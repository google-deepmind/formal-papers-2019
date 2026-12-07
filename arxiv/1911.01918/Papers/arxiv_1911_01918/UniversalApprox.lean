module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi,
   Li Geoffrey Ye, "Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and
   Comparison", arXiv:1911.01918 (v3), https://arxiv.org/abs/1911.01918. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs
public import Papers.arxiv_1911_01918.ParamBallAndAffine

import PaperLib.NumericalAnalysis.NeuralNetwork.FiniteInterpolation
import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Depth/Width Alignment and Universal L² Approximation of the MMSE Estimator

Formalizes Remark `\ref{remark2}` (`\eqref{affine-remark}`) and Theorem 2 (`\label{theorem1}`,
`\eqref{theo1-2}`, Remark `\ref{remark3}`) of
`inference.tex` (`arXiv:1911.01918v3`) under standard Lean axioms:

- `relu_dnn_depth_extend`: depth alignment via `ANN.extendDepth` preserving realizations.
- `exists_dnnFun_eq_realize_of_dims_eq`, `exists_dnnFun_eq_affine_of_two_le_length`: realizing
  architecture-matching networks and arbitrary affine maps on ReLU templates with `2 ≤ Φ₀.length`
  and hidden widths `≥ 2d`.
- `theorem2_approx_error`: `L²(P)` universal approximation of `mmseEstimator P x h` by a ReLU DNN
  with at most `Nat.clog 2 (d + 1)` hidden layers (covering `d = 0`, `d = 1` via hat
  interpolation, and `2 ≤ d` via clamped single-hidden-layer ReLU approximation).
- `theorem2_paramBall_approx_error`: uniform `ε`-approximation witness `θo ∈ paramBall Φ₀ B`
  with excess MSE bound.
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix BoundedContinuousFunction

namespace Papers.arxiv_1911_01918

section DepthAndWidthExtensions

private lemma mem_paramBall_self (Φ : ANN) (θ : Fin Φ.chain.paramCount → ℝ) :
    θ ∈ paramBall Φ √(∑ p, θ p ^ 2) := by
  rw [mem_paramBall_iff, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma memLp_dnnFun_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hx2 : MemLp x 2 P)
    {B : ℝ} {θ : Fin Φ.chain.paramCount → ℝ} (hθ : θ ∈ paramBall Φ B) :
    MemLp (fun ω ↦ dnnFun Φ hin hout θ (x ω)) 2 P := by
  obtain ⟨C, _, hlin⟩ := exists_linearGrowth_paramBall Φ hin hout B
  have hm := (measurable_dnnFun Φ hin hout θ).comp hx
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx2).add
      (integrable_const 1)).const_mul (2 * C ^ 2) |>.mono'
      (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_))
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (hlin θ hθ (x ω)) 2).trans_eq (mul_pow _ _ _)
  have hsq : (‖x ω‖ + 1) ^ 2 ≤ 2 * (‖x ω‖ ^ 2 + 1) := by nlinarith [sq_nonneg (‖x ω‖ - 1)]
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg C)).trans_eq (by ring))

private lemma dnnFun_eq_realize_of_ofParams_eq {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = d) {θ : Fin Φ.chain.paramCount → ℝ} {c : ANNChain Φ.inDim Φ.outDim}
    (hc : Φ.chain.ofParams θ = c) (z : EuclideanSpace ℝ (Fin d)) :
    dnnFun Φ hin hout θ z = (ANN.mk Φ.inDim Φ.outDim c).realizeEuclidVec relu hin hout z := by
  rw [dnnFun_def]; exact congrArg (fun ch : ANNChain Φ.inDim Φ.outDim ↦
    (ANN.mk Φ.inDim Φ.outDim ch).realizeEuclidVec relu hin hout z) hc

private lemma norm_sq_euclid1_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_euclid1_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [norm_sq_euclid1_eq, sq_abs])

/-- **Depth alignment (`Remark \ref{remark2}`)**: any ReLU DNN `Φ` with `Φ.length ≤ L'` extends
via `ANN.extendDepth` to depth `L'` while preserving input/output dimensions and realization. -/
theorem relu_dnn_depth_extend {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    {L' : ℕ} (hL : Φ.length ≤ L') :
    let Φ' := Φ.extendDepth L'
    ∃ (hin' : Φ'.inDim = d) (hout' : Φ'.outDim = d),
      Φ'.length = L' ∧
      Φ'.realizeEuclidVec relu hin' hout' = Φ.realizeEuclidVec relu hin hout := by
  refine ⟨(ANN.inDim_extendDepth Φ L').trans hin, (ANN.outDim_extendDepth Φ L').trans hout,
    ANN.length_extendDepth Φ hL, funext fun x ↦ PiLp.ext fun i ↦ ?_⟩
  rw [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realizeEuclidVec_apply,
    ANN.realizeAt_apply]
  exact congrFun (ANN.realize_extendDepth Φ L' (castVec hin x.ofLp)) (i.cast hout.symm)

/-- Any `ANN` sharing layer dimensions `Φ₁.dims = Φ₀.dims` has a parameter vector realizing `Φ₁`
on `Φ₀`. -/
lemma exists_dnnFun_eq_realize_of_dims_eq {d : ℕ} {Φ₁ Φ₀ : ANN}
    (hdims : Φ₁.dims = Φ₀.dims) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = d) :
    ∃ (hin₁ : Φ₁.inDim = d) (hout₁ : Φ₁.outDim = d) (θ : Fin Φ₀.chain.paramCount → ℝ),
      dnnFun Φ₀ hin₀ hout₀ θ = Φ₁.realizeEuclidVec relu hin₁ hout₁ := by
  rcases Φ₁ with ⟨m₁, n₁, c₁⟩
  have h_in := ANN.inDim_eq_of_dims_eq hdims; have h_out := ANN.outDim_eq_of_dims_eq hdims
  obtain ⟨θ, hθ⟩ := ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain (c₁.cast h_in h_out)
    ((ANNChain.dims_cast h_in h_out c₁).trans hdims)
  refine ⟨h_in.trans hin₀, h_out.trans hout₀, θ, funext fun x ↦ ?_⟩
  rw [dnnFun_eq_realize_of_ofParams_eq Φ₀ hin₀ hout₀ hθ x]
  exact PiLp.ext fun i ↦ by
    simp [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk, ANNChain.realize_cast]

/-- **Deep and wide affine representation (`Remark \ref{remark2}`, `\eqref{affine-remark}`)**:
any ReLU template `Φ₀` with `2 ≤ Φ₀.length` and every hidden width at least `2 * d` represents an
arbitrary affine map `x ↦ W x + b` on `\mathbb{R}^d`. -/
theorem exists_dnnFun_eq_affine_of_two_le_length {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (hL : 2 ≤ Φ₀.length)
    (hw : ∀ k < Φ₀.length - 1, 2 * d ≤ Φ₀.dimAt (k + 1))
    (W : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    ∃ θ : Fin Φ₀.chain.paramCount → ℝ, dnnFun Φ₀ hin hout θ = fun x ↦ W.toEuclideanLin x + b := by
  let w : Fin (Φ₀.length - 1) → ℕ := fun k ↦ Φ₀.dimAt (k.val + 1)
  let Φ₁ : ANN := affineReluNetDeep W b Φ₀.length hL w
  have hlen₁ := length_affineReluNetDeep W b Φ₀.length hL w
  have hdims : Φ₁.dims = Φ₀.dims := by
    rw [ANN.dims_eq_ofFn_dimAt Φ₁, ANN.dims_eq_ofFn_dimAt Φ₀]
    refine List.ext_getElem (by simp only [List.length_ofFn]; exact congrArg (· + 1) hlen₁)
      fun i _ hi2 ↦ ?_
    simp only [List.getElem_ofFn]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [Φ₁, inDim_affineReluNetDeep, hin]
    · by_cases hitop : i = Φ₀.length
      · subst hitop; rw [← hlen₁, ANN.dimAt_length, hlen₁, ANN.dimAt_length,
          outDim_affineReluNetDeep, hout]
      · have hik : i - 1 < Φ₀.length - 1 := by rw [List.length_ofFn] at hi2; omega
        have hdim := dimAt_affineReluNetDeep W b Φ₀.length hL w ⟨i - 1, hik⟩
        dsimp only [w] at hdim
        rwa [show (⟨i - 1, hik⟩ : Fin (Φ₀.length - 1)).val + 1 = i by simp; omega] at hdim
  obtain ⟨hin₁, hout₁, θ, hθ⟩ := exists_dnnFun_eq_realize_of_dims_eq hdims hin hout
  refine ⟨θ, funext fun x ↦ ?_⟩; rw [hθ]
  have hcast : Φ₁.realizeEuclidVec relu hin₁ hout₁ x = Φ₁.realizeEuclidVec relu
      (inDim_affineReluNetDeep W b Φ₀.length hL w)
      (outDim_affineReluNetDeep W b Φ₀.length hL w) x := PiLp.ext fun _ ↦ rfl
  rw [hcast, realizeEuclidVec_affineReluNetDeep W b Φ₀.length hL w (fun k ↦ hw k.val k.isLt) x]

end DepthAndWidthExtensions

section Theorem2Approximation

private noncomputable def clampL1 (d : ℕ) (M : ℝ) : AffineLayer d (2 * d) where
  weight := Matrix.of fun idx j ↦ if (finProdFinEquiv.symm idx).2 = j then 1 else 0
  bias := fun idx ↦ if (finProdFinEquiv.symm idx).1 = (0 : Fin 2) then M else -M

private noncomputable def clampL2 (d : ℕ) (M : ℝ) : AffineLayer (2 * d) d where
  weight := Matrix.of fun i idx ↦
    if (finProdFinEquiv.symm idx).2 = i then
      if (finProdFinEquiv.symm idx).1 = (0 : Fin 2) then 1 else -1
    else 0
  bias := fun _ ↦ -M

private noncomputable def clampNet (d : ℕ) (M : ℝ) : ANN :=
  ANN.mk d d (ANNChain.cons (clampL1 d M) (ANNChain.single (clampL2 d M)))

private lemma realize_clampNet (d : ℕ) (M : ℝ) (y : Fin d → ℝ) (i : Fin d) :
    (clampNet d M).realize relu y i = relu (y i + M) - relu (y i - M) - M := by
  dsimp only [clampNet]
  rw [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Pi.add_apply, Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have hev : ∀ sgn k, (clampL1 d M).eval y (finProdFinEquiv (sgn, k)) =
      y k + (if sgn = 0 then M else -M) := fun sgn k ↦ by
    simp only [clampL1, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Equiv.symm_apply_apply]; simp
  have ht0 : ∀ k, (clampL2 d M).weight i (finProdFinEquiv (0, k)) * relu (y k + M) =
      if k = i then relu (y k + M) else 0 := fun k ↦ by
    simp only [clampL2, Matrix.of_apply, Equiv.symm_apply_apply]; split_ifs <;> simp
  have ht1 : ∀ k, (clampL2 d M).weight i (finProdFinEquiv (1, k)) * relu (y k - M) =
      if k = i then -relu (y k - M) else 0 := fun k ↦ by
    simp only [clampL2, Matrix.of_apply, Equiv.symm_apply_apply]
    split_ifs with hk h1 <;> [exact absurd h1 (by decide); simp; simp]
  have hbias : (clampL2 d M).bias i = -M := rfl
  simp only [multidimAct_apply, hev, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, ← sub_eq_add_neg]
  simp only [ht0, ht1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hbias, ← sub_eq_add_neg]

private lemma abs_realize_clampNet_le {d : ℕ} {M : ℝ} (hM : 0 ≤ M) (y : Fin d → ℝ) (i : Fin d) :
    |(clampNet d M).realize relu y i| ≤ M := by
  rw [realize_clampNet]
  rcases le_total (y i) (-M) with hlo | hlo
  · rw [relu_eq_zero_of_nonpos (by linarith), relu_eq_zero_of_nonpos (by linarith)]
    simp [abs_neg, abs_of_nonneg hM]
  · rcases le_total (y i) M with hmid | hhi
    · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith)]
      ring_nf; exact abs_le.mpr ⟨by linarith, hmid⟩
    · rw [relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith)]
      ring_nf; exact le_of_eq (abs_of_nonneg hM)

private lemma realize_clampNet_eq_of_abs_le {d : ℕ} {M : ℝ} (y : Fin d → ℝ)
    (hy : ∀ i : Fin d, |y i| ≤ M) (i : Fin d) : (clampNet d M).realize relu y i = y i := by
  rw [realize_clampNet]; have := abs_le.mp (hy i)
  rw [relu_eq_self_of_nonneg (by linarith), relu_eq_zero_of_nonpos (by linarith)]; ring

private lemma reluHat_grid_partition {R δ₁ : ℝ} {m : ℕ} (hR : 0 < R) (hm : 0 < m)
    (hδ₁ : δ₁ = (2 * R) / (m : ℝ)) :
    let s : Fin (m + 1) → ℝ := fun i ↦ -R + (i.val : ℝ) * δ₁
    (∀ u : ℝ, ∑ i : Fin (m + 1), reluHat (s i) δ₁ u ≤ 1) ∧
    (∀ u ∈ Set.Icc (-R) R, ∑ i : Fin (m + 1), reluHat (s i) δ₁ u = 1) := by
  intro s
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ_pos : 0 < δ₁ := by rw [hδ₁]; positivity
  have hs0 : s 0 = -R := by simp [s]
  have hsm : s (Fin.last m) = R := by
    simp only [s, Fin.val_last, hδ₁, mul_div_cancel₀ _ hm_pos.ne']; ring
  have hs_diff : ∀ i j : Fin (m + 1), s j - s i = ((j.val : ℝ) - (i.val : ℝ)) * δ₁ :=
    fun i j ↦ by simp only [s]; ring
  have h_int : ∀ u : ℝ, -R < u → u < R → ∑ i : Fin (m + 1), reluHat (s i) δ₁ u = 1 := by
    intro u hlt0 hltm
    have hrat : (u + R) / δ₁ < (m : ℝ) := by
      rw [hδ₁, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    let k : ℕ := Nat.floor ((u + R) / δ₁)
    have hk_le : (k : ℝ) ≤ (u + R) / δ₁ := Nat.floor_le (div_nonneg (by linarith) hδ_pos.le)
    have hk_lt : k < m := by exact_mod_cast lt_of_le_of_lt hk_le hrat
    let i0 : Fin (m + 1) := ⟨k, by omega⟩; let i1 : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hlo : s i0 ≤ u := by have := (le_div_iff₀ hδ_pos).mp hk_le; simp only [s, i0]; linarith
    have hhi : u < s i1 := by
      have := (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one ((u + R) / δ₁))
      simp only [s, i1]; push_cast; linarith
    have hzero : ∀ i ∉ ({i0, i1} : Finset (Fin (m + 1))), reluHat (s i) δ₁ u = 0 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      refine reluHat_eq_zero_of_abs_sub_ge hδ_pos ?_
      have hne1 : i.val ≠ k := fun h ↦ hi.1 (Fin.ext h)
      have hne2 : i.val ≠ k + 1 := fun h ↦ hi.2 (Fin.ext h)
      rcases (by omega : i.val < k ∨ k + 1 < i.val) with hlt | hgt
      · have h1 : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        have h2 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ k - i.val) hδ_pos.le
        exact (show δ₁ ≤ u - s i by nlinarith [hs_diff i i0]).trans (le_abs_self _)
      · have h1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hgt
        have h2 := mul_le_mul_of_nonneg_right
          (by linarith : (1 : ℝ) ≤ (i.val : ℝ) - ((k + 1 : ℕ) : ℝ)) hδ_pos.le
        exact (show δ₁ ≤ s i - u by nlinarith [hs_diff i1 i]).trans
          (by rw [abs_sub_comm]; exact le_abs_self _)
    rw [← Finset.sum_subset (Finset.subset_univ {i0, i1}) (fun i _ hi ↦ hzero i hi),
      Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])]
    let α : ℝ := (u - s i0) / δ₁
    have hsi1 : s i1 = s i0 + δ₁ := by
      have := hs_diff i0 i1; simp only [i0, i1, Nat.cast_add, Nat.cast_one] at this; linarith
    rw [reluHat_eq_max, reluHat_eq_max, show (u - s i1) / δ₁ = α - 1 by
      rw [hsi1, show u - (s i0 + δ₁) = (u - s i0) - δ₁ by ring, sub_div, div_self hδ_pos.ne']]
    change max 0 (1 - |α|) + max 0 (1 - |α - 1|) = 1
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hlo) hδ_pos.le
    have hα1 : α < 1 := by rw [div_lt_one hδ_pos]; linarith
    rw [abs_of_nonneg hα0, abs_of_neg (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hle_negR : ∀ u ≤ -R, ∑ i : Fin (m + 1), reluHat (s i) δ₁ u = reluHat (s 0) δ₁ u :=
    fun u hu ↦ Finset.sum_eq_single 0 (fun i _ hi ↦ reluHat_eq_zero_of_abs_sub_ge hδ_pos (by
      have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)
      have h2 := mul_le_mul_of_nonneg_right hi1 hδ_pos.le
      exact (show δ₁ ≤ s i - u by nlinarith [hs_diff 0 i, hs0]).trans
        (by rw [abs_sub_comm]; exact le_abs_self _))) (by simp)
  have hge_R : ∀ u ≥ R,
      ∑ i : Fin (m + 1), reluHat (s i) δ₁ u = reluHat (s (Fin.last m)) δ₁ u := fun u hu ↦
    Finset.sum_eq_single (Fin.last m) (fun i _ hi ↦ reluHat_eq_zero_of_abs_sub_ge hδ_pos (by
      have hi1 : (i.val : ℝ) + 1 ≤ (m : ℝ) := by
        exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hi (Fin.ext h)
      have hm_eq := hs_diff i (Fin.last m); simp only [Fin.val_last, hsm] at hm_eq
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ m - i.val) hδ_pos.le
      exact (show δ₁ ≤ u - s i by nlinarith).trans (le_abs_self _))) (by simp)
  refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
  · by_cases h0 : u ≤ -R
    · rw [hle_negR u h0]; exact reluHat_le_one _ _ _
    · by_cases hm' : R ≤ u
      · rw [hge_R u hm']; exact reluHat_le_one _ _ _
      · exact (h_int u (lt_of_not_ge h0) (lt_of_not_ge hm')).le
  · rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0, hle_negR (-R) le_rfl, ← hs0, reluHat_self]
    · rcases eq_or_lt_of_le hu.2 with h1 | h1
      · rw [h1, hge_R R le_rfl, ← hsm, reluHat_self]
      · exact h_int u h0 h1

private lemma exists_closedBall_compl_measure_lt {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ (μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ).toReal < δ := by
  have hinter : (⋂ n : ℕ, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ))ᶜ) = ∅ := by
    ext z; simp [exists_nat_ge ‖z‖]
  have ht := tendsto_measure_iInter_atTop
    (fun n : ℕ ↦ measurableSet_closedBall.compl.nullMeasurableSet)
    (fun _ _ hmn _ hz ↦ by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hz)
    ⟨0, measure_ne_top μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (0 : ℕ))ᶜ⟩
  rw [hinter, measure_empty] at ht
  have ht' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  rw [ENNReal.toReal_zero] at ht'
  obtain ⟨n, hn⟩ := (ht'.eventually (Iio_mem_nhds hδ)).exists
  refine ⟨max (n : ℝ) 1, by positivity, lt_of_le_of_lt (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun z hz ↦ ?_)) hn⟩
  simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using
    lt_of_le_of_lt (le_max_left (n : ℝ) 1) (by simpa using hz)

private lemma integral_sq_sub_mmse_le_of_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x)
    {g : EuclideanSpace ℝ (Fin d) →ᵇ EuclideanSpace ℝ (Fin d)}
    (hgh_int : Integrable (fun ω ↦ ‖g (x ω) - mmseEstimator P x h (x ω)‖ ^ 2) P)
    {ε Mf R : ℝ} (hε : 0 < ε) (hgh_le : ∫ ω, ‖g (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P ≤ ε / 4)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf_cont : Continuous f)
    (hf_bd : ∀ z, ‖f z‖ ≤ Mf)
    (hball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ‖f z - g z‖ ^ 2 ≤ ε / 8)
    (hcompl : ((P.map x) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ).toReal ≤
      ε / (8 * ((Mf + ‖g‖) ^ 2 + 1))) :
    ∫ ω, ‖f (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P ≤ ε := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  let B₀ : ℝ := (Mf + ‖g‖) ^ 2 + 1
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖f z - g z‖ ^ 2
  have hφ_cont : Continuous φ := (hf_cont.sub g.continuous).norm.pow 2
  have hφ_bd : ∀ z, 0 ≤ φ z ∧ φ z ≤ B₀ := fun z ↦ ⟨sq_nonneg _, by
    have := (norm_sub_le (f z) (g z)).trans (add_le_add (hf_bd z) (g.norm_coe_le_norm z))
    linarith [pow_le_pow_left₀ (norm_nonneg _) this 2]⟩
  have : IsProbabilityMeasure (P.map x) :=
    (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have hφ_int : Integrable φ (P.map x) := Integrable.of_bound hφ_cont.aestronglyMeasurable B₀
    (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hφ_bd z).1]; exact (hφ_bd z).2)
  have hfg_int : Integrable (fun ω ↦ φ (x ω)) P := Integrable.of_bound
    (hφ_cont.measurable.comp hx).aestronglyMeasurable B₀ (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hφ_bd (x ω)).1]; exact (hφ_bd (x ω)).2)
  have hK1 : ((P.map x) K).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (measure_ne_top (P.map x) Set.univ)
      (measure_mono (Set.subset_univ K))
  have hK_le : ∫ z in K, φ z ∂(P.map x) ≤ ε / 8 := by
    have h1 := setIntegral_mono_on hφ_int.integrableOn
      (integrableOn_const (hs := measure_ne_top _ K)) measurableSet_closedBall hball
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hK1 (by linarith)).trans_eq (one_mul _))
  have hKc_le : ∫ z in Kᶜ, φ z ∂(P.map x) ≤ ε / 8 := by
    have h1 := setIntegral_mono_on hφ_int.integrableOn
      (integrableOn_const (hs := measure_ne_top _ Kᶜ))
      (measurableSet_closedBall : MeasurableSet K).compl (fun z _ ↦ (hφ_bd z).2)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h1
    have h2 := mul_le_mul_of_nonneg_right hcompl (by positivity : 0 ≤ B₀)
    rw [show (ε / (8 * B₀)) * B₀ = ε / 8 by field_simp [(by positivity : (0 : ℝ) < B₀).ne']] at h2
    exact h1.trans h2
  have hfg_le : ∫ ω, ‖f (x ω) - g (x ω)‖ ^ 2 ∂P ≤ ε / 4 := by
    have hmap : ∫ ω, φ (x ω) ∂P = ∫ z, φ z ∂(P.map x) :=
      (integral_map hx.aemeasurable hφ_cont.aestronglyMeasurable).symm
    have hadd := integral_add_compl (measurableSet_closedBall : MeasurableSet K) hφ_int
    change ∫ ω, φ (x ω) ∂P ≤ ε / 4; linarith
  have hpt : ∀ ω, ‖f (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ≤
      2 * ‖f (x ω) - g (x ω)‖ ^ 2 + 2 * ‖g (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 := fun ω ↦ by
    have htri := norm_sub_le_norm_sub_add_norm_sub (f (x ω)) (g (x ω)) (mmseEstimator P x h (x ω))
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖f (x ω) - g (x ω)‖ - ‖g (x ω) - mmseEstimator P x h (x ω)‖)]
  have hint := (hfg_int.const_mul 2).add (hgh_int.const_mul 2)
  have h_left_int : Integrable (fun ω ↦ ‖f (x ω) - mmseEstimator P x h (x ω)‖ ^ 2) P :=
    hint.mono' ((((hf_cont.measurable.comp hx).sub
      ((measurable_mmseEstimator P x h).comp hx)).norm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hmono := integral_mono h_left_int hint hpt
  dsimp only [Pi.add_apply, φ] at hmono
  rw [integral_add (hfg_int.const_mul 2) (hgh_int.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono
  linarith

/-- **Theorem 2 (`\label{theorem1}`, `inference.tex:393-400`)**: for any `ε > 0`, `mmseEstimator`
can be approximated in `L²(P)` within `ε` by a ReLU DNN with at most `⌈log_2(d + 1)⌉ =
Nat.clog 2 (d + 1)` hidden layers, uniformly across `d = 0`, `d = 1`, and `2 ≤ d`. -/
theorem theorem2_approx_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {x h : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hh : MemLp h 2 P) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d),
      Φ.chain.hiddenLength ≤ Nat.clog 2 (d + 1) ∧
      ∫ ω, ‖Φ.realizeEuclidVec relu hin hout (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P ≤ ε := by
  by_cases hd0 : d = 0
  · subst hd0; let Φ : ANN := ANN.affineANN (0 : Matrix (Fin 0) (Fin 0) ℝ) 0
    refine ⟨Φ, ANN.inDim_affineANN _ _, ANN.outDim_affineANN _ _, Nat.zero_le _, ?_⟩
    have hzero : ∀ ω, ‖Φ.realizeEuclidVec relu (ANN.inDim_affineANN _ _)
        (ANN.outDim_affineANN _ _) (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 = 0 := fun ω ↦ by
      rw [show Φ.realizeEuclidVec relu _ _ (x ω) = mmseEstimator P x h (x ω) from
        PiLp.ext fun i ↦ Fin.elim0 i, sub_self, norm_zero]; norm_num
    simp only [hzero, integral_zero]; exact hε.le
  · have hfo_comp := memLp_mmseEstimator_comp (x := x) hh
    have hfo_mem : MemLp (mmseEstimator P x h) 2 (P.map x) := by
      rw [memLp_map_measure_iff (stronglyMeasurable_mmseEstimator P x h).aestronglyMeasurable
        hx.aemeasurable]; exact hfo_comp
    have : IsProbabilityMeasure (P.map x) :=
      (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
    obtain ⟨g, hg_err, hg_mem⟩ := (show MemLp (mmseEstimator P x h) (ENNReal.ofReal 2) (P.map x)
      by simpa only [ENNReal.ofReal_ofNat] using hfo_mem)
      |>.exists_boundedContinuous_integral_rpow_sub_le (p := 2) zero_lt_two
        (show 0 < ε / 4 by linarith)
    have hg_comp : MemLp (fun ω ↦ g (x ω)) 2 P :=
      (memLp_map_measure_iff g.continuous.measurable.aestronglyMeasurable hx.aemeasurable).mp
        (by simpa only [ENNReal.ofReal_ofNat] using hg_mem)
    have hgh_int := (memLp_two_iff_integrable_sq_norm
      (hg_comp.sub hfo_comp).aestronglyMeasurable).mp (hg_comp.sub hfo_comp)
    have hgh_le : ∫ ω, ‖g (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P ≤ ε / 4 := by
      have hm_g : Measurable (fun z ↦ ‖mmseEstimator P x h z - g z‖ ^ 2) :=
        ((measurable_mmseEstimator P x h).sub g.continuous.measurable).norm.pow_const 2
      have hmap : ∫ z, ‖mmseEstimator P x h z - g z‖ ^ 2 ∂(P.map x) =
          ∫ ω, ‖g (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P := by
        rw [integral_map hx.aemeasurable hm_g.aestronglyMeasurable]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp; rw [norm_sub_rev])
      simpa only [Real.rpow_two, hmap] using hg_err
    let M : ℝ := max 1 ‖g‖
    have hg_bd : ∀ z, ‖g z‖ ≤ M := fun z ↦ (g.norm_coe_le_norm z).trans (le_max_right 1 ‖g‖)
    by_cases hd1 : d = 1
    · subst hd1
      obtain ⟨R, hR_pos, hR_meas⟩ := exists_closedBall_compl_measure_lt (P.map x)
        (show 0 < ε / (8 * ((M + ‖g‖) ^ 2 + 1)) by positivity)
      let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 R
      obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).uniformContinuousOn_of_continuous
          g.continuous.continuousOn) (√(ε / 8)) (by positivity)
      obtain ⟨m, hm_lt⟩ := exists_nat_gt (2 * R / δ)
      let m' : ℕ := max m 1
      have hm'_pos : 0 < m' := Nat.lt_of_lt_of_le zero_lt_one (le_max_right m 1)
      let δ₁ : ℝ := (2 * R) / (m' : ℝ); have hδ₁_pos : 0 < δ₁ := by positivity
      have hδ₁_lt : δ₁ < δ := by
        have hlt : 2 * R / δ < (m' : ℝ) :=
          lt_of_lt_of_le hm_lt (by exact_mod_cast le_max_left m 1)
        rw [show δ₁ = 2 * R / (m' : ℝ) from rfl, div_lt_iff₀ (Nat.cast_pos.mpr hm'_pos)]
        rw [div_lt_iff₀ hδ_pos] at hlt; linarith
      let s : Fin (m' + 1) → ℝ := fun i ↦ -R + (i.val : ℝ) * δ₁
      let pt : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
      let Φ : ANN :=
        ANN.hatInterpRelu (fun _ : Fin 1 ↦ 1) s δ₁ (fun i (_ : Fin 1) ↦ (g (pt (s i))) 0)
      have hpart := reluHat_grid_partition hR_pos hm'_pos rfl; dsimp only at hpart
      have hΦ_apply : ∀ z : EuclideanSpace ℝ (Fin 1),
          (Φ.realizeEuclidVec relu (ANN.inDim_hatInterpRelu _ _ _ _)
            (ANN.outDim_hatInterpRelu _ _ _ _) z) 0 =
            ∑ i : Fin (m' + 1), (g (pt (s i))) 0 * reluHat (s i) δ₁ (z 0) := fun z ↦ by
        have h := ANN.realize_hatInterpRelu (fun _ : Fin 1 ↦ 1) s δ₁
          (fun i (_ : Fin 1) ↦ (g (pt (s i))) 0) z.ofLp (0 : Fin 1)
        have hdot : (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ z.ofLp = z 0 := by simp [dotProduct]
        rw [ANN.realizeEuclidVec_apply]; dsimp only [Φ]; rw [hdot] at h; simpa using h
      have hΦ_glob : ∀ z : EuclideanSpace ℝ (Fin 1),
          ‖Φ.realizeEuclidVec relu (ANN.inDim_hatInterpRelu _ _ _ _)
            (ANN.outDim_hatInterpRelu _ _ _ _) z‖ ≤ M := fun z ↦ by
        rw [norm_euclid1_eq, hΦ_apply z]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (g := fun i ↦ M * reluHat (s i) δ₁ (z 0)) fun i _ ↦ ?_).trans ?_)
        · rw [abs_mul, abs_of_nonneg (reluHat_nonneg _ _ _)]
          exact mul_le_mul_of_nonneg_right (norm_euclid1_eq _ ▸ hg_bd (pt (s i)))
            (reluHat_nonneg _ _ _)
        · rw [← Finset.mul_sum]; nlinarith [hpart.1 (z 0), le_max_left 1 ‖g‖]
      have hΦ_ball : ∀ z ∈ K,
          ‖Φ.realizeEuclidVec relu (ANN.inDim_hatInterpRelu _ _ _ _)
            (ANN.outDim_hatInterpRelu _ _ _ _) z - g z‖ ^ 2 ≤ ε / 8 := fun z hz ↦ by
        have hsum1 : ∑ i : Fin (m' + 1), reluHat (s i) δ₁ (z 0) = 1 :=
          hpart.2 (z 0) (abs_le.mp (by simpa [K, norm_euclid1_eq] using hz))
        rw [norm_sq_euclid1_eq, PiLp.sub_apply, hΦ_apply z]
        have hdiff : (∑ i : Fin (m' + 1), (g (pt (s i))) 0 * reluHat (s i) δ₁ (z 0)) - (g z) 0 =
            ∑ i : Fin (m' + 1), ((g (pt (s i))) 0 - (g z) 0) * reluHat (s i) δ₁ (z 0) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]; rw [← Finset.mul_sum, hsum1, mul_one]
        have hterm : ∀ i : Fin (m' + 1), |((g (pt (s i))) 0 - (g z) 0) * reluHat (s i) δ₁ (z 0)| ≤
            √(ε / 8) * reluHat (s i) δ₁ (z 0) := fun i ↦ by
          rw [abs_mul, abs_of_nonneg (reluHat_nonneg _ _ _)]
          by_cases hw : reluHat (s i) δ₁ (z 0) = 0
          · simp [hw]
          · have hlt : |z 0 - s i| < δ₁ := by_contra fun hge ↦
              hw (reluHat_eq_zero_of_abs_sub_ge hδ₁_pos (not_lt.mp hge))
            have h2R : (i.val : ℝ) * δ₁ ≤ 2 * R :=
              (mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt : (i.val : ℝ) ≤ m')
                hδ₁_pos.le).trans_eq (by
                  dsimp only [δ₁]; exact mul_div_cancel₀ _ (Nat.cast_pos.mpr hm'_pos).ne')
            have hpt_mem : pt (s i) ∈ K := by
              simp only [K, Metric.mem_closedBall, dist_zero_right, norm_euclid1_eq, pt, s]
              exact abs_le.mpr
                ⟨by linarith [show 0 ≤ (i.val : ℝ) * δ₁ by positivity], by linarith⟩
            have huc := hδ_uc (pt (s i)) hpt_mem z hz (by
              rw [dist_eq_norm, norm_euclid1_eq, PiLp.sub_apply]
              change |s i - z 0| < δ; rw [abs_sub_comm]; exact lt_trans hlt hδ₁_lt)
            rw [dist_eq_norm, norm_euclid1_eq, PiLp.sub_apply] at huc
            exact mul_le_mul_of_nonneg_right huc.le (reluHat_nonneg _ _ _)
        have habs : |(∑ i : Fin (m' + 1), (g (pt (s i))) 0 * reluHat (s i) δ₁ (z 0)) -
            (g z) 0| ≤ √(ε / 8) := by
          rw [hdiff]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
            hterm i).trans_eq (by rw [← Finset.mul_sum, hsum1, mul_one]))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rwa [sq_abs, Real.sq_sqrt (by linarith)] at hsq
      refine ⟨Φ, ANN.inDim_hatInterpRelu _ _ _ _, ANN.outDim_hatInterpRelu _ _ _ _, ?_,
        integral_sq_sub_mmse_le_of_approx hx hgh_int hε hgh_le
          (Φ.continuous_realizeEuclidVec continuous_relu _ _) hΦ_glob hΦ_ball hR_meas.le⟩
      dsimp only [Φ]; change (ANN.hatInterpRelu _ _ _ _).hiddenLength ≤ Nat.clog 2 (1 + 1)
      rw [ANN.hiddenLength_hatInterpRelu]; decide
    · have hd2 : 2 ≤ d := by omega
      let M' : ℝ := √(d : ℝ) * (M + 1)
      obtain ⟨R, _, hR_meas⟩ := exists_closedBall_compl_measure_lt (P.map x)
        (show 0 < ε / (8 * ((M' + ‖g‖) ^ 2 + 1)) by positivity)
      obtain ⟨N, W₁, b₁, W₂, hΨ⟩ :=
        exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial
          continuous_relu relu_not_isPolynomialFun (isCompact_closedBall 0 R)
          g.continuous.continuousOn (by positivity : 0 < min (1 / 2) (√(ε / 8)))
      let Ψ : ANN := ANN.singleHiddenLayerMulti W₁ b₁ W₂
      have hinΨ := ANN.inDim_singleHiddenLayerMulti W₁ b₁ W₂
      have houtΨ := ANN.outDim_singleHiddenLayerMulti W₁ b₁ W₂
      let hCin : (clampNet d (M + 1)).inDim = d := rfl
      let hCout : (clampNet d (M + 1)).outDim = d := rfl
      let Φ : ANN := (clampNet d (M + 1)).comp Ψ (hCin.trans houtΨ.symm)
      have hinΦ : Φ.inDim = d := (ANN.inDim_comp (clampNet d (M + 1)) Ψ _).trans hinΨ
      have houtΦ : Φ.outDim = d := (ANN.outDim_comp (clampNet d (M + 1)) Ψ _).trans hCout
      have hreal_i : ∀ (z : EuclideanSpace ℝ (Fin d)) (i : Fin d),
          Φ.realizeEuclidVec relu hinΦ houtΦ z i =
            (clampNet d (M + 1)).realize relu (Ψ.realizeAt relu hinΨ houtΨ z.ofLp) i :=
        fun z i ↦ ANN.realizeEuclidVec_apply _ _ _ _ _ _ ▸
          congrFun (ANN.realizeAt_comp (clampNet d (M + 1)) Ψ (hCin.trans houtΨ.symm)
            relu hinΨ houtΨ hCin hCout z.ofLp) i
      have hΦ_glob : ∀ z : EuclideanSpace ℝ (Fin d),
          ‖Φ.realizeEuclidVec relu hinΦ houtΦ z‖ ≤ M' := fun z ↦ by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (M + 1) ^ 2) fun i _ ↦ ?_).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [M']; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)])
        rw [Real.norm_eq_abs, sq_abs, hreal_i]
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_realize_clampNet_le
          (show 0 ≤ M + 1 by linarith [le_max_left 1 ‖g‖])
          (Ψ.realizeAt relu hinΨ houtΨ z.ofLp) i) 2
        rwa [sq_abs] at hsq
      have hΦ_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          ‖Φ.realizeEuclidVec relu hinΦ houtΦ z - g z‖ ^ 2 ≤ ε / 8 := fun z hz ↦ by
        have hΨz := hΨ z hz
        have hΨ_bd : ∀ i : Fin d, |Ψ.realizeAt relu hinΨ houtΨ z.ofLp i| ≤ M + 1 := fun i ↦ by
          have hi : |Ψ.realizeAt relu hinΨ houtΨ z.ofLp i| ≤
              ‖Ψ.realizeEuclidVec relu hinΨ houtΨ z‖ := by
            simpa [ANN.realizeEuclidVec_apply, Real.norm_eq_abs] using
              PiLp.norm_apply_le (Ψ.realizeEuclidVec relu hinΨ houtΨ z) i
          have htri := norm_add_le (g z) (Ψ.realizeEuclidVec relu hinΨ houtΨ z - g z)
          rw [add_sub_cancel] at htri
          exact hi.trans (by linarith [hg_bd z, hΨz.le, min_le_left (1 / 2 : ℝ) (√(ε / 8))])
        have heq_z : Φ.realizeEuclidVec relu hinΦ houtΦ z =
            Ψ.realizeEuclidVec relu hinΨ houtΨ z := PiLp.ext fun i ↦ by
          rw [hreal_i]; exact (realize_clampNet_eq_of_abs_le
            (Ψ.realizeAt relu hinΨ houtΨ z.ofLp) hΨ_bd i).trans
            (ANN.realizeEuclidVec_apply Ψ relu hinΨ houtΨ z i).symm
        rw [heq_z]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hΨz.le.trans (min_le_right _ _)) 2
        rwa [Real.sq_sqrt (by linarith)] at hsq
      refine ⟨Φ, hinΦ, houtΦ, ?_, integral_sq_sub_mmse_le_of_approx hx hgh_int hε hgh_le
        (Φ.continuous_realizeEuclidVec continuous_relu hinΦ houtΦ) hΦ_glob hΦ_ball hR_meas.le⟩
      dsimp only [Φ]
      change ((clampNet d (M + 1)).comp Ψ (hCin.trans houtΨ.symm)).hiddenLength ≤
        Nat.clog 2 (d + 1)
      rw [ANN.hiddenLength_def, ANN.length_comp, ANN.length_singleHiddenLayerMulti]
      have : (clampNet d (M + 1)).length = 2 := rfl
      have hclog : 2 ≤ Nat.clog 2 (d + 1) := by
        rw [← (by decide : Nat.clog 2 3 = 2)]; exact Nat.clog_mono_right 2 (by omega)
      omega

/-- **Theorem 2 on parameter balls (`\label{theorem1}` + `\eqref{theo1-2}`)**: when `x ∈ L²(P)`
and `h` is measurable in `L²(P)`, for every `ε > 0` there exist a bounded-depth ReLU template `Φ₀`
(`hiddenLength ≤ Nat.clog 2 (d + 1)`), radius `B ≥ 0`, and population minimizer `θo ∈ paramBall
Φ₀ B` whose approximation error and excess MSE over `mmseEstimator P x h` are both at most `ε`. -/
theorem theorem2_paramBall_approx_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {x h : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hh_meas : Measurable h) (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ) (_ : 0 ≤ B)
      (θo : Fin Φ₀.chain.paramCount → ℝ),
      θo ∈ paramBall Φ₀ B ∧
      Φ₀.chain.hiddenLength ≤ Nat.clog 2 (d + 1) ∧
      IsMinOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) θo ∧
      (∫ ω, ‖dnnFun Φ₀ hin hout θo (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P) ≤ ε ∧
      mseLoss P x h (dnnFun Φ₀ hin hout θo) - mseLoss P x h (mmseEstimator P x h) ≤ ε := by
  obtain ⟨Φ₀, hin, hout, hdepth, herr⟩ := theorem2_approx_error hx hh2 hε
  obtain ⟨θ_ε, hθ_ε⟩ := ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain Φ₀.chain rfl
  let B : ℝ := √(∑ p, θ_ε p ^ 2)
  have hmem_ε : θ_ε ∈ paramBall Φ₀ B := mem_paramBall_self Φ₀ θ_ε
  obtain ⟨θo, hθo_mem, hθo_min⟩ :=
    exists_isMinOn_mseLoss_paramBall Φ₀ hin hout B hx hh_meas hx2 hh2
  have heq_ε : dnnFun Φ₀ hin hout θ_ε = Φ₀.realizeEuclidVec relu hin hout :=
    funext fun z ↦ dnnFun_eq_realize_of_ofParams_eq Φ₀ hin hout hθ_ε z
  have horth_o := mseLoss_inf_eq_approxError_add_mmse hx hh2 (measurable_dnnFun Φ₀ hin hout θo)
    (memLp_dnnFun_comp Φ₀ hin hout hx hx2 hθo_mem)
  have horth_ε := mseLoss_inf_eq_approxError_add_mmse hx hh2 (measurable_dnnFun Φ₀ hin hout θ_ε)
    (memLp_dnnFun_comp Φ₀ hin hout hx hx2 hmem_ε)
  have hle : mseLoss P x h (dnnFun Φ₀ hin hout θo) ≤ mseLoss P x h (dnnFun Φ₀ hin hout θ_ε) :=
    hθo_min hmem_ε
  have herr_ε : ∫ ω, ‖dnnFun Φ₀ hin hout θ_ε (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P ≤ ε := by
    simpa only [heq_ε] using herr
  exact ⟨Φ₀, hin, hout, B, Real.sqrt_nonneg _, θo, hθo_mem, hdepth, hθo_min,
    by linarith, by linarith⟩

end Theorem2Approximation

end Papers.arxiv_1911_01918
