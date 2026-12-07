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
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import PaperLib.Probability.EmpiricalProcess.Caratheodory
public import Papers.arxiv_1911_01918.ActivationRegions

/-!
# Affine ReLU Representations, Parameter-Ball Compactness, and Uniform LLN

This module formalizes the exact affine representation constructions (`\eqref{affine}`,
`\eqref{affine-remark}`, Remark `\ref{remark2}`), `¬ IsPolynomialFun relu`, and the compact
parameter-ball continuity, linear growth, minimizer existence, and Carathéodory ULLN results
(`paramBall`, `ae_tendstoUniformlyOn_empiricalLoss_paramBall`) needed in Sections 3.3 and 4 of
`inference.tex` (`arXiv:1911.01918v3`).

## Source correspondence

From `inference.tex` (`arXiv:1911.01918v3`):

- `\eqref{affine}`, `\eqref{affine-remark}`, Remark `\ref{remark2}`: `affineReluNet`,
  `realizeEuclidVec_affineReluNet`, `affineReluNetDeep`, `realizeEuclidVec_affineReluNetDeep`,
  `relu_not_isPolynomialFun`.
- Compactness & ULLN groundwork on parameter balls: `paramBall`, `isCompact_paramBall`,
  `continuous_dnnFun_joint`, `exists_linearGrowth_paramBall`, `continuousOn_mseLoss_paramBall`,
  `exists_isMinOn_mseLoss_paramBall`, `exists_isMinOn_empiricalLoss_paramBall`,
  `ae_tendstoUniformlyOn_empiricalLoss_paramBall`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix

namespace Papers.arxiv_1911_01918

section AffineRepresentation

/-- Depth-2 hidden-size-`2d` ReLU DNN representing an arbitrary affine map
`\mathcal{A}(x) = W x + b` on `\mathbb{R}^d` (`\eqref{affine}`, `inference.tex:295`). -/
@[expose] noncomputable def affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : ANN :=
  let L₁ : AffineLayer d (2 * d) :=
    { weight := Matrix.of fun idx j ↦
        if (finProdFinEquiv.symm idx).1 = (0 : Fin 2) then
          W (finProdFinEquiv.symm idx).2 j
        else -W (finProdFinEquiv.symm idx).2 j
      bias := fun idx ↦
        if (finProdFinEquiv.symm idx).1 = (0 : Fin 2) then
          b (finProdFinEquiv.symm idx).2
        else -b (finProdFinEquiv.symm idx).2 }
  let L₂ : AffineLayer (2 * d) d :=
    { weight := Matrix.of fun i idx ↦
        if (finProdFinEquiv.symm idx).2 = i then
          if (finProdFinEquiv.symm idx).1 = (0 : Fin 2) then 1 else -1
        else 0
      bias := 0 }
  ANN.mk d d (ANNChain.cons L₁ (ANNChain.single L₂))

lemma inDim_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : (affineReluNet W b).inDim = d := rfl

lemma outDim_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : (affineReluNet W b).outDim = d := rfl

lemma length_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : (affineReluNet W b).length = 2 := rfl

lemma dims_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : (affineReluNet W b).dims = [d, 2 * d, d] := rfl

lemma hiddenSize_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : hiddenSize (affineReluNet W b) = 2 * d := by
  rw [hiddenSize_def]
  change ∑ k : Fin 1, (affineReluNet W b).dimAt (k.val + 1) = 2 * d
  rw [Fin.sum_univ_one]
  rfl

/-- Realization of `affineReluNet W b` under `relu` equals `x ↦ W x + b` (`\eqref{affine}`). -/
theorem realizeEuclidVec_affineReluNet {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (affineReluNet W b).realizeEuclidVec relu (d := d) rfl rfl x = W.toEuclideanLin x + b := by
  apply PiLp.ext
  intro i
  have hreal : ((affineReluNet W b).realizeEuclidVec relu (d := d) rfl rfl x).ofLp i =
      (affineReluNet W b).chain.realize relu x.ofLp i := rfl
  rw [hreal]
  dsimp only [affineReluNet]
  rw [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
    PiLp.add_apply, Matrix.toLpLin_apply, multidimAct_apply, AffineLayer.eval_def]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Equiv.symm_apply_apply]
  have hval : ∀ (sgn : Fin 2),
      ∑ k : Fin d, (if k = i then (if sgn = 0 then (1 : ℝ) else -1) else 0) *
        relu ((∑ j : Fin d, (if sgn = 0 then W k j else -W k j) * x.ofLp j) +
          (if sgn = 0 then b k else -b k)) =
        (if sgn = 0 then 1 else -1) *
          relu ((if sgn = 0 then 1 else -1) * ((∑ j : Fin d, W i j * x.ofLp j) + b i)) := by
    intro sgn
    have hsum : ∀ k : Fin d, (if k = i then (if sgn = 0 then (1 : ℝ) else -1) else 0) *
        relu ((∑ j : Fin d, (if sgn = 0 then W k j else -W k j) * x.ofLp j) +
          (if sgn = 0 then b k else -b k)) =
        if k = i then (if sgn = 0 then (1 : ℝ) else -1) *
          relu ((∑ j : Fin d, (if sgn = 0 then W k j else -W k j) * x.ofLp j) +
            (if sgn = 0 then b k else -b k)) else 0 := by
      intro k
      split_ifs <;> simp
    simp_rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    fin_cases sgn <;> simp [Finset.sum_neg_distrib, neg_add_rev, add_comm]
  have h0 := hval 0
  have h1 := hval 1
  simp only [↓reduceIte, one_mul, Fin.isValue, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
    neg_mul] at h0 h1 ⊢
  rw [h0, h1]
  simpa [sub_eq_add_neg] using relu_sub_relu_neg ((∑ j : Fin d, W i j * x.ofLp j) + b i)

private def splitCopyLayer (d m m' : ℕ) : AffineLayer m m' where
  weight := Matrix.of fun j k ↦
    if j.val < d then
      if k.val = j.val then 1 else if k.val = d + j.val then -1 else 0
    else if j.val < 2 * d then
      if k.val = j.val - d then -1 else if k.val = d + (j.val - d) then 1 else 0
    else 0
  bias := 0

private def splitReadoutLayer (d m : ℕ) : AffineLayer m d where
  weight := Matrix.of fun i k ↦
    if k.val = i.val then 1 else if k.val = d + i.val then -1 else 0
  bias := 0

private lemma eval_splitReadoutLayer {d m : ℕ} (hm : 2 * d ≤ m) (u : Fin m → ℝ)
    (z : Fin d → ℝ) (hz : ∀ i : Fin d, u ⟨i.val, by omega⟩ - u ⟨d + i.val, by omega⟩ = z i) :
    (splitReadoutLayer d m).eval u = z := by
  ext i
  have hd : 0 < d := i.pos
  simp only [splitReadoutLayer, AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  have h1 : ∀ k : Fin m, (if k.val = i.val then (1 : ℝ)
      else if k.val = d + i.val then -1 else 0) * u k =
      (if k = ⟨i.val, by omega⟩ then u k else 0) +
        (if k = ⟨d + i.val, by omega⟩ then -u k else 0) := by
    intro k
    split_ifs with h1 h2 h3 h4 <;> simp only [Fin.ext_iff] at *
    all_goals first | omega | ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [← sub_eq_add_neg]
  exact hz i

private lemma eval_splitCopyLayer_pos {d m m' : ℕ} (hm : 2 * d ≤ m) (hm' : 2 * d ≤ m')
    (u : Fin m → ℝ) (z : Fin d → ℝ)
    (hz : ∀ i : Fin d, u ⟨i.val, by omega⟩ - u ⟨d + i.val, by omega⟩ = z i)
    (i : Fin d) :
    (splitCopyLayer d m m').eval u ⟨i.val, by omega⟩ = z i := by
  have hrd := eval_splitReadoutLayer hm u z hz
  have hi := congrFun hrd i
  simpa [splitCopyLayer, splitReadoutLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
    i.isLt] using hi

private lemma eval_splitCopyLayer_neg {d m m' : ℕ} (hm : 2 * d ≤ m) (hm' : 2 * d ≤ m')
    (u : Fin m → ℝ) (z : Fin d → ℝ)
    (hz : ∀ i : Fin d, u ⟨i.val, by omega⟩ - u ⟨d + i.val, by omega⟩ = z i)
    (i : Fin d) :
    (splitCopyLayer d m m').eval u ⟨d + i.val, by omega⟩ = -z i := by
  have hd : 0 < d := i.pos
  have hrd := eval_splitReadoutLayer hm u z hz
  have hi := congrFun hrd i
  simp only [splitReadoutLayer, AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, Matrix.of_apply] at hi
  simp only [splitCopyLayer, AffineLayer.eval_def, Pi.add_apply, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, Matrix.of_apply, show ¬ d + i.val < d by omega, ↓reduceIte,
    show d + i.val < 2 * d by omega, Nat.add_sub_cancel_left]
  rw [← hi, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> try omega
  all_goals ring

private def deepAffineTail (d : ℕ) : (k : ℕ) → (m : ℕ) → (Fin k → ℕ) → ANNChain m d
  | 0, m, _ => ANNChain.single (splitReadoutLayer d m)
  | k + 1, m, w =>
      ANNChain.cons (splitCopyLayer d m (w 0))
        (deepAffineTail d k (w 0) (fun j ↦ w j.succ))

private lemma length_deepAffineTail (d k m : ℕ) (w : Fin k → ℕ) :
    (deepAffineTail d k m w).length = k + 1 := by
  induction k generalizing m with
  | zero => simp [deepAffineTail, ANNChain.length_single]
  | succ k ih =>
    simp only [deepAffineTail, ANNChain.length_cons, ih (w 0) (fun j ↦ w j.succ)]

private lemma dimAt_deepAffineTail (d k m : ℕ) (w : Fin k → ℕ) (j : Fin k) :
    (deepAffineTail d k m w).dimAt (j.val + 1) = w j := by
  induction k generalizing m with
  | zero => exact j.elim0
  | succ k ih =>
    cases j using Fin.cases with
    | zero => simp [deepAffineTail, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
    | succ j' =>
      simp only [deepAffineTail, ANNChain.dimAt_cons_succ, Fin.val_succ]
      exact ih (w 0) (fun q ↦ w q.succ) j'

private lemma realize_deepAffineTail (d : ℕ) :
    ∀ (k m : ℕ) (w : Fin k → ℕ) (_ : 2 * d ≤ m) (_ : ∀ j, 2 * d ≤ w j)
      (u : Fin m → ℝ) (z : Fin d → ℝ)
      (_ : ∀ i : Fin d, u ⟨i.val, by omega⟩ - u ⟨d + i.val, by omega⟩ = z i),
      (deepAffineTail d k m w).realize relu u = z
  | 0, m, _, hm, _, u, z, hz => by
    simp only [deepAffineTail, ANNChain.realize_single]
    exact eval_splitReadoutLayer hm u z hz
  | k + 1, m, w, hm, hw, u, z, hz => by
    change (deepAffineTail d k (w 0) (fun j ↦ w j.succ)).realize relu
      (multidimAct relu ((splitCopyLayer d m (w 0)).eval u)) = z
    refine realize_deepAffineTail d k (w 0) (fun j ↦ w j.succ) (hw 0)
      (fun j ↦ hw j.succ) _ z fun i ↦ ?_
    simp only [multidimAct_apply]
    have hp := eval_splitCopyLayer_pos hm (hw 0) u z hz i
    have hn := eval_splitCopyLayer_neg hm (hw 0) u z hz i
    rw [hp, hn]
    exact relu_sub_relu_neg (z i)

private noncomputable def deepAffineInitLayer {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (m : ℕ) : AffineLayer d m where
  weight := Matrix.of fun j c ↦
    if hj : j.val < d then W ⟨j.val, hj⟩ c
    else if _hj2 : j.val < 2 * d then -W ⟨j.val - d, by omega⟩ c
    else 0
  bias := fun j ↦
    if hj : j.val < d then b ⟨j.val, hj⟩
    else if _hj2 : j.val < 2 * d then -b ⟨j.val - d, by omega⟩
    else 0

/-- Arbitrary-depth (`L ≥ 2`), arbitrary-width (`w k ≥ 2 * d`) ReLU DNN representing
`\mathcal{A}(x) = W x + b` (`\eqref{affine-remark}`, Remark `\ref{remark2}`). -/
noncomputable def affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (_hL : 2 ≤ L) (w : Fin (L - 1) → ℕ) : ANN :=
  let tailW : Fin (L - 2) → ℕ := fun k ↦ w ⟨k.val + 1, by omega⟩
  ANN.mk d d
    (ANNChain.cons (deepAffineInitLayer W b (w ⟨0, by omega⟩))
      (deepAffineTail d (L - 2) (w ⟨0, by omega⟩) tailW))

theorem length_affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ) :
    (affineReluNetDeep W b L hL w).length = L := by
  simp only [affineReluNetDeep, ANN.length_mk, ANNChain.length_cons, length_deepAffineTail]
  omega

theorem inDim_affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ) :
    (affineReluNetDeep W b L hL w).inDim = d := by
  dsimp only [affineReluNetDeep]

theorem outDim_affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ) :
    (affineReluNetDeep W b L hL w).outDim = d := by
  dsimp only [affineReluNetDeep]

theorem dimAt_affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ)
    (k : Fin (L - 1)) :
    (affineReluNetDeep W b L hL w).dimAt (k.val + 1) = w k := by
  rcases k with ⟨kv, hkv⟩
  by_cases hk0 : kv = 0
  · subst hk0
    simp only [affineReluNetDeep, ANN.dimAt_mk, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
  · have hpos : 0 < kv := Nat.pos_of_ne_zero hk0
    let j : Fin (L - 2) := ⟨kv - 1, by omega⟩
    have hdim := dimAt_deepAffineTail d (L - 2) (w ⟨0, by omega⟩)
      (fun q ↦ w ⟨q.val + 1, by omega⟩) j
    have hval : j.val + 1 = kv := Nat.sub_add_cancel hpos
    simp only [affineReluNetDeep, ANN.dimAt_mk, ANNChain.dimAt_cons_succ]
    conv_lhs => rw [← hval]
    rw [hdim]
    congr 1
    exact Fin.ext hval

theorem realizeEuclidVec_affineReluNetDeep {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ)
    (hw : ∀ k, 2 * d ≤ w k) (x : EuclideanSpace ℝ (Fin d)) :
    (affineReluNetDeep W b L hL w).realizeEuclidVec relu
      (inDim_affineReluNetDeep W b L hL w) (outDim_affineReluNetDeep W b L hL w) x =
      W.toEuclideanLin x + b := by
  apply PiLp.ext
  intro i
  have htail := realize_deepAffineTail d (L - 2) (w ⟨0, by omega⟩)
    (fun k ↦ w ⟨k.val + 1, by omega⟩) (hw ⟨0, by omega⟩) (fun k ↦ hw ⟨k.val + 1, by omega⟩)
    (multidimAct relu ((deepAffineInitLayer W b (w ⟨0, by omega⟩)).eval x.ofLp))
    (W.toEuclideanLin x + b).ofLp
    fun r ↦ by
      simp only [deepAffineInitLayer, multidimAct_apply, AffineLayer.eval_def, Pi.add_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, r.isLt, ↓reduceDIte,
        show ¬ d + r.val < d by omega, show d + r.val < 2 * d by omega, Nat.add_sub_cancel_left]
      have hW : ∑ c : Fin d, -W ⟨r.val, r.isLt⟩ c * x.ofLp c =
          -(∑ c : Fin d, W r c * x.ofLp c) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hW, ← neg_add]
      have hz : (W.toEuclideanLin x + b).ofLp r = (∑ c : Fin d, W r c * x.ofLp c) + b r := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [← hz]
      exact relu_sub_relu_neg _
  have hreal :
      ((affineReluNetDeep W b L hL w).realizeEuclidVec relu
        (inDim_affineReluNetDeep W b L hL w) (outDim_affineReluNetDeep W b L hL w) x).ofLp i =
        (deepAffineTail d (L - 2) (w ⟨0, by omega⟩)
          (fun k ↦ w ⟨k.val + 1, by omega⟩)).realize relu
          (multidimAct relu ((deepAffineInitLayer W b (w ⟨0, by omega⟩)).eval x.ofLp)) i := rfl
  rw [hreal]
  exact congrFun htail i

/-- ReLU is not a polynomial function on `ℝ`, enabling `NonPolynomialUniversal`. -/
theorem relu_not_isPolynomialFun : ¬ IsPolynomialFun relu := by
  intro hp
  rw [isPolynomialFun_iff] at hp
  obtain ⟨p, hp⟩ := hp
  have hinf : (Set.range (fun k : ℕ ↦ -(k : ℝ))).Infinite := by
    refine Set.infinite_range_of_injective fun a b hab ↦ ?_
    exact Nat.cast_injective (neg_inj.mp hab)
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ?_
    refine hinf.mono ?_
    rintro x ⟨k, rfl⟩
    change p.IsRoot (-(k : ℝ))
    rw [Polynomial.IsRoot.def, hp, relu_eq_zero_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg k))]
  have h1 := hp 1
  rw [hp0, Polynomial.eval_zero, relu_eq_self_of_nonneg zero_le_one] at h1
  exact zero_ne_one h1

end AffineRepresentation

section ParamBallCompactnessAndULLN

/-- Bounded `\ell_2` parameter ball `\{\boldsymbol{\theta} \in \Theta \mid
\|\boldsymbol{\theta}\|_2 \le B\}` (`paramBall Φ₀ B`). -/
@[expose] def paramBall (Φ₀ : ANN) (B : ℝ) : Set (Fin Φ₀.chain.paramCount → ℝ) :=
  {θ | ∑ p, θ p ^ 2 ≤ B ^ 2}

lemma mem_paramBall_iff (Φ₀ : ANN) (B : ℝ) (θ : Fin Φ₀.chain.paramCount → ℝ) :
    θ ∈ paramBall Φ₀ B ↔ ∑ p, θ p ^ 2 ≤ B ^ 2 := Iff.rfl

theorem zero_mem_paramBall (Φ₀ : ANN) (B : ℝ) :
    (0 : Fin Φ₀.chain.paramCount → ℝ) ∈ paramBall Φ₀ B := by
  simp [paramBall, sq_nonneg]

theorem isCompact_paramBall (Φ₀ : ANN) (B : ℝ) : IsCompact (paramBall Φ₀ B) := by
  have hsub : paramBall Φ₀ B ⊆ Set.univ.pi fun _ ↦ Set.Icc (-|B|) |B| := by
    intro θ hθ p _
    have hp : θ p ^ 2 ≤ B ^ 2 :=
      (Finset.single_le_sum (fun q _ ↦ sq_nonneg (θ q)) (Finset.mem_univ p)).trans hθ
    have habs : |θ p| ≤ |B| := sq_le_sq.mp hp
    exact abs_le.mp habs
  have hclosed : IsClosed (paramBall Φ₀ B) := by
    refine isClosed_le ?_ continuous_const
    fun_prop
  exact IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

theorem abs_coord_le_of_mem_paramBall (Φ₀ : ANN) {B : ℝ} {θ : Fin Φ₀.chain.paramCount → ℝ}
    (hθ : θ ∈ paramBall Φ₀ B) (p : Fin Φ₀.chain.paramCount) : |θ p| ≤ |B| :=
  sq_le_sq.mp ((Finset.single_le_sum (fun q _ ↦ sq_nonneg (θ q)) (Finset.mem_univ p)).trans hθ)

/-- Joint continuity of `(c.ofParams p.1).realize relu p.2` in `(θ, x)`. -/
theorem continuous_realize_ofParams_joint :
    ∀ {m n : ℕ} (c : ANNChain m n),
      Continuous fun p : (Fin c.paramCount → ℝ) × (Fin m → ℝ) ↦ (c.ofParams p.1).realize relu p.2
  | m, n, ANNChain.single L => by
    have heq :
        (fun p : (Fin (ANNChain.single L).paramCount → ℝ) × (Fin m → ℝ) ↦
          ((ANNChain.single L).ofParams p.1).realize relu p.2) =
          fun p ↦ fun i : Fin n ↦
            (∑ j : Fin m, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
              p.1 (finProdFinEquiv (i, Fin.last m)) := by
      funext p i
      have hof := ANNChain.ofParams_single L p.1
      have hev := AffineLayer.eval_ofParams_apply (m := m) (n := n) p.1 p.2 i
      rw [hof, ANNChain.realize_single, hev]
    rw [heq]
    refine continuous_pi fun i ↦ ?_
    fun_prop
  | m, k, ANNChain.cons (k := hdim) head tail => by
    have heq :
        (fun p : (Fin (ANNChain.cons head tail).paramCount → ℝ) × (Fin m → ℝ) ↦
          ((ANNChain.cons head tail).ofParams p.1).realize relu p.2) =
          fun p ↦ (tail.ofParams fun q ↦ p.1 (Fin.natAdd (hdim * (m + 1)) q)).realize relu
            (multidimAct relu
              ((AffineLayer.ofParams fun q ↦ p.1 (Fin.castAdd tail.paramCount q)).eval p.2)) := by
      funext p
      have hof := ANNChain.ofParams_cons head tail p.1
      rw [hof, ANNChain.realize_cons]
      rfl
    rw [heq]
    have hhead : Continuous fun p : (Fin (ANNChain.cons head tail).paramCount → ℝ) ×
          (Fin m → ℝ) ↦
        multidimAct relu
          ((AffineLayer.ofParams fun q ↦ p.1 (Fin.castAdd tail.paramCount q)).eval p.2) := by
      refine continuous_pi fun i ↦ continuous_relu.comp ?_
      change Continuous fun p : (Fin (ANNChain.cons head tail).paramCount → ℝ) × (Fin m → ℝ) ↦
        (∑ j : Fin m,
          p.1 (Fin.castAdd tail.paramCount (finProdFinEquiv (i, j.castSucc))) * p.2 j) +
          p.1 (Fin.castAdd tail.paramCount (finProdFinEquiv (i, Fin.last m)))
      fun_prop
    have htail := continuous_realize_ofParams_joint tail
    have hpair : Continuous fun p : (Fin (ANNChain.cons head tail).paramCount → ℝ) ×
          (Fin m → ℝ) ↦
        ((fun q ↦ p.1 (Fin.natAdd (hdim * (m + 1)) q)),
          multidimAct relu
            ((AffineLayer.ofParams fun q ↦ p.1 (Fin.castAdd tail.paramCount q)).eval p.2)) :=
      Continuous.prodMk (continuous_pi fun q ↦ (continuous_apply _).comp continuous_fst) hhead
    exact htail.comp hpair

/-- Joint continuity of `dnnFun Φ₀ hin hout θ x` in `(θ, x)`. -/
theorem continuous_dnnFun_joint {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) :
    Continuous fun p : (Fin Φ₀.chain.paramCount → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      dnnFun Φ₀ hin hout p.1 p.2 := by
  have hcomp : (fun p : (Fin Φ₀.chain.paramCount → ℝ) × EuclideanSpace ℝ (Fin d) ↦
      dnnFun Φ₀ hin hout p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (castVec hout.symm
        ((Φ₀.chain.ofParams p.1).realize relu (castVec hin p.2.ofLp))) := rfl
  rw [hcomp]
  refine (PiLp.continuous_toLp 2 _).comp ((continuous_castVec hout.symm).comp ?_)
  exact (continuous_realize_ofParams_joint Φ₀.chain).comp
    (Continuous.prodMk continuous_fst ((continuous_castVec hin).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

private lemma linearGrowth_ofParams_aux :
    ∀ {m n : ℕ} (c : ANNChain m n) {M : ℝ} (_ : 0 ≤ M),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (θ : Fin c.paramCount → ℝ) (_ : ∀ p, |θ p| ≤ M) (x : Fin m → ℝ) (i : Fin n),
          |(c.ofParams θ).realize relu x i| ≤ C * ((∑ j : Fin m, |x j|) + 1)
  | m, n, ANNChain.single L, M, hM => by
    refine ⟨M, hM, fun θ hθ x i ↦ ?_⟩
    have hof := ANNChain.ofParams_single L θ
    have hev := AffineLayer.eval_ofParams_apply (m := m) (n := n) θ x i
    rw [hof, ANNChain.realize_single, hev]
    have hs : |∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j| ≤
        M * ∑ j : Fin m, |x j| := by
      calc |∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j|
          ≤ ∑ j : Fin m, |θ (finProdFinEquiv (i, j.castSucc)) * x j| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, M * |x j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hθ _) (abs_nonneg _)
        _ = M * ∑ j : Fin m, |x j| := (Finset.mul_sum _ _ _).symm
    have hb := hθ (finProdFinEquiv (i, Fin.last m))
    calc |(∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j) +
          θ (finProdFinEquiv (i, Fin.last m))|
        ≤ |∑ j : Fin m, θ (finProdFinEquiv (i, j.castSucc)) * x j| +
          |θ (finProdFinEquiv (i, Fin.last m))| := abs_add_le _ _
      _ ≤ M * (∑ j : Fin m, |x j|) + M := add_le_add hs hb
      _ = M * ((∑ j : Fin m, |x j|) + 1) := by ring
  | m, k, ANNChain.cons (k := hdim) head tail, M, hM => by
    obtain ⟨C, hC, htail⟩ := linearGrowth_ofParams_aux tail hM
    refine ⟨C * (↑hdim * M + 1), mul_nonneg hC (by positivity), fun θ hθ x i ↦ ?_⟩
    have hof := ANNChain.ofParams_cons head tail θ
    rw [hof, ANNChain.realize_cons]
    let u : Fin hdim → ℝ :=
      multidimAct relu ((AffineLayer.ofParams fun q ↦ θ (Fin.castAdd tail.paramCount q)).eval x)
    have hu_coord : ∀ r : Fin hdim, |u r| ≤ M * ((∑ j : Fin m, |x j|) + 1) := by
      intro r
      have hrelu : |relu ((AffineLayer.ofParams fun q ↦
          θ (Fin.castAdd tail.paramCount q)).eval x r)| ≤
          |(AffineLayer.ofParams fun q ↦ θ (Fin.castAdd tail.paramCount q)).eval x r| := by
        rcases le_total 0
            ((AffineLayer.ofParams fun q ↦ θ (Fin.castAdd tail.paramCount q)).eval x r)
            with hnonneg | hnonpos
        · rw [relu_eq_self_of_nonneg hnonneg]
        · rw [relu_eq_zero_of_nonpos hnonpos, abs_zero]
          exact abs_nonneg _
      have hs : |∑ j : Fin m,
          θ (Fin.castAdd tail.paramCount (finProdFinEquiv (r, j.castSucc))) * x j| ≤
          M * ∑ j : Fin m, |x j| := by
        calc _ ≤ ∑ j : Fin m,
              |θ (Fin.castAdd tail.paramCount (finProdFinEquiv (r, j.castSucc))) * x j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, M * |x j| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hθ _) (abs_nonneg _)
          _ = M * ∑ j : Fin m, |x j| := (Finset.mul_sum _ _ _).symm
      have hb := hθ (Fin.castAdd tail.paramCount (finProdFinEquiv (r, Fin.last m)))
      calc |u r|
          ≤ |(AffineLayer.ofParams fun q ↦ θ (Fin.castAdd tail.paramCount q)).eval x r| := hrelu
        _ = |(∑ j : Fin m,
              θ (Fin.castAdd tail.paramCount (finProdFinEquiv (r, j.castSucc))) * x j) +
              θ (Fin.castAdd tail.paramCount (finProdFinEquiv (r, Fin.last m)))| := by
            rw [AffineLayer.eval_ofParams_apply]
        _ ≤ M * (∑ j : Fin m, |x j|) + M := (abs_add_le _ _).trans (add_le_add hs hb)
        _ = M * ((∑ j : Fin m, |x j|) + 1) := by ring
    have hsum_u : ∑ r : Fin hdim, |u r| ≤ (↑hdim * M) * ((∑ j : Fin m, |x j|) + 1) := by
      calc ∑ r : Fin hdim, |u r|
          ≤ ∑ _r : Fin hdim, M * ((∑ j : Fin m, |x j|) + 1) :=
              Finset.sum_le_sum fun r _ ↦ hu_coord r
        _ = (↑hdim * M) * ((∑ j : Fin m, |x j|) + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have ht := htail (fun q ↦ θ (Fin.natAdd (hdim * (m + 1)) q)) (fun q ↦ hθ _) u i
    have h1 : (∑ r : Fin hdim, |u r|) + 1 ≤
        (↑hdim * M + 1) * ((∑ j : Fin m, |x j|) + 1) := by
      have hsum_nonneg : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith
    calc |(tail.ofParams fun q ↦ θ (Fin.natAdd (hdim * (m + 1)) q)).realize relu u i|
        ≤ C * ((∑ r : Fin hdim, |u r|) + 1) := ht
      _ ≤ C * ((↑hdim * M + 1) * ((∑ j : Fin m, |x j|) + 1)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = C * (↑hdim * M + 1) * ((∑ j : Fin m, |x j|) + 1) := by ring

/-- **Uniform linear growth envelope on any parameter ball `paramBall Φ₀ B`**. -/
theorem exists_linearGrowth_paramBall {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ paramBall Φ₀ B, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖dnnFun Φ₀ hin hout θ x‖ ≤ C * (‖x‖ + 1) := by
  obtain ⟨C₀, hC₀, haux⟩ := linearGrowth_ofParams_aux Φ₀.chain (abs_nonneg B)
  refine ⟨(↑d : ℝ) * C₀ * ((↑d : ℝ) + 1), by positivity, fun θ hθ x ↦ ?_⟩
  have hsum_x : ∑ j : Fin Φ₀.inDim, |castVec hin x.ofLp j| ≤ (↑d : ℝ) * ‖x‖ := by
    calc ∑ j : Fin Φ₀.inDim, |castVec hin x.ofLp j|
        ≤ ∑ j : Fin Φ₀.inDim, ‖x‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          simpa [castVec_apply, Real.norm_eq_abs] using PiLp.norm_apply_le x (j.cast hin)
      _ = (↑d : ℝ) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hin, nsmul_eq_mul]
  have hcoord : ∀ i : Fin d, ‖dnnFun Φ₀ hin hout θ x i‖ ≤
      C₀ * ((↑d : ℝ) * (‖x‖ + 1)) := by
    intro i
    have hi := haux θ (fun p ↦ abs_coord_le_of_mem_paramBall Φ₀ hθ p)
      (castVec hin x.ofLp) (i.cast hout.symm)
    have h1 : (∑ j : Fin Φ₀.inDim, |castVec hin x.ofLp j|) + 1 ≤ (↑d : ℝ) * (‖x‖ + 1) := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · subst hd0
        exact False.elim (Fin.elim0 i)
      · have hd1 : (1 : ℝ) ≤ ↑d := by exact_mod_cast hdpos
        linarith
    simpa [dnnFun_def, ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, Real.norm_eq_abs] using
      hi.trans (mul_le_mul_of_nonneg_left h1 hC₀)
  have hnorm_le_sum : ‖dnnFun Φ₀ hin hout θ x‖ ≤ ∑ i : Fin d, ‖dnnFun Φ₀ hin hout θ x i‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖dnnFun Φ₀ hin hout θ x‖
      ≤ ∑ i : Fin d, ‖dnnFun Φ₀ hin hout θ x i‖ := hnorm_le_sum
    _ ≤ ∑ _i : Fin d, C₀ * ((↑d : ℝ) * (‖x‖ + 1)) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (↑d : ℝ) * (C₀ * ((↑d : ℝ) * (‖x‖ + 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (↑d : ℝ) * C₀ * ((↑d : ℝ) + 1) * (‖x‖ + 1) := by
        have hx1 : 0 ≤ ‖x‖ + 1 := by positivity
        have hd0 : (0 : ℝ) ≤ ↑d := Nat.cast_nonneg d
        have hdiff : 0 ≤ (↑d : ℝ) * C₀ * (‖x‖ + 1) := mul_nonneg (mul_nonneg hd0 hC₀) hx1
        linarith

/-- Uniform `L¹(P)` integrable envelope for the squared loss integrand on `paramBall Φ₀ B`. -/
theorem exists_integrable_envelope_paramBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (B : ℝ) {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : MemLp x 2 P) (hh : MemLp h 2 P) :
    ∃ g : Ω → ℝ, Integrable g P ∧ ∀ θ ∈ paramBall Φ₀ B, ∀ ω : Ω,
      |‖dnnFun Φ₀ hin hout θ (x ω) - h ω‖ ^ 2| ≤ g ω := by
  obtain ⟨C, hC, hlin⟩ := exists_linearGrowth_paramBall Φ₀ hin hout B
  let g : Ω → ℝ := fun ω ↦ 2 * (2 * C ^ 2 * (‖x ω‖ ^ 2 + 1) + ‖h ω‖ ^ 2)
  refine ⟨g, ?_, fun θ hθ ω ↦ ?_⟩
  · have hint_x : Integrable (fun ω ↦ ‖x ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
    have hint_h : Integrable (fun ω ↦ ‖h ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
    exact (((hint_x.add (integrable_const (1 : ℝ))).const_mul (2 * C ^ 2)).add
      hint_h).const_mul 2
  · rw [abs_of_nonneg (sq_nonneg _)]
    have hf := hlin θ hθ (x ω)
    have h1 : ‖dnnFun Φ₀ hin hout θ (x ω) - h ω‖ ≤ ‖dnnFun Φ₀ hin hout θ (x ω)‖ + ‖h ω‖ :=
      norm_sub_le _ _
    have h2 : (‖dnnFun Φ₀ hin hout θ (x ω)‖ + ‖h ω‖) ^ 2 ≤
        2 * (‖dnnFun Φ₀ hin hout θ (x ω)‖ ^ 2 + ‖h ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖dnnFun Φ₀ hin hout θ (x ω)‖ - ‖h ω‖)]
    have h3 : ‖dnnFun Φ₀ hin hout θ (x ω)‖ ^ 2 ≤ 2 * C ^ 2 * (‖x ω‖ ^ 2 + 1) := by
      have hsq : ‖dnnFun Φ₀ hin hout θ (x ω)‖ ^ 2 ≤ (C * (‖x ω‖ + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hf 2
      nlinarith [sq_nonneg (‖x ω‖ - 1), sq_nonneg C]
    calc ‖dnnFun Φ₀ hin hout θ (x ω) - h ω‖ ^ 2
        ≤ (‖dnnFun Φ₀ hin hout θ (x ω)‖ + ‖h ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * (‖dnnFun Φ₀ hin hout θ (x ω)‖ ^ 2 + ‖h ω‖ ^ 2) := h2
      _ ≤ g ω := by dsimp only [g]; linarith

/-- The squared-error integrand on `paramBall Φ₀ B` forms a Carathéodory family. -/
theorem isCaratheodoryFamilyOn_mseIntegrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh : Measurable h) :
    IsCaratheodoryFamilyOn P (paramBall Φ₀ B)
      fun θ ω ↦ ‖dnnFun Φ₀ hin hout θ (x ω) - h ω‖ ^ 2 := by
  rw [isCaratheodoryFamilyOn_iff]
  refine ⟨fun θ _ ↦ ?_, fun ω ↦ ?_⟩
  · exact (((measurable_dnnFun Φ₀ hin hout θ).comp hx).sub hh).norm.pow_const 2 |>.aemeasurable
  · have hθcont : Continuous fun θ : Fin Φ₀.chain.paramCount → ℝ ↦
        ‖dnnFun Φ₀ hin hout θ (x ω) - h ω‖ ^ 2 := by
      have h1 : Continuous fun θ ↦ dnnFun Φ₀ hin hout θ (x ω) :=
        (continuous_dnnFun_joint Φ₀ hin hout).comp
          (Continuous.prodMk continuous_id continuous_const)
      exact ((h1.sub continuous_const).norm).pow 2
    exact hθcont.continuousOn

/-- Expected MSE loss is continuous on every parameter ball `paramBall Φ₀ B`. -/
theorem continuousOn_mseLoss_paramBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (B : ℝ) {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P) :
    ContinuousOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) := by
  obtain ⟨g, hg, hdom⟩ := exists_integrable_envelope_paramBall Φ₀ hin hout B hx2 hh2
  have hcar := isCaratheodoryFamilyOn_mseIntegrand P Φ₀ hin hout B hx hh_meas
  simpa only [mseLoss_def] using
    hcar.continuousOn_integral hg fun θ hθ ↦ Filter.Eventually.of_forall (hdom θ hθ)

/-- Empirical MSE loss is continuous everywhere on parameter space `Fin Φ₀.chain.paramCount → ℝ`. -/
theorem continuous_empiricalLoss {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous fun θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ) := by
  have hcont_m : ∀ m : Fin N, Continuous fun θ ↦ ‖dnnFun Φ₀ hin hout θ (Z m).1 - (Z m).2‖ ^ 2 :=
    fun m ↦ by
      have h1 : Continuous fun θ ↦ dnnFun Φ₀ hin hout θ (Z m).1 :=
        (continuous_dnnFun_joint Φ₀ hin hout).comp
          (Continuous.prodMk continuous_id continuous_const)
      exact ((h1.sub continuous_const).norm).pow 2
  have heq : (fun θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ)) =
      fun θ ↦ (N : ℝ)⁻¹ * ∑ m : Fin N, ‖dnnFun Φ₀ hin hout θ (Z m).1 - (Z m).2‖ ^ 2 := by
    funext θ
    rw [empiricalLoss_def]
  rw [heq]
  fun_prop

/-- Existence of a population minimizer `\theta_o \in \Theta_B` (`\eqref{mini1}` on `paramBall`). -/
theorem exists_isMinOn_mseLoss_paramBall {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (B : ℝ) {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P) :
    ∃ θo ∈ paramBall Φ₀ B,
      IsMinOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) θo :=
  (isCompact_paramBall Φ₀ B).exists_isMinOn ⟨0, zero_mem_paramBall Φ₀ B⟩
    (continuousOn_mseLoss_paramBall Φ₀ hin hout B hx hh_meas hx2 hh2)

/-- Existence of an empirical minimizer `\theta_Z \in \Theta_B` (`\eqref{min2}` on `paramBall`). -/
theorem exists_isMinOn_empiricalLoss_paramBall {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ θZ ∈ paramBall Φ₀ B,
      IsMinOn (fun θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) θZ :=
  (isCompact_paramBall Φ₀ B).exists_isMinOn ⟨0, zero_mem_paramBall Φ₀ B⟩
    (continuous_empiricalLoss Φ₀ hin hout Z).continuousOn

/-- **Uniform Strong Law of Large Numbers on parameter balls** via Carathéodory bracketing:
for an i.i.d. sample sequence `(X_n, H_n)` with common joint law `P` and `x, h ∈ L^2(P)`,
`empiricalLoss (Z_N(ω)) (dnnFun θ)` converges `μ`-almost surely uniformly over `paramBall Φ₀ B`
to `mseLoss P x h (dnnFun θ)`. -/
theorem ae_tendstoUniformlyOn_empiricalLoss_paramBall {Ω_s Ω : Type*} [MeasurableSpace Ω_s]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (Φ₀ : ANN)
    (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P)
    {μ : Measure Ω_s} {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ n, Measurable (fun ω ↦ (X n ω, H n ω)))
    (hXH_law : ∀ n, μ.map (fun ω ↦ (X n ω, H n ω)) = P.map (fun ω ↦ (x ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω))) :
    ∀ᵐ ω ∂μ, TendstoUniformlyOn
      (fun (N : ℕ) (θ : Fin Φ₀.chain.paramCount → ℝ) ↦
        empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ))
      (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ))
      Filter.atTop (paramBall Φ₀ B) := by
  let Q : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    P.map (fun ω ↦ (x ω, h ω))
  let F : (Fin Φ₀.chain.paramCount → ℝ) →
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun θ z ↦ ‖dnnFun Φ₀ hin hout θ z.1 - z.2‖ ^ 2
  have hQ_fst : MemLp Prod.fst 2 Q := by
    have hm : Measurable (fun ω ↦ (x ω, h ω)) := hx.prodMk hh_meas
    rw [memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact hx2
  have hQ_snd : MemLp Prod.snd 2 Q := by
    have hm : Measurable (fun ω ↦ (x ω, h ω)) := hx.prodMk hh_meas
    rw [memLp_map_measure_iff (by fun_prop) hm.aemeasurable]
    exact hh2
  have : IsFiniteMeasure Q := Measure.isFiniteMeasure_map P (fun ω ↦ (x ω, h ω))
  obtain ⟨g, hg, hdom⟩ := exists_integrable_envelope_paramBall Φ₀ hin hout B hQ_fst hQ_snd
  have hcar := isCaratheodoryFamilyOn_mseIntegrand Q Φ₀ hin hout B measurable_fst measurable_snd
  have hulln := hcar.ae_tendstoUniformlyOn_range_avg_of_isCompact (isCompact_paramBall Φ₀ B)
    hg hdom hXH_meas hXH_law hXH_ind
  filter_upwards [hulln] with ω hω
  have heq_emp : ∀ (N : ℕ) (θ : Fin Φ₀.chain.paramCount → ℝ),
      empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ) =
        (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F θ (X i ω, H i ω) := by
    intro N θ
    rw [empiricalLoss_def, Fin.sum_univ_eq_sum_range (fun i ↦ F θ (X i ω, H i ω))]
  have heq_exp : ∀ θ : Fin Φ₀.chain.paramCount → ℝ,
      mseLoss P x h (dnnFun Φ₀ hin hout θ) = ∫ z, F θ z ∂Q := by
    intro θ
    rw [mseLoss_def, integral_map (hx.prodMk hh_meas).aemeasurable]
    exact ((((measurable_dnnFun Φ₀ hin hout θ).comp measurable_fst).sub
      measurable_snd).norm.pow_const 2).aestronglyMeasurable
  simp_rw [heq_emp, heq_exp]
  exact hω

end ParamBallCompactnessAndULLN

end Papers.arxiv_1911_01918
