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
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs

import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_1911_01918.ParamBallAndAffine

/-!
# Unconstrained Parameter-Space Errata Witnesses

Formalizes rigorous counterexamples showing why the unconstrained optimization domain `\Theta` and
pointwise finiteness hypotheses (`\|\theta_o\|_2, \|\theta_{\mathcal{Z}}\|_2 < \infty`) in
`inference.tex` (`arXiv:1911.01918v3`) fail without a uniform
compact norm bound `paramBall \Phi_0 B`:

- `unconstrained_population_argmin_nonexistence`: non-existence of an unconstrained population
  minimizer `\theta_o \in \Theta` for `\eqref{mini1}` (`inference.tex:255`) on `ANN.idRelu₁`.
- `unconstrained_empiricalMin_unbounded_risk`: adding an out-of-sample neuron leaves
  `empiricalLoss Z` invariant while driving `mseLoss` above any `M : ℝ`.
- `unconstrained_empiricalMin_global_unbounded_risk`: existence of an unconstrained global
  empirical minimizer `\theta_{\mathcal{Z}}` on `ANN.idRelu₁` (with `\|\theta_{\mathcal{Z}}\|_2
  < \infty`) and population risk `> M` for any `M : ℝ`, refuting unconstrained Theorem 3
  (`\label{theorem2}`, `inference.tex:434`).
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1911_01918

section UnconstrainedErrata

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

private lemma continuous_euclid1 : Continuous fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

private lemma norm_sq_euclid1_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ ^ 2 = (u 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_euclid1_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [norm_sq_euclid1_eq, sq_abs])

private lemma le_sum_abs_fst {N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (m : Fin N) :
    (Z m).1 0 ≤ ∑ q : Fin N, |(Z q).1 0| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun q : Fin N ↦ |(Z q).1 0|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m))

private lemma gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < (gaussianReal 0 1 (Set.Ioo a b)).toReal := by
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  rw [gaussianReal_apply 0 one_ne_zero (Set.Ioo a b),
    setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
    show Function.support (gaussianPDF 0 1) = Set.univ from by ext t; simp,
    Set.univ_inter, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private lemma memLp_euclid1_id_gaussianReal :
    MemLp (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) 2 (gaussianReal 0 1) :=
  ({ toFun := fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t), map_add' := fun _ _ ↦ by ext i; simp,
     map_smul' := fun _ _ ↦ by ext i; simp, cont := continuous_euclid1 } :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp_memLp' IsGaussian.memLp_two_id

private noncomputable def stepApproxChain (k : ℕ) : ANNChain 1 1 :=
  ANNChain.cons
    { weight := Matrix.of fun _ _ ↦ (k : ℝ), bias := fun i ↦ if i = (0 : Fin 2) then 0 else -1 }
    (ANNChain.single
      { weight := Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 else -1, bias := 0 })

private lemma realize_stepApproxChain (k : ℕ) (t : ℝ) :
    ((ANN.mk 1 1 (stepApproxChain k)).realizeEuclidVec relu rfl rfl
      (WithLp.toLp 2 fun _ : Fin 1 ↦ t)) 0 = relu ((k : ℝ) * t) - relu ((k : ℝ) * t - 1) := by
  rw [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk]
  simp only [stepApproxChain, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
    Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero, multidimAct_apply, Fin.isValue,
    ↓reduceIte, one_mul, Fin.one_eq_zero_iff, Nat.reduceEqDiff, neg_mul, castVec_apply]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg]

/-- **Erratum witness for unconstrained `\eqref{mini1}`**: on `d = 1` with
`x \sim \mathcal{N}(0, 1)` and `h(x) = \mathbf{1}_{x > 0}` on the `[1, 2, 1]` ReLU template
`ANN.idRelu₁`, every network realization has strictly positive population MSE, while
`relu(k x) - relu(k x - 1)` drives the expected MSE to `0`. Hence no unconstrained minimizer
`\theta_o \in \Theta` exists. -/
theorem unconstrained_population_argmin_nonexistence :
    let P : Measure ℝ := gaussianReal 0 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    let h : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ if 0 < t then (1 : ℝ) else 0)
    let Φ₀ : ANN := ANN.idRelu₁
    Φ₀.dims = [1, 2, 1] ∧ Φ₀.inDim = 1 ∧ Φ₀.outDim = 1 ∧
      Measurable x ∧ Measurable h ∧ MemLp x 2 P ∧ MemLp h 2 P ∧
      (∀ θ : Fin Φ₀.chain.paramCount → ℝ, 0 < mseLoss P x h (dnnFun Φ₀ rfl rfl θ)) ∧
      (∃ θSeq : ℕ → Fin Φ₀.chain.paramCount → ℝ,
        Filter.Tendsto (fun k ↦ mseLoss P x h (dnnFun Φ₀ rfl rfl (θSeq k)))
          Filter.atTop (𝓝 0)) ∧
      ¬ ∃ θo : Fin Φ₀.chain.paramCount → ℝ,
        IsMinOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ rfl rfl θ)) Set.univ θo := by
  intro P x h Φ₀
  have hh_meas : Measurable h := (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr
    fun _ ↦ Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hh2 : MemLp h 2 P := MemLp.of_bound hh_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ by
      rw [norm_euclid1_eq]; change |if 0 < t then (1 : ℝ) else 0| ≤ 1; split_ifs <;> norm_num)
  have hpos : ∀ θ : Fin Φ₀.chain.paramCount → ℝ,
      0 < mseLoss P x h (dnnFun Φ₀ (d := 1) rfl rfl θ) := fun θ ↦ by
    let f := dnnFun Φ₀ (d := 1) rfl rfl θ
    have hf2 := memLp_dnnFun_comp Φ₀ (d := 1) rfl rfl continuous_euclid1.measurable
      memLp_euclid1_id_gaussianReal (mem_paramBall_self Φ₀ θ)
    have hint : Integrable (fun t ↦ ‖f (x t) - h t‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hf2.sub hh2).aestronglyMeasurable).mp (hf2.sub hh2)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((((PiLp.continuous_apply 2 _ 0).comp (continuous_dnnFun Φ₀ (d := 1) rfl rfl θ)).comp
        continuous_euclid1).continuousAt) (1 / 4 : ℝ) (by norm_num)
    obtain ⟨a, b, hab, hbound⟩ :
        ∃ a b : ℝ, a < b ∧ ∀ t ∈ Set.Ioo a b, (1 / 16 : ℝ) ≤ ‖f (x t) - h t‖ ^ 2 := by
      by_cases h0 : (f (x 0)) 0 ≤ 1 / 2
      · refine ⟨0, δ, hδ_pos, fun t ht ↦ ?_⟩
        have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hδ (show dist t 0 < δ by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2))).2
        rw [norm_sq_euclid1_eq, PiLp.sub_apply, show (h t) 0 = 1 by simp [h, ht.1]]; nlinarith
      · push Not at h0
        refine ⟨-δ, 0, neg_lt_zero.mpr hδ_pos, fun t ht ↦ ?_⟩
        have hd := (abs_lt.mp (by simpa [Real.dist_eq] using hδ (show dist t 0 < δ by
          rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1]))).1
        have hht : (h t) 0 = 0 := ite_eq_right_iff.mpr fun hlt' ↦ by linarith [ht.2]
        rw [norm_sq_euclid1_eq, PiLp.sub_apply, hht, sub_zero]; nlinarith
    have h1 : (1 / 16 : ℝ) * (P (Set.Ioo a b)).toReal = ∫ _ in Set.Ioo a b, (1 / 16 : ℝ) ∂P := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
    have h2 := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
      hint.integrableOn measurableSet_Ioo hbound
    have h3 : ∫ t in Set.Ioo a b, ‖f (x t) - h t‖ ^ 2 ∂P ≤ mseLoss P x h f :=
      mseLoss_def P x h f ▸ setIntegral_le_integral (s := Set.Ioo a b) hint
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact lt_of_lt_of_le (mul_pos (by norm_num) (gaussianReal_Ioo_pos hab)) ((h1 ▸ h2).trans h3)
  have hseq : ∃ θSeq : ℕ → Fin Φ₀.chain.paramCount → ℝ,
      Filter.Tendsto (fun k ↦ mseLoss P x h (dnnFun Φ₀ (d := 1) rfl rfl (θSeq k)))
        Filter.atTop (𝓝 0) := by
    have hch : ∀ k : ℕ, ∃ θ, Φ₀.chain.ofParams θ = stepApproxChain k :=
      fun k ↦ ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain (stepApproxChain k) rfl
    let θSeq : ℕ → Fin Φ₀.chain.paramCount → ℝ := fun k ↦ Classical.choose (hch k)
    have hfn : ∀ k t, (dnnFun Φ₀ (d := 1) rfl rfl (θSeq k) (x t)) 0 =
        relu ((k : ℝ) * t) - relu ((k : ℝ) * t - 1) := fun k t ↦ by
      rw [dnnFun_eq_realize_of_ofParams_eq Φ₀ (d := 1) rfl rfl (Classical.choose_spec (hch k))]
      exact realize_stepApproxChain k t
    let F : ℕ → ℝ → ℝ := fun k t ↦ ‖dnnFun Φ₀ (d := 1) rfl rfl (θSeq k) (x t) - h t‖ ^ 2
    refine ⟨θSeq, ?_⟩
    simpa only [integral_zero, mseLoss_def] using
      tendsto_integral_of_dominated_convergence (F := F) (f := fun _ : ℝ ↦ (0 : ℝ))
        (fun _ : ℝ ↦ (1 : ℝ))
        (fun k ↦ ((((measurable_dnnFun Φ₀ (d := 1) rfl rfl (θSeq k)).comp
          continuous_euclid1.measurable).sub hh_meas).norm.pow_const 2).aestronglyMeasurable)
        (integrable_const (1 : ℝ) : Integrable _ P)
        (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
          dsimp only [F]; rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_euclid1_eq,
            PiLp.sub_apply, hfn k t]
          have h0 : 0 ≤ relu ((k : ℝ) * t) - relu ((k : ℝ) * t - 1) := sub_nonneg.mpr
            (by rw [relu_def, relu_def]; exact max_le_max (sub_le_self _ zero_le_one) le_rfl)
          have h1 : relu ((k : ℝ) * t) - relu ((k : ℝ) * t - 1) ≤ 1 := by
            rw [relu_def, relu_def]; rcases le_total ((k : ℝ) * t - 1) 0 with h' | h'
            · rw [max_eq_right h', sub_zero]; exact max_le (by linarith) zero_le_one
            · rw [max_eq_left h', max_eq_left (by linarith)]; linarith
          have hh01 : 0 ≤ (h t) 0 ∧ (h t) 0 ≤ 1 := by
            change 0 ≤ (if 0 < t then (1 : ℝ) else 0) ∧ (if 0 < t then (1 : ℝ) else 0) ≤ 1
            split_ifs <;> norm_num
          nlinarith [sq_nonneg (relu ((k : ℝ) * t) - relu ((k : ℝ) * t - 1) - (h t) 0)])
        (Filter.Eventually.of_forall fun t ↦ by
          by_cases ht : t ≤ 0
          · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
            dsimp only [F]; rw [norm_sq_euclid1_eq, PiLp.sub_apply, hfn k t,
              relu_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ht),
              relu_eq_zero_of_nonpos (by
                linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ht]),
              show (h t) 0 = 0 from ite_eq_right_iff.mpr fun hlt ↦ by linarith]; norm_num
          · push Not at ht; obtain ⟨K, hK⟩ := exists_nat_gt (1 / t)
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
            dsimp only [F]; rw [norm_sq_euclid1_eq, PiLp.sub_apply, hfn k t]
            have hkt : 1 ≤ (k : ℝ) * t :=
              ((div_lt_iff₀ ht).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hk))).le
            rw [relu_eq_self_of_nonneg (by linarith), relu_eq_self_of_nonneg (by linarith),
              show (h t) 0 = 1 from ite_eq_left_iff.mpr fun hle ↦ absurd ht hle]; norm_num)
  refine ⟨rfl, rfl, rfl, continuous_euclid1.measurable, hh_meas, memLp_euclid1_id_gaussianReal,
    hh2, hpos, hseq, ?_⟩
  rintro ⟨θo, hmin⟩; obtain ⟨θSeq, hlim⟩ := hseq
  exact absurd (hpos θo) (not_lt.mpr (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun k ↦ hmin (Set.mem_univ (θSeq k)))))

private lemma exists_layers_of_dims_eq_three :
    ∀ {m n w : ℕ} (c : ANNChain m n), c.dims = [m, w, n] →
      ∃ (L₁ : AffineLayer m w) (L₂ : AffineLayer w n), c = ANNChain.cons L₁ (ANNChain.single L₂)
  | _, _, _, ANNChain.single _, h => by
    have := congrArg List.length h; simp [ANNChain.dims_single] at this
  | _, _, w, ANNChain.cons (k := k) head tail, h => by
    cases tail with
    | single L₂ =>
      have hk : k = w := by simpa [ANNChain.dims_cons, ANNChain.dims_single] using h
      subst hk; exact ⟨head, L₂, rfl⟩
    | cons _ tail' =>
      have h1 := congrArg List.length h
      rw [ANNChain.length_dims, ANNChain.length_cons, ANNChain.length_cons] at h1
      simp only [List.length_cons, List.length_nil] at h1; have := tail'.one_le_length; omega

private noncomputable def addTailNeuronChain {w : ℕ} (L₁ : AffineLayer 1 w) (L₂ : AffineLayer w 1)
    (C R : ℝ) : ANNChain 1 1 :=
  ANNChain.cons (k := w + 1)
    { weight := Matrix.of fun i j ↦ if hi : i.val < w then L₁.weight ⟨i.val, hi⟩ j else 1
      bias := fun i ↦ if hi : i.val < w then L₁.bias ⟨i.val, hi⟩ else -(R + 1) }
    (ANNChain.single
      { weight := Matrix.of fun i j ↦ if hj : j.val < w then L₂.weight i ⟨j.val, hj⟩ else C
        bias := L₂.bias })

private lemma dims_addTailNeuronChain {w : ℕ} (L₁ : AffineLayer 1 w) (L₂ : AffineLayer w 1)
    (C R : ℝ) : (addTailNeuronChain L₁ L₂ C R).dims = [1, w + 1, 1] := by
  dsimp only [addTailNeuronChain]; rw [ANNChain.dims_cons, ANNChain.dims_single]

private lemma realize_addTailNeuronChain {w : ℕ} (L₁ : AffineLayer 1 w) (L₂ : AffineLayer w 1)
    (C R : ℝ) (u : Fin 1 → ℝ) :
    (addTailNeuronChain L₁ L₂ C R).realize relu u 0 =
      (ANNChain.cons L₁ (ANNChain.single L₂)).realize relu u 0 + C * relu (u 0 - (R + 1)) := by
  dsimp only [addTailNeuronChain]
  simp only [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def, Pi.add_apply,
    Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc (n := w)]
  simp only [Matrix.of_apply, Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last,
    lt_self_iff_false, multidimAct_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Fin.isValue, one_mul, sub_eq_add_neg]; ring

private lemma exists_addTailNeuron_dnn {m n w : ℕ} (hm : m = 1) (hn : n = 1)
    (c₀ : ANNChain m n) (hdims : c₀.dims = [1, w, 1]) (θ₀ : Fin c₀.paramCount → ℝ) (C R : ℝ) :
    ∃ (Φ₁ : ANN) (hin₁ : Φ₁.inDim = 1) (hout₁ : Φ₁.outDim = 1)
      (θ₁ : Fin Φ₁.chain.paramCount → ℝ), Φ₁.dims = [1, w + 1, 1] ∧
      ∀ u : EuclideanSpace ℝ (Fin 1), (dnnFun Φ₁ hin₁ hout₁ θ₁ u) 0 =
        (dnnFun (ANN.mk m n c₀) hm hn θ₀ u) 0 + C * relu (u 0 - (R + 1)) := by
  subst hm hn
  obtain ⟨L₁, L₂, hc⟩ := exists_layers_of_dims_eq_three (c₀.ofParams θ₀)
    (by rw [ANNChain.dims_ofParams]; exact hdims)
  let c₁ : ANNChain 1 1 := addTailNeuronChain L₁ L₂ C R
  obtain ⟨θ₁, hθ₁⟩ := ANNChain.exists_ofParams_eq_of_dims_eq c₁ c₁ rfl
  refine ⟨ANN.mk 1 1 c₁, rfl, rfl, θ₁,
    (ANN.dims_mk 1 1 c₁).trans (dims_addTailNeuronChain L₁ L₂ C R), fun u ↦ ?_⟩
  rw [dnnFun_eq_realize_of_ofParams_eq (ANN.mk 1 1 c₁) (d := 1) rfl rfl hθ₁,
    dnnFun_eq_realize_of_ofParams_eq (ANN.mk 1 1 c₀) (d := 1) rfl rfl hc,
    ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk,
    ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk]
  exact realize_addTailNeuronChain L₁ L₂ C R (castVec (by rfl) u.ofLp)

private lemma gaussianReal_Ioo_tail_mse_gt {R M I₀ : ℝ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {h : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hf₀2 : MemLp (fun t ↦ f₀ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) 2 (gaussianReal 0 1))
    (hf₁2 : MemLp (fun t ↦ f₁ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) 2 (gaussianReal 0 1))
    (hh2 : MemLp h 2 (gaussianReal 0 1))
    (hI₀ : I₀ = ∫ t, ‖f₀ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) - h t‖ ^ 2 ∂(gaussianReal 0 1))
    {C : ℝ} (hC : C = √(2 * (max M 0 + 1 + I₀) /
      (gaussianReal 0 1 (Set.Ioo (R + 2) (R + 3))).toReal))
    (htail : ∀ u : EuclideanSpace ℝ (Fin 1), (f₁ u) 0 = (f₀ u) 0 + C * relu (u 0 - (R + 1))) :
    M < mseLoss (gaussianReal 0 1) (fun t ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) h f₁ := by
  let P : Measure ℝ := gaussianReal 0 1
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  let A : Set ℝ := Set.Ioo (R + 2) (R + 3)
  have hA_pos : 0 < (P A).toReal := gaussianReal_Ioo_pos (by linarith)
  have hC_nn : 0 ≤ C := hC ▸ Real.sqrt_nonneg _
  have hf₁h : Integrable (fun t ↦ ‖f₁ (x t) - h t‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hf₁2.sub hh2).aestronglyMeasurable).mp (hf₁2.sub hh2)
  have hf₀h : Integrable (fun t ↦ ‖f₀ (x t) - h t‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hf₀2.sub hh2).aestronglyMeasurable).mp (hf₀2.sub hh2)
  have hpt : ∀ t ∈ A, C ^ 2 / 2 - ‖f₀ (x t) - h t‖ ^ 2 ≤ ‖f₁ (x t) - h t‖ ^ 2 := fun t ht ↦ by
    have hdiff : C ≤ |(f₁ (x t)) 0 - (f₀ (x t)) 0| := by
      rw [htail (x t), add_sub_cancel_left, show (x t) 0 = t from rfl,
        relu_eq_self_of_nonneg (by linarith [ht.1]), abs_mul, abs_of_nonneg hC_nn]
      have h1 : 1 ≤ |t - (R + 1)| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
      nlinarith
    have htri : ‖f₁ (x t) - f₀ (x t)‖ ≤ ‖f₁ (x t) - h t‖ + ‖f₀ (x t) - h t‖ := by
      simpa using norm_sub_le (f₁ (x t) - h t) (f₀ (x t) - h t)
    have hnorm : C ≤ ‖f₁ (x t) - f₀ (x t)‖ := by rw [norm_euclid1_eq, PiLp.sub_apply]; exact hdiff
    nlinarith [pow_le_pow_left₀ hC_nn (hnorm.trans htri) 2,
      sq_nonneg (‖f₁ (x t) - h t‖ - ‖f₀ (x t) - h t‖)]
  have hint_sub : IntegrableOn (fun t ↦ C ^ 2 / 2 - ‖f₀ (x t) - h t‖ ^ 2) A P :=
    (integrableOn_const (C := C ^ 2 / 2) (hs := measure_ne_top P A)).sub hf₀h.integrableOn
  have hmono := setIntegral_mono_on hint_sub hf₁h.integrableOn measurableSet_Ioo hpt
  rw [integral_sub (integrableOn_const (hs := measure_ne_top P A)) hf₀h.integrableOn,
    setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm] at hmono
  have htot := hI₀ ▸
    setIntegral_le_integral (s := A) hf₀h (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hmse_ge := mseLoss_def P x h f₁ ▸
    setIntegral_le_integral (s := A) hf₁h (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hI₀_nn : 0 ≤ I₀ := hI₀ ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hC_sq : C ^ 2 = 2 * (max M 0 + 1 + I₀) / (P A).toReal := by
    rw [hC, Real.sq_sqrt (div_nonneg (by linarith [hI₀_nn, le_max_right M 0]) hA_pos.le)]
  have hC_large : M < C ^ 2 / 2 * (P A).toReal - I₀ := by
    rw [hC_sq]; field_simp [hA_pos.ne']; linarith [le_max_left M 0, le_max_right M 0]
  linarith

/-- **Unconstrained-`Θ` empirical risk counterexample** (`\label{theorem2}`, Corollary 1):
given any 1-hidden-layer `[1, w, 1]` network parameter `θ₀`, adding a single neuron
`C * relu(x - (R + 1))` outside the training sample range `[-R, R]` leaves `empiricalLoss Z`
unchanged while pushing population `mseLoss` above any `M : ℝ`. -/
theorem unconstrained_empiricalMin_unbounded_risk
    {w N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = 1) (hout : Φ₀.outDim = 1)
    (hdims : Φ₀.dims = [1, w, 1]) (θ₀ : Fin Φ₀.chain.paramCount → ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    {h : ℝ → EuclideanSpace ℝ (Fin 1)} (hh2 : MemLp h 2 (gaussianReal 0 1)) (M : ℝ) :
    let P : Measure ℝ := gaussianReal 0 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    ∃ (Φ₁ : ANN) (hin₁ : Φ₁.inDim = 1) (hout₁ : Φ₁.outDim = 1)
      (θ₁ : Fin Φ₁.chain.paramCount → ℝ),
      Φ₁.dims = [1, w + 1, 1] ∧
      empiricalLoss Z (dnnFun Φ₁ hin₁ hout₁ θ₁) = empiricalLoss Z (dnnFun Φ₀ hin hout θ₀) ∧
      M < mseLoss P x h (dnnFun Φ₁ hin₁ hout₁ θ₁) := by
  intro P x; let R : ℝ := ∑ m : Fin N, |(Z m).1 0|; let f₀ := dnnFun Φ₀ hin hout θ₀
  let C : ℝ := √(2 * (max M 0 + 1 + ∫ t, ‖f₀ (x t) - h t‖ ^ 2 ∂P) /
    (P (Set.Ioo (R + 2) (R + 3))).toReal)
  rcases Φ₀ with ⟨m₀, n₀, c₀⟩
  obtain ⟨Φ₁, hin₁, hout₁, θ₁, hdims₁, htail⟩ := exists_addTailNeuron_dnn hin hout c₀ hdims θ₀ C R
  refine ⟨Φ₁, hin₁, hout₁, θ₁, hdims₁, ?_, gaussianReal_Ioo_tail_mse_gt
    (memLp_dnnFun_comp ⟨m₀, n₀, c₀⟩ hin hout continuous_euclid1.measurable
      memLp_euclid1_id_gaussianReal (mem_paramBall_self _ θ₀))
    (memLp_dnnFun_comp Φ₁ hin₁ hout₁ continuous_euclid1.measurable
      memLp_euclid1_id_gaussianReal (mem_paramBall_self Φ₁ θ₁)) hh2 rfl rfl htail⟩
  rw [empiricalLoss_def, empiricalLoss_def]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (fun v ↦ ‖v - (Z m).2‖ ^ 2)
    (PiLp.ext fun i ↦ by
      rw [Fin.eq_zero i, htail (Z m).1,
        relu_eq_zero_of_nonpos (by linarith [le_sum_abs_fst Z m]), mul_zero, add_zero])

private lemma realizeEuclidVec_cast {d m₁ n₁ m₂ n₂ : ℕ} (c : ANNChain m₁ n₁)
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hm₁ : m₁ = d) (hn₁ : n₁ = d)
    (hm₂ : (ANN.mk m₂ n₂ (c.cast hm hn)).inDim = d)
    (hn₂ : (ANN.mk m₂ n₂ (c.cast hm hn)).outDim = d)
    (a : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (ANN.mk m₂ n₂ (c.cast hm hn)).realizeEuclidVec a hm₂ hn₂ u =
      (ANN.mk m₁ n₁ c).realizeEuclidVec a hm₁ hn₁ u := by
  subst hm hn hm₁ hn₁; rfl

private lemma realizeEuclidVec_mk1 (c : ANNChain 1 1) (a : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    ((ANN.mk 1 1 c).realizeEuclidVec a (d := 1) rfl rfl u) 0 = c.realize a u.ofLp 0 := by
  rw [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, ANN.realize_mk]
  have h1 : (0 : Fin 1).cast (Eq.symm (rfl : (ANN.mk 1 1 c).outDim = 1)) = 0 := Fin.eq_zero _
  have h2 : castVec (rfl : (ANN.mk 1 1 c).inDim = 1) u.ofLp = u.ofLp := by
    ext i; rw [castVec_apply, Fin.eq_zero i]; exact congrArg u.ofLp (Fin.eq_zero _)
  rw [h1, h2]

/-- **Unconstrained global-minimizer unbounded-risk witness** on the fixed `[1, 2, 1]` template
`ANN.idRelu₁`: with `h = 0` and any training sample `Z` satisfying `(Z m).2 = 0`, there exists a
global unconstrained empirical minimizer `θZ` (`IsMinOn ... Set.univ θZ`, hence `‖θZ‖_2 < ∞`)
whose population MSE exceeds any `M : ℝ`. -/
theorem unconstrained_empiricalMin_global_unbounded_risk
    {N : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (hZ : ∀ m : Fin N, (Z m).2 = 0) (M : ℝ) :
    let P : Measure ℝ := gaussianReal 0 1
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    let Φ₀ : ANN := ANN.idRelu₁
    ∃ θZ : Fin Φ₀.chain.paramCount → ℝ,
      IsMinOn (fun θ ↦ empiricalLoss Z (dnnFun Φ₀ rfl rfl θ)) Set.univ θZ ∧
      M < mseLoss P x 0 (dnnFun Φ₀ rfl rfl θZ) := by
  intro P x Φ₀
  let L₁ : AffineLayer 1 1 := ⟨0, 0⟩; let L₂ : AffineLayer 1 1 := ⟨0, 0⟩
  let R : ℝ := ∑ m : Fin N, |(Z m).1 0|
  let C : ℝ := √(2 * (max M 0 + 1 + 0) / (P (Set.Ioo (R + 2) (R + 3))).toReal)
  let c0 := addTailNeuronChain L₁ L₂ C R
  let cZ := c0.cast ANN.inDim_idRelu₁.symm ANN.outDim_idRelu₁.symm
  obtain ⟨θZ, hθZ⟩ := ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain cZ (by
    rw [ANNChain.dims_cast, dims_addTailNeuronChain]
    exact (ANN.dims_idRelu₁ : Φ₀.chain.dims = [1, 2, 1]).symm)
  let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := 0
  have hf_val : ∀ u : EuclideanSpace ℝ (Fin 1),
      (dnnFun Φ₀ (d := 1) rfl rfl θZ u) 0 = (f₀ u) 0 + C * relu (u 0 - (R + 1)) := fun u ↦ by
    rw [dnnFun_eq_realize_of_ofParams_eq Φ₀ (d := 1) rfl rfl hθZ]
    have hcast := congrFun (congrArg WithLp.ofLp
      (realizeEuclidVec_cast (d := 1) c0 ANN.inDim_idRelu₁.symm ANN.outDim_idRelu₁.symm
        rfl rfl rfl rfl relu u)) 0
    change ((ANN.mk Φ₀.inDim Φ₀.outDim cZ).realizeEuclidVec relu (d := 1) rfl rfl u) 0 = _
    rw [hcast, realizeEuclidVec_mk1]
    have h0 : (ANNChain.cons L₁ (ANNChain.single L₂)).realize relu u.ofLp 0 = 0 := by
      simp [L₁, L₂, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def]
    rw [realize_addTailNeuronChain, h0, zero_add]; simp [f₀]
  refine ⟨θZ, fun θ _ ↦ ?_, gaussianReal_Ioo_tail_mse_gt
    (MemLp.zero : MemLp (fun t ↦ f₀ (x t)) 2 P)
    (memLp_dnnFun_comp Φ₀ (d := 1) rfl rfl continuous_euclid1.measurable
      memLp_euclid1_id_gaussianReal (mem_paramBall_self Φ₀ θZ))
    MemLp.zero (by simp [f₀]) rfl hf_val⟩
  have hemp0 : empiricalLoss Z (dnnFun Φ₀ (d := 1) rfl rfl θZ) = 0 := by
    rw [empiricalLoss_def, Finset.sum_eq_zero fun m _ ↦ ?_, mul_zero]
    rw [hZ m, sub_zero, norm_sq_euclid1_eq, hf_val,
      relu_eq_zero_of_nonpos (by dsimp only [R]; linarith [le_sum_abs_fst Z m])]
    simp [f₀]
  change empiricalLoss Z (dnnFun Φ₀ (d := 1) rfl rfl θZ) ≤ _
  rw [hemp0]; exact empiricalLoss_nonneg Z _

end UnconstrainedErrata

end Papers.arxiv_1911_01918
