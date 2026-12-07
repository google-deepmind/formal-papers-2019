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
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs
public import Papers.arxiv_1911_01918.ParamBallAndAffine

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_1911_01918.UniversalApprox
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Empirical Risk Selector, Theorem 3 Generalization Error, and Nonlinear Corollary 1

Formalizes the measurable empirical risk minimizer selector `empiricalMinSelector`, Theorem 3,
and Corollary 1 (`\label{corollary}`, `\eqref{coro1-1}`, `\eqref{con}`,
`\eqref{comparison}`) of `inference.tex` (`arXiv:1911.01918v3`)
under standard Lean axioms:

- `empiricalMinSelector`, `empiricalMinSelector_mem_paramBall`, `empiricalMinSelector_isMinOn`,
  `measurable_empiricalMinSelector`: measurable empirical MSE minimizer on `paramBall Φ₀ B`.
- `theorem3_generalization_error`, `theorem3_empiricalMinSelector_generalization_error`:
  generalization error `J(f_{θ_Z}) - J(f_{θ_o}) → 0` a.s. and in probability on `paramBall`.
- `corollary1_nonlinear_convergence`, `corollary1_beats_linear_estimators`: nonlinear convergence
  to `mmseEstimator` and asymptotic dominance over `lsEstimator` and `lmmseEstimator`.
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1911_01918

section SharedHelpers

private lemma mem_paramBall_of_sqrt_le (Φ : ANN) {θ : Fin Φ.chain.paramCount → ℝ} {B : ℝ}
    (hB : √(∑ p, θ p ^ 2) ≤ B) : θ ∈ paramBall Φ B := by
  rw [mem_paramBall_iff]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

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

private lemma tendsto_prob_lt_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : ℕ → Set Ω} (hst : ∀ N, s N ⊆ t N)
    (ht : Filter.Tendsto (fun N ↦ (μ (t N)).toReal) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun N ↦ (μ (s N)).toReal) Filter.atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (hst N))

private lemma tendsto_measureReal_compl_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ → Set Ω} (hs : ∀ N, MeasurableSet (s N))
    (htend : Filter.Tendsto (fun N ↦ (μ (s N)ᶜ).toReal) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun N ↦ (μ (s N)).toReal) Filter.atTop (𝓝 1) := by
  have hsum : ∀ N, (μ (s N)).toReal = 1 - (μ (s N)ᶜ).toReal := fun N ↦ by
    have htr := congrArg ENNReal.toReal (measure_add_measure_compl (hs N) (μ := μ))
    rw [measure_univ, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
      ENNReal.toReal_one] at htr; linarith
  simp_rw [hsum]; simpa using tendsto_const_nhds.sub htend

end SharedHelpers

section EmpiricalMinimizerAndTheorem3

private lemma continuous_empiricalLoss_joint {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) :
    Continuous fun p : (Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (Fin Φ₀.chain.paramCount → ℝ) ↦ empiricalLoss p.1 (dnnFun Φ₀ hin hout p.2) := by
  simp_rw [empiricalLoss_def]
  have ht : ∀ m : Fin N, Continuous fun p :
      (Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (Fin Φ₀.chain.paramCount → ℝ) ↦ ‖dnnFun Φ₀ hin hout p.2 (p.1 m).1 - (p.1 m).2‖ ^ 2 :=
    fun m ↦ (((continuous_dnnFun_joint Φ₀ hin hout).comp
      (continuous_snd.prodMk (by fun_prop))).sub (by fun_prop)).norm.pow 2
  fun_prop

private lemma exists_measurable_isMinOn_compact {Z X : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {F : Z → X → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∃ T : Z → X, Measurable T ∧ ∀ z, T z ∈ K ∧ IsMinOn (F z) K (T z) := by
  have : PolishSpace ↥K := hK.isClosed.polishSpace
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let F' : Z → ↥K → ℝ := fun z x ↦ F z x.1
  have hF' : Continuous (Function.uncurry F') :=
    hF.comp (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))
  obtain ⟨S, hS_meas, hS_min⟩ := Continuous.exists_measurable_isMinOn hF' fun z ↦
    let ⟨x, hxK, hxm⟩ := hK.exists_isMinOn hne
      (hF.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn
    ⟨⟨x, hxK⟩, fun y _ ↦ hxm y.2⟩
  exact ⟨fun z ↦ (S z).1, continuous_subtype_val.measurable.comp hS_meas,
    fun z ↦ ⟨(S z).2, fun x hx ↦ hS_min z (Set.mem_univ ⟨x, hx⟩)⟩⟩

private lemma exists_empiricalMinSelector {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ) :
    ∃ T : (Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        (Fin Φ₀.chain.paramCount → ℝ), Measurable T ∧ ∀ Z, T Z ∈ paramBall Φ₀ B ∧
        IsMinOn (fun θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) (T Z) :=
  exists_measurable_isMinOn_compact (isCompact_paramBall Φ₀ B) ⟨0, zero_mem_paramBall Φ₀ B⟩
    (F := fun Z θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ))
    (continuous_empiricalLoss_joint (N := N) Φ₀ hin hout)

/-- **Measurable empirical risk minimizer selector** `\theta_{\mathcal{Z}} \in \Theta_B`:
canonically selects an empirical MSE minimizer on compact `paramBall Φ₀ B` measurably in the
training sample `Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def empiricalMinSelector {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Fin Φ₀.chain.paramCount → ℝ :=
  Classical.choose (exists_empiricalMinSelector (N := N) Φ₀ hin hout B) Z

/-- The selected parameter `empiricalMinSelector Φ₀ hin hout B Z` lies in `paramBall Φ₀ B`. -/
theorem empiricalMinSelector_mem_paramBall {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    empiricalMinSelector Φ₀ hin hout B Z ∈ paramBall Φ₀ B :=
  ((Classical.choose_spec (exists_empiricalMinSelector (N := N) Φ₀ hin hout B)).2 Z).1

/-- `empiricalMinSelector Φ₀ hin hout B Z` minimizes `empiricalLoss Z` on `paramBall Φ₀ B`. -/
theorem empiricalMinSelector_isMinOn {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun θ ↦ empiricalLoss Z (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B)
      (empiricalMinSelector Φ₀ hin hout B Z) :=
  ((Classical.choose_spec (exists_empiricalMinSelector (N := N) Φ₀ hin hout B)).2 Z).2

/-- `empiricalMinSelector Φ₀ hin hout B` is measurable as a function of the sample `Z`. -/
theorem measurable_empiricalMinSelector {d N : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (B : ℝ) :
    Measurable (empiricalMinSelector (N := N) Φ₀ hin hout B) :=
  (Classical.choose_spec (exists_empiricalMinSelector (N := N) Φ₀ hin hout B)).1

/-- **Theorem 3 (`\label{theorem2}`, `inference.tex:434-454`)**: for any i.i.d. sample sequence
`(X_n, H_n)` with law `P` (`x, h ∈ L²(P)`), any population minimizer `θo ∈ paramBall Φ₀ B`, and
any measurable sequence of `paramBall Φ₀ B` empirical minimizers `θZ N ω`, the generalization
error `J(f_{θZ N}) - J(f_{θo})` is nonnegative, measurable, converges to `0` `μ`-almost surely,
and converges to `0` in probability. -/
theorem theorem3_generalization_error {Ω_s Ω : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω]
    {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ n, Measurable (fun ω ↦ (X n ω, H n ω)))
    (hXH_law : ∀ n, μ.map (fun ω ↦ (X n ω, H n ω)) = P.map (fun ω ↦ (x ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    {θo : Fin Φ₀.chain.paramCount → ℝ} (hθo_mem : θo ∈ paramBall Φ₀ B)
    (hθo_min : IsMinOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) θo)
    (θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ))
    (hθZ_meas : ∀ N, Measurable (θZ N))
    (hθZ_mem : ∀ N ω, θZ N ω ∈ paramBall Φ₀ B)
    (hθZ_min : ∀ N ω, IsMinOn
      (fun θ ↦ empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ))
      (paramBall Φ₀ B) (θZ N ω)) :
    (∀ N ω, 0 ≤ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo)) ∧
    (∀ N, Measurable fun ω ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo)) ∧
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun N ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo))
      Filter.atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Filter.Tendsto
      (fun N ↦ (μ {ω | ε < mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo)}).toReal)
      Filter.atTop (𝓝 0)) := by
  have hnonneg : ∀ N ω, 0 ≤ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
      mseLoss P x h (dnnFun Φ₀ hin hout θo) := fun N ω ↦ sub_nonneg.mpr (hθo_min (hθZ_mem N ω))
  have hmeas : ∀ N, Measurable fun ω ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
      mseLoss P x h (dnnFun Φ₀ hin hout θo) := fun N ↦
    (((continuousOn_mseLoss_paramBall Φ₀ hin hout B hx hh_meas hx2 hh2).comp_continuous
      continuous_subtype_val (fun θ : ↥(paramBall Φ₀ B) ↦ θ.2)).measurable.comp
      ((hθZ_meas N).codRestrict (hθZ_mem N))).sub measurable_const
  have hae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
      mseLoss P x h (dnnFun Φ₀ hin hout θo)) Filter.atTop (𝓝 0) := by
    filter_upwards [ae_tendstoUniformlyOn_empiricalLoss_paramBall Φ₀ hin hout B hx hh_meas hx2 hh2
      hXH_meas hXH_law hXH_ind] with ω hω
    rw [Metric.tendsto_atTop]; intro ε hε; rw [Metric.tendstoUniformlyOn_iff] at hω
    obtain ⟨N₀, hN₀⟩ := (hω (ε / 2) (by linarith)).exists_forall_of_atTop
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have ho := abs_lt.mp (by simpa [Real.dist_eq] using hN₀ N hN θo hθo_mem)
    have hZ := abs_lt.mp (by simpa [Real.dist_eq] using hN₀ N hN (θZ N ω) (hθZ_mem N ω))
    have hle := sub_nonpos.mpr (hθZ_min N ω hθo_mem)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg N ω)]; linarith
  refine ⟨hnonneg, hmeas, hae, fun ε hε ↦ tendsto_prob_lt_zero (fun N ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at hω ⊢
    exact hω.le.trans (le_abs_self _)) ((tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_of_tendsto_ae (fun N ↦ (hmeas N).aestronglyMeasurable) hae)) ε hε)⟩

/-- **Theorem 3 instantiated with `empiricalMinSelector`**. -/
theorem theorem3_empiricalMinSelector_generalization_error {Ω_s Ω : Type*}
    [MeasurableSpace Ω_s] [MeasurableSpace Ω] {μ : Measure Ω_s} [IsProbabilityMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ n, Measurable (fun ω ↦ (X n ω, H n ω)))
    (hXH_law : ∀ n, μ.map (fun ω ↦ (X n ω, H n ω)) = P.map (fun ω ↦ (x ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    {θo : Fin Φ₀.chain.paramCount → ℝ} (hθo_mem : θo ∈ paramBall Φ₀ B)
    (hθo_min : IsMinOn (fun θ ↦ mseLoss P x h (dnnFun Φ₀ hin hout θ)) (paramBall Φ₀ B) θo) :
    let θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) :=
      fun N ω ↦ empiricalMinSelector Φ₀ hin hout B (fun m : Fin N ↦ (X m.val ω, H m.val ω))
    (∀ᵐ ω ∂μ, Filter.Tendsto
      (fun N ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo))
      Filter.atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Filter.Tendsto
      (fun N ↦ (μ {ω | ε < mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (dnnFun Φ₀ hin hout θo)}).toReal)
      Filter.atTop (𝓝 0)) := by
  intro θZ
  have hres := theorem3_generalization_error Φ₀ hin hout B hx hh_meas hx2 hh2 hXH_meas hXH_law
    hXH_ind hθo_mem hθo_min θZ
    (fun N ↦ (measurable_empiricalMinSelector (N := N) Φ₀ hin hout B).comp
      (measurable_pi_iff.mpr fun m : Fin N ↦ hXH_meas m.val))
    (fun N ω ↦ empiricalMinSelector_mem_paramBall Φ₀ hin hout B _)
    (fun N ω ↦ empiricalMinSelector_isMinOn Φ₀ hin hout B _)
  exact ⟨hres.2.2.1, hres.2.2.2⟩

end EmpiricalMinimizerAndTheorem3

section Corollary1Nonlinear

private lemma sum_fin_dite_lt {n k : ℕ} (hk : k ≤ n) (g : Fin k → ℝ) :
    (∑ j : Fin n, if h : j.val < k then g ⟨j.val, h⟩ else 0) = ∑ j : Fin k, g j := by
  have hr : k + (n - k) = n := Nat.add_sub_cancel' hk
  rw [← Fintype.sum_equiv (finCongr hr) (fun j ↦ if h : ((finCongr hr) j).val < k then
    g ⟨((finCongr hr) j).val, h⟩ else 0) _ (fun _ ↦ rfl), Fin.sum_univ_add,
    Finset.sum_congr rfl fun j _ ↦ show (if h : ((finCongr hr) (Fin.castAdd (n - k) j)).val < k
      then g ⟨_, h⟩ else 0) = g j by simp [finCongr_apply, j.isLt],
    Finset.sum_eq_zero fun j _ ↦ show (if h : ((finCongr hr) (Fin.natAdd k j)).val < k
      then g ⟨_, h⟩ else 0) = 0 by simp [finCongr_apply, show ¬ (k + j.val < k) by omega],
    add_zero]

private def padIn (M : ℕ) {k n : ℕ} (L : AffineLayer k n) : AffineLayer (max M k) n where
  weight := Matrix.of fun i j ↦ if hj : j.val < k then L.weight i ⟨j.val, hj⟩ else 0
  bias := L.bias

private def padOut (M : ℕ) {m k : ℕ} (L : AffineLayer m k) : AffineLayer m (max M k) where
  weight := Matrix.of fun i j ↦ if hi : i.val < k then L.weight ⟨i.val, hi⟩ j else 0
  bias := fun i ↦ if hi : i.val < k then L.bias ⟨i.val, hi⟩ else 0

private def padTail (M : ℕ) : {k n : ℕ} → ANNChain k n → ANNChain (max M k) n
  | _, _, ANNChain.single L => ANNChain.single (padIn M L)
  | _, _, ANNChain.cons head tail => ANNChain.cons (padOut M (padIn M head)) (padTail M tail)

private def padChain (M : ℕ) : {m n : ℕ} → ANNChain m n → ANNChain m n
  | _, _, ANNChain.single L => ANNChain.single L
  | _, _, ANNChain.cons head tail => ANNChain.cons (padOut M head) (padTail M tail)

private def padANN (M : ℕ) (Φ : ANN) : ANN := ANN.mk Φ.inDim Φ.outDim (padChain M Φ.chain)

private lemma eval_padIn (M : ℕ) {k n : ℕ} (L : AffineLayer k n) (y : Fin (max M k) → ℝ)
    (x : Fin k → ℝ)
    (hy : ∀ j : Fin k, y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_max_right M k)⟩ = x j) :
    (padIn M L).eval y = L.eval x := by
  ext i; simp only [padIn, AffineLayer.eval_def, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]; congr 1
  exact (Finset.sum_congr rfl fun j _ ↦ show (if hj : j.val < k then L.weight i ⟨j.val, hj⟩
      else 0) * y j = if hj : j.val < k then L.weight i ⟨j.val, hj⟩ * x ⟨j.val, hj⟩ else 0 from
      by split_ifs with hj <;> [rw [← hy ⟨j.val, hj⟩]; simp]).trans
    (sum_fin_dite_lt (le_max_right M k) (fun r ↦ L.weight i r * x r))

private lemma eval_padOut (M : ℕ) {m k : ℕ} (L : AffineLayer m k) (x : Fin m → ℝ) (i : Fin k) :
    (padOut M L).eval x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (le_max_right M k)⟩ = L.eval x i := by
  simp [padOut, Matrix.mulVec, dotProduct, i.isLt]

private lemma realize_padTail (M : ℕ) (a : ℝ → ℝ) :
    ∀ {k n : ℕ} (c : ANNChain k n) (y : Fin (max M k) → ℝ) (x : Fin k → ℝ),
      (∀ j : Fin k, y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (le_max_right M k)⟩ = x j) →
      (padTail M c).realize a y = c.realize a x
  | _, _, ANNChain.single L, y, x, hy => eval_padIn M L y x hy
  | _, _, ANNChain.cons head tail, y, x, hy => realize_padTail M a tail _ _ fun j ↦ by
      simp only [multidimAct_apply]; rw [eval_padOut, eval_padIn M head y x hy]

private lemma realize_padChain (M : ℕ) (a : ℝ → ℝ) :
    ∀ {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ), (padChain M c).realize a x = c.realize a x
  | _, _, ANNChain.single _, _ => rfl
  | _, _, ANNChain.cons _ tail, _ =>
    realize_padTail M a tail _ _ fun _ ↦ by simp only [multidimAct_apply, eval_padOut]

private lemma length_padTail (M : ℕ) :
    ∀ {k n : ℕ} (c : ANNChain k n), (padTail M c).length = c.length
  | _, _, ANNChain.single _ => rfl
  | _, _, ANNChain.cons _ tail => by simp [padTail, length_padTail M tail]

private lemma length_padChain (M : ℕ) :
    ∀ {m n : ℕ} (c : ANNChain m n), (padChain M c).length = c.length
  | _, _, ANNChain.single _ => rfl
  | _, _, ANNChain.cons _ tail => by simp [padChain, length_padTail M tail]

private lemma le_dimAt_padTail (M : ℕ) :
    ∀ {k n : ℕ} (c : ANNChain k n) {j : ℕ}, j < c.length → M ≤ (padTail M c).dimAt j
  | _, _, ANNChain.single _, 0, _ => le_max_left M _
  | _, _, ANNChain.single _, _ + 1, hj => by simp at hj
  | _, _, ANNChain.cons _ _, 0, _ => le_max_left M _
  | _, _, ANNChain.cons _ tail, j + 1, hj =>
    le_dimAt_padTail M tail (Nat.succ_lt_succ_iff.mp (by simpa using hj))

private lemma le_dimAt_padChain (M : ℕ) {m n : ℕ} (c : ANNChain m n) {k : ℕ}
    (hk : k < c.length - 1) : M ≤ (padChain M c).dimAt (k + 1) := by
  cases c with
  | single _ => simp at hk
  | cons _ tail => exact le_dimAt_padTail M tail (by simpa using hk)

/-- **Corollary 1 (`\label{corollary}`, `\eqref{coro1-1}`, `\eqref{con}`,
`inference.tex:459-468`)**: for any `ε > 0`, there exist a bounded-depth ReLU template `Φ₀`
(`hiddenLength ≤ Nat.clog 2 (d + 1)`) and radius `B ≥ 0` such that the measurable parameter-ball
empirical minimizer `θZ` achieves nonnegative excess risk over `mmseEstimator P x h` bounded by
`ε` a.s. eventually and with probability converging to `1`. -/
theorem corollary1_nonlinear_convergence {Ω_s Ω : Type*} [MeasurableSpace Ω_s] [MeasurableSpace Ω]
    {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) (hh_meas : Measurable h)
    (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P) {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ n, Measurable (fun ω ↦ (X n ω, H n ω)))
    (hXH_law : ∀ n, μ.map (fun ω ↦ (X n ω, H n ω)) = P.map (fun ω ↦ (x ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ),
      0 ≤ B ∧ Φ₀.chain.hiddenLength ≤ Nat.clog 2 (d + 1) ∧
      let θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) :=
        fun N ω ↦ empiricalMinSelector Φ₀ hin hout B (fun m : Fin N ↦ (X m.val ω, H m.val ω))
      (∀ N ω, 0 ≤ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
        mseLoss P x h (mmseEstimator P x h)) ∧
      (∀ᵐ ω ∂μ, ∃ N₀, ∀ N ≥ N₀,
        mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) - mseLoss P x h (mmseEstimator P x h) ≤ ε) ∧
      Filter.Tendsto
        (fun N ↦ (μ {ω | ε < mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
          mseLoss P x h (mmseEstimator P x h)}).toReal)
        Filter.atTop (𝓝 0) := by
  obtain ⟨Φ₀, hin, hout, B, hB, θo, hθo_mem, hdepth, hθo_min, _, happrox⟩ :=
    theorem2_paramBall_approx_error hx hh_meas hx2 hh2 (show 0 < ε / 2 by linarith)
  refine ⟨Φ₀, hin, hout, B, hB, hdepth, ?_⟩; intro θZ
  obtain ⟨hae, hprob⟩ := theorem3_empiricalMinSelector_generalization_error Φ₀ hin hout B
    hx hh_meas hx2 hh2 hXH_meas hXH_law hXH_ind hθo_mem hθo_min
  refine ⟨fun N ω ↦ sub_nonneg.mpr (mseLoss_mmseEstimator_le hx hh2
      (measurable_dnnFun Φ₀ hin hout (θZ N ω))
      (memLp_dnnFun_comp Φ₀ hin hout hx hx2
        (empiricalMinSelector_mem_paramBall Φ₀ hin hout B _))),
    ?_, tendsto_prob_lt_zero (fun N ω hω ↦ by
      dsimp only [θZ] at hω ⊢; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
      (hprob (ε / 2) (by linarith))⟩
  filter_upwards [hae] with ω hω
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hω.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 2 by linarith)))
  exact ⟨N₀, fun N hN ↦ by dsimp only [θZ]; linarith [hN₀ N hN]⟩

/-- **Nonlinear comparison with LS and LMMSE (`\eqref{comparison}`, `inference.tex:509-516`)**:
widening and depth-extending a bounded-depth universal approximator (when `1 ≤ d`, or trivially
at `d = 0`) ensures `paramBall Φ₀ B` contains both `lsEstimator τ` and `lmmseEstimator τ σnSq R`,
so empirical risk minimization achieves excess risk `< ε` over `mmseEstimator` and simultaneously
dominates both `lsEstimator` and `lmmseEstimator` up to any `δ > 0`. -/
theorem corollary1_beats_linear_estimators {Ω_s Ω : Type*} [MeasurableSpace Ω_s]
    [MeasurableSpace Ω] {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x)
    (hh_meas : Measurable h) (hx2 : MemLp x 2 P) (hh2 : MemLp h 2 P)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ n, Measurable (fun ω ↦ (X n ω, H n ω)))
    (hXH_law : ∀ n, μ.map (fun ω ↦ (X n ω, H n ω)) = P.map (fun ω ↦ (x ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ),
      0 ≤ B ∧ Φ₀.chain.hiddenLength ≤ Nat.clog 2 (d + 1) ∧
      let θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) :=
        fun N ω ↦ empiricalMinSelector Φ₀ hin hout B (fun m : Fin N ↦ (X m.val ω, H m.val ω))
      Filter.Tendsto
        (fun N ↦ (μ {ω | ε < mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
          mseLoss P x h (mmseEstimator P x h)}).toReal)
        Filter.atTop (𝓝 0) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ᵐ ω ∂μ, ∃ N₀, ∀ N ≥ N₀,
          mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤ mseLoss P x h (lsEstimator τ) + δ ∧
          mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
            mseLoss P x h (lmmseEstimator τ σnSq R) + δ) ∧
        Filter.Tendsto
          (fun N ↦ (μ {ω |
            mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤ mseLoss P x h (lsEstimator τ) + δ ∧
            mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
              mseLoss P x h (lmmseEstimator τ σnSq R) + δ}).toReal)
          Filter.atTop (𝓝 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨Φ₀, hin, hout, B, hB, _, _, hdepth, _, _, _⟩ :=
      theorem2_paramBall_approx_error hx hh_meas hx2 hh2 hε
    refine ⟨Φ₀, hin, hout, B, hB, hdepth, ?_⟩; intro θZ
    have heq : ∀ f g, mseLoss P x h f = mseLoss P x h g :=
      fun _ _ ↦ congrArg (mseLoss P x h) (funext fun _ ↦ Subsingleton.elim _ _)
    have heq1 : ∀ f, mseLoss P x h f = mseLoss P x h (lsEstimator τ) := fun _ ↦ heq _ _
    have heq2 : ∀ f, mseLoss P x h f = mseLoss P x h (lmmseEstimator τ σnSq R) := fun _ ↦ heq _ _
    refine ⟨by simp_rw [heq _ (mmseEstimator P x h), sub_self, not_lt.mpr hε.le]; simp,
      fun δ hδ ↦ ⟨Filter.Eventually.of_forall fun _ ↦ ⟨0, fun _ _ ↦
        ⟨by rw [heq1]; linarith, by rw [heq2]; linarith⟩⟩, ?_⟩⟩
    have huniv : ∀ N, {ω | mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
        mseLoss P x h (lsEstimator τ) + δ ∧ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
        mseLoss P x h (lmmseEstimator τ σnSq R) + δ} = Set.univ := fun N ↦ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨by rw [heq1]; linarith, by rw [heq2]; linarith⟩
    simp_rw [huniv]; simp
  · obtain ⟨Φ, hinΦ, houtΦ, hdepthΦ, herrΦ⟩ :=
      theorem2_approx_error hx hh2 (show 0 < ε / 2 by linarith)
    let Φ_ext := Φ.extendDepth (max Φ.length 2); let Φ₀ : ANN := padANN (2 * d) Φ_ext
    have hin₀ : Φ₀.inDim = d := (ANN.inDim_extendDepth Φ (max Φ.length 2)).trans hinΦ
    have hout₀ : Φ₀.outDim = d := (ANN.outDim_extendDepth Φ (max Φ.length 2)).trans houtΦ
    have hlen₀ : Φ₀.length = max Φ.length 2 :=
      (length_padChain (2 * d) Φ_ext.chain).trans (ANN.length_extendDepth Φ (le_max_left _ _))
    have h2L : 2 ≤ Φ₀.length := hlen₀ ▸ le_max_right _ _
    have hclog : 1 ≤ Nat.clog 2 (d + 1) :=
      le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
    have hdepth₀ : Φ₀.chain.hiddenLength ≤ Nat.clog 2 (d + 1) := by
      rw [ANNChain.hiddenLength_def] at hdepthΦ ⊢
      have h1 : Φ₀.chain.length = max Φ.chain.length 2 := hlen₀
      omega
    obtain ⟨θ_ε, hθ_ε⟩ := ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain Φ₀.chain rfl
    have hw₀ : ∀ k < Φ₀.length - 1, 2 * d ≤ Φ₀.dimAt (k + 1) := fun k hk ↦
      le_dimAt_padChain (2 * d) Φ_ext.chain
        (by rwa [show Φ₀.length = Φ_ext.chain.length from length_padChain (2 * d) _] at hk)
    obtain ⟨θ_LS, hθ_LS⟩ :=
      exists_dnnFun_eq_affine_of_two_le_length Φ₀ hin₀ hout₀ h2L hw₀ (τ⁻¹ • 1) 0
    obtain ⟨θ_LMMSE, hθ_LMMSE⟩ :=
      exists_dnnFun_eq_affine_of_two_le_length Φ₀ hin₀ hout₀ h2L hw₀ (lmmseMatrix τ σnSq R) 0
    let B : ℝ := max √(∑ p, θ_ε p ^ 2) (max √(∑ p, θ_LS p ^ 2) √(∑ p, θ_LMMSE p ^ 2))
    have hmem_ε : θ_ε ∈ paramBall Φ₀ B := mem_paramBall_of_sqrt_le Φ₀ (le_max_left _ _)
    have hmem_LS : θ_LS ∈ paramBall Φ₀ B :=
      mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_left _ _) (le_max_right _ _))
    have hmem_LMMSE : θ_LMMSE ∈ paramBall Φ₀ B :=
      mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨θo, hθo_mem, hθo_min⟩ :=
      exists_isMinOn_mseLoss_paramBall Φ₀ hin₀ hout₀ B hx hh_meas hx2 hh2
    have hε_eq : dnnFun Φ₀ hin₀ hout₀ θ_ε = Φ.realizeEuclidVec relu hinΦ houtΦ := by
      ext z i; rw [dnnFun_eq_realize_of_ofParams_eq Φ₀ hin₀ hout₀ hθ_ε z]
      simp only [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply]
      change (padChain (2 * d) Φ_ext.chain).realize relu (castVec hin₀ z.ofLp)
          (i.cast hout₀.symm) = Φ.realize relu (castVec hinΦ z.ofLp) (i.cast houtΦ.symm)
      rw [realize_padChain]
      exact congrFun (ANN.realize_extendDepth Φ (max Φ.length 2) (castVec hinΦ z.ofLp))
        (i.cast houtΦ.symm)
    have horth_o := mseLoss_inf_eq_approxError_add_mmse hx hh2
      (measurable_dnnFun Φ₀ hin₀ hout₀ θo) (memLp_dnnFun_comp Φ₀ hin₀ hout₀ hx hx2 hθo_mem)
    have horth_ε := mseLoss_inf_eq_approxError_add_mmse hx hh2
      (measurable_dnnFun Φ₀ hin₀ hout₀ θ_ε) (memLp_dnnFun_comp Φ₀ hin₀ hout₀ hx hx2 hmem_ε)
    have happrox_o : mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θo) -
        mseLoss P x h (mmseEstimator P x h) ≤ ε / 2 := by
      have hle : mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θo) ≤
          mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θ_ε) := hθo_min hmem_ε
      rw [hε_eq] at horth_ε hle; linarith
    have hle_ls : mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θo) ≤ mseLoss P x h (lsEstimator τ) := by
      rw [show lsEstimator τ = fun z ↦ (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z + 0
        from by ext z i; simp [lsEstimator_apply], ← hθ_LS]; exact hθo_min hmem_LS
    have hle_lmmse : mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θo) ≤
        mseLoss P x h (lmmseEstimator τ σnSq R) := by
      rw [show lmmseEstimator τ σnSq R = fun z ↦ (lmmseMatrix τ σnSq R).toEuclideanLin z + 0
        from by ext z i; rw [lmmseEstimator_def, add_zero], ← hθ_LMMSE]
      exact hθo_min hmem_LMMSE
    refine ⟨Φ₀, hin₀, hout₀, B, le_trans (Real.sqrt_nonneg _) (le_max_left _ _), hdepth₀, ?_⟩
    intro θZ
    obtain ⟨_, hmeas, hae, hprob⟩ := theorem3_generalization_error Φ₀ hin₀ hout₀ B hx hh_meas
      hx2 hh2 hXH_meas hXH_law hXH_ind hθo_mem hθo_min θZ
      (fun N ↦ (measurable_empiricalMinSelector (N := N) Φ₀ hin₀ hout₀ B).comp
        (measurable_pi_iff.mpr fun m : Fin N ↦ hXH_meas m.val))
      (fun N ω ↦ empiricalMinSelector_mem_paramBall Φ₀ hin₀ hout₀ B _)
      (fun N ω ↦ empiricalMinSelector_isMinOn Φ₀ hin₀ hout₀ B _)
    refine ⟨tendsto_prob_lt_zero (fun N ω hω ↦ by
        dsimp only [θZ] at hω ⊢; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith)
      (hprob (ε / 2) (by linarith)), fun δ hδ ↦ ⟨?_, ?_⟩⟩
    · filter_upwards [hae] with ω hω
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω.eventually (Iio_mem_nhds hδ))
      exact ⟨N₀, fun N hN ↦ ⟨by dsimp only [θZ]; linarith [hN₀ N hN],
        by dsimp only [θZ]; linarith [hN₀ N hN]⟩⟩
    · let Mlin : ℝ :=
        min (mseLoss P x h (lsEstimator τ)) (mseLoss P x h (lmmseEstimator τ σnSq R))
      simp_rw [show ∀ N, {ω | mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ (θZ N ω)) ≤
          mseLoss P x h (lsEstimator τ) + δ ∧ mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ (θZ N ω)) ≤
          mseLoss P x h (lmmseEstimator τ σnSq R) + δ} =
          {ω | mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ (θZ N ω)) ≤ Mlin + δ} from fun N ↦ by
        ext ω; simp only [Set.mem_ofPred_eq, Mlin, min_add, le_min_iff]]
      refine tendsto_measureReal_compl_one (fun N ↦
        (by simpa using (hmeas N).add_const (mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ θo)) :
          Measurable fun ω ↦ mseLoss P x h (dnnFun Φ₀ hin₀ hout₀ (θZ N ω))) measurableSet_Iic)
        (tendsto_prob_lt_zero (fun N ω hω ↦ by
          dsimp only [θZ] at hω ⊢
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
          linarith [le_min hle_ls hle_lmmse]) (hprob δ hδ))

end Corollary1Nonlinear

end Papers.arxiv_1911_01918
