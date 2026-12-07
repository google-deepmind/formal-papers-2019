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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1911_01918.ActivationRegions
public import Papers.arxiv_1911_01918.Defs
public import Papers.arxiv_1911_01918.GeneralizationAndApprox
public import Papers.arxiv_1911_01918.ParamBallAndAffine

import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_1911_01918.UniversalApprox
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Repaired Linear-Gaussian Convergence of Theorem 1

Formalizes the sound convergence conclusions of Theorem 1 (`\label{theorem1-1}`,
`\eqref{theo1-1}`, `\eqref{comparison}`) and Remark `\ref{remark2}` of
`inference.tex` (`arXiv:1911.01918v3`) on compact parameter balls
`paramBall Φ₀ B`, under standard Lean axioms:

- `theorem1_1_repaired_convergence_of_rep`: convergence of expected MSE to `J_{\mathrm{LMMSE}}`,
  prediction convergence in `(μ.prod P)` probability to `lmmseEstimator`, and dominance over
  `lsEstimator` on any parameter-ball template representing both `lmmseEstimator` and `lsEstimator`.
- `theorem1_1_repaired_convergence_deep`: specialization to deep ReLU templates of depth `L ≥ 2`
  and hidden widths `w k ≥ 2d` (`Remark \ref{remark2}`).
- `theorem1_1_repaired_convergence`: specialization to the depth-2 `[d, 2d, d]` template.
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

section Theorem1_1RepairedConvergence

private lemma memLp_linearGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {h n : Ω → EuclideanSpace ℝ (Fin d)} {τ σnSq : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hh_law : HasLaw h (multivariateGaussian 0 R) P)
    (hn_law : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hh_meas : Measurable h) (hn_meas : Measurable n) :
    Measurable (fun ω ↦ τ • h ω + n ω) ∧ MemLp h 2 P ∧ MemLp n 2 P ∧
      MemLp (fun ω ↦ τ • h ω + n ω) 2 P :=
  have hh2 : MemLp h 2 P := (hh_law.map_eq ▸ IsGaussian.memLp_two_id :
    MemLp id 2 (P.map h)).comp_of_map hh_law.aemeasurable
  have hn2 : MemLp n 2 P := (hn_law.map_eq ▸ IsGaussian.memLp_two_id :
    MemLp id 2 (P.map n)).comp_of_map hn_law.aemeasurable
  ⟨(hh_meas.const_smul τ).add hn_meas, hh2, hn2, (hh2.const_smul τ).add hn2⟩

/-- **Repaired Theorem 1 convergence on any representing template (`\label{theorem1-1}`,
`\eqref{theo1-1}`, `\eqref{comparison}`, `inference.tex:276-345`)**: under the linear Gaussian
model `x = \tau h + n` (`|\tau|^2 = 1`, `\sigma_n^2 > 0`, `R \succeq 0`), whenever
`paramBall Φ₀ B` represents both `lmmseEstimator τ σnSq R` and `lsEstimator τ`, any measurable
`paramBall Φ₀ B` empirical minimizer sequence `θZ` satisfies expected MSE convergence to
`J_{LMMSE}`, `(μ.prod P)` in-probability prediction convergence to `lmmseEstimator`, and
eventual dominance over `lsEstimator`. -/
theorem theorem1_1_repaired_convergence_of_rep {Ω_s Ω : Type*} [MeasurableSpace Ω_s]
    [MeasurableSpace Ω] {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {h n : Ω → EuclideanSpace ℝ (Fin d)} {τ σnSq : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hR : R.PosSemidef)
    (hh_law : HasLaw h (multivariateGaussian 0 R) P)
    (hn_law : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) (hh_meas : Measurable h) (hn_meas : Measurable n)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ m, Measurable (fun ω ↦ (X m ω, H m ω)))
    (hXH_law : ∀ m, μ.map (fun ω ↦ (X m ω, H m ω)) =
      P.map (fun ω ↦ (τ • h ω + n ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d) (B : ℝ)
    (hrep_lmmse : ∃ θ ∈ paramBall Φ₀ B, dnnFun Φ₀ hin hout θ = lmmseEstimator τ σnSq R)
    (hrep_ls : ∃ θ ∈ paramBall Φ₀ B, dnnFun Φ₀ hin hout θ = lsEstimator τ)
    (θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ))
    (hθZ_meas : ∀ N, Measurable (θZ N)) (hθZ_mem : ∀ N ω, θZ N ω ∈ paramBall Φ₀ B)
    (hθZ_min : ∀ N ω, IsMinOn
      (fun θ ↦ empiricalLoss (fun m : Fin N ↦ (X m.val ω, H m.val ω)) (dnnFun Φ₀ hin hout θ))
      (paramBall Φ₀ B) (θZ N ω)) :
    let x := fun ω ↦ τ • h ω + n ω
    ((∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)))
        Filter.atTop (𝓝 (mseLoss P x h (lmmseEstimator τ σnSq R)))) ∧
      (∀ ε : ℝ, 0 < ε → Filter.Tendsto
        (fun N ↦ (μ {ω | ε < |mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
          mseLoss P x h (lmmseEstimator τ σnSq R)|}).toReal)
        Filter.atTop (𝓝 0))) ∧
    (∀ ε : ℝ, 0 < ε → Filter.Tendsto
      (fun N ↦ ((μ.prod P) {p : Ω_s × Ω |
        ε < ‖dnnFun Φ₀ hin hout (θZ N p.1) (x p.2) - lmmseEstimator τ σnSq R (x p.2)‖}).toReal)
      Filter.atTop (𝓝 0)) ∧
    (∀ δ : ℝ, 0 < δ →
      (∀ᵐ ω ∂μ, ∃ N₀, ∀ N ≥ N₀,
        mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤ mseLoss P x h (lsEstimator τ) + δ) ∧
      Filter.Tendsto
        (fun N ↦ (μ {ω | mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
          mseLoss P x h (lsEstimator τ) + δ}).toReal)
        Filter.atTop (𝓝 1)) := by
  intro x
  obtain ⟨hx_meas0, hh2, _, hx20⟩ := memLp_linearGaussian hh_law hn_law hh_meas hn_meas
  have hx_meas : Measurable x := hx_meas0; have hx2 : MemLp x 2 P := hx20
  have hgauss := gaussian_condExp_eq_lmmse hτ hσ hR hh_law hn_law hind hh_meas hn_meas
  obtain ⟨θ_lmmse, hθ_lmmse_mem, hθ_lmmse_eq⟩ := hrep_lmmse
  obtain ⟨θ_ls, hθ_ls_mem, hθ_ls_eq⟩ := hrep_ls
  obtain ⟨θo, hθo_mem, hθo_min⟩ :=
    exists_isMinOn_mseLoss_paramBall Φ₀ hin hout B hx_meas hh_meas hx2 hh2
  have hJ_eq : mseLoss P x h (dnnFun Φ₀ hin hout θo) = mseLoss P x h (lmmseEstimator τ σnSq R) :=
    le_antisymm ((hθo_min hθ_lmmse_mem).trans_eq (congrArg _ hθ_lmmse_eq))
      (hgauss.2.2 ▸ mseLoss_mmseEstimator_le hx_meas hh2 (measurable_dnnFun Φ₀ hin hout θo)
        (memLp_dnnFun_comp Φ₀ hin hout hx_meas hx2 hθo_mem))
  have hJ_ls : mseLoss P x h (lmmseEstimator τ σnSq R) ≤ mseLoss P x h (lsEstimator τ) := by
    rw [← hJ_eq, ← hθ_ls_eq]; exact hθo_min hθ_ls_mem
  obtain ⟨hnn, hmeas, hae, hprob⟩ := theorem3_generalization_error Φ₀ hin hout B hx_meas hh_meas
    hx2 hh2 hXH_meas hXH_law hXH_ind hθo_mem hθo_min θZ hθZ_meas hθZ_mem hθZ_min
  rw [hJ_eq] at hnn hmeas hae hprob
  refine ⟨⟨by filter_upwards [hae] with ω hω; simpa only [sub_add_cancel, zero_add] using
      hω.add_const (mseLoss P x h (lmmseEstimator τ σnSq R)), fun ε hε ↦ by
      have habs : ∀ N ω, |mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
          mseLoss P x h (lmmseEstimator τ σnSq R)| = mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
          mseLoss P x h (lmmseEstimator τ σnSq R) := fun N ω ↦ abs_of_nonneg (hnn N ω)
      simp_rw [habs]; exact hprob ε hε⟩, ?_, fun δ hδ ↦ ⟨?_, ?_⟩⟩
  · intro ε hε
    let F : ℕ → Ω_s × Ω → ℝ := fun N p ↦
      ‖dnnFun Φ₀ hin hout (θZ N p.1) (x p.2) - lmmseEstimator τ σnSq R (x p.2)‖ ^ 2
    have hF_meas : ∀ N, Measurable (F N) := fun N ↦
      ((((continuous_dnnFun_joint Φ₀ hin hout).measurable.comp
        (((hθZ_meas N).comp measurable_fst).prodMk (hx_meas.comp measurable_snd))).sub
        ((measurable_lmmseEstimator τ σnSq R).comp (hx_meas.comp measurable_snd))).norm.pow_const
        2)
    obtain ⟨C, _, hlin⟩ := exists_linearGrowth_paramBall Φ₀ hin hout B
    let Aclm := Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseMatrix τ σnSq R)
    have hF_int : ∀ N, Integrable (F N) (μ.prod P) := fun N ↦
      (((((memLp_two_iff_integrable_sq_norm hx_meas.aestronglyMeasurable).mp hx2).add
        (integrable_const 1)).const_mul (2 * (C + ‖Aclm‖) ^ 2)).comp_snd μ).mono'
        (hF_meas N).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hl : ‖lmmseEstimator τ σnSq R (x p.2)‖ ≤ ‖Aclm‖ * ‖x p.2‖ := by
            rw [lmmseEstimator_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            exact Aclm.le_opNorm (x p.2)
          have h1 := (norm_sub_le _ _).trans (add_le_add (hlin _ (hθZ_mem N p.1) (x p.2)) hl)
          have h2 : ‖dnnFun Φ₀ hin hout (θZ N p.1) (x p.2) - lmmseEstimator τ σnSq R (x p.2)‖ ≤
              (C + ‖Aclm‖) * (‖x p.2‖ + 1) := by nlinarith [norm_nonneg (x p.2), norm_nonneg Aclm]
          have h3 := (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (mul_pow _ _ _)
          have hsq : (‖x p.2‖ + 1) ^ 2 ≤ 2 * (‖x p.2‖ ^ 2 + 1) := by
            nlinarith [sq_nonneg (‖x p.2‖ - 1)]
          exact h3.trans ((mul_le_mul_of_nonneg_left hsq (sq_nonneg (C + ‖Aclm‖))).trans_eq
            (by ring)))
    obtain ⟨θmax, _, hθmax⟩ := (isCompact_paramBall Φ₀ B).exists_isMaxOn
      ⟨0, zero_mem_paramBall Φ₀ B⟩ (continuousOn_mseLoss_paramBall Φ₀ hin hout B hx_meas
        hh_meas hx2 hh2)
    have htend_int : Filter.Tendsto (fun N ↦ ∫ p, F N p ∂(μ.prod P)) Filter.atTop (𝓝 0) := by
      have hEq_int : ∀ N, ∫ p, F N p ∂(μ.prod P) = ∫ ω, (mseLoss P x h
          (dnnFun Φ₀ hin hout (θZ N ω)) - mseLoss P x h (lmmseEstimator τ σnSq R)) ∂μ :=
        fun N ↦ by
          rw [integral_prod (F N) (hF_int N)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
            have := orthogonal_principle_of_ae_eq_condExp hx_meas hh2 hgauss.1
              (measurable_dnnFun Φ₀ hin hout (θZ N ω))
              (memLp_dnnFun_comp Φ₀ hin hout hx_meas hx2 (hθZ_mem N ω))
            linarith)
      simp_rw [hEq_int]
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (fun _ : Ω_s ↦ mseLoss P x h (dnnFun Φ₀ hin hout θmax))
        (fun N ↦ (hmeas N).aestronglyMeasurable) (integrable_const _)
        (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hnn N ω)]
          have hmax_le : mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
              mseLoss P x h (dnnFun Φ₀ hin hout θmax) := hθmax (hθZ_mem N ω)
          linarith [mseLoss_nonneg P x h (lmmseEstimator τ σnSq R)]) hae
    refine tendsto_prob_lt_zero (t := fun N ↦ {p : Ω_s × Ω | ε ^ 2 ≤ F N p})
      (fun N p hp ↦ by
        simp only [Set.mem_ofPred_eq] at hp ⊢; exact pow_le_pow_left₀ hε.le hp.le 2)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend_int.div_const (ε ^ 2)) (fun _ ↦ ENNReal.toReal_nonneg) fun N ↦ by
          rw [← Measure.real_def]
          exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr (mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) (hF_int N) (ε ^ 2)))
  · filter_upwards [hae] with ω hω
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω.eventually (Iio_mem_nhds hδ))
    exact ⟨N₀, fun N hN ↦ by linarith [hN₀ N hN, hJ_ls]⟩
  · refine tendsto_measureReal_compl_one (fun N ↦
      (by simpa only [sub_add_cancel] using
          (hmeas N).add_const (mseLoss P x h (lmmseEstimator τ σnSq R)) :
        Measurable fun ω ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω))) measurableSet_Iic)
      (tendsto_prob_lt_zero (fun N ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; linarith) (hprob δ hδ))

/-- **Repaired Theorem 1 for deep wide templates** (`Remark \ref{remark2}`,
`\eqref{affine-remark}`): for any `L ≥ 2` and hidden widths `w k ≥ 2 * d`, there exists a norm
bound `B₀ ≥ 0` such that for every `B ≥ B₀`, the `paramBall Φ₀ B` empirical minimizer achieves
LMMSE MSE, converges in `(μ.prod P)` probability to `lmmseEstimator`, and dominates
`lsEstimator`. -/
theorem theorem1_1_repaired_convergence_deep {Ω_s Ω : Type*} [MeasurableSpace Ω_s]
    [MeasurableSpace Ω] {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {h n : Ω → EuclideanSpace ℝ (Fin d)} {τ σnSq : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hR : R.PosSemidef)
    (hh_law : HasLaw h (multivariateGaussian 0 R) P)
    (hn_law : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) (hh_meas : Measurable h) (hn_meas : Measurable n)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ m, Measurable (fun ω ↦ (X m ω, H m ω)))
    (hXH_law : ∀ m, μ.map (fun ω ↦ (X m ω, H m ω)) =
      P.map (fun ω ↦ (τ • h ω + n ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω)))
    (L : ℕ) (hL : 2 ≤ L) (w : Fin (L - 1) → ℕ) (hw : ∀ k, 2 * d ≤ w k) :
    let Φ₀ : ANN := affineReluNetDeep (0 : Matrix (Fin d) (Fin d) ℝ) 0 L hL w
    let hin := inDim_affineReluNetDeep (0 : Matrix (Fin d) (Fin d) ℝ) 0 L hL w
    let hout := outDim_affineReluNetDeep (0 : Matrix (Fin d) (Fin d) ℝ) 0 L hL w
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ B ≥ B₀,
      let θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) :=
        fun N ω ↦ empiricalMinSelector Φ₀ hin hout B (fun m : Fin N ↦ (X m.val ω, H m.val ω))
      let x := fun ω ↦ τ • h ω + n ω
      ((∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)))
          Filter.atTop (𝓝 (mseLoss P x h (lmmseEstimator τ σnSq R)))) ∧
        (∀ ε : ℝ, 0 < ε → Filter.Tendsto
          (fun N ↦ (μ {ω | ε < |mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) -
            mseLoss P x h (lmmseEstimator τ σnSq R)|}).toReal)
          Filter.atTop (𝓝 0))) ∧
      (∀ ε : ℝ, 0 < ε → Filter.Tendsto
        (fun N ↦ ((μ.prod P) {p : Ω_s × Ω |
          ε < ‖dnnFun Φ₀ hin hout (θZ N p.1) (x p.2) - lmmseEstimator τ σnSq R (x p.2)‖}).toReal)
        Filter.atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ →
        (∀ᵐ ω ∂μ, ∃ N₀, ∀ N ≥ N₀,
          mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤ mseLoss P x h (lsEstimator τ) + δ) ∧
        Filter.Tendsto
          (fun N ↦ (μ {ω | mseLoss P x h (dnnFun Φ₀ hin hout (θZ N ω)) ≤
            mseLoss P x h (lsEstimator τ) + δ}).toReal)
          Filter.atTop (𝓝 1)) := by
  intro Φ₀ hin hout
  have hw' : ∀ k < Φ₀.length - 1, 2 * d ≤ Φ₀.dimAt (k + 1) := fun k hk ↦ by
    have hk' : k < L - 1 := by rwa [length_affineReluNetDeep _ _ L hL w] at hk
    rw [dimAt_affineReluNetDeep _ _ L hL w ⟨k, hk'⟩]; exact hw ⟨k, hk'⟩
  obtain ⟨θ_lmmse, hθ_lmmse⟩ := exists_dnnFun_eq_affine_of_two_le_length Φ₀ hin hout
    (by rw [length_affineReluNetDeep]; exact hL) hw' (lmmseMatrix τ σnSq R) 0
  obtain ⟨θ_ls, hθ_ls⟩ := exists_dnnFun_eq_affine_of_two_le_length Φ₀ hin hout
    (by rw [length_affineReluNetDeep]; exact hL) hw' (τ⁻¹ • 1) 0
  refine ⟨max √(∑ p, θ_lmmse p ^ 2) √(∑ p, θ_ls p ^ 2),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _), fun B hB ↦ ?_⟩
  intro θZ
  exact theorem1_1_repaired_convergence_of_rep hτ hσ hR hh_law hn_law hind hh_meas hn_meas
    hXH_meas hXH_law hXH_ind Φ₀ hin hout B
    ⟨θ_lmmse, mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_left _ _) hB),
      by rw [hθ_lmmse]; ext z i; rw [lmmseEstimator_def, add_zero]⟩
    ⟨θ_ls, mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_right _ _) hB),
      by rw [hθ_ls]; ext z i; simp [lsEstimator_apply]⟩
    θZ (fun N ↦ (measurable_empiricalMinSelector (N := N) Φ₀ hin hout B).comp
      (measurable_pi_iff.mpr fun m : Fin N ↦ hXH_meas m.val))
    (fun N ω ↦ empiricalMinSelector_mem_paramBall Φ₀ hin hout B _)
    (fun N ω ↦ empiricalMinSelector_isMinOn Φ₀ hin hout B _)

/-- **Repaired Theorem 1 on the depth-2 `[d, 2d, d]` template** (`\label{theorem1-1}`,
`\eqref{theo1-1}`, `\eqref{comparison}`, `inference.tex:276-345`): specializes
`theorem1_1_repaired_convergence_of_rep` to `affineReluNet 0 0` (`dims = [d, 2 * d, d]`). -/
theorem theorem1_1_repaired_convergence {Ω_s Ω : Type*} [MeasurableSpace Ω_s]
    [MeasurableSpace Ω] {μ : Measure Ω_s} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {h n : Ω → EuclideanSpace ℝ (Fin d)} {τ σnSq : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hR : R.PosSemidef)
    (hh_law : HasLaw h (multivariateGaussian 0 R) P)
    (hn_law : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) (hh_meas : Measurable h) (hn_meas : Measurable n)
    {X H : ℕ → Ω_s → EuclideanSpace ℝ (Fin d)}
    (hXH_meas : ∀ m, Measurable (fun ω ↦ (X m ω, H m ω)))
    (hXH_law : ∀ m, μ.map (fun ω ↦ (X m ω, H m ω)) =
      P.map (fun ω ↦ (τ • h ω + n ω, h ω)))
    (hXH_ind : Pairwise fun i j ↦ (fun ω ↦ (X i ω, H i ω)) ⟂ᵢ[μ] (fun ω ↦ (X j ω, H j ω))) :
    let Φ₀ : ANN := affineReluNet (0 : Matrix (Fin d) (Fin d) ℝ) 0
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ B ≥ B₀,
      let θZ : (N : ℕ) → Ω_s → (Fin Φ₀.chain.paramCount → ℝ) :=
        fun N ω ↦ empiricalMinSelector Φ₀ rfl rfl B (fun m : Fin N ↦ (X m.val ω, H m.val ω))
      let x := fun ω ↦ τ • h ω + n ω
      ((∀ᵐ ω ∂μ, Filter.Tendsto (fun N ↦ mseLoss P x h (dnnFun Φ₀ rfl rfl (θZ N ω)))
          Filter.atTop (𝓝 (mseLoss P x h (lmmseEstimator τ σnSq R)))) ∧
        (∀ ε : ℝ, 0 < ε → Filter.Tendsto
          (fun N ↦ (μ {ω | ε < |mseLoss P x h (dnnFun Φ₀ rfl rfl (θZ N ω)) -
            mseLoss P x h (lmmseEstimator τ σnSq R)|}).toReal)
          Filter.atTop (𝓝 0))) ∧
      (∀ ε : ℝ, 0 < ε → Filter.Tendsto
        (fun N ↦ ((μ.prod P) {p : Ω_s × Ω |
          ε < ‖dnnFun Φ₀ (d := d) rfl rfl (θZ N p.1) (x p.2) -
            lmmseEstimator τ σnSq R (x p.2)‖}).toReal)
        Filter.atTop (𝓝 0)) ∧
      (∀ δ : ℝ, 0 < δ →
        (∀ᵐ ω ∂μ, ∃ N₀, ∀ N ≥ N₀,
          mseLoss P x h (dnnFun Φ₀ rfl rfl (θZ N ω)) ≤ mseLoss P x h (lsEstimator τ) + δ) ∧
        Filter.Tendsto
          (fun N ↦ (μ {ω | mseLoss P x h (dnnFun Φ₀ rfl rfl (θZ N ω)) ≤
            mseLoss P x h (lsEstimator τ) + δ}).toReal)
          Filter.atTop (𝓝 1)) := by
  intro Φ₀
  obtain ⟨_, _, θ_lmmse, hθ_lmmse⟩ := exists_dnnFun_eq_realize_of_dims_eq
    (Φ₁ := affineReluNet (lmmseMatrix τ σnSq R) 0) (Φ₀ := Φ₀) rfl (d := d) rfl rfl
  obtain ⟨_, _, θ_ls, hθ_ls⟩ := exists_dnnFun_eq_realize_of_dims_eq
    (Φ₁ := affineReluNet (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) 0) (Φ₀ := Φ₀) rfl (d := d) rfl rfl
  have haff : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
      (h1 : (affineReluNet M b).inDim = d) (h2 : (affineReluNet M b).outDim = d),
      (affineReluNet M b).realizeEuclidVec relu h1 h2 = fun z ↦ M.toEuclideanLin z + b :=
    fun M b _ _ ↦ funext (realizeEuclidVec_affineReluNet M b)
  refine ⟨max √(∑ p, θ_lmmse p ^ 2) √(∑ p, θ_ls p ^ 2),
    le_trans (Real.sqrt_nonneg _) (le_max_left _ _), fun B hB ↦ ?_⟩
  intro θZ
  exact theorem1_1_repaired_convergence_of_rep hτ hσ hR hh_law hn_law hind hh_meas hn_meas
    hXH_meas hXH_law hXH_ind Φ₀ rfl rfl B
    ⟨θ_lmmse, mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_left _ _) hB),
      by rw [hθ_lmmse, haff]; ext z i; rw [lmmseEstimator_def, add_zero]⟩
    ⟨θ_ls, mem_paramBall_of_sqrt_le Φ₀ (le_trans (le_max_right _ _) hB),
      by rw [hθ_ls, haff]; ext z i; simp [lsEstimator_apply]⟩
    θZ (fun N ↦ (measurable_empiricalMinSelector (N := N) Φ₀ rfl rfl B).comp
      (measurable_pi_iff.mpr fun m : Fin N ↦ hXH_meas m.val))
    (fun N ω ↦ empiricalMinSelector_mem_paramBall Φ₀ rfl rfl B _)
    (fun N ω ↦ empiricalMinSelector_isMinOn Φ₀ rfl rfl B _)

end Theorem1_1RepairedConvergence

end Papers.arxiv_1911_01918
