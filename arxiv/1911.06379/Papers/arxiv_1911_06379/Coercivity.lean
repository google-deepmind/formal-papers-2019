module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa, Mauricio
   Delbracio, Pablo Musé, Pauline Tan, "Solving Inverse Problems by Joint Posterior Maximization
   with a VAE Prior", arXiv:1911.06379, https://arxiv.org/abs/1911.06379v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, "Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior", arXiv:1911.06379 (v1), https://arxiv.org/abs/1911.06379v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_1911_06379.GaussianVAE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Coercivity, Compactness of Sublevel Sets, and Lemma 3 Errata Witnesses

Formalization of Lemma 3 (`coercivity`, `newdemo.tex:86-100`) from Appendix A of
Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`),
together with its sharp necessary-and-sufficient latent growth characterization and explicit
counterexamples showing that:

1. the Gaussian decoder coupling $H_\theta(x, z)$ can take strictly negative values
   (`newdemo.tex:92`), and
2. Lemma 3 (`coercivity`, `newdemo.tex:86-98`) fails for general `GaussianDecoder` models without
   the sharp growth condition $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ (satisfied in
   particular by any uniform determinant lower bound $\det \Sigma_\theta(z) \ge \underline{d} > 0$,
   including Section 3.1's `isotropicGaussianDecoder`).

## Main declarations

* `Papers.arxiv_1911_06379.decoder_coupling_ge_add_sq`,
  `Papers.arxiv_1911_06379.decoder_coupling_ge`: pointwise and uniform lower bounds on
  $H_\theta(x, z)$ under a determinant lower bound $0 < d \le \det \Sigma_\theta(z)$.
* `Papers.arxiv_1911_06379.tendsto_log_covDet_add_norm_sq_of_detLowerBound`,
  `Papers.arxiv_1911_06379.tendsto_log_covDet_add_norm_sq_isotropic`: sufficient determinant
  lower-bound and isotropic criteria for $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$.
* `Papers.arxiv_1911_06379.isBounded_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.isCompact_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.tendsto_jpmapEnergy1_cocompact_atTop`: boundedness and compactness of
  all sublevel sets $\{(x, z) \mid J_1(x, z) \le C\}$ and coercivity $J_1(x, z) \to +\infty$
  along `cocompact` under the minimal latent growth hypothesis (`coercivity`), plus
  `tendsto_jpmapEnergy1_cocompact_atTop_iff_of_zero_model` proving necessity.
* `Papers.arxiv_1911_06379.coupling_neg_witness`: witness that $H_\theta(0, 0) < 0$ for an
  isotropic Gaussian decoder with $\gamma = (4\pi)^{-1}$.
* `Papers.arxiv_1911_06379.lemma3_counterexample_without_detLowerBound`,
  `Papers.arxiv_1911_06379.lemma3_counterexample_gaussianDecoder`: counterexamples exhibiting a
  smooth, zero-mean `GaussianDecoder 1 1` whose $\Sigma_\theta^{1/2}$ is globally bounded yet whose
  $J_1$ energy has unbounded sublevel sets and fails to be coercive for every degradation model `M`.

## Source correspondence

* Appendix A, Lemma 3 (`coercivity`, `newdemo.tex:86-100`) and Proposition 1 proof
  (`newdemo.tex:133`) ↔ `Papers.arxiv_1911_06379.decoder_coupling_ge_add_sq`,
  `Papers.arxiv_1911_06379.decoder_coupling_ge`,
  `Papers.arxiv_1911_06379.isBounded_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.isCompact_sublevel_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.tendsto_jpmapEnergy1_cocompact_atTop`.

## Formalization Notes

* Appendix A (`newdemo.tex:92`) calls all three terms of $J_1(x, z)$ non-negative; in fact
  $H_\theta(x, z)$ can be negative when $\det \Sigma_\theta(z) < (2\pi)^{-n}$, as witnessed by
  `Papers.arxiv_1911_06379.coupling_neg_witness`.
* Appendix A, Lemma 3 (`coercivity`, `newdemo.tex:86-98`) omits any lower growth condition on
  $\det \Sigma_\theta(z)$; without $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ (satisfied in
  particular under $\det \Sigma_\theta(z) \ge \underline{d} > 0$, as for Section 3.1's isotropic
  decoder with $\underline{d} = \gamma^n$), $J_1$ need not be coercive, as witnessed by
  `Papers.arxiv_1911_06379.lemma3_counterexample_gaussianDecoder` and
  `Papers.arxiv_1911_06379.lemma3_counterexample_without_detLowerBound`. See
  `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1911_06379

section Coercivity

variable {n m k : ℕ} (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)

/-- Lower bound on the Gaussian decoder coupling term $H_\theta(x, z)$ under a determinant lower
bound $0 < d \le \det \Sigma_\theta(z)$:
$\frac{1}{2}(n \log(2\pi) + \log d) +
\frac{1}{2}\|\Sigma_\theta^{-1/2}(z)(x - \mu_\theta(z))\|^2 \le H_\theta(x, z)$. -/
theorem decoder_coupling_ge_add_sq (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) {d : ℝ} (hd : 0 < d) (hdet : d ≤ dec.covDet z) :
    (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log d) +
      (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2 ≤ dec.coupling x z := by
  rw [GaussianDecoder.coupling_def]
  have hlog : Real.log d ≤ Real.log (dec.covDet z) := Real.log_le_log hd hdet
  linarith

/-- Constant lower bound on the Gaussian decoder coupling term $H_\theta(x, z)$ under
$0 < d \le \det \Sigma_\theta(z)$:
$\frac{1}{2}(n \log(2\pi) + \log d) \le H_\theta(x, z)$. -/
theorem decoder_coupling_ge (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k))
    {d : ℝ} (hd : 0 < d) (hdet : d ≤ dec.covDet z) :
    (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log d) ≤ dec.coupling x z := by
  have h := decoder_coupling_ge_add_sq dec x z hd hdet
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2 := by positivity
  linarith

/-- Any uniform positive determinant lower bound $0 < d \le \det \Sigma_\theta(z)$ implies the
latent growth condition $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ along
`cocompact`. -/
theorem tendsto_log_covDet_add_norm_sq_of_detLowerBound {d : ℝ} (hd : 0 < d)
    (hdet : ∀ z, d ≤ dec.covDet z) :
    Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  refine mem_of_superset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k))
      (Real.sqrt (max 0 (B - Real.log d)))).compl_mem_cocompact
    fun z hz ↦ ?_
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hz_sq : max 0 (B - Real.log d) < ‖z‖ ^ 2 := Real.lt_sq_of_sqrt_lt hz
  have hB : B - Real.log d < ‖z‖ ^ 2 := lt_of_le_of_lt (le_max_right 0 _) hz_sq
  have hlog : Real.log d ≤ Real.log (dec.covDet z) := Real.log_le_log hd (hdet z)
  change B ≤ Real.log (dec.covDet z) + ‖z‖ ^ 2
  linarith

/-- Section 3.1's isotropic Gaussian decoder $\Sigma_\theta(z) = \gamma I_n$ ($\gamma > 0$)
satisfies $\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ unconditionally. -/
theorem tendsto_log_covDet_add_norm_sq_isotropic
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (hμ : Continuous μ)
    (γ : ℝ) (hγ : 0 < γ) :
    Tendsto
      (fun z ↦ Real.log ((isotropicGaussianDecoder μ hμ γ hγ).covDet z) + ‖z‖ ^ 2)
      (cocompact _) atTop :=
  tendsto_log_covDet_add_norm_sq_of_detLowerBound (isotropicGaussianDecoder μ hμ γ hγ)
    (pow_pos hγ n) fun z ↦ by rw [isotropicGaussianDecoder_covDet]

/-- Every sublevel set $\{(x, z) \in \mathbb{R}^n \times \mathbb{R}^k \mid J_1(x, z) \le C\}$ of
the joint posterior objective $J_1$ is bounded under the sharp latent growth hypothesis
$\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ (Lemma 3, `coercivity`,
`newdemo.tex:86-100`, and Proposition 1 proof, `newdemo.tex:133`). -/
theorem isBounded_sublevel_jpmapEnergy1
    (hcoerc : Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop)
    (C : ℝ) :
    Bornology.IsBounded
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
        jpmapEnergy1 M dec p.1 p.2 ≤ C} := by
  set B : ℝ := 2 * C - (n : ℝ) * Real.log (2 * Real.pi)
  obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := mem_cocompact.mp ((tendsto_atTop.mp hcoerc) (B + 1))
  obtain ⟨Rz₀, hRz₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin k))
  set Rz : ℝ := max 0 Rz₀
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) Rz) :=
    isCompact_closedBall 0 Rz
  obtain ⟨Mμ, hMμ⟩ := hK.exists_bound_of_continuousOn dec.continuous_μ.continuousOn
  obtain ⟨Mc, hMc⟩ := hK.exists_bound_of_continuousOn dec.continuous_covHalf.continuousOn
  have hcont_log : Continuous (fun z ↦ Real.log (dec.covDet z)) :=
    dec.continuous_covDet.log dec.covDet_ne_zero
  obtain ⟨ML, hML⟩ := hK.exists_bound_of_continuousOn hcont_log.continuousOn
  set Rc : ℝ := Real.sqrt (max 0 (B + max 0 ML))
  set Rx : ℝ := max 0 Mc * Rc + max 0 Mμ
  refine (isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
    (r := max Rx Rz)).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  have hdata : 0 ≤ M.dataFidelity p.1 := M.dataFidelity_nonneg p.1
  have hC_nn : 0 ≤ (1 / 2 : ℝ) * ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 := by positivity
  have hJ_low : (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet p.2)) +
      (1 / 2 : ℝ) * ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 ≤ C := by
    rw [jpmapEnergy1_def, GaussianDecoder.coupling_def] at hp
    linarith
  have hlogz : Real.log (dec.covDet p.2) + ‖p.2‖ ^ 2 ≤ B := by linarith
  have hz_mem₀ : p.2 ∈ K₀ := by
    by_contra hpK₀
    have hge : B + 1 ≤ Real.log (dec.covDet p.2) + ‖p.2‖ ^ 2 := hK₀_sub hpK₀
    linarith
  have hz_mem : p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) Rz :=
    closedBall_subset_closedBall (le_max_right 0 Rz₀) (hRz₀ hz_mem₀)
  have hz_norm : ‖p.2‖ ≤ Rz := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz_mem
  have hlog_bd : ‖Real.log (dec.covDet p.2)‖ ≤ max 0 ML :=
    le_trans (hML p.2 hz_mem) (le_max_right 0 ML)
  have hlog_ge : -(max 0 ML) ≤ Real.log (dec.covDet p.2) := by
    have := abs_le.mp (by simpa only [Real.norm_eq_abs] using hlog_bd)
    exact this.1
  have hz_sq_nn : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by positivity
  have hC_sq : ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ^ 2 ≤ max 0 (B + max 0 ML) :=
    le_max_of_le_right (by linarith)
  have hC_norm : ‖dec.covInvHalf p.2 (p.1 - dec.μ p.2)‖ ≤ Rc := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hC_sq
  have hμ_le : ‖dec.μ p.2‖ ≤ max 0 Mμ := le_trans (hMμ p.2 hz_mem) (le_max_right 0 Mμ)
  have hc_le :
      ‖(dec.covHalf p.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤
        max 0 Mc :=
    le_trans (hMc p.2 hz_mem) (le_max_right 0 Mc)
  have hx_sub : ‖p.1 - dec.μ p.2‖ ≤ max 0 Mc * Rc :=
    le_trans (dec.norm_le_norm_covHalf_mul_norm_covInvHalf p.2 (p.1 - dec.μ p.2))
      (mul_le_mul hc_le hC_norm (norm_nonneg _) (le_max_left 0 Mc))
  have hx_norm : ‖p.1‖ ≤ Rx := by
    calc
      ‖p.1‖ = ‖(p.1 - dec.μ p.2) + dec.μ p.2‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.1 - dec.μ p.2‖ + ‖dec.μ p.2‖ := norm_add_le _ _
      _ ≤ max 0 Mc * Rc + max 0 Mμ := add_le_add hx_sub hμ_le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le (le_trans hx_norm (le_max_left Rx Rz)) (le_trans hz_norm (le_max_right Rx Rz))

/-- Every sublevel set $\{(x, z) \in \mathbb{R}^n \times \mathbb{R}^k \mid J_1(x, z) \le C\}$ of
the joint posterior objective $J_1$ is compact (Lemma 3, `coercivity`, and Proposition 1 proof,
`newdemo.tex:133`). -/
theorem isCompact_sublevel_jpmapEnergy1
    (hcoerc : Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop)
    (C : ℝ) :
    IsCompact
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
        jpmapEnergy1 M dec p.1 p.2 ≤ C} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_sublevel_jpmapEnergy1 M dec hcoerc C)
  exact isClosed_Iic.preimage (continuous_jpmapEnergy1 M dec)

/-- The exact joint posterior objective $J_1(x, z)$ is coercive:
$J_1(x, z) \to +\infty$ as $\|(x, z)\| \to \infty$ (Lemma 3, `coercivity`,
`newdemo.tex:86-100`). -/
theorem tendsto_jpmapEnergy1_cocompact_atTop
    (hcoerc : Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M dec p.1 p.2) (cocompact _) atTop :=
  tendsto_atTop.mpr fun C ↦
    mem_of_superset (isCompact_sublevel_jpmapEnergy1 M dec hcoerc C).compl_mem_cocompact
      fun _ hp ↦ le_of_not_ge hp

/-- Compactness of every sublevel set of `jpmapEnergy1` for any isotropic Gaussian decoder
(Section 3.1, `body.tex:282`, Lemma 3, `coercivity`). -/
theorem isCompact_sublevel_jpmapEnergy1_isotropic
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (hμ : Continuous μ)
    (γ : ℝ) (hγ : 0 < γ) (C : ℝ) :
    IsCompact
      {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) |
        jpmapEnergy1 M (isotropicGaussianDecoder μ hμ γ hγ) p.1 p.2 ≤ C} :=
  isCompact_sublevel_jpmapEnergy1 M (isotropicGaussianDecoder μ hμ γ hγ)
    (tendsto_log_covDet_add_norm_sq_isotropic μ hμ γ hγ) C

/-- Coercivity of `jpmapEnergy1` for any isotropic Gaussian decoder (Section 3.1, `body.tex:282`,
Lemma 3, `coercivity`). -/
theorem tendsto_jpmapEnergy1_cocompact_atTop_isotropic
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) (hμ : Continuous μ)
    (γ : ℝ) (hγ : 0 < γ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M (isotropicGaussianDecoder μ hμ γ hγ) p.1 p.2) (cocompact _) atTop :=
  tendsto_jpmapEnergy1_cocompact_atTop M (isotropicGaussianDecoder μ hμ γ hγ)
    (tendsto_log_covDet_add_norm_sq_isotropic μ hμ γ hγ)

/-- **Sharp characterization of Lemma 3 (`coercivity`, `newdemo.tex:86-100`)**: when $A = 0$ and
$y = 0$, $J_1(x, z)$ is coercive on $\mathbb{R}^n \times \mathbb{R}^k$ if and only if
$\log \det \Sigma_\theta(z) + \|z\|^2 \to +\infty$ along `cocompact`. -/
theorem tendsto_jpmapEnergy1_cocompact_atTop_iff_of_zero_model
    (hA : M.A = 0) (hy : M.y = 0) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M dec p.1 p.2) (cocompact _) atTop ↔
      Tendsto (fun z ↦ Real.log (dec.covDet z) + ‖z‖ ^ 2) (cocompact _) atTop := by
  refine ⟨fun htend ↦ Filter.tendsto_atTop.mpr fun B ↦ ?_,
    tendsto_jpmapEnergy1_cocompact_atTop M dec⟩
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    mem_cocompact.mp ((Filter.tendsto_atTop.mp htend)
      ((1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + B)))
  refine mem_of_superset (hK_comp.image continuous_snd).compl_mem_cocompact fun z hz ↦ ?_
  have hzK : (dec.μ z, z) ∉ K := fun hmem ↦ hz ⟨(dec.μ z, z), hmem, rfl⟩
  have hge := hK_sub hzK
  have hval : jpmapEnergy1 M dec (dec.μ z) z =
      (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z) + ‖z‖ ^ 2) := by
    rw [jpmapEnergy1_def, GaussianDecoder.coupling_def, LinearDegradationModel.dataFidelity_def,
      hA, hy]
    simp only [zero_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
      sub_self, map_zero, add_zero, zero_add]
    ring
  change (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + B) ≤
    jpmapEnergy1 M dec (dec.μ z) z at hge
  rw [hval] at hge
  change B ≤ Real.log (dec.covDet z) + ‖z‖ ^ 2
  linarith

end Coercivity

/-! ### Counterexamples for `newdemo.tex:92` and Lemma 3 (`coercivity`) -/

section ErrataWitnesses

/-- **Disproof of `newdemo.tex:92` non-negativity claim**: for an isotropic Gaussian
decoder on $\mathbb{R}^1$ with variance $\gamma = (4\pi)^{-1}$, the decoder coupling term
$H_\theta(0, 0) = \frac{1}{2}\log(1/2)$ is strictly negative. -/
theorem coupling_neg_witness :
    ∃ dec : GaussianDecoder 1 1,
      ∃ x : EuclideanSpace ℝ (Fin 1), ∃ z : EuclideanSpace ℝ (Fin 1),
        dec.coupling x z < 0 := by
  have hγ : 0 < (4 * Real.pi)⁻¹ := by positivity
  refine ⟨isotropicGaussianDecoder (fun _ ↦ 0) continuous_const (4 * Real.pi)⁻¹ hγ, 0, 0, ?_⟩
  rw [GaussianDecoder.coupling_def, isotropicGaussianDecoder_covDet, isotropicGaussianDecoder_μ]
  simp only [Nat.cast_one, one_mul, pow_one, sub_zero, map_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have h4pi : (4 * Real.pi)⁻¹ ≠ 0 := by positivity
  have hlog : Real.log (2 * Real.pi) + Real.log (4 * Real.pi)⁻¹ = Real.log (1 / 2 : ℝ) := by
    rw [← Real.log_mul h2pi h4pi]
    congr 1
    field_simp
    norm_num
  have hneg : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- **Counterexample for Lemma 3 (`coercivity`, `newdemo.tex:86-98`) without the
uniform positive determinant lower bound**: with smooth zero-mean $\mu_\theta = 0$ and globally
bounded, smooth, symmetric positive-definite covariance square root
$\Sigma_\theta^{1/2}(z) = \exp(-\|z\|^2) I_1$, for every `M : LinearDegradationModel 1 1`
(including non-degenerate forward models $A \ne 0$) the resulting objective $J_1$ has unbounded
sublevel sets and fails to diverge to $+\infty$ along `cocompact`. -/
theorem lemma3_counterexample_without_detLowerBound :
    let μ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let covHalf : EuclideanSpace ℝ (Fin 1) →
        (EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      fun z ↦ ContinuousLinearEquiv.smulLeft
        (Units.mk0 (Real.exp (-‖z‖ ^ 2)) (Real.exp_ne_zero _))
    Continuous μ ∧
      (∃ C ≥ 0, ∀ z, ‖μ z‖ ≤ C * ‖z‖) ∧
      (∀ z u v, ⟪covHalf z u, v⟫ = ⟪u, covHalf z v⟫) ∧
      Continuous (fun z ↦ (covHalf z :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) ∧
      Continuous (fun z ↦ ((covHalf z).symm :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) ∧
      (∀ z, ‖(covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤ 1) ∧
      (∀ z, 0 < LinearMap.det ((covHalf z).trans (covHalf z)).toLinearMap) ∧
      ∀ M : LinearDegradationModel 1 1,
        let J₁ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦
          M.dataFidelity p.1 + (1 / 2 : ℝ) * ((1 : ℝ) * Real.log (2 * Real.pi) +
            Real.log (LinearMap.det ((covHalf p.2).trans (covHalf p.2)).toLinearMap) +
            ‖(covHalf p.2).symm (p.1 - μ p.2)‖ ^ 2) + (1 / 2 : ℝ) * ‖p.2‖ ^ 2
        ¬ Bornology.IsBounded {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} ∧
        ¬ Tendsto J₁ (cocompact _) atTop := by
  intro μ covHalf
  have hsymm : ∀ z u v, ⟪covHalf z u, v⟫ = ⟪u, covHalf z v⟫ := fun z u v ↦ by
    change ⟪Real.exp (-‖z‖ ^ 2) • u, v⟫ = ⟪u, Real.exp (-‖z‖ ^ 2) • v⟫
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hcont_half : Continuous (fun z ↦
      (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have hfun : (fun z ↦ (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
        fun z ↦ Real.exp (-‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext z u i
      rfl
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_norm.pow 2).neg).smul continuous_const
  have hcont_invhalf : Continuous (fun z ↦
      ((covHalf z).symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) := by
    have hfun : (fun z ↦
        ((covHalf z).symm : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))) =
        fun z ↦ Real.exp (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext z u i
      change ((Real.exp (-‖z‖ ^ 2))⁻¹ • u) i = (Real.exp (‖z‖ ^ 2) • u) i
      rw [Real.exp_neg, inv_inv]
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_norm.pow 2)).smul continuous_const
  have hnorm_half : ∀ z,
      ‖(covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤ 1 := by
    intro z
    have hlin : (covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
        Real.exp (-‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext u i; rfl
    rw [hlin, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp : Real.exp (-‖z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    nlinarith [Real.exp_pos (-‖z‖ ^ 2), norm_nonneg
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))]
  have hdet_eq : ∀ z,
      LinearMap.det ((covHalf z).trans (covHalf z)).toLinearMap = Real.exp (-2 * ‖z‖ ^ 2) := by
    intro z
    have hlin : ((covHalf z).trans (covHalf z)).toLinearMap =
        Real.exp (-2 * ‖z‖ ^ 2) •
          (LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := by
      apply LinearMap.ext
      intro u
      change Real.exp (-‖z‖ ^ 2) • (Real.exp (-‖z‖ ^ 2) • u) = Real.exp (-2 * ‖z‖ ^ 2) • u
      rw [smul_smul, ← Real.exp_add]
      congr 1
      ring
    rw [hlin, LinearMap.det_smul, finrank_euclideanSpace_fin, pow_one, LinearMap.det_id, mul_one]
  refine ⟨continuous_const, ⟨0, le_rfl, fun z ↦ by simp [μ]⟩, hsymm, hcont_half, hcont_invhalf,
    hnorm_half, fun z ↦ by rw [hdet_eq]; exact Real.exp_pos _, fun M ↦ ?_⟩
  intro J₁
  have hval : ∀ z : EuclideanSpace ℝ (Fin 1),
      J₁ (0, z) = M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * ‖z‖ ^ 2 :=
    fun z ↦ by
      dsimp only [J₁, μ]
      rw [hdet_eq, Real.log_exp, sub_zero, map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        one_mul]
      ring
  have hnotbdd : ¬ Bornology.IsBounded
      {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} := by
    intro hbdd
    obtain ⟨R, hR⟩ :=
      hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ max R 0 + 1)
    have hz_mem : ((0 : EuclideanSpace ℝ (Fin 1)), z) ∈
        {p | J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} := by
      change J₁ (0, z) ≤ _
      rw [hval z]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by positivity
      linarith
    have hball := hR hz_mem
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero] at hball
    have hznorm : ‖z‖ = max R 0 + 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by positivity)
    have hle : max R 0 + 1 ≤ R := by
      have := le_trans (le_max_right (0 : ℝ) ‖z‖) hball
      linarith [hznorm]
    linarith [le_max_left R (0 : ℝ)]
  refine ⟨hnotbdd, fun htend ↦ hnotbdd ?_⟩
  rw [Filter.tendsto_atTop] at htend
  have hmem := htend (M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1)
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp hmem
  refine hK_comp.isBounded.subset fun p hp ↦ ?_
  by_contra hpK
  have hge := hK_sub hpK
  change M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 ≤ J₁ p at hge
  change J₁ p ≤ M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) at hp
  linarith

/-- **Non-coercive `GaussianDecoder` witness for Lemma 3 (`coercivity`, `newdemo.tex:86-98`)**:
with `detLowerBound` omitted from `GaussianDecoder`, there exists an actual
`dec : GaussianDecoder 1 1` with `dec.μ = 0` and globally bounded `‖dec.covHalf z‖ ≤ 1` whose
`jpmapEnergy1 M dec` fails to have bounded sublevel sets and fails to be coercive for every `M`. -/
theorem lemma3_counterexample_gaussianDecoder :
    ∃ dec : GaussianDecoder 1 1,
      (∀ z, dec.μ z = 0) ∧
      (∀ z, ‖(dec.covHalf z : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))‖ ≤ 1) ∧
      ∀ M : LinearDegradationModel 1 1,
        ¬ Bornology.IsBounded
            {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
              jpmapEnergy1 M dec p.1 p.2 ≤
                M.dataFidelity 0 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)} ∧
        ¬ Tendsto (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          jpmapEnergy1 M dec p.1 p.2) (cocompact _) atTop := by
  obtain ⟨hcont_μ, _, hsymm, hcont_half, hcont_invhalf, hnorm_half, _, hfail⟩ :=
    lemma3_counterexample_without_detLowerBound
  let covHalf : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun z ↦ ContinuousLinearEquiv.smulLeft
      (Units.mk0 (Real.exp (-‖z‖ ^ 2)) (Real.exp_ne_zero _))
  let dec : GaussianDecoder 1 1 :=
    { μ := fun _ ↦ 0
      continuous_μ := hcont_μ
      covHalf := covHalf
      isSymm_covHalf := hsymm
      continuous_covHalf := hcont_half
      continuous_covInvHalf := hcont_invhalf }
  refine ⟨dec, fun _ ↦ rfl, hnorm_half, fun M ↦ ?_⟩
  have hfun (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
      jpmapEnergy1 M dec p.1 p.2 =
        M.dataFidelity p.1 + (1 / 2 : ℝ) * ((1 : ℝ) * Real.log (2 * Real.pi) +
          Real.log (LinearMap.det ((covHalf p.2).trans (covHalf p.2)).toLinearMap) +
          ‖(covHalf p.2).symm (p.1 - 0)‖ ^ 2) + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by
    rw [jpmapEnergy1_def, GaussianDecoder.coupling_def, GaussianDecoder.covDet_def,
      GaussianDecoder.cov_def, GaussianDecoder.covInvHalf_def]
    simp only [Nat.cast_one]
    rfl
  simp_rw [hfun]
  exact hfail M

end ErrataWitnesses

end Papers.arxiv_1911_06379
