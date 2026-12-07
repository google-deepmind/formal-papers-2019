module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bahamou, Donald Goldfarb, "A Dynamic
   Sampling Adaptive-SGD Method for Machine Learning", arXiv:1912.13357 (v2),
   https://arxiv.org/abs/1912.13357. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_13357.Defs
public import PaperLib.Optimization.Conic.SelfConcordant

import PaperLib.Optimization.SelfConcordant.Nesterov
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Concordant Step Decrease, Curvature Bounds, and One-Step Contractions

Formalizes the deterministic descent and alignment lemmas for Adaptive-SGD from Achraf Bahamou and
Donald Goldfarb, *A Dynamic Sampling Adaptive-SGD Method for Machine Learning*
(`arXiv:1912.13357v2`):

1. **Line upper bound and Gao–Goldfarb step-decrease function**:
   `selfConcordant_line_upper_bound`, `gaoStepDecrease` ($\Delta(\delta, \rho, t)$),
   `gaoStepDecrease_exactStepSize` ($\Delta(\delta, \rho, t^*) = \omega(\rho / \delta)$),
   `nesterovOmega_ge_sq_div_two_mul_one_add`
   ($\omega(z) \ge z^2 / (2(1 + \Gamma))$ on $[0, \Gamma]$),
   `gaoStepDecrease_antitone_delta`, `adaptiveStepSize_nonneg`, and
   `adaptiveStepSize_mul_delta_lt_one`.
2. **Local curvature ratio sandwiches**:
   `delta_ratio_bounds_of_hessian_opNorm` (from spectral operator-norm accuracy
   $\|H_k - \nabla^2 F(x_k)\| \le \varepsilon m$) and `delta_ratio_bounds_of_quad_sq_error` (from
   quadratic-form relative error $(\hat{\delta}_k^2 - \delta_k^2)^2 \le \varepsilon^2 \delta_k^4$).
3. **One-step decrease and optimality-gap contractions**:
   `one_step_decrease_of_curvature_bound`, `grad_alignment_of_norm_bound`,
   `grad_alignment_of_acuteAngle_bound`, `one_step_opt_gap_contract_theorem1_det`, and
   `one_step_opt_gap_contract_theorem2_det`.

## Main declarations

* `Papers.arxiv_1912_13357.selfConcordant_line_upper_bound`.
* `Papers.arxiv_1912_13357.gaoStepDecrease`,
  `Papers.arxiv_1912_13357.gaoStepDecrease_exactStepSize`,
  `Papers.arxiv_1912_13357.nesterovOmega_ge_sq_div_two_mul_one_add`,
  `Papers.arxiv_1912_13357.gaoStepDecrease_antitone_delta`,
  `Papers.arxiv_1912_13357.adaptiveStepSize_nonneg`,
  `Papers.arxiv_1912_13357.adaptiveStepSize_mul_delta_lt_one`.
* `Papers.arxiv_1912_13357.delta_ratio_bounds_of_hessian_opNorm`,
  `Papers.arxiv_1912_13357.delta_ratio_bounds_of_quad_sq_error`.
* `Papers.arxiv_1912_13357.one_step_decrease_of_curvature_bound`,
  `Papers.arxiv_1912_13357.grad_alignment_of_norm_bound`,
  `Papers.arxiv_1912_13357.grad_alignment_of_acuteAngle_bound`,
  `Papers.arxiv_1912_13357.one_step_opt_gap_contract_theorem1_det`,
  `Papers.arxiv_1912_13357.one_step_opt_gap_contract_theorem2_det`.

## Source correspondence

Read against `main.tex` (`arXiv:1912.13357v2`):

* Section 4.3, Lemma 1 and Equation `(4)` (`main.tex:343-356`):
  `selfConcordant_line_upper_bound`, `gaoStepDecrease`, `gaoStepDecrease_exactStepSize`.
* Appendix I (`main.tex:747-818`): `grad_alignment_of_norm_bound`,
  `delta_ratio_bounds_of_hessian_opNorm`, `gaoStepDecrease_antitone_delta`,
  `adaptiveStepSize_nonneg`, `adaptiveStepSize_mul_delta_lt_one`,
  `nesterovOmega_ge_sq_div_two_mul_one_add`, `one_step_decrease_of_curvature_bound`,
  `one_step_opt_gap_contract_theorem1_det`.
* Appendix I (`main.tex:840-897`): `grad_alignment_of_acuteAngle_bound`,
  `delta_ratio_bounds_of_quad_sq_error`, `one_step_opt_gap_contract_theorem2_det`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1912_13357

open Filter InnerProductSpace Optimization Set
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Self-concordant line bound and Gao–Goldfarb step-decrease function -/

section ScalarStepAnalysis

/-- Gao–Goldfarb step-decrease surrogate `Δ(δ, ρ, t) = (δ + ρ) * t + log (1 - δ * t)`. -/
@[expose] noncomputable def gaoStepDecrease (δ ρ t : ℝ) : ℝ :=
  (δ + ρ) * t + Real.log (1 - δ * t)

theorem gaoStepDecrease_def (δ ρ t : ℝ) :
    gaoStepDecrease δ ρ t = (δ + ρ) * t + Real.log (1 - δ * t) := rfl

/-- Evaluating `gaoStepDecrease` at `exactStepSize ρ δ = ρ / ((ρ + δ) * δ)` recovers Nesterov's
auxiliary function `Conic.nesterovOmega (decreaseRatio ρ δ)` for `0 < δ` and `0 ≤ ρ`. -/
theorem gaoStepDecrease_exactStepSize {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ) :
    gaoStepDecrease δ ρ (exactStepSize ρ δ) = Conic.nesterovOmega (decreaseRatio ρ δ) := by
  have hsum : 0 < ρ + δ := by linarith
  have h1 : (δ + ρ) * exactStepSize ρ δ = decreaseRatio ρ δ := by
    rw [exactStepSize_def, decreaseRatio_def]
    field_simp [hδ.ne', hsum.ne']; ring
  have h2 : 1 - δ * exactStepSize ρ δ = (1 + decreaseRatio ρ δ)⁻¹ := by
    rw [exactStepSize_def, decreaseRatio_def]
    field_simp [hδ.ne', hsum.ne']; ring
  rw [gaoStepDecrease_def, h1, h2, Real.log_inv, Conic.nesterovOmega_def, sub_eq_add_neg]

private lemma nesterovOmega_ge_sq_div_two_mul_one_add_self {z : ℝ} (hz : 0 ≤ z) :
    z ^ 2 / (2 * (1 + z)) ≤ Conic.nesterovOmega z := by
  let φ : ℝ → ℝ := fun t ↦ Conic.nesterovOmega t - t ^ 2 / (2 * (1 + t))
  have hφ_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt φ (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [(Set.mem_Ici.mp ht : 0 ≤ t)]
    have hden_ne : 2 * (1 + t) ≠ 0 := by linarith [(Set.mem_Ici.mp ht : 0 ≤ t)]
    have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + u)) 2 t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (2 : ℝ)
    convert (Conic.hasDerivAt_nesterovOmega (by linarith [(Set.mem_Ici.mp ht : 0 ≤ t)] :
      -1 < t)).fun_sub (hnum.fun_div hden hden_ne) using 1
    field_simp [h1t]; ring
  have hmono : MonotoneOn φ (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hφ_deriv t ht.le).hasDerivWithinAt)
      (fun t _ ↦ by positivity)
  have h0z := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hz hz
  dsimp only [φ] at h0z
  simp only [Conic.nesterovOmega_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at h0z
  linarith

/-- Quadratic lower bound `z ^ 2 / (2 * (1 + Γ)) ≤ Conic.nesterovOmega z` for
`z ∈ Set.Icc 0 Γ`. -/
theorem nesterovOmega_ge_sq_div_two_mul_one_add {Γ z : ℝ} (hz : z ∈ Set.Icc 0 Γ) :
    z ^ 2 / (2 * (1 + Γ)) ≤ Conic.nesterovOmega z := by
  calc
    z ^ 2 / (2 * (1 + Γ)) ≤ z ^ 2 / (2 * (1 + z)) :=
      div_le_div_of_nonneg_left (sq_nonneg z) (by linarith [hz.1]) (by linarith [hz.2])
    _ ≤ Conic.nesterovOmega z := nesterovOmega_ge_sq_div_two_mul_one_add_self hz.1

/-- Antitonicity of `gaoStepDecrease` in its curvature argument: for `0 ≤ t`, `0 ≤ δ₁ ≤ δ₂`, and
`t * δ₂ < 1`, `gaoStepDecrease δ₂ ρ t ≤ gaoStepDecrease δ₁ ρ t`. -/
theorem gaoStepDecrease_antitone_delta {δ₁ δ₂ ρ t : ℝ} (ht : 0 ≤ t)
    (hδ₁ : 0 ≤ δ₁) (hδ₁₂ : δ₁ ≤ δ₂) (htδ₂ : t * δ₂ < 1) :
    gaoStepDecrease δ₂ ρ t ≤ gaoStepDecrease δ₁ ρ t := by
  have h1 : 0 < 1 - δ₂ * t := by linarith [show δ₂ * t = t * δ₂ by ring]
  have h2 : 0 < 1 - δ₁ * t := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at hlog
  have hfrac : (1 - δ₂ * t) / (1 - δ₁ * t) - 1 = -(((δ₂ - δ₁) * t) / (1 - δ₁ * t)) := by
    rw [div_sub_one h2.ne']; ring
  have hdiv_ge : (δ₂ - δ₁) * t ≤ ((δ₂ - δ₁) * t) / (1 - δ₁ * t) :=
    le_div_self (mul_nonneg (sub_nonneg.mpr hδ₁₂) ht) h2 (by nlinarith)
  rw [gaoStepDecrease_def, gaoStepDecrease_def]
  linarith

/-- Nonnegativity of `adaptiveStepSize ρ δ_hat ε` when `0 ≤ ρ`, `0 ≤ δ_hat`, and `ε < 1`. -/
theorem adaptiveStepSize_nonneg {ρ δ_hat ε : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ_hat) (hε : ε < 1) :
    0 ≤ adaptiveStepSize ρ δ_hat ε := by
  rw [adaptiveStepSize_def, penalizedCurvature_def]
  have hsqrt : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε)
  positivity

/-- Dikin-ellipsoid step-size admissibility: `adaptiveStepSize ρ δ_hat ε * δ < 1` whenever
`0 < δ`, `0 ≤ ρ`, and `δ ≤ penalizedCurvature δ_hat ε`. -/
theorem adaptiveStepSize_mul_delta_lt_one {ρ δ δ_hat ε : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hcurv : δ ≤ penalizedCurvature δ_hat ε) :
    adaptiveStepSize ρ δ_hat ε * δ < 1 := by
  set δ_eps : ℝ := penalizedCurvature δ_hat ε
  have hδ_eps : 0 < δ_eps := hδ.trans_le hcurv
  have hsum : 0 < ρ + δ_eps := by linarith
  have hstep_nonneg : 0 ≤ adaptiveStepSize ρ δ_hat ε := by rw [adaptiveStepSize_def]; positivity
  calc
    adaptiveStepSize ρ δ_hat ε * δ ≤ adaptiveStepSize ρ δ_hat ε * δ_eps :=
      mul_le_mul_of_nonneg_left hcurv hstep_nonneg
    _ = ρ / (ρ + δ_eps) := by
      rw [adaptiveStepSize_def]; dsimp only [δ_eps]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hδ_eps.ne']
    _ < 1 := (div_lt_one hsum).mpr (by linarith)

end ScalarStepAnalysis

/-! ### 2. Self-concordant line upper bound -/

section LineUpperBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma line_fderiv_zero {F : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 F)
    (x_k d_k : EuclideanSpace ℝ ι) :
    deriv (fun s : ℝ ↦ F (x_k + s • d_k)) 0 = ⟪gradient F x_k, d_k⟫_ℝ := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x_k + s • d_k) d_k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d_k).const_add x_k
  have hd := (hf.differentiable (by norm_num) (x_k + (0 : ℝ) • d_k)).hasGradientAt.hasFDerivAt
  have hcomp := hd.comp_hasDerivAt (0 : ℝ) hγ
  simp only [Function.comp_def, zero_smul, add_zero, toDual_apply_apply] at hcomp
  exact hcomp.deriv

private lemma line_secondDeriv_zero {F : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 F)
    (x_k d_k : EuclideanSpace ℝ ι) :
    deriv (deriv (fun s : ℝ ↦ F (x_k + s • d_k))) 0 =
      d_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ d_k.ofLp) := by
  have h1 : deriv (fun s : ℝ ↦ F (x_k + s • d_k)) =
      fun s : ℝ ↦ fderiv ℝ F (x_k + s • d_k) d_k := by
    ext s
    have hγ : HasDerivAt (fun u : ℝ ↦ x_k + u • d_k) d_k s := by
      simpa using ((hasDerivAt_id s).smul_const d_k).const_add x_k
    exact ((hf.differentiable (by norm_num) (x_k + s • d_k)).hasFDerivAt.comp_hasDerivAt s
      hγ).deriv
  rw [h1]
  have hγ0 : HasDerivAt (fun s : ℝ ↦ x_k + s • d_k) d_k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d_k).const_add x_k
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) (x_k + (0 : ℝ) • d_k) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) _
  let ev : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d_k
  have hcomp := (ev.hasFDerivAt.comp _ hd2.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ0
  simp only [Function.comp_def, ev, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hcomp
  rw [hcomp.deriv, dotProduct_hessianMat_mulVec]

/-- Standard self-concordant upper bound along a line `x_k + t • d_k`: for `0 ≤ t` with
`t * localGradNorm F x_k d_k < 1`,
`F (x_k + t • d_k) ≤ F x_k + t * ⟪gradient F x_k, d_k⟫_ℝ - δ * t - log (1 - δ * t)` where
`δ = localGradNorm F x_k d_k`. -/
theorem selfConcordant_line_upper_bound {F : EuclideanSpace ℝ ι → ℝ} {m M : ℝ}
    (hf : Optimization.IsSelfConcordant F 1) (hreg : HasHessianRegularity F m M)
    (x_k d_k : EuclideanSpace ℝ ι) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t * localGradNorm F x_k d_k < 1) :
    F (x_k + t • d_k) ≤
      F x_k + t * ⟪gradient F x_k, d_k⟫_ℝ -
        localGradNorm F x_k d_k * t - Real.log (1 - localGradNorm F x_k d_k * t) := by
  by_cases hd : d_k = 0
  · subst hd; simp [localGradNorm_def]
  · have hpos : (hessianMat F x_k).PosDef :=
      posDef_hessianMat_of_regularity (hf.contDiff.of_le (by norm_num)) hreg x_k
    have hδ_pos : 0 < localGradNorm F x_k d_k := by
      rw [localGradNorm_def]; exact (hessianLocalNorm_pos_iff hpos d_k).mpr hd
    let φ : ℝ → ℝ := fun s ↦ (1 : ℝ) ^ 2 * F (x_k + s • d_k)
    have hφ_eq : φ = fun s ↦ F (x_k + s • d_k) := by ext s; simp [φ]
    have hφ'0 : deriv φ 0 = ⟪gradient F x_k, d_k⟫_ℝ := by
      rw [hφ_eq]; exact line_fderiv_zero hf.contDiff x_k d_k
    have hφ''0 : deriv (deriv φ) 0 = localGradNorm F x_k d_k ^ 2 := by
      rw [hφ_eq, line_secondDeriv_zero hf.contDiff x_k d_k, localGradNorm_def,
        sq_hessianLocalNorm_of_posSemidef hpos.posSemidef d_k]
    have hφ''0_pos : 0 < deriv (deriv φ) 0 := by rw [hφ''0]; exact sq_pos_of_pos hδ_pos
    have hsqrt : Real.sqrt (deriv (deriv φ) 0) = localGradNorm F x_k d_k := by
      rw [hφ''0, Real.sqrt_sq hδ_pos.le]
    have hub := (hf.isSelfConcordant1DOn_line x_k d_k).upper_bound_on_Icc (Set.subset_univ _)
      hφ''0_pos (by rwa [hsqrt]) ⟨ht0, le_rfl⟩
    change φ t ≤ φ 0 + t * deriv φ 0 +
      Conic.nesterovOmegaStar (t * Real.sqrt (deriv (deriv φ) 0)) at hub
    rw [hφ'0, hsqrt, Conic.nesterovOmegaStar_def, hφ_eq] at hub
    simp only [zero_smul, add_zero] at hub
    rw [show t * localGradNorm F x_k d_k = localGradNorm F x_k d_k * t by ring] at hub
    linarith

end LineUpperBound

/-! ### 3. Local curvature approximation sandwiches and one-step decrease -/

section CurvatureAndDecrease

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma delta_ratio_bounds_of_sq_sandwich {δ δ_hat ε : ℝ} (hδ : 0 ≤ δ) (hδ_hat : 0 ≤ δ_hat)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlow : (1 - ε) * δ ^ 2 ≤ δ_hat ^ 2) (hhigh : δ_hat ^ 2 ≤ (1 + ε) * δ ^ 2) :
    δ_hat / Real.sqrt (1 + ε) ≤ δ ∧ δ ≤ penalizedCurvature δ_hat ε := by
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have h1add_pos : 0 < 1 + ε := by linarith
  refine ⟨?_, ?_⟩
  · have hsq : δ_hat ^ 2 ≤ (Real.sqrt (1 + ε) * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1add_pos.le]; exact hhigh
    have hle := (sq_le_sq₀ hδ_hat (by positivity)).mp hsq
    exact (div_le_iff₀ (Real.sqrt_pos.mpr h1add_pos)).mpr
      (by linarith [mul_comm (Real.sqrt (1 + ε)) δ])
  · have hsq : (Real.sqrt (1 - ε) * δ) ^ 2 ≤ δ_hat ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1sub_pos.le]; exact hlow
    have hle := (sq_le_sq₀ (by positivity) hδ_hat).mp hsq
    rw [penalizedCurvature_def, le_div_iff₀ (Real.sqrt_pos.mpr h1sub_pos)]
    linarith [mul_comm (Real.sqrt (1 - ε)) δ]

private lemma abs_dotProduct_mulVec_le_opNorm_mul_sq (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    |v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  rw [← Matrix.inner_toEuclideanCLM A v v]
  calc
    |⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ|
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by
      rw [Matrix.l2_opNorm_def]
      change ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖v‖ ^ 2
      ring

/-- Curvature ratio sandwich from spectral operator-norm accuracy: if `‖H_k - ∇²F(x_k)‖ ≤ ε * m`
under `HasHessianRegularity F m M`, then `δ̂_k / √(1 + ε) ≤ δ_k ≤ δ̂_k / √(1 - ε)`. -/
theorem delta_ratio_bounds_of_hessian_opNorm {F : EuclideanSpace ℝ ι → ℝ} {m M ε : ℝ}
    (hreg : HasHessianRegularity F m M) (hε0 : 0 < ε) (hε1 : ε < 1)
    {H_k : Matrix ι ι ℝ}
    {x_k g_k : EuclideanSpace ℝ ι} (hH_nonneg : 0 ≤ g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp))
    (hop : ‖H_k - hessianMat F x_k‖ ≤ ε * m) :
    subLocalGradNorm H_k g_k / Real.sqrt (1 + ε) ≤ localGradNorm F x_k g_k ∧
      localGradNorm F x_k g_k ≤ penalizedCurvature (subLocalGradNorm H_k g_k) ε := by
  have hq_bounds := hessian_quadForm_bounds_of_regularity hreg x_k g_k
  have hqF_nonneg : 0 ≤ g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp) :=
    (mul_nonneg hreg.1.le (sq_nonneg _)).trans hq_bounds.1
  have habs := abs_dotProduct_mulVec_le_opNorm_mul_sq (H_k - hessianMat F x_k) g_k
  rw [Matrix.sub_mulVec, dotProduct_sub] at habs
  have herr : |g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) - g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp)| ≤
      ε * (g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp)) := by
    calc
      |g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) - g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp)|
        ≤ ‖H_k - hessianMat F x_k‖ * ‖g_k‖ ^ 2 := habs
      _ ≤ (ε * m) * ‖g_k‖ ^ 2 := mul_le_mul_of_nonneg_right hop (sq_nonneg _)
      _ = ε * (m * ‖g_k‖ ^ 2) := by ring
      _ ≤ ε * (g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp)) :=
        mul_le_mul_of_nonneg_left hq_bounds.1 hε0.le
  have hδ_sq : localGradNorm F x_k g_k ^ 2 = g_k.ofLp ⬝ᵥ (hessianMat F x_k *ᵥ g_k.ofLp) := by
    rw [localGradNorm_def, hessianLocalNorm_def, Real.sq_sqrt hqF_nonneg]
  have hδhat_sq : subLocalGradNorm H_k g_k ^ 2 = g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) := by
    rw [subLocalGradNorm_def, Real.sq_sqrt hH_nonneg]
  obtain ⟨hlow_abs, hhigh_abs⟩ := abs_le.mp herr
  refine delta_ratio_bounds_of_sq_sandwich (localGradNorm_nonneg F x_k g_k)
    (subLocalGradNorm_nonneg H_k g_k) hε0 hε1 ?_ ?_ <;> rw [hδ_sq, hδhat_sq] <;> linarith

/-- Curvature ratio sandwich from quadratic-form relative error: when
`(δ̂_k^2 - δ_k^2)^2 ≤ ε^2 * δ_k^4` with `0 < ε < 1`,
`δ̂_k / √(1 + ε) ≤ δ_k ≤ δ̂_k / √(1 - ε)`. -/
theorem delta_ratio_bounds_of_quad_sq_error {F : EuclideanSpace ℝ ι → ℝ}
    {H_k : Matrix ι ι ℝ} {x_k g_k : EuclideanSpace ℝ ι} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (herr : (subLocalGradNorm H_k g_k ^ 2 - localGradNorm F x_k g_k ^ 2) ^ 2 ≤
      ε ^ 2 * localGradNorm F x_k g_k ^ 4) :
    subLocalGradNorm H_k g_k / Real.sqrt (1 + ε) ≤ localGradNorm F x_k g_k ∧
      localGradNorm F x_k g_k ≤ penalizedCurvature (subLocalGradNorm H_k g_k) ε := by
  set δ : ℝ := localGradNorm F x_k g_k
  set δ_hat : ℝ := subLocalGradNorm H_k g_k
  have hrhs : 0 ≤ ε * δ ^ 2 := mul_nonneg hε0.le (sq_nonneg δ)
  have hsq : |δ_hat ^ 2 - δ ^ 2| ^ 2 ≤ (ε * δ ^ 2) ^ 2 := by
    rw [sq_abs]
    exact herr.trans_eq (by ring)
  obtain ⟨hlow, hhigh⟩ := abs_le.mp ((sq_le_sq₀ (abs_nonneg _) hrhs).mp hsq)
  exact delta_ratio_bounds_of_sq_sandwich (localGradNorm_nonneg F x_k g_k)
    (subLocalGradNorm_nonneg H_k g_k) hε0 hε1 (by linarith) (by linarith)

/-- Deterministic one-step function-value decrease under standard self-concordance, Hessian
regularity, bounded gradient norm, and penalized curvature upper bound `δ_k ≤ δ̂_{k,ε}`. -/
theorem one_step_decrease_of_curvature_bound {F : EuclideanSpace ℝ ι → ℝ} {m M γ ε : ℝ}
    (hf : Optimization.IsSelfConcordant F 1) (hreg : HasHessianRegularity F m M)
    {x_k g_k : EuclideanSpace ℝ ι} {H_k : Matrix ι ι ℝ}
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ0 : 0 < γ) (hε1 : ε < 1)
    (hρ : 0 ≤ gradInner g_k (gradient F x_k)) (hg_k : g_k ≠ 0)
    (hH_upper : g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) ≤ M * ‖g_k‖ ^ 2)
    (hcurv : localGradNorm F x_k g_k ≤ penalizedCurvature (subLocalGradNorm H_k g_k) ε) :
    F (adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε) ≤
      F x_k - ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) *
        (gradInner g_k (gradient F x_k) ^ 2 / ‖g_k‖ ^ 2) := by
  set g : EuclideanSpace ℝ ι := gradient F x_k
  set ρ : ℝ := gradInner g_k g
  set δ : ℝ := localGradNorm F x_k g_k
  set δ_hat : ℝ := subLocalGradNorm H_k g_k
  set δ_eps : ℝ := penalizedCurvature δ_hat ε
  set t_eps : ℝ := adaptiveStepSize ρ δ_hat ε
  have hpos : (hessianMat F x_k).PosDef :=
    posDef_hessianMat_of_regularity (hf.contDiff.of_le (by norm_num)) hreg x_k
  have hδ_pos : 0 < δ := by
    rw [show δ = hessianLocalNorm F x_k g_k from localGradNorm_def F x_k g_k]
    exact (hessianLocalNorm_pos_iff hpos g_k).mpr hg_k
  have hδ_eps_pos : 0 < δ_eps := hδ_pos.trans_le hcurv
  have ht_nonneg : 0 ≤ t_eps := adaptiveStepSize_nonneg hρ (subLocalGradNorm_nonneg H_k g_k) hε1
  have ht_δ_lt : t_eps * δ < 1 := adaptiveStepSize_mul_delta_lt_one hδ_pos hρ hcurv
  have ht_δeps_lt : t_eps * δ_eps < 1 := adaptiveStepSize_mul_delta_lt_one hδ_eps_pos hρ le_rfl
  have hline := selfConcordant_line_upper_bound hf hreg x_k (-g_k) ht_nonneg
    (by rwa [localGradNorm_def, hessianLocalNorm_neg, ← localGradNorm_def])
  rw [localGradNorm_def, hessianLocalNorm_neg, ← localGradNorm_def, inner_neg_right,
    real_inner_comm] at hline
  have hstep_eq : adaptiveSGDStep x_k g_k g H_k ε = x_k + t_eps • (-g_k) := by
    rw [adaptiveSGDStep_def, searchDir_def]
  have hdec1 : F (adaptiveSGDStep x_k g_k g H_k ε) ≤ F x_k - gaoStepDecrease δ ρ t_eps := by
    rw [hstep_eq, gaoStepDecrease_def]
    change F (x_k + t_eps • (-g_k)) ≤ F x_k + t_eps * (-ρ) - δ * t_eps - Real.log (1 - δ * t_eps)
      at hline
    linarith
  have hdec2 : gaoStepDecrease δ_eps ρ t_eps ≤ gaoStepDecrease δ ρ t_eps :=
    gaoStepDecrease_antitone_delta ht_nonneg hδ_pos.le hcurv ht_δeps_lt
  have hdec3 : gaoStepDecrease δ_eps ρ t_eps = Conic.nesterovOmega (decreaseRatio ρ δ_eps) := by
    have ht_exact : t_eps = exactStepSize ρ δ_eps := by
      dsimp only [t_eps]; rw [adaptiveStepSize_def, exactStepSize_def]
    rw [ht_exact]; exact gaoStepDecrease_exactStepSize hδ_eps_pos hρ
  set η_eps : ℝ := decreaseRatio ρ δ_eps
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hreg.1
  have hgk_pos : 0 < ‖g_k‖ := norm_pos_iff.mpr hg_k
  have hδ_ge_sqrtm : Real.sqrt m * ‖g_k‖ ≤ δ := by
    have hsq : (Real.sqrt m * ‖g_k‖) ^ 2 ≤ δ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hreg.1.le]
      dsimp only [δ]; rw [localGradNorm_def, sq_hessianLocalNorm_of_posSemidef hpos.posSemidef g_k]
      exact (hessian_quadForm_bounds_of_regularity hreg x_k g_k).1
    exact (sq_le_sq₀ (by positivity) hδ_pos.le).mp hsq
  have hη_le : η_eps ≤ γ / Real.sqrt m := by
    have hden_pos : 0 < Real.sqrt m * ‖g_k‖ := mul_pos hsqrtm_pos hgk_pos
    calc
      η_eps = ρ / δ_eps := decreaseRatio_def ρ δ_eps
      _ ≤ (‖g_k‖ * ‖g‖) / (Real.sqrt m * ‖g_k‖) :=
        div_le_div₀ (by positivity) (real_inner_le_norm g_k g) hden_pos (hδ_ge_sqrtm.trans hcurv)
      _ = ‖g‖ / Real.sqrt m := by field_simp [hgk_pos.ne']
      _ ≤ γ / Real.sqrt m := div_le_div_of_nonneg_right hgrad_bdd hsqrtm_pos.le
  have hω_lb := nesterovOmega_ge_sq_div_two_mul_one_add ⟨div_nonneg hρ hδ_eps_pos.le, hη_le⟩
  rw [← decreaseRatio_def ρ δ_eps] at hω_lb
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hδhat_pos : 0 < δ_hat := by
    have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1sub_pos
    have : 0 < δ_hat / Real.sqrt (1 - ε) := by
      simpa [δ_eps, penalizedCurvature_def] using hδ_eps_pos
    exact (div_pos_iff_of_pos_right hsq_pos).mp this
  have hδhat_sq_le : δ_hat ^ 2 ≤ M * ‖g_k‖ ^ 2 := by
    have hq_pos : 0 < g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) := by
      by_contra hle; push Not at hle
      have h0 : δ_hat = 0 := Real.sqrt_eq_zero_of_nonpos hle
      linarith
    rw [show δ_hat ^ 2 = g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) from Real.sq_sqrt hq_pos.le]
    exact hH_upper
  have hM_pos : 0 < M := hreg.1.trans_le hreg.2.1
  have hη_sq_eq : η_eps ^ 2 = (1 - ε) * ρ ^ 2 / δ_hat ^ 2 := by
    have hη_val : η_eps = ρ / (δ_hat / Real.sqrt (1 - ε)) := by
      dsimp only [η_eps, δ_eps]; rw [decreaseRatio_def, penalizedCurvature_def]
    rw [hη_val, div_pow, div_pow, Real.sq_sqrt h1sub_pos.le]
    field_simp [hδhat_pos.ne', h1sub_pos.ne']
  have hη_sq_lb : ((1 - ε) / M) * (ρ ^ 2 / ‖g_k‖ ^ 2) ≤ η_eps ^ 2 := by
    rw [hη_sq_eq]
    have h1 := div_le_div_of_nonneg_left (a := (1 - ε) * ρ ^ 2) (by positivity)
      (sq_pos_of_pos hδhat_pos) hδhat_sq_le
    have h2 : ((1 - ε) / M) * (ρ ^ 2 / ‖g_k‖ ^ 2) = (1 - ε) * ρ ^ 2 / (M * ‖g_k‖ ^ 2) := by
      field_simp [hM_pos.ne', hgk_pos.ne']
    linarith
  have hΓ_den_pos : 0 < 2 * (1 + γ / Real.sqrt m) := by positivity
  have hfinal_lb :
      ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) * (ρ ^ 2 / ‖g_k‖ ^ 2) ≤
        Conic.nesterovOmega η_eps := by
    have hstep := div_le_div_of_nonneg_right hη_sq_lb hΓ_den_pos.le
    have hrew :
        ((1 - ε) / M) * (ρ ^ 2 / ‖g_k‖ ^ 2) / (2 * (1 + γ / Real.sqrt m)) =
          ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) * (ρ ^ 2 / ‖g_k‖ ^ 2) := by
      field_simp [hM_pos.ne', hgk_pos.ne', hΓ_den_pos.ne']
    linarith
  linarith

end CurvatureAndDecrease

/-! ### 4. Gradient alignment and deterministic one-step optimality-gap contractions -/

section AlignmentAndContraction

variable {ι : Type*} [Fintype ι]

/-- Gradient alignment from norm-test relative error `‖g - g_k‖ ≤ ν * ‖g_k‖` (`0 < ν < 1`):
`0 ≤ gradInner g_k g` and
`((1 - ν) ^ 2 / (2 * (1 + ν ^ 2))) * ‖g‖ ^ 2 ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2`. -/
theorem grad_alignment_of_norm_bound {g_k g : EuclideanSpace ℝ ι} {ν : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hg_k : g_k ≠ 0) (hnorm : ‖g - g_k‖ ≤ ν * ‖g_k‖) :
    0 ≤ gradInner g_k g ∧
      ((1 - ν) ^ 2 / (2 * (1 + ν ^ 2))) * ‖g‖ ^ 2 ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2 := by
  have hgk_pos : 0 < ‖g_k‖ := norm_pos_iff.mpr hg_k
  have hinner_diff : ‖g_k‖ ^ 2 - gradInner g_k g ≤ ν * ‖g_k‖ ^ 2 := by
    have heq : ‖g_k‖ ^ 2 - gradInner g_k g = ⟪g_k, g_k - g⟫_ℝ := by
      rw [gradInner_def, ← real_inner_self_eq_norm_sq, ← inner_sub_right]
    rw [heq]
    calc
      ⟪g_k, g_k - g⟫_ℝ ≤ ‖g_k‖ * ‖g_k - g‖ := real_inner_le_norm _ _
      _ = ‖g_k‖ * ‖g - g_k‖ := by rw [norm_sub_rev]
      _ ≤ ‖g_k‖ * (ν * ‖g_k‖) := mul_le_mul_of_nonneg_left hnorm hgk_pos.le
      _ = ν * ‖g_k‖ ^ 2 := by ring
  have hinner_ge : (1 - ν) * ‖g_k‖ ^ 2 ≤ gradInner g_k g := by linarith
  refine ⟨(mul_nonneg (sub_nonneg.mpr hν1.le) (sq_nonneg _)).trans hinner_ge, ?_⟩
  have hg_norm : ‖g‖ ≤ (1 + ν) * ‖g_k‖ := by
    calc
      ‖g‖ = ‖(g - g_k) + g_k‖ := by abel_nf
      _ ≤ ‖g - g_k‖ + ‖g_k‖ := norm_add_le _ _
      _ ≤ ν * ‖g_k‖ + ‖g_k‖ := add_le_add_left hnorm _
      _ = (1 + ν) * ‖g_k‖ := by ring
  have hg_sq : ‖g‖ ^ 2 ≤ 2 * (1 + ν ^ 2) * ‖g_k‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
    nlinarith [sq_nonneg (1 - ν), sq_nonneg ‖g_k‖]
  have hnum_sq : (1 - ν) ^ 2 * ‖g_k‖ ^ 4 ≤ gradInner g_k g ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hν1.le) (sq_nonneg _)) hinner_ge 2
    linarith [show ((1 - ν) * ‖g_k‖ ^ 2) ^ 2 = (1 - ν) ^ 2 * ‖g_k‖ ^ 4 by ring]
  have hden1 : 0 < 2 * (1 + ν ^ 2) := by positivity [hν0]
  have hden2 : 0 < ‖g_k‖ ^ 2 := sq_pos_of_pos hgk_pos
  have h1 : ‖g‖ ^ 2 / (2 * (1 + ν ^ 2)) ≤ ‖g_k‖ ^ 2 :=
    (div_le_iff₀ hden1).mpr (by linarith [mul_comm (2 * (1 + ν ^ 2)) (‖g_k‖ ^ 2)])
  have h2 : (1 - ν) ^ 2 * ‖g_k‖ ^ 2 ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2 :=
    (le_div_iff₀ hden2).mpr (by linarith [show (1 - ν) ^ 2 * ‖g_k‖ ^ 2 * ‖g_k‖ ^ 2 =
      (1 - ν) ^ 2 * ‖g_k‖ ^ 4 by ring])
  calc
    ((1 - ν) ^ 2 / (2 * (1 + ν ^ 2))) * ‖g‖ ^ 2
      = (1 - ν) ^ 2 * (‖g‖ ^ 2 / (2 * (1 + ν ^ 2))) := by ring
    _ ≤ (1 - ν) ^ 2 * ‖g_k‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2 := h2

/-- Gradient alignment from the acute-angle residual bound `acuteAngleResidualSq g_k g ≤ ν ^ 2`
for nonzero `g_k` and `g`: `(1 - ν ^ 2) * ‖g‖ ^ 2 ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2`. -/
theorem grad_alignment_of_acuteAngle_bound {g_k g : EuclideanSpace ℝ ι} {ν : ℝ}
    (hg_k : g_k ≠ 0) (hg : g ≠ 0) (hangle : acuteAngleResidualSq g_k g ≤ ν ^ 2) :
    (1 - ν ^ 2) * ‖g‖ ^ 2 ≤ gradInner g_k g ^ 2 / ‖g_k‖ ^ 2 := by
  have hgk_pos : 0 < ‖g_k‖ := norm_pos_iff.mpr hg_k
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let u : EuclideanSpace ℝ ι := (1 / ‖g_k‖) • g_k
  let v : EuclideanSpace ℝ ι := (⟪g_k, g⟫_ℝ / (‖g_k‖ * ‖g‖ ^ 2)) • g
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hgk_pos.ne']
  have hv_sq : ‖v‖ ^ 2 = gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2) := by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, gradInner_def]
    field_simp [hgk_pos.ne', hg_pos.ne']
  have huv : ⟪u, v⟫_ℝ = gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2) := by
    dsimp only [u, v]; rw [inner_smul_left, inner_smul_right, gradInner_def]
    simp only [RCLike.conj_to_real]; field_simp [hgk_pos.ne', hg_pos.ne']
  have hres : acuteAngleResidualSq g_k g = 1 - gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2) := by
    rw [acuteAngleResidualSq_def]
    change ‖u - v‖ ^ 2 = 1 - gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2)
    rw [norm_sub_sq_real, hu_sq, hv_sq, huv]; ring
  rw [hres] at hangle
  have hmul := mul_le_mul_of_nonneg_right (show 1 - ν ^ 2 ≤
    gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2) by linarith) (sq_nonneg ‖g‖)
  have hrew : gradInner g_k g ^ 2 / (‖g_k‖ ^ 2 * ‖g‖ ^ 2) * ‖g‖ ^ 2 =
      gradInner g_k g ^ 2 / ‖g_k‖ ^ 2 := by
    field_simp [hgk_pos.ne', hg_pos.ne']
  linarith

section Contractions

variable [DecidableEq ι]

/-- Deterministic one-step optimality-gap contraction under norm-test gradient accuracy and
penalized Hessian curvature accuracy:
`F(x_{k+1}) - F(x^*) ≤
  (1 - (m (1 - ν)^2 (1 - ε)) / (2 (1 + ν^2) M (1 + γ / √m))) (F(x_k) - F(x^*))`. -/
theorem one_step_opt_gap_contract_theorem1_det {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε : ℝ}
    (hf : Optimization.IsSelfConcordant F 1) (hreg : HasHessianRegularity F m M)
    {xstar x_k g_k : EuclideanSpace ℝ ι} {H_k : Matrix ι ι ℝ}
    (hxstar : IsMinOn F Set.univ xstar)
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ0 : 0 < γ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hε1 : ε < 1)
    (hg_k : g_k ≠ 0) (hnorm : ‖gradient F x_k - g_k‖ ≤ ν * ‖g_k‖)
    (hH_upper : g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) ≤ M * ‖g_k‖ ^ 2)
    (hcurv : localGradNorm F x_k g_k ≤ penalizedCurvature (subLocalGradNorm H_k g_k) ε) :
    F (adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε) - F xstar ≤
      (1 - (m * (1 - ν) ^ 2 * (1 - ε)) /
        (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m))) * (F x_k - F xstar) := by
  obtain ⟨hρ, halign⟩ := grad_alignment_of_norm_bound hν0 hν1 hg_k hnorm
  have hdec := one_step_decrease_of_curvature_bound hf hreg hgrad_bdd hγ0 hε1 hρ hg_k
    hH_upper hcurv
  have hpl := grad_norm_sq_ge_of_hessianRegularity
    (hf.contDiff.of_le (by norm_num)) hreg hxstar x_k
  have hm_pos : 0 < m := hreg.1
  have hM_pos : 0 < M := hreg.1.trans_le hreg.2.1
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hc1_nonneg : 0 ≤ (1 - ε) / (2 * M * (1 + γ / Real.sqrt m)) := by positivity
  have hc2_nonneg : 0 ≤ (1 - ν) ^ 2 / (2 * (1 + ν ^ 2)) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left halign hc1_nonneg
  have hstep2 := mul_le_mul_of_nonneg_left hpl (mul_nonneg hc1_nonneg hc2_nonneg)
  have hident :
      ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) * (((1 - ν) ^ 2 / (2 * (1 + ν ^ 2))) *
        (2 * m * (F x_k - F xstar))) =
        ((m * (1 - ν) ^ 2 * (1 - ε)) /
          (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m))) * (F x_k - F xstar) := by
    have hden1 : (1 + γ / Real.sqrt m) ≠ 0 := by positivity
    have hden2 : (1 + ν ^ 2) ≠ 0 := by positivity
    field_simp [hM_pos.ne', hden1, hden2]
  linarith

/-- Deterministic one-step optimality-gap contraction under the acute-angle gradient condition
and penalized Hessian curvature accuracy:
`F(x_{k+1}) - F(x^*) ≤ (1 - (m (1 - ν^2) (1 - ε)) / (M (1 + γ / √m))) (F(x_k) - F(x^*))`. -/
theorem one_step_opt_gap_contract_theorem2_det {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε : ℝ}
    (hf : Optimization.IsSelfConcordant F 1) (hreg : HasHessianRegularity F m M)
    {xstar x_k g_k : EuclideanSpace ℝ ι} {H_k : Matrix ι ι ℝ}
    (hxstar : IsMinOn F Set.univ xstar)
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ0 : 0 < γ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hε1 : ε < 1)
    (hρ : 0 ≤ gradInner g_k (gradient F x_k)) (hg_k : g_k ≠ 0)
    (hangle : acuteAngleResidualSq g_k (gradient F x_k) ≤ ν ^ 2)
    (hH_upper : g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) ≤ M * ‖g_k‖ ^ 2)
    (hcurv : localGradNorm F x_k g_k ≤ penalizedCurvature (subLocalGradNorm H_k g_k) ε) :
    F (adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε) - F xstar ≤
      (1 - (m * (1 - ν ^ 2) * (1 - ε)) /
        (M * (1 + γ / Real.sqrt m))) * (F x_k - F xstar) := by
  have hm_pos : 0 < m := hreg.1
  by_cases hg0 : gradient F x_k = 0
  · have hρ0 : gradInner g_k (gradient F x_k) = 0 := by rw [gradInner_def, hg0, inner_zero_right]
    have hstep0 : adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε = x_k := by
      simp [adaptiveSGDStep_def, hρ0, adaptiveStepSize_def]
    have hpl := grad_norm_sq_ge_of_hessianRegularity
      (hf.contDiff.of_le (by norm_num)) hreg hxstar x_k
    rw [hg0, norm_zero] at hpl
    have hgap0 : F x_k - F xstar = 0 :=
      le_antisymm (by nlinarith) (sub_nonneg.mpr (hxstar (Set.mem_univ x_k)))
    rw [hstep0, hgap0, mul_zero]
  · have halign := grad_alignment_of_acuteAngle_bound hg_k hg0 hangle
    have hdec := one_step_decrease_of_curvature_bound hf hreg hgrad_bdd hγ0 hε1 hρ hg_k
      hH_upper hcurv
    have hpl := grad_norm_sq_ge_of_hessianRegularity
      (hf.contDiff.of_le (by norm_num)) hreg hxstar x_k
    have hM_pos : 0 < M := hreg.1.trans_le hreg.2.1
    have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
    have hc1_nonneg : 0 ≤ (1 - ε) / (2 * M * (1 + γ / Real.sqrt m)) := by positivity
    have h1ν_nonneg : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν0, hν1]
    have hstep1 := mul_le_mul_of_nonneg_left halign hc1_nonneg
    have hstep2 := mul_le_mul_of_nonneg_left hpl (mul_nonneg hc1_nonneg h1ν_nonneg)
    have hident :
        ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) * ((1 - ν ^ 2) * (2 * m * (F x_k - F xstar))) =
          ((m * (1 - ν ^ 2) * (1 - ε)) / (M * (1 + γ / Real.sqrt m))) * (F x_k - F xstar) := by
      have hden : (1 + γ / Real.sqrt m) ≠ 0 := by positivity
      field_simp [hM_pos.ne', hden]
    linarith

end Contractions

end AlignmentAndContraction

end Papers.arxiv_1912_13357
