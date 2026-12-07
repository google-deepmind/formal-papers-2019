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

public import Papers.arxiv_1911_06379.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Gaussian VAE Closed-Form Coordinate Minimizers, Convexity, and Differentiability (Lemmas 1–2)

Formalization of the closed-form partial minimizers $x_{\min}(z)$ (Equation (8)) and
$z_{\min}(x) = \mu_\phi(x)$ (Equation (14)), partial Fréchet derivative formulas for $J_1$, and
Lemmas 1 and 2 from Section 2.1 and Appendix A of
Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

## Main declarations

* `Papers.arxiv_1911_06379.xStepCLM`, `Papers.arxiv_1911_06379.xStepOperator`,
  `xStepRhs`, `xMin`: Equation (8) operator $A^T A + \sigma^2 \Sigma_\theta^{-1}(z)$ and closed-form
  minimizer $x_{\min}(z)$.
* `Papers.arxiv_1911_06379.jpmapEnergy1_sub_jpmapEnergy1_xMin`,
  `Papers.arxiv_1911_06379.strictConvexOn_jpmapEnergy1_fst`,
  `Papers.arxiv_1911_06379.continuous_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.continuous_xMin`,
  `Papers.arxiv_1911_06379.contDiff_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.hasFDerivAt_jpmapEnergy1_fst`,
  `Papers.arxiv_1911_06379.fderiv_jpmapEnergy1_fst`,
  `Papers.arxiv_1911_06379.fderiv_jpmapEnergy1_fst_eq_zero_iff`: Lemma 1
  and first-order stationarity characterization in $x$.
* `Papers.arxiv_1911_06379.zMin`,
  `Papers.arxiv_1911_06379.jpmapEnergy2_sub_jpmapEnergy2_zMin`,
  `Papers.arxiv_1911_06379.strictConvexOn_jpmapEnergy2_snd`,
  `Papers.arxiv_1911_06379.continuous_jpmapEnergy2`,
  `Papers.arxiv_1911_06379.continuous_zMin`: Equation (14) and Lemma 2.

## Source correspondence

* Section 2.1, Eq. (8) (`eq:xmin`, `body.tex:97–100`) ↔
  `Papers.arxiv_1911_06379.xStepCLM`, `Papers.arxiv_1911_06379.xStepOperator`,
  `Papers.arxiv_1911_06379.xStepRhs`, `Papers.arxiv_1911_06379.xMin`,
  `Papers.arxiv_1911_06379.jpmapEnergy1_sub_jpmapEnergy1_xMin`,
  `Papers.arxiv_1911_06379.isMinOn_univ_jpmapEnergy1_fst_iff`.
* Appendix A, Lemma 1 (`x-convexity`, `newdemo.tex:60–72`) ↔
  `Papers.arxiv_1911_06379.continuous_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.strictConvexOn_jpmapEnergy1_fst`,
  `Papers.arxiv_1911_06379.convexOn_jpmapEnergy1_fst`,
  `Papers.arxiv_1911_06379.setOf_isMinOn_jpmapEnergy1_fst_eq_singleton`,
  `Papers.arxiv_1911_06379.continuous_xMin`,
  `Papers.arxiv_1911_06379.contDiff_jpmapEnergy1`,
  `Papers.arxiv_1911_06379.fderiv_jpmapEnergy1_fst_eq_zero_iff`.
* Section 2.1, Eq. (14) (`eq:zmin`, `body.tex:131–135`) and Appendix A, Lemma 2
  (`z-convexity`, `newdemo.tex:74–82`) ↔
  `Papers.arxiv_1911_06379.zMin`,
  `Papers.arxiv_1911_06379.jpmapEnergy2_sub_jpmapEnergy2_zMin`,
  `Papers.arxiv_1911_06379.isMinOn_univ_jpmapEnergy2_snd_iff`,
  `Papers.arxiv_1911_06379.strictConvexOn_jpmapEnergy2_snd`,
  `Papers.arxiv_1911_06379.convexOn_jpmapEnergy2_snd`,
  `Papers.arxiv_1911_06379.setOf_isMinOn_jpmapEnergy2_snd_eq_singleton`,
  `Papers.arxiv_1911_06379.continuous_jpmapEnergy2`,
  `Papers.arxiv_1911_06379.continuous_zMin`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1911_06379

private theorem norm_combo_sq_add_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 + a * b * ‖u - v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have ha : a = 1 - b := by linarith
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    RCLike.conj_to_real, ha]
  ring

private theorem norm_affine_combo_sq_add_mul_norm_sub_sq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (y₀ : F) (x₁ x₂ : E) {a b : ℝ} (hab : a + b = 1) :
    ‖L (a • x₁ + b • x₂) - y₀‖ ^ 2 + a * b * ‖L (x₁ - x₂)‖ ^ 2 =
      a * ‖L x₁ - y₀‖ ^ 2 + b * ‖L x₂ - y₀‖ ^ 2 := by
  have h1 : L (a • x₁ + b • x₂) - y₀ = a • (L x₁ - y₀) + b • (L x₂ - y₀) := by
    calc
      L (a • x₁ + b • x₂) - y₀ = a • L x₁ + b • L x₂ - (a + b) • y₀ := by
        rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (L x₁ - y₀) + b • (L x₂ - y₀) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  have h2 : (L x₁ - y₀) - (L x₂ - y₀) = L (x₁ - x₂) := by
    rw [sub_sub_sub_cancel_right, map_sub]
  rw [h1, ← h2]
  exact norm_combo_sq_add_mul_norm_sub_sq (L x₁ - y₀) (L x₂ - y₀) hab

/-! ### Closed-Form $x$-Minimizer (Equation (8)) and Lemma 1 -/

section XMinimization

variable {n m k : ℕ} (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)

/-- Continuous linear operator $A^T A + \sigma^2 \Sigma_\theta^{-1}(z)$ on $\mathbb{R}^n$
appearing in the closed-form $x$-step minimizer (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
@[expose] noncomputable def xStepCLM (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  M.A.adjoint.comp M.A +
    (M.σ ^ 2) • (dec.covInv z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

theorem xStepCLM_def (z : EuclideanSpace ℝ (Fin k)) :
    xStepCLM M dec z = M.A.adjoint.comp M.A +
      (M.σ ^ 2) • (dec.covInv z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  rfl

@[simp]
theorem xStepCLM_apply (z : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    xStepCLM M dec z x = M.A.adjoint (M.A x) + (M.σ ^ 2) • dec.covInv z x := rfl

/-- Exact quadratic-form identity
$\langle u, (A^T A + \sigma^2 \Sigma_\theta^{-1}(z)) u \rangle =
\|A u\|^2 + \sigma^2 \|\Sigma_\theta^{-1/2}(z) u\|^2$. -/
theorem inner_xStepCLM_self (z : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, xStepCLM M dec z u⟫ = ‖M.A u‖ ^ 2 + M.σ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 := by
  rw [xStepCLM_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, real_inner_self_eq_norm_sq, dec.inner_covInv_self]

/-- Pointwise strict positive-definiteness of $A^T A + \sigma^2 \Sigma_\theta^{-1}(z)$. -/
theorem exists_pos_forall_le_inner_xStepCLM (z : EuclideanSpace ℝ (Fin k)) :
    ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, xStepCLM M dec z u⟫ := by
  obtain ⟨c, hc, hle⟩ := dec.exists_pos_forall_le_inner_covInv z
  refine ⟨M.σ ^ 2 * c, mul_pos M.sq_σ_pos hc, fun u ↦ ?_⟩
  rw [inner_xStepCLM_self, ← dec.inner_covInv_self]
  have h1 : M.σ ^ 2 * (c * ‖u‖ ^ 2) ≤ M.σ ^ 2 * ⟪u, dec.covInv z u⟫ :=
    mul_le_mul_of_nonneg_left (hle u) M.sq_σ_pos.le
  linarith [sq_nonneg ‖M.A u‖]

/-- The operator $A^T A + \sigma^2 \Sigma_\theta^{-1}(z)$ as a continuous linear equivalence on
$\mathbb{R}^n$ (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
@[expose] noncomputable def xStepOperator (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hinj : Function.Injective (xStepCLM M dec z).toLinearMap :=
    injective_of_pos_le_inner (xStepCLM M dec z) (exists_pos_forall_le_inner_xStepCLM M dec z)
  (LinearEquiv.ofBijective (xStepCLM M dec z).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp]
theorem xStepOperator_apply (z : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin n)) :
    xStepOperator M dec z x = xStepCLM M dec z x := rfl

/-- Right-hand side vector $A^T y + \sigma^2 \Sigma_\theta^{-1}(z) \mu_\theta(z)$ in the closed-form
$x$-step minimization formula (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
@[expose] noncomputable def xStepRhs (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  M.A.adjoint M.y + (M.σ ^ 2) • dec.covInv z (dec.μ z)

theorem xStepRhs_def (z : EuclideanSpace ℝ (Fin k)) :
    xStepRhs M dec z = M.A.adjoint M.y + (M.σ ^ 2) • dec.covInv z (dec.μ z) := rfl

/-- Closed-form global minimizer of $x \mapsto J_1(x, z)$:
$x_{\min}(z) = (A^T A + \sigma^2 \Sigma_\theta^{-1}(z))^{-1}(A^T y +
\sigma^2 \Sigma_\theta^{-1}(z)\mu_\theta(z))$ (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
noncomputable def xMin (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin n) :=
  (xStepOperator M dec z).symm (xStepRhs M dec z)

theorem xMin_def (z : EuclideanSpace ℝ (Fin k)) :
    xMin M dec z = (xStepOperator M dec z).symm (xStepRhs M dec z) := by
  unfold xMin; rfl

/-- The partial minimizer `xMin M dec z` satisfies the normal equation
$(A^T A + \sigma^2 \Sigma_\theta^{-1}(z)) x_{\min}(z) =
A^T y + \sigma^2 \Sigma_\theta^{-1}(z)\mu_\theta(z)$. -/
theorem xStepCLM_xMin (z : EuclideanSpace ℝ (Fin k)) :
    xStepCLM M dec z (xMin M dec z) = xStepRhs M dec z := by
  rw [xMin_def]
  exact (xStepOperator M dec z).apply_symm_apply (xStepRhs M dec z)

/-- Equivalent operator-equivalence form of the normal equation for `xMin M dec z`. -/
theorem xStepOperator_xMin (z : EuclideanSpace ℝ (Fin k)) :
    xStepOperator M dec z (xMin M dec z) = xStepRhs M dec z := by
  rw [xMin_def]
  exact (xStepOperator M dec z).apply_symm_apply (xStepRhs M dec z)

/-- Exact completion-of-squares identity for $J_1(\cdot, z)$ around $x_{\min}(z)$:
$J_1(x, z) - J_1(x_{\min}(z), z) = \frac{1}{2\sigma^2}\|A(x - x_{\min}(z))\|^2 +
\frac{1}{2}\|\Sigma_\theta^{-1/2}(z)(x - x_{\min}(z))\|^2$
(Equation (8), `eq:xmin`, `body.tex:97–100`). -/
theorem jpmapEnergy1_sub_jpmapEnergy1_xMin (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec x z - jpmapEnergy1 M dec (xMin M dec z) z =
      (1 / (2 * M.σ ^ 2)) * ‖M.A (x - xMin M dec z)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - xMin M dec z)‖ ^ 2 := by
  set x₀ := xMin M dec z
  set u := x - x₀
  have hx : x = x₀ + u := (add_sub_cancel x₀ x).symm
  have hAx : M.A x - M.y = (M.A x₀ - M.y) + M.A u := by rw [hx, map_add]; abel
  have hCx : dec.covInvHalf z (x - dec.μ z) =
      dec.covInvHalf z (x₀ - dec.μ z) + dec.covInvHalf z u := by
    have hsub : x - dec.μ z = (x₀ - dec.μ z) + u := by rw [hx]; abel
    rw [hsub, map_add]
  have hnormA : ‖M.A x - M.y‖ ^ 2 =
      ‖M.A x₀ - M.y‖ ^ 2 + 2 * ⟪M.A x₀ - M.y, M.A u⟫ + ‖M.A u‖ ^ 2 := by
    rw [hAx, norm_add_sq_real]
  have hnormC : ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2 =
      ‖dec.covInvHalf z (x₀ - dec.μ z)‖ ^ 2 +
        2 * ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫ +
        ‖dec.covInvHalf z u‖ ^ 2 := by
    rw [hCx, norm_add_sq_real]
  have hstat : ⟪M.A x₀ - M.y, M.A u⟫ +
      M.σ ^ 2 * ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫ = 0 := by
    have h1 : ⟪M.A x₀ - M.y, M.A u⟫ = ⟪M.A.adjoint (M.A x₀) - M.A.adjoint M.y, u⟫ := by
      rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]
    have h2 : ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫ =
        ⟪dec.covInv z x₀ - dec.covInv z (dec.μ z), u⟫ := by
      rw [← dec.isSymm_covInvHalf, ← dec.covInv_apply, map_sub]
    have h3 : M.A.adjoint (M.A x₀) + (M.σ ^ 2) • dec.covInv z x₀ =
        M.A.adjoint M.y + (M.σ ^ 2) • dec.covInv z (dec.μ z) :=
      xStepCLM_xMin M dec z
    have h4 : (M.A.adjoint (M.A x₀) - M.A.adjoint M.y) +
        (M.σ ^ 2) • (dec.covInv z x₀ - dec.covInv z (dec.μ z)) = 0 := by
      rw [smul_sub]
      calc
        (M.A.adjoint (M.A x₀) - M.A.adjoint M.y) +
            ((M.σ ^ 2) • dec.covInv z x₀ - (M.σ ^ 2) • dec.covInv z (dec.μ z))
          = (M.A.adjoint (M.A x₀) + (M.σ ^ 2) • dec.covInv z x₀) -
              (M.A.adjoint M.y + (M.σ ^ 2) • dec.covInv z (dec.μ z)) := by abel
        _ = 0 := sub_eq_zero.mpr h3
    have h5 : ⟪(M.A.adjoint (M.A x₀) - M.A.adjoint M.y) +
        (M.σ ^ 2) • (dec.covInv z x₀ - dec.covInv z (dec.μ z)), u⟫ = 0 := by
      rw [h4, inner_zero_left]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, ← h1, ← h2] at h5
    exact h5
  have hstat' : (1 / M.σ ^ 2) * ⟪M.A x₀ - M.y, M.A u⟫ +
      ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫ = 0 := by
    calc
      (1 / M.σ ^ 2) * ⟪M.A x₀ - M.y, M.A u⟫ +
          ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫
        = (1 / M.σ ^ 2) * (⟪M.A x₀ - M.y, M.A u⟫ +
            M.σ ^ 2 * ⟪dec.covInvHalf z (x₀ - dec.μ z), dec.covInvHalf z u⟫) := by
          rw [mul_add, ← mul_assoc, one_div_mul_cancel M.sq_σ_pos.ne', one_mul]
      _ = 0 := by rw [hstat, mul_zero]
  simp only [jpmapEnergy1_def, LinearDegradationModel.dataFidelity_def,
    GaussianDecoder.coupling_def, hnormA, hnormC]
  linear_combination hstat'

/-- Global optimality $J_1(x_{\min}(z), z) \le J_1(x, z)$ for all $x \in \mathbb{R}^n$ and
$z \in \mathbb{R}^k$ (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
theorem jpmapEnergy1_xMin_le (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec (xMin M dec z) z ≤ jpmapEnergy1 M dec x z := by
  have hdiff := jpmapEnergy1_sub_jpmapEnergy1_xMin M dec x z
  have hσ := M.two_mul_sq_σ_pos
  have hnn : 0 ≤ (1 / (2 * M.σ ^ 2)) * ‖M.A (x - xMin M dec z)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - xMin M dec z)‖ ^ 2 := by positivity
  linarith

/-- Strict global optimality $J_1(x_{\min}(z), z) < J_1(x, z)$ whenever $x \ne x_{\min}(z)$. -/
theorem jpmapEnergy1_xMin_lt_of_ne {x : EuclideanSpace ℝ (Fin n)} (z : EuclideanSpace ℝ (Fin k))
    (hx : x ≠ xMin M dec z) :
    jpmapEnergy1 M dec (xMin M dec z) z < jpmapEnergy1 M dec x z := by
  have hdiff := jpmapEnergy1_sub_jpmapEnergy1_xMin M dec x z
  have hσ := M.two_mul_sq_σ_pos
  have hne : dec.covInvHalf z (x - xMin M dec z) ≠ 0 := by
    intro h0; apply hx
    exact sub_eq_zero.mp ((dec.covInvHalf z).injective (h0.trans (map_zero _).symm))
  have hpos : 0 < (1 / 2 : ℝ) * ‖dec.covInvHalf z (x - xMin M dec z)‖ ^ 2 :=
    mul_pos one_half_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
  have hnn : 0 ≤ (1 / (2 * M.σ ^ 2)) * ‖M.A (x - xMin M dec z)‖ ^ 2 := by positivity
  linarith

/-- A point $x \in \mathbb{R}^n$ minimizes $x' \mapsto J_1(x', z)$ over $\mathbb{R}^n$ if and only
if $x = x_{\min}(z)$ (Equation (8), `eq:xmin`, `body.tex:97–100`). -/
theorem isMinOn_univ_jpmapEnergy1_fst_iff (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (fun x' ↦ jpmapEnergy1 M dec x' z) Set.univ x ↔ x = xMin M dec z := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, true_implies]
  constructor
  · intro h; by_contra hne
    exact (jpmapEnergy1_xMin_lt_of_ne M dec z hne).not_ge (h (xMin M dec z))
  · rintro rfl x'; exact jpmapEnergy1_xMin_le M dec x' z

/-- The set of global minimizers of $x' \mapsto J_1(x', z)$ is the singleton $\{x_{\min}(z)\}$,
so $\mathrm{argmin}_x J_1(x, z)$ is single-valued (Lemma 1, `x-convexity`, `newdemo.tex:60–66`). -/
theorem setOf_isMinOn_jpmapEnergy1_fst_eq_singleton (z : EuclideanSpace ℝ (Fin k)) :
    {x | IsMinOn (fun x' ↦ jpmapEnergy1 M dec x' z) Set.univ x} = {xMin M dec z} := by
  ext x; simp [isMinOn_univ_jpmapEnergy1_fst_iff]

/-- For every fixed $z \in \mathbb{R}^k$, the partial objective $x \mapsto J_1(x, z)$ is strictly
convex on $\mathbb{R}^n$ (Lemma 1, `x-convexity`, `newdemo.tex:60–66`). -/
theorem strictConvexOn_jpmapEnergy1_fst (z : EuclideanSpace ℝ (Fin k)) :
    StrictConvexOn ℝ Set.univ (fun x ↦ jpmapEnergy1 M dec x z) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [jpmapEnergy1_def, LinearDegradationModel.dataFidelity_def,
    GaussianDecoder.coupling_def, smul_eq_mul]
  have hidA := norm_affine_combo_sq_add_mul_norm_sub_sq M.A M.y x₁ x₂ hab
  have hidC := norm_affine_combo_sq_add_mul_norm_sub_sq
    (dec.covInvHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    ((dec.covInvHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (dec.μ z))
    x₁ x₂ hab
  simp only [← map_sub, ContinuousLinearEquiv.coe_coe] at hidC
  have hleA : ‖M.A (a • x₁ + b • x₂) - M.y‖ ^ 2 ≤
      a * ‖M.A x₁ - M.y‖ ^ 2 + b * ‖M.A x₂ - M.y‖ ^ 2 := by
    have : 0 ≤ a * b * ‖M.A (x₁ - x₂)‖ ^ 2 := by positivity
    linarith
  have hneC : dec.covInvHalf z (x₁ - x₂) ≠ 0 := by
    intro h0; apply hne
    exact sub_eq_zero.mp ((dec.covInvHalf z).injective (h0.trans (map_zero _).symm))
  have hltC : ‖dec.covInvHalf z (a • x₁ + b • x₂ - dec.μ z)‖ ^ 2 <
      a * ‖dec.covInvHalf z (x₁ - dec.μ z)‖ ^ 2 + b * ‖dec.covInvHalf z (x₂ - dec.μ z)‖ ^ 2 := by
    have : 0 < a * b * ‖dec.covInvHalf z (x₁ - x₂)‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr hneC))
    linarith
  have hσ : 0 < 1 / (2 * M.σ ^ 2) := one_div_pos.mpr M.two_mul_sq_σ_pos
  have hA_term := mul_le_mul_of_nonneg_left hleA hσ.le
  have hC_term := mul_lt_mul_of_pos_left hltC one_half_pos
  set c₀ := (n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z)
  have hconst : (1 / 2 : ℝ) * c₀ + (1 / 2 : ℝ) * ‖z‖ ^ 2 =
      (a + b) * ((1 / 2 : ℝ) * c₀ + (1 / 2 : ℝ) * ‖z‖ ^ 2) := by rw [hab, one_mul]
  linarith

/-- For every fixed $z \in \mathbb{R}^k$, the partial objective $x \mapsto J_1(x, z)$ is convex on
$\mathbb{R}^n$ (Lemma 1, `x-convexity`, `newdemo.tex:60–66`). -/
theorem convexOn_jpmapEnergy1_fst (z : EuclideanSpace ℝ (Fin k)) :
    ConvexOn ℝ Set.univ (fun x ↦ jpmapEnergy1 M dec x z) :=
  (strictConvexOn_jpmapEnergy1_fst M dec z).convexOn

/-- The joint objective $(x, z) \mapsto J_1(x, z)$ is continuous on
$\mathbb{R}^n \times \mathbb{R}^k$ (Lemma 1, `x-convexity`, `newdemo.tex:60–66`). -/
theorem continuous_jpmapEnergy1 :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M dec p.1 p.2) := by
  simp only [jpmapEnergy1_def, GaussianDecoder.coupling_def]
  have hdata : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      M.dataFidelity p.1) := M.continuous_dataFidelity.comp continuous_fst
  have hlog : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      Real.log (dec.covDet p.2)) :=
    (dec.continuous_covDet.comp continuous_snd).log fun p ↦ dec.covDet_ne_zero p.2
  have hvec : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      dec.covInvHalf p.2 (p.1 - dec.μ p.2)) :=
    (dec.continuous_covInvHalf.comp continuous_snd).clm_apply
      (continuous_fst.sub (dec.continuous_μ.comp continuous_snd))
  exact ((hdata.add (continuous_const.mul ((continuous_const.add hlog).add
    (hvec.norm.pow 2)))).add (continuous_const.mul (continuous_snd.norm.pow 2)))

/-- Continuity of the right-hand side map $z \mapsto A^T y +
\sigma^2 \Sigma_\theta^{-1}(z)\mu_\theta(z)$. -/
theorem continuous_xStepRhs :
    Continuous (xStepRhs M dec) := by
  rw [show xStepRhs M dec = fun z ↦
    M.A.adjoint M.y + (M.σ ^ 2) • dec.covInv z (dec.μ z) from funext (xStepRhs_def M dec)]
  have h1 : Continuous (fun z ↦ dec.covInvHalf z (dec.μ z)) :=
    dec.continuous_covInvHalf.clm_apply dec.continuous_μ
  have h2 : Continuous (fun z ↦ dec.covInv z (dec.μ z)) :=
    dec.continuous_covInvHalf.clm_apply h1
  exact continuous_const.add (h2.const_smul (M.σ ^ 2))

/-- Continuity of the operator application $z \mapsto (A^T A + \sigma^2 \Sigma_\theta^{-1}(z)) u$
for any fixed vector $u \in \mathbb{R}^n$. -/
theorem continuous_xStepCLM_apply (u : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun z ↦ xStepCLM M dec z u) := by
  simp only [xStepCLM_apply]
  have h1 : Continuous (fun z ↦ dec.covInvHalf z u) :=
    dec.continuous_covInvHalf.clm_apply continuous_const
  have h2 : Continuous (fun z ↦ dec.covInv z u) :=
    dec.continuous_covInvHalf.clm_apply h1
  exact continuous_const.add (h2.const_smul (M.σ ^ 2))

/-- The closed-form partial minimizer mapping $z \mapsto x_{\min}(z)$ is continuous on
$\mathbb{R}^k$ (Lemma 1 proof, `x-convexity`, `newdemo.tex:70`). -/
theorem continuous_xMin :
    Continuous (xMin M dec) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ z, ‖xMin M dec z - xMin M dec z₀‖ ≤
      (‖(dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 /
        M.σ ^ 2) * ‖xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀)‖ := by
    intro z
    set u := xMin M dec z - xMin M dec z₀
    set C := ‖(dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
    have hu_le : ‖u‖ ≤ C * ‖dec.covInvHalf z u‖ :=
      dec.norm_le_norm_covHalf_mul_norm_covInvHalf z u
    have hsq : ‖u‖ ^ 2 ≤ C ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 := by
      calc
        ‖u‖ ^ 2 ≤ (C * ‖dec.covInvHalf z u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
        _ = C ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 := mul_pow _ _ 2
    have hinner : M.σ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 ≤ ⟪u, xStepCLM M dec z u⟫ := by
      rw [inner_xStepCLM_self]; linarith [sq_nonneg ‖M.A u‖]
    have hcs : ⟪u, xStepCLM M dec z u⟫ ≤ ‖u‖ * ‖xStepCLM M dec z u‖ :=
      real_inner_le_norm u (xStepCLM M dec z u)
    have hTu : xStepCLM M dec z u = xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀) := by
      rw [map_sub, xStepCLM_xMin]
    have hmain : M.σ ^ 2 * ‖u‖ ^ 2 ≤
        ‖u‖ * (C ^ 2 * ‖xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀)‖) := by
      calc
        M.σ ^ 2 * ‖u‖ ^ 2 ≤ M.σ ^ 2 * (C ^ 2 * ‖dec.covInvHalf z u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq M.sq_σ_pos.le
        _ = C ^ 2 * (M.σ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2) := by ring
        _ ≤ C ^ 2 * ⟪u, xStepCLM M dec z u⟫ :=
          mul_le_mul_of_nonneg_left hinner (sq_nonneg C)
        _ ≤ C ^ 2 * (‖u‖ * ‖xStepCLM M dec z u‖) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
        _ = ‖u‖ * (C ^ 2 * ‖xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀)‖) := by
          rw [hTu]; ring
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0]; positivity
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have h1 : M.σ ^ 2 * ‖u‖ ≤
          C ^ 2 * ‖xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀)‖ := by
        apply le_of_mul_le_mul_left _ hu_pos; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ M.sq_σ_pos]; linarith
  have hcont_rhs : Continuous (fun z ↦
      (‖(dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 /
        M.σ ^ 2) * ‖xStepRhs M dec z - xStepCLM M dec z (xMin M dec z₀)‖) :=
    ((dec.continuous_covHalf.norm.pow 2).div_const (M.σ ^ 2)).mul
      ((continuous_xStepRhs M dec).sub (continuous_xStepCLM_apply M dec (xMin M dec z₀))).norm
  have hzero : (‖(dec.covHalf z₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2 /
      M.σ ^ 2) * ‖xStepRhs M dec z₀ - xStepCLM M dec z₀ (xMin M dec z₀)‖ = 0 := by
    rw [xStepCLM_xMin, sub_self, norm_zero, mul_zero]
  have hlim := hcont_rhs.tendsto z₀
  rw [hzero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- If the decoder mean $\mu_\theta$, covariance determinant $\det \Sigma_\theta$, and inverse
covariance square root $\Sigma_\theta^{-1/2}$ are continuously differentiable ($C^1$), then the
joint objective $J_1$ is continuously differentiable ($C^1$) on $\mathbb{R}^n \times \mathbb{R}^k$
(Lemma 1, `x-convexity`, `newdemo.tex:60–66`). -/
theorem contDiff_jpmapEnergy1
    (hμ : ContDiff ℝ 1 dec.μ)
    (hcovDet : ContDiff ℝ 1 dec.covDet)
    (hcovInvHalf : ContDiff ℝ 1 (fun z ↦
      (dec.covInvHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M dec p.1 p.2) := by
  simp only [jpmapEnergy1_def, GaussianDecoder.coupling_def]
  have hdata : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      M.dataFidelity p.1) := M.contDiff_dataFidelity.comp contDiff_fst
  have hlog : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      Real.log (dec.covDet p.2)) :=
    (hcovDet.comp contDiff_snd).log fun p ↦ dec.covDet_ne_zero p.2
  have hvec : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      (dec.covInvHalf p.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (p.1 - dec.μ p.2)) :=
    (hcovInvHalf.comp contDiff_snd).clm_apply
      (contDiff_fst.sub (hμ.comp contDiff_snd))
  exact (hdata.add (contDiff_const.mul ((contDiff_const.add hlog).add
    ((contDiff_norm_sq ℝ).comp hvec)))).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

/-- For any isotropic Gaussian decoder $\Sigma_\theta(z) = \gamma I_n$ with $C^1$ mean network
$\mu_\theta$, $J_1$ is continuously differentiable ($C^1$) on $\mathbb{R}^n \times \mathbb{R}^k$
(`body.tex` lines 183, 282–285). -/
theorem contDiff_jpmapEnergy1_isotropicGaussianDecoder
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ_cont : Continuous μ) (hμ_c1 : ContDiff ℝ 1 μ) (γ : ℝ) (hγ : 0 < γ) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy1 M (isotropicGaussianDecoder μ hμ_cont γ hγ) p.1 p.2) := by
  have hcovDet : ContDiff ℝ 1 (isotropicGaussianDecoder μ hμ_cont γ hγ).covDet := by
    have hfun : (isotropicGaussianDecoder μ hμ_cont γ hγ).covDet = fun _ ↦ γ ^ n :=
      funext (isotropicGaussianDecoder_covDet μ hμ_cont γ hγ)
    rw [hfun]
    exact contDiff_const
  have hcovInvHalf : ContDiff ℝ 1 (fun z ↦
      ((isotropicGaussianDecoder μ hμ_cont γ hγ).covInvHalf z :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) := by
    have hfun : (fun z ↦
        ((isotropicGaussianDecoder μ hμ_cont γ hγ).covInvHalf z :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
        fun _ ↦ ((isotropicGaussianDecoder μ hμ_cont γ hγ).covInvHalf 0 :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
      ext z u
      simp
    rw [hfun]
    exact contDiff_const
  have hμ : ContDiff ℝ 1 (isotropicGaussianDecoder μ hμ_cont γ hγ).μ := by
    rw [isotropicGaussianDecoder_μ]
    exact hμ_c1
  exact contDiff_jpmapEnergy1 M (isotropicGaussianDecoder μ hμ_cont γ hγ)
    hμ hcovDet hcovInvHalf

/-- Partial Fréchet derivative of $x' \mapsto J_1(x', z)$ at $x$:
$\frac{\partial J_1}{\partial x}(x, z) = \langle \sigma^{-2}((A^T A +
\sigma^2 \Sigma_\theta^{-1}(z))x - (A^T y + \sigma^2 \Sigma_\theta^{-1}(z)\mu_\theta(z))),
\cdot \rangle$. -/
theorem hasFDerivAt_jpmapEnergy1_fst (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    HasFDerivAt (fun x' ↦ jpmapEnergy1 M dec x' z)
      (innerSL ℝ ((1 / M.σ ^ 2) • (xStepCLM M dec z x - xStepRhs M dec z))) x := by
  have hA : HasFDerivAt (fun x' ↦ M.A x' - M.y) M.A x :=
    M.A.hasFDerivAt.sub_const M.y
  have hdata : HasFDerivAt M.dataFidelity
      ((1 / (2 * M.σ ^ 2)) • (2 • (innerSL ℝ (M.A x - M.y)).comp M.A)) x :=
    hA.norm_sq.const_smul (1 / (2 * M.σ ^ 2))
  set L := (dec.covInvHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hC1 : HasFDerivAt (fun x' ↦ L (x' - dec.μ z)) L x := by
    have hfun : (fun x' ↦ L (x' - dec.μ z)) = fun x' ↦ L x' - L (dec.μ z) :=
      funext fun x' ↦ map_sub L x' (dec.μ z)
    rw [hfun]
    exact L.hasFDerivAt.sub_const (L (dec.μ z))
  have hcoupling : HasFDerivAt (fun x' ↦ dec.coupling x' z)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (L (x - dec.μ z))).comp L)) x := by
    have hfun : (fun x' ↦ dec.coupling x' z) = fun x' ↦
        (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z) +
          ‖dec.covInvHalf z (x' - dec.μ z)‖ ^ 2) :=
      funext fun x' ↦ dec.coupling_def x' z
    rw [hfun]
    have h0 := (hasFDerivAt_const
      ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z)) x).add hC1.norm_sq
    rw [zero_add] at h0
    exact h0.const_smul (1 / 2 : ℝ)
  have htot := (hdata.add hcoupling).add (hasFDerivAt_const ((1 / 2 : ℝ) * ‖z‖ ^ 2) x)
  refine htot.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, add_apply,
    smul_apply, nsmul_eq_mul, smul_eq_mul, add_zero]
  have h1 : ⟪M.A x - M.y, M.A u⟫ = ⟪M.A.adjoint (M.A x) - M.A.adjoint M.y, u⟫ := by
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ⟪L (x - dec.μ z), L u⟫ = ⟪dec.covInv z x - dec.covInv z (dec.μ z), u⟫ := by
    change ⟪dec.covInvHalf z (x - dec.μ z), dec.covInvHalf z u⟫ = _
    rw [← dec.isSymm_covInvHalf, ← dec.covInv_apply, map_sub]
  simp only [xStepCLM_apply, xStepRhs_def, h1, h2, inner_smul_left, inner_sub_left,
    inner_add_left, RCLike.conj_to_real, Nat.cast_ofNat]
  have hσ : M.σ ^ 2 ≠ 0 := M.sq_σ_pos.ne'
  calc
    1 / (2 * M.σ ^ 2) * (2 * (⟪M.A.adjoint (M.A x), u⟫ - ⟪M.A.adjoint M.y, u⟫)) +
        1 / 2 * (2 * (⟪dec.covInv z x, u⟫ - ⟪dec.covInv z (dec.μ z), u⟫))
      = 1 / M.σ ^ 2 * (⟪M.A.adjoint (M.A x), u⟫ - ⟪M.A.adjoint M.y, u⟫) +
          (1 / M.σ ^ 2 * M.σ ^ 2) * (⟪dec.covInv z x, u⟫ - ⟪dec.covInv z (dec.μ z), u⟫) := by
        rw [one_div_mul_cancel hσ]; ring
    _ = 1 / M.σ ^ 2 * (⟪M.A.adjoint (M.A x), u⟫ + M.σ ^ 2 * ⟪dec.covInv z x, u⟫ -
          (⟪M.A.adjoint M.y, u⟫ + M.σ ^ 2 * ⟪dec.covInv z (dec.μ z), u⟫)) := by ring

/-- Explicit formula for the partial Fréchet derivative $\frac{\partial J_1}{\partial x}(x, z)$. -/
theorem fderiv_jpmapEnergy1_fst (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fun x' ↦ jpmapEnergy1 M dec x' z) x =
      innerSL ℝ ((1 / M.σ ^ 2) • (xStepCLM M dec z x - xStepRhs M dec z)) :=
  (hasFDerivAt_jpmapEnergy1_fst M dec x z).fderiv

/-- First-order stationarity characterization in $x$:
$\frac{\partial J_1}{\partial x}(x, z) = 0 \iff x = x_{\min}(z)$
(`newdemo.tex` lines 192–196 and 231–232). -/
theorem fderiv_jpmapEnergy1_fst_eq_zero_iff (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (fun x' ↦ jpmapEnergy1 M dec x' z) x = 0 ↔ x = xMin M dec z := by
  rw [fderiv_jpmapEnergy1_fst]
  constructor
  · intro h
    set v := (1 / M.σ ^ 2) • (xStepCLM M dec z x - xStepRhs M dec z)
    have hv : ⟪v, v⟫ = 0 := by
      have := ContinuousLinearMap.ext_iff.mp h v
      simpa using this
    have hv0 : v = 0 := inner_self_eq_zero.mp hv
    have hσ : (1 / M.σ ^ 2 : ℝ) ≠ 0 := one_div_ne_zero M.sq_σ_pos.ne'
    have hsub0 : xStepCLM M dec z x - xStepRhs M dec z = 0 :=
      (smul_eq_zero.mp hv0).resolve_left hσ
    have heq : xStepOperator M dec z x = xStepRhs M dec z := sub_eq_zero.mp hsub0
    rw [xMin_def, ← heq, ContinuousLinearEquiv.symm_apply_apply]
  · rintro rfl
    rw [xStepCLM_xMin, sub_self, smul_zero, map_zero]

end XMinimization

/-! ### Closed-Form $z$-Minimizer (Equation (14)) and Lemma 2 -/

section ZMinimization

variable {n m k : ℕ} (M : LinearDegradationModel n m) (enc : GaussianEncoder n k)

/-- Closed-form global minimizer of $z \mapsto J_2(x, z)$:
$z_{\min}(x) = \mu_\phi(x)$ (Equation (14), `eq:zmin`, `body.tex:131–135`). -/
noncomputable def zMin (enc : GaussianEncoder n k) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  enc.μ x

theorem zMin_def (enc : GaussianEncoder n k) (x : EuclideanSpace ℝ (Fin n)) :
    zMin enc x = enc.μ x := by
  unfold zMin
  exact Eq.refl (enc.μ x)

/-- Exact quadratic difference identity for $J_2(x, \cdot)$ around $z_{\min}(x) = \mu_\phi(x)$:
$J_2(x, z) - J_2(x, z_{\min}(x)) = \frac{1}{2}\|\Sigma_\phi^{-1/2}(x)(z - z_{\min}(x))\|^2$
(Equation (14), `eq:zmin`, `body.tex:131–135`). -/
theorem jpmapEnergy2_sub_jpmapEnergy2_zMin (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy2 M enc x z - jpmapEnergy2 M enc x (zMin enc x) =
      (1 / 2 : ℝ) * ‖enc.covInvHalf x (z - zMin enc x)‖ ^ 2 := by
  simp only [jpmapEnergy2_def, GaussianEncoder.coupling_def, zMin_def, sub_self, map_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- Global optimality $J_2(x, z_{\min}(x)) \le J_2(x, z)$ for all $x \in \mathbb{R}^n$ and
$z \in \mathbb{R}^k$ (Equation (14), `eq:zmin`, `body.tex:131–135`). -/
theorem jpmapEnergy2_zMin_le (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy2 M enc x (zMin enc x) ≤ jpmapEnergy2 M enc x z := by
  have hdiff := jpmapEnergy2_sub_jpmapEnergy2_zMin M enc x z
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖enc.covInvHalf x (z - zMin enc x)‖ ^ 2 := by positivity
  linarith

/-- Strict global optimality $J_2(x, z_{\min}(x)) < J_2(x, z)$ whenever $z \ne z_{\min}(x)$. -/
theorem jpmapEnergy2_zMin_lt_of_ne (x : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin k)}
    (hz : z ≠ zMin enc x) :
    jpmapEnergy2 M enc x (zMin enc x) < jpmapEnergy2 M enc x z := by
  have hdiff := jpmapEnergy2_sub_jpmapEnergy2_zMin M enc x z
  have hne : enc.covInvHalf x (z - zMin enc x) ≠ 0 := by
    intro h0; apply hz
    exact sub_eq_zero.mp ((enc.covInvHalf x).injective (h0.trans (map_zero _).symm))
  have hpos : 0 < (1 / 2 : ℝ) * ‖enc.covInvHalf x (z - zMin enc x)‖ ^ 2 :=
    mul_pos one_half_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
  linarith

/-- A point $z \in \mathbb{R}^k$ minimizes $z' \mapsto J_2(x, z')$ over $\mathbb{R}^k$ if and only
if $z = z_{\min}(x)$ (Equation (14), `eq:zmin`, `body.tex:131–135`). -/
theorem isMinOn_univ_jpmapEnergy2_snd_iff (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (fun z' ↦ jpmapEnergy2 M enc x z') Set.univ z ↔ z = zMin enc x := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, true_implies]
  constructor
  · intro h; by_contra hne
    exact (jpmapEnergy2_zMin_lt_of_ne M enc x hne).not_ge (h (zMin enc x))
  · rintro rfl z'; exact jpmapEnergy2_zMin_le M enc x z'

/-- The set of global minimizers of $z' \mapsto J_2(x, z')$ is the singleton $\{z_{\min}(x)\}$,
so $\mathrm{argmin}_z J_2(x, z)$ is single-valued (Lemma 2, `z-convexity`,
`newdemo.tex:74–77`). -/
theorem setOf_isMinOn_jpmapEnergy2_snd_eq_singleton (x : EuclideanSpace ℝ (Fin n)) :
    {z | IsMinOn (fun z' ↦ jpmapEnergy2 M enc x z') Set.univ z} = {zMin enc x} := by
  ext z; simp [isMinOn_univ_jpmapEnergy2_snd_iff]

/-- For every fixed $x \in \mathbb{R}^n$, the partial objective $z \mapsto J_2(x, z)$ is strictly
convex on $\mathbb{R}^k$ (Lemma 2, `z-convexity`, `newdemo.tex:74–77`). -/
theorem strictConvexOn_jpmapEnergy2_snd (x : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (fun z ↦ jpmapEnergy2 M enc x z) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [jpmapEnergy2_def, GaussianEncoder.coupling_def, smul_eq_mul]
  have hidC := norm_affine_combo_sq_add_mul_norm_sub_sq
    (enc.covInvHalf x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    ((enc.covInvHalf x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) (enc.μ x))
    z₁ z₂ hab
  simp only [← map_sub, ContinuousLinearEquiv.coe_coe] at hidC
  have hneC : enc.covInvHalf x (z₁ - z₂) ≠ 0 := by
    intro h0; apply hne
    exact sub_eq_zero.mp ((enc.covInvHalf x).injective (h0.trans (map_zero _).symm))
  have hltC : ‖enc.covInvHalf x (a • z₁ + b • z₂ - enc.μ x)‖ ^ 2 <
      a * ‖enc.covInvHalf x (z₁ - enc.μ x)‖ ^ 2 + b * ‖enc.covInvHalf x (z₂ - enc.μ x)‖ ^ 2 := by
    have : 0 < a * b * ‖enc.covInvHalf x (z₁ - z₂)‖ ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr hneC))
    linarith
  have hC_term := mul_lt_mul_of_pos_left hltC one_half_pos
  set c₀ := (k : ℝ) * Real.log (2 * Real.pi) + Real.log (enc.covDet x)
  have hconst : M.dataFidelity x + (1 / 2 : ℝ) * c₀ - enc.logPrior x =
      (a + b) * (M.dataFidelity x + (1 / 2 : ℝ) * c₀ - enc.logPrior x) := by rw [hab, one_mul]
  linarith

/-- For every fixed $x \in \mathbb{R}^n$, the partial objective $z \mapsto J_2(x, z)$ is convex on
$\mathbb{R}^k$ (Lemma 2, `z-convexity`, `newdemo.tex:74–77`). -/
theorem convexOn_jpmapEnergy2_snd (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun z ↦ jpmapEnergy2 M enc x z) :=
  (strictConvexOn_jpmapEnergy2_snd M enc x).convexOn

/-- The approximate joint objective $(x, z) \mapsto J_2(x, z)$ is continuous on
$\mathbb{R}^n \times \mathbb{R}^k$ (Lemma 2, `z-convexity`, `newdemo.tex:74–77`). -/
theorem continuous_jpmapEnergy2 :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      jpmapEnergy2 M enc p.1 p.2) := by
  simp only [jpmapEnergy2_def, GaussianEncoder.coupling_def]
  have hdata : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      M.dataFidelity p.1) := M.continuous_dataFidelity.comp continuous_fst
  have hlog : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      Real.log (enc.covDet p.1)) :=
    (enc.continuous_covDet.comp continuous_fst).log fun p ↦ enc.covDet_ne_zero p.1
  have hvec : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) ↦
      enc.covInvHalf p.1 (p.2 - enc.μ p.1)) :=
    (enc.continuous_covInvHalf.comp continuous_fst).clm_apply
      (continuous_snd.sub (enc.continuous_μ.comp continuous_fst))
  exact (hdata.add (continuous_const.mul ((continuous_const.add hlog).add
    (hvec.norm.pow 2)))).sub (enc.continuous_logPrior.comp continuous_fst)

/-- The closed-form partial minimizer mapping $x \mapsto z_{\min}(x) = \mu_\phi(x)$ is continuous on
$\mathbb{R}^n$ (Lemma 2, `z-convexity`, `newdemo.tex:74–77`). -/
theorem continuous_zMin :
    Continuous (zMin enc) := by
  have h : zMin enc = enc.μ := funext (zMin_def enc)
  rw [h]
  exact enc.continuous_μ

end ZMinimization

end Papers.arxiv_1911_06379
