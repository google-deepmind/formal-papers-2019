module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_1912_13154.BregmanAdaptation
public import Papers.arxiv_1912_13154.SlidingBootstrap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Bounded Gain Forgetting Least Squares Adaptation Laws

This module formalizes Appendix E (Assumption E.1, Propositions E.1–E.4) and Appendices G.3–G.6
of Boffi and Slotine, *Implicit Regularization and Momentum Algorithms in Nonlinearly Parameterized
Adaptive Control and Prediction* (`arXiv:1912.13154v7`): Riccati gain-bound invariance (`outerProd`,
`matOpNorm`, `hasDerivAt_inv_of_efls`, `bgfForgettingFactor`, `bgf_riccati_invariance`), composite
BGF laws (`bgf_composite_firstOrder_convergence`, `bgf_composite_higherOrder_convergence`), and
nonlinear Tyukin BGF laws (`isTyukinLowerBounded_of_singleLayer`,
`bgf_tyukin_firstOrder_convergence`, `bgf_tyukin_higherOrder_convergence`,
`bgf_tyukin_higherOrder_witness`).

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `outerProd`, `outerProd_def`, `outerProd_apply`, `quadForm_outerProd`, `matOpNorm`,
  `matOpNorm_def`, `hasDerivAt_inv_of_efls`, `bgfForgettingFactor`, `bgfForgettingFactor_def`,
  `bgfForgettingFactor_nonneg_and_boundary`, `bgf_riccati_invariance`.
- `bgf_composite_firstOrder_convergence`, `bgf_composite_higherOrder_convergence`,
  `isTyukinLowerBounded_of_singleLayer`, `bgf_tyukin_firstOrder_convergence`,
  `bgf_tyukin_higherOrder_convergence`, `bgf_tyukin_higherOrder_witness`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Appendix E: `outerProd`, `quadForm_outerProd`, `matOpNorm`, `hasDerivAt_inv_of_efls`,
  `bgfForgettingFactor`, `bgfForgettingFactor_nonneg_and_boundary`, `bgf_riccati_invariance`.
- Appendix E & Appendices G.3–G.6 (Assumption E.1, Propositions E.1–E.4):
  `bgf_composite_firstOrder_convergence`, `bgf_composite_higherOrder_convergence`,
  `isTyukinLowerBounded_of_singleLayer`, `bgf_tyukin_firstOrder_convergence`,
  `bgf_tyukin_higherOrder_convergence`, `bgf_tyukin_higherOrder_witness`.

## Formalization notes

In Appendix G.6 (proof of Proposition E.4), the concluding sentence contains a proof-only typo
writing $D_2 < \frac{1}{2}$ whereas Proposition E.4 itself correctly states $D_2 > \frac{1}{2}$.
`bgf_tyukin_higherOrder_convergence` proves Proposition E.4 under the exact stated condition
$D_2 > \frac{1}{2}$ and $\mu > (4 D_2 - 2 + (2 D_1 + 1)^2) / (\beta (4 D_2 - 1))$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1912_13154

/-! ### 1. Outer Product, Matrix Operator Norm, and BGF Riccati Invariance -/

section RiccatiInvariance

variable {p : ℕ}

/-- The rank-one outer product matrix `v vᵀ` for `v : EuclideanSpace ℝ (Fin p)`. -/
@[expose]
def outerProd (v : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Definitional unfolding of `outerProd`. -/
theorem outerProd_def (v : EuclideanSpace ℝ (Fin p)) :
    outerProd v = Matrix.of fun i j ↦ v i * v j := rfl

@[simp, grind =]
theorem outerProd_apply (v : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    outerProd v i j = v i * v j := rfl

/-- Evaluating `quadForm (outerProd v) x` yields the squared inner product `⟪x, v⟫ ^ 2`. -/
theorem quadForm_outerProd (v x : EuclideanSpace ℝ (Fin p)) :
    quadForm (outerProd v) x = ⟪x, v⟫ ^ 2 := by
  rw [quadForm_eq_dotProduct, PiLp.inner_apply, sq]
  simp only [dotProduct, Matrix.mulVec, outerProd_def, Matrix.of_apply, star_trivial,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Euclidean operator norm `‖M‖ = sup_{‖x‖ ≤ 1} ‖M x‖₂` of a real `p × p` matrix acting on
`EuclideanSpace ℝ (Fin p)`. -/
@[expose]
noncomputable def matOpNorm (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- Definitional unfolding of `matOpNorm`. -/
theorem matOpNorm_def (M : Matrix (Fin p) (Fin p) ℝ) :
    matOpNorm M = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := rfl

/-- **Inverse-gain matrix differential equation for exponential forgetting least squares**:
if `P(τ) * P⁻¹(τ) = 1` for all `τ ≥ 0`, `P⁻¹(t) * P(t) = 1` at `t ≥ 0`, `P⁻¹` is entrywise
differentiable at `t`, and `P` satisfies `d/dt P(t) = λ P(t) - P(t) (v vᵀ) P(t)` entrywise at `t`,
then `P⁻¹` satisfies `d/dt P⁻¹(t) = -λ P⁻¹(t) + v vᵀ` entrywise at `t`. -/
theorem hasDerivAt_inv_of_efls
    {P Pinv : ℝ → Matrix (Fin p) (Fin p) ℝ} {v : EuclideanSpace ℝ (Fin p)} {lam t : ℝ}
    (ht : t ≥ (0 : ℝ)) (hP_Pinv : ∀ τ ≥ (0 : ℝ), P τ * Pinv τ = 1)
    (hPinv_P : Pinv t * P t = 1)
    (hPinv_diff : ∀ i j, DifferentiableAt ℝ (fun τ ↦ Pinv τ i j) t)
    (hP_deriv : ∀ i j, HasDerivAt (fun τ ↦ P τ i j)
      (lam * P t i j - (P t * outerProd v * P t) i j) t) :
    ∀ i j, HasDerivAt (fun τ ↦ Pinv τ i j) (-lam * Pinv t i j + outerProd v i j) t := by
  let Q' : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k l ↦ deriv (fun τ ↦ Pinv τ k l) t
  let P' : Matrix (Fin p) (Fin p) ℝ := lam • P t - P t * outerProd v * P t
  have hQ'_hd : ∀ k l, HasDerivAt (fun τ ↦ Pinv τ k l) (Q' k l) t := fun k l ↦
    (hPinv_diff k l).hasDerivAt
  have hP'_hd : ∀ k l, HasDerivAt (fun τ ↦ P τ k l) (P' k l) t := fun k l ↦ by
    simpa [P', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using hP_deriv k l
  have hprod_zero : P' * Pinv t + P t * Q' = 0 := by
    ext r c
    have hconst : HasDerivWithinAt (fun τ ↦ ∑ k : Fin p, P τ r k * Pinv τ k c) 0 (Ici (0 : ℝ)) t :=
      (hasDerivWithinAt_const t (Ici (0 : ℝ)) ((1 : Matrix (Fin p) (Fin p) ℝ) r c)).congr
        (fun τ hτ ↦ by simpa [Matrix.mul_apply] using congrFun (congrFun (hP_Pinv τ hτ) r) c)
        (by simpa [Matrix.mul_apply] using congrFun (congrFun (hP_Pinv t ht) r) c)
    have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin p, P τ r k * Pinv τ k c)
        (∑ k : Fin p, (P' r k * Pinv t k c + P t r k * Q' k c)) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hP'_hd r k).mul (hQ'_hd k c)
    have h0 := (uniqueDiffOn_Ici (0 : ℝ) t ht).eq_deriv (Ici (0 : ℝ)) hsum.hasDerivWithinAt hconst
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using h0
  have hPQ' : P t * Q' = -(P' * Pinv t) := eq_neg_of_add_eq_zero_right hprod_zero
  have hQ'_eq : Q' = -(lam • Pinv t) + outerProd v := by
    calc Q' = (Pinv t * P t) * Q' := by rw [hPinv_P, Matrix.one_mul]
      _ = Pinv t * (P t * Q') := Matrix.mul_assoc _ _ _
      _ = -(Pinv t * (P' * Pinv t)) := by rw [hPQ', Matrix.mul_neg]
      _ = -(lam • Pinv t) + outerProd v := by
          dsimp [P']
          rw [Matrix.sub_mul, Matrix.smul_mul, hP_Pinv t ht,
            Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
          have hmid : Pinv t * (P t * outerProd v * P t * Pinv t) = outerProd v := by
            calc Pinv t * (P t * outerProd v * P t * Pinv t)
                = (Pinv t * P t) * outerProd v * (P t * Pinv t) := by simp only [Matrix.mul_assoc]
              _ = outerProd v := by rw [hPinv_P, hP_Pinv t ht, Matrix.one_mul, Matrix.mul_one]
          rw [hmid, neg_sub, add_comm]; abel
  intro i j; refine (hQ'_hd i j).congr_deriv ?_
  rw [hQ'_eq]; simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]

/-- The bounded-gain forgetting factor `λ(t) = λ₀ * (1 - ‖P‖ / P₀)`. -/
@[expose]
noncomputable def bgfForgettingFactor (lam₀ P₀ normP : ℝ) : ℝ :=
  lam₀ * (1 - normP / P₀)

/-- Definitional unfolding of `bgfForgettingFactor`. -/
theorem bgfForgettingFactor_def (lam₀ P₀ normP : ℝ) :
    bgfForgettingFactor lam₀ P₀ normP = lam₀ * (1 - normP / P₀) := rfl

@[simp, grind =]
theorem bgfForgettingFactor_zero_right (lam₀ P₀ : ℝ) :
    bgfForgettingFactor lam₀ P₀ 0 = lam₀ := by simp [bgfForgettingFactor_def]

/-- **Nonnegativity and boundary behavior of the bounded-gain forgetting factor**:
when `λ₀ ≥ 0`, `P₀ > 0`, and `‖P‖ ≤ P₀`, `λ₀ (1 - ‖P‖ / P₀) ≥ 0`, equals `λ₀` at `0`, and `0` at
`P₀`. -/
theorem bgfForgettingFactor_nonneg_and_boundary {lam₀ P₀ normP : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀) (hbd : normP ≤ P₀) :
    0 ≤ bgfForgettingFactor lam₀ P₀ normP ∧
      bgfForgettingFactor lam₀ P₀ 0 = lam₀ ∧ bgfForgettingFactor lam₀ P₀ P₀ = 0 := by
  refine ⟨?_, bgfForgettingFactor_zero_right lam₀ P₀, ?_⟩
  · rw [bgfForgettingFactor_def]; exact mul_nonneg hlam₀ (sub_nonneg.mpr ((div_le_one hP₀).mpr hbd))
  · rw [bgfForgettingFactor_def, div_self hP₀.ne', sub_self, mul_zero]

private lemma isSymm_of_isSymm_mul_eq_one {P Pinv : Matrix (Fin p) (Fin p) ℝ}
    (hPsym : P.IsSymm) (hPPinv : P * Pinv = 1) : Pinv.IsSymm := by
  rw [Matrix.IsSymm] at hPsym ⊢
  calc Pinvᵀ = Pinvᵀ * (P * Pinv) := by rw [hPPinv, Matrix.mul_one]
    _ = (Pinvᵀ * Pᵀ) * Pinv := by rw [hPsym, Matrix.mul_assoc]
    _ = (P * Pinv)ᵀ * Pinv := by rw [Matrix.transpose_mul]
    _ = Pinv := by rw [hPPinv, Matrix.transpose_one, Matrix.one_mul]

private lemma toEuclideanLin_left_inv {Pinv P : Matrix (Fin p) (Fin p) ℝ}
    (hPinvP : Pinv * P = 1) (u : EuclideanSpace ℝ (Fin p)) :
    Matrix.toEuclideanLin Pinv (Matrix.toEuclideanLin P u) = u := by
  ext i; change (Pinv *ᵥ (P *ᵥ u.ofLp)) i = u.ofLp i
  rw [Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]

private lemma inner_toEuclideanLin_symm {A : Matrix (Fin p) (Fin p) ℝ}
    (hAsym : A.IsSymm) (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪x, Matrix.toEuclideanLin A y⟫ = ⟪Matrix.toEuclideanLin A x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin p, (A *ᵥ y.ofLp) i * x.ofLp i = ∑ i : Fin p, y.ofLp i * (A *ᵥ x.ofLp) i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym i) j
  rw [hij]; ring

private lemma quadForm_smul_right (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin p)) : quadForm A (c • u) = c ^ 2 * quadForm A u := by
  rw [quadForm_def, quadForm_def]
  change ⟪c • u, Matrix.toEuclideanLin A (c • u)⟫ = c ^ 2 * ⟪u, Matrix.toEuclideanLin A u⟫
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring

private lemma matOpNorm_le_inv_of_quadForm_ge {P Pinv : Matrix (Fin p) (Fin p) ℝ}
    {c : ℝ} (hc : 0 < c) (hPinvP : Pinv * P = 1)
    (hcoerc : ∀ w : EuclideanSpace ℝ (Fin p), c * ‖w‖ ^ 2 ≤ quadForm Pinv w) :
    matOpNorm P ≤ c⁻¹ := by
  rw [matOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  set w : EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanLin P x
  change ‖w‖ ≤ c⁻¹ * ‖x‖
  by_cases hw : w = 0
  · rw [hw, norm_zero]; positivity
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : c * ‖w‖ ^ 2 ≤ ⟪w, x⟫ := by
      have hq := hcoerc w; rw [quadForm_def] at hq
      have hinv : (EuclideanSpace.equiv (Fin p) ℝ).symm (Pinv.mulVec w.ofLp) = x :=
        toEuclideanLin_left_inv hPinvP x
      rwa [hinv] at hq
    have h2 : c * ‖w‖ ≤ ‖x‖ :=
      le_of_mul_le_mul_left (by nlinarith [h1.trans (real_inner_le_norm w x)]) hwn
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)
    rwa [inv_mul_cancel_left₀ hc.ne'] at h3

private lemma inv_mul_norm_sq_le_quadForm_of_matOpNorm_le
    {P Pinv : Matrix (Fin p) (Fin p) ℝ} {M : ℝ}
    (hM : 0 < M) (hPsym : P.IsSymm) (hPPinv : P * Pinv = 1)
    (hP_nn : ∀ z : EuclideanSpace ℝ (Fin p), 0 ≤ quadForm P z) (hnorm : matOpNorm P ≤ M) :
    ∀ w : EuclideanSpace ℝ (Fin p), M⁻¹ * ‖w‖ ^ 2 ≤ quadForm Pinv w := fun w ↦ by
  set z : EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanLin Pinv w
  have hPz : Matrix.toEuclideanLin P z = w := toEuclideanLin_left_inv hPPinv w
  have hqPz : quadForm P z = quadForm Pinv w := by
    rw [quadForm_def, quadForm_def]; change ⟪z, Matrix.toEuclideanLin P z⟫ = ⟪w, z⟫
    rw [hPz, real_inner_comm]
  set α : ℝ := M⁻¹
  have hnn : 0 ≤ quadForm P (z - α • w) := hP_nn (z - α • w)
  have hexp : quadForm P (z - α • w) =
      quadForm P z - 2 * α * ‖w‖ ^ 2 + α ^ 2 * quadForm P w := by
    rw [quadForm_def, quadForm_def, quadForm_def]
    change ⟪z - α • w, Matrix.toEuclideanLin P (z - α • w)⟫ =
      ⟪z, Matrix.toEuclideanLin P z⟫ - 2 * α * ‖w‖ ^ 2 + α ^ 2 * ⟪w, Matrix.toEuclideanLin P w⟫
    rw [map_sub, map_smul, hPz, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, RCLike.conj_to_real,
      inner_toEuclideanLin_symm hPsym z w, hPz, real_inner_self_eq_norm_sq]; ring
  have hPw_norm : ‖Matrix.toEuclideanLin P w‖ ≤ M * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) w).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg w))
  have hqPw_le : quadForm P w ≤ M * ‖w‖ ^ 2 := by
    rw [quadForm_def]
    calc ⟪w, Matrix.toEuclideanLin P w⟫
        ≤ ‖w‖ * ‖Matrix.toEuclideanLin P w‖ := real_inner_le_norm _ _
      _ ≤ ‖w‖ * (M * ‖w‖) := mul_le_mul_of_nonneg_left hPw_norm (norm_nonneg w)
      _ = M * ‖w‖ ^ 2 := by ring
  have hα2 : α ^ 2 * quadForm P w ≤ M⁻¹ * ‖w‖ ^ 2 := by
    calc α ^ 2 * quadForm P w
        ≤ α ^ 2 * (M * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hqPw_le (sq_nonneg α)
      _ = M⁻¹ * ‖w‖ ^ 2 := by dsimp [α]; field_simp [hM.ne']
  rw [hexp, hqPz] at hnn; dsimp [α] at hnn; linarith

private lemma quadForm_neg_smul_add_outerProd
    (Pinv : Matrix (Fin p) (Fin p) ℝ) (lam_t : ℝ) (v w : EuclideanSpace ℝ (Fin p)) :
    quadForm (-(lam_t) • Pinv + outerProd v) w = -lam_t * quadForm Pinv w + ⟪w, v⟫ ^ 2 := by
  have hlin : quadForm (-(lam_t) • Pinv + outerProd v) w =
      -lam_t * quadForm Pinv w + quadForm (outerProd v) w := by
    rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct, quadForm_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hrow : ∀ i : Fin p,
        ∑ j : Fin p, w.ofLp i * ((-lam_t * Pinv i j + outerProd v i j) * w.ofLp j) =
        (-lam_t) * ∑ j : Fin p, w.ofLp i * (Pinv i j * w.ofLp j) +
        ∑ j : Fin p, w.ofLp i * (outerProd v i j * w.ofLp j) := fun i ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, quadForm_outerProd]

private lemma hasDerivAt_half_quadForm_efls
    {Pinv : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin p)} {w' v_t : EuclideanSpace ℝ (Fin p)} {lam_t t : ℝ}
    (hPinv_sym : (Pinv t).IsSymm)
    (hPinv_d : ∀ i j, HasDerivAt (fun τ ↦ Pinv τ i j)
      (-lam_t * Pinv t i j + outerProd v_t i j) t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * quadForm (Pinv τ) (w τ))
      (⟪w t, Matrix.toEuclideanLin (Pinv t) w'⟫ -
        (lam_t / 2) * quadForm (Pinv t) (w t) + (1 / 2 : ℝ) * ⟪w t, v_t⟫ ^ 2) t := by
  let A' : ℝ → Matrix (Fin p) (Fin p) ℝ := fun _ ↦ -(lam_t) • Pinv t + outerProd v_t
  have hA'_d : ∀ i j, HasDerivAt (fun τ ↦ Pinv τ i j) (A' t i j) t := fun i j ↦ by
    simpa [A', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_mul] using hPinv_d i j
  refine (hasDerivAt_half_quadForm_timeVarying hPinv_sym hA'_d hw).congr_deriv ?_
  have hq := quadForm_neg_smul_add_outerProd (Pinv t) lam_t v_t (w t)
  change ⟪w t, Matrix.toEuclideanLin (Pinv t) w'⟫ +
      (1 / 2 : ℝ) * quadForm (-(lam_t) • Pinv t + outerProd v_t) (w t) =
    ⟪w t, Matrix.toEuclideanLin (Pinv t) w'⟫ -
      (lam_t / 2) * quadForm (Pinv t) (w t) + (1 / 2 : ℝ) * ⟪w t, v_t⟫ ^ 2
  rw [hq]; ring

private lemma tendsto_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_quadForm_seq {Pinv : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {tseq : ℕ → ℝ} {t_lim : ℝ}
    {wseq : ℕ → EuclideanSpace ℝ (Fin p)} {w_lim : EuclideanSpace ℝ (Fin p)}
    (hPinv_cont : ∀ i j, ContinuousOn (fun t ↦ Pinv t i j) (Ici (0 : ℝ)))
    (ht_mem : ∀ k, tseq k ∈ Ici (0 : ℝ)) (ht_lim_mem : t_lim ∈ Ici (0 : ℝ))
    (ht : Tendsto tseq atTop (𝓝 t_lim)) (hw : Tendsto wseq atTop (𝓝 w_lim)) :
    Tendsto (fun k ↦ quadForm (Pinv (tseq k)) (wseq k)) atTop
      (𝓝 (quadForm (Pinv t_lim) w_lim)) := by
  have hsum : ∀ (A : Matrix (Fin p) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin p)),
      quadForm A u = ∑ i : Fin p, ∑ j : Fin p, u i * A i j * u j := fun A u ↦ by
    rw [quadForm_eq_dotProduct]; simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hsum]
  have ht_within := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (Eventually.of_forall ht_mem)
  refine tendsto_sum_real Finset.univ fun i _ ↦ tendsto_sum_real Finset.univ fun j _ ↦ ?_
  exact ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto w_lim).comp hw).mul
    ((hPinv_cont i j t_lim ht_lim_mem).tendsto.comp ht_within)).mul
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.tendsto w_lim).comp hw)

private lemma bgf_riccati_barrier_sphere
    {P Pinv : ℝ → Matrix (Fin p) (Fin p) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin p)}
    {lam₀ P₀ T : ℝ} {u₀ : EuclideanSpace ℝ (Fin p)}
    (hlam₀_pos : 0 < lam₀) (hP₀ : 0 < P₀) (hT : 0 < T)
    (hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (h0_coerc : ∀ w : EuclideanSpace ℝ (Fin p), P₀⁻¹ * ‖w‖ ^ 2 ≤ quadForm (Pinv 0) w)
    (hPinv_cont : ∀ i j, ContinuousOn (fun t ↦ Pinv t i j) (Ici (0 : ℝ)))
    (hq_deriv : ∀ (w : EuclideanSpace ℝ (Fin p)), ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ quadForm (Pinv τ) w)
        (-bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * quadForm (Pinv t) w +
          ⟪w, v t⟫ ^ 2) t) :
    P₀⁻¹ ≤ quadForm (Pinv T) u₀ := by
  by_contra h_not
  have h_lt : quadForm (Pinv T) u₀ < P₀⁻¹ := lt_of_not_ge h_not
  set ε : ℝ := (1 / 2 : ℝ) * min (P₀⁻¹) (P₀⁻¹ - quadForm (Pinv T) u₀)
  have hε_pos : 0 < ε := mul_pos (by norm_num) (lt_min (inv_pos.mpr hP₀) (sub_pos.mpr h_lt))
  have hc_pos : 0 < P₀⁻¹ - ε := sub_pos.mpr (by
    have := min_le_left (P₀⁻¹) (P₀⁻¹ - quadForm (Pinv T) u₀); dsimp [ε]; linarith [inv_pos.mpr hP₀])
  have hu₀_le : quadForm (Pinv T) u₀ ≤ P₀⁻¹ - ε := by
    have := min_le_right (P₀⁻¹) (P₀⁻¹ - quadForm (Pinv T) u₀); dsimp [ε]; linarith
  let B : Set ℝ := {t ∈ Icc (0 : ℝ) T |
    ∃ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1, quadForm (Pinv t) w ≤ P₀⁻¹ - ε}
  have hB_sub : B ⊆ Icc (0 : ℝ) T := fun _ h ↦ h.1
  have hB_closed : IsClosed B := by
    refine IsSeqClosed.isClosed fun tseq t_lim htseq ht_lim ↦ ?_
    have ht_lim_Icc : t_lim ∈ Icc (0 : ℝ) T :=
      isClosed_Icc.mem_of_tendsto ht_lim (Eventually.of_forall fun n ↦ (htseq n).1)
    choose wseq hwseq_sp hwseq_le using fun n ↦ (htseq n).2
    obtain ⟨w_lim, hw_lim_sp, φ, hφ_mono, hw_sub⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin p)) 1).isSeqCompact hwseq_sp
    exact ⟨ht_lim_Icc, w_lim, hw_lim_sp, le_of_tendsto (tendsto_quadForm_seq hPinv_cont
      (fun k ↦ (htseq (φ k)).1.1) ht_lim_Icc.1 (ht_lim.comp hφ_mono.tendsto_atTop) hw_sub)
      (Eventually.of_forall fun k ↦ hwseq_le (φ k))⟩
  set t_star : ℝ := sInf B
  have ht_star_mem : t_star ∈ B := (IsCompact.of_isClosed_subset isCompact_Icc hB_closed
    hB_sub).sInf_mem ⟨T, ⟨hT.le, le_rfl⟩, u₀, hu₀, hu₀_le⟩
  have ht_star_pos : 0 < t_star := by
    refine lt_of_le_of_ne ht_star_mem.1.1 fun h0 ↦ ?_
    rcases (h0 ▸ ht_star_mem : (0 : ℝ) ∈ B) with ⟨_, w, hw_sp, hw_le⟩
    have h0w := h0_coerc w
    rw [show ‖w‖ = 1 by simpa [Metric.mem_sphere] using hw_sp, one_pow, mul_one] at h0w
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (lt_min (inv_pos.mpr hP₀) (sub_pos.mpr h_lt))]
  obtain ⟨ht_star_Icc, w_star, hw_star_sp, hw_star_le⟩ := ht_star_mem
  have hbefore : ∀ τ ∈ Ico (0 : ℝ) t_star,
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        P₀⁻¹ - ε < quadForm (Pinv τ) u := fun τ hτ u hu ↦ by
    by_contra h_le
    have hle := csInf_le (bddBelow_Icc.mono hB_sub)
      ⟨⟨hτ.1, hτ.2.le.trans ht_star_Icc.2⟩, u, hu, not_lt.mp h_le⟩
    linarith [hτ.2]
  have hstep_back : ∀ δ > (0 : ℝ), ∃ h > (0 : ℝ),
      t_star - h ∈ Ico (0 : ℝ) t_star ∧ dist (t_star - h) t_star < δ := fun δ hδ_pos ↦ by
    set h : ℝ := min (t_star / 2) (δ / 2)
    have hh_pos : 0 < h := lt_min (half_pos ht_star_pos) (half_pos hδ_pos)
    refine ⟨h, hh_pos, ⟨by have := min_le_left (t_star / 2) (δ / 2); dsimp [h]; linarith,
      by linarith⟩, ?_⟩
    rw [Real.dist_eq, show t_star - h - t_star = -h by ring, abs_neg, abs_of_pos hh_pos]
    exact (min_le_right (t_star / 2) (δ / 2)).trans_lt (half_lt_self hδ_pos)
  have hat_star : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      P₀⁻¹ - ε ≤ quadForm (Pinv t_star) u := fun u hu ↦ by
    by_contra h_lt_u
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (hq_deriv u t_star ht_star_Icc.1).continuousAt _ (sub_pos.mpr (lt_of_not_ge h_lt_u))
    obtain ⟨h, _, hτ_mem, hdist⟩ := hstep_back δ hδ_pos
    have hclose := hδ hdist; rw [Real.dist_eq] at hclose
    linarith [le_abs_self (quadForm (Pinv (t_star - h)) u - quadForm (Pinv t_star) u),
      hbefore (t_star - h) hτ_mem u hu]
  have hw_star_pos : 0 < quadForm (Pinv t_star) w_star :=
    hc_pos.trans_le (hat_star w_star hw_star_sp)
  have hPt_nn : ∀ z : EuclideanSpace ℝ (Fin p), 0 ≤ quadForm (P t_star) z := fun z ↦ by
    set u : EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanLin (P t_star) z
    rw [show quadForm (P t_star) z = quadForm (Pinv t_star) u by
      rw [quadForm_def, quadForm_def]; change ⟪z, u⟫ = ⟪u, Matrix.toEuclideanLin (Pinv t_star) u⟫
      rw [toEuclideanLin_left_inv (hPinv_P t_star ht_star_Icc.1) z, real_inner_comm]]
    by_cases hu : u = 0
    · rw [hu, quadForm_zero_right]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 := hc_pos.le.trans
        (hat_star (‖u‖⁻¹ • u) (by simp [norm_smul, inv_mul_cancel₀ hun.ne']))
      rw [quadForm_smul_right] at h1
      exact nonneg_of_mul_nonneg_right h1 (pow_pos (inv_pos.mpr hun) 2)
  have hnorm_gt : P₀ < matOpNorm (P t_star) := by
    by_contra hnorm_le
    have hcoerc_star := inv_mul_norm_sq_le_quadForm_of_matOpNorm_le hP₀
      (hP_sym t_star ht_star_Icc.1) (hP_Pinv t_star ht_star_Icc.1) hPt_nn
      (not_lt.mp hnorm_le) w_star
    rw [show ‖w_star‖ = 1 by simpa [Metric.mem_sphere] using hw_star_sp, one_pow, mul_one]
      at hcoerc_star; linarith
  have hlam_neg : bgfForgettingFactor lam₀ P₀ (matOpNorm (P t_star)) < 0 := by
    rw [bgfForgettingFactor_def]
    exact mul_neg_of_pos_of_neg hlam₀_pos (sub_neg.mpr ((one_lt_div hP₀).mpr hnorm_gt))
  set q : ℝ → ℝ := fun τ ↦ quadForm (Pinv τ) w_star
  set d : ℝ := -bgfForgettingFactor lam₀ P₀ (matOpNorm (P t_star)) * q t_star +
    ⟪w_star, v t_star⟫ ^ 2
  have hd_pos : 0 < d := add_pos_of_pos_of_nonneg (by dsimp [q]; nlinarith) (sq_nonneg _)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp (hq_deriv w_star t_star ht_star_Icc.1)).bound (half_pos hd_pos))
  obtain ⟨h, hh_pos, hτ_mem, hdist⟩ := hstep_back δ hδ_pos
  have hbound := hδ hdist
  simp only [Real.norm_eq_abs, smul_eq_mul, show t_star - h - t_star = -h by ring,
    abs_neg, abs_of_pos hh_pos] at hbound
  linarith [le_abs_self (q (t_star - h) - q t_star - -h * d), mul_pos hd_pos hh_pos,
    hbefore (t_star - h) hτ_mem w_star hw_star_sp, hw_star_le]

/-- **Bounded-gain forgetting Riccati ODE invariance**:
if `P(t)` and `P⁻¹(t)` are mutual inverses on `[0, ∞)` with `P(t)` symmetric, `P(0)` positive
definite, `matOpNorm (P 0) ≤ P₀` (`P₀ > 0`), `λ₀ ≥ 0`, `P⁻¹` entrywise differentiable, and
`d/dt P(t) = λ(t) P(t) - P(t) (v(t) v(t)ᵀ) P(t)` where
`λ(t) = bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))`, then for all `t ≥ 0`:
`(Pinv t).IsSymm`, `d/dt P⁻¹(t) = -λ(t) P⁻¹(t) + v(t) v(t)ᵀ`,
`P₀⁻¹ * ‖w‖ ^ 2 ≤ quadForm (Pinv t) w`, `matOpNorm (P t) ≤ P₀`, and `0 ≤ λ(t)`. -/
theorem bgf_riccati_invariance
    {P Pinv Pinv' : ℝ → Matrix (Fin p) (Fin p) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin p)}
    {lam₀ P₀ : ℝ} (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm) (hP0_pd : (P 0).PosDef)
    (hP0_norm : matOpNorm (P 0) ≤ P₀)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (hP_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
      (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
        (P t * outerProd (v t) * P t) i j) t)
    (hPinv_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t) :
    ∀ t ≥ (0 : ℝ),
      (Pinv t).IsSymm ∧
      (∀ i j, HasDerivAt (fun τ ↦ Pinv τ i j)
        (-bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * Pinv t i j +
          outerProd (v t) i j) t) ∧
      (∀ w : EuclideanSpace ℝ (Fin p), P₀⁻¹ * ‖w‖ ^ 2 ≤ quadForm (Pinv t) w) ∧
      matOpNorm (P t) ≤ P₀ ∧
      0 ≤ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) := by
  set lam : ℝ → ℝ := fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))
  have hPinv_sym : ∀ t ≥ (0 : ℝ), (Pinv t).IsSymm := fun t ht ↦
    isSymm_of_isSymm_mul_eq_one (hP_sym t ht) (hP_Pinv t ht)
  have hPinv_ode : ∀ t ≥ (0 : ℝ), ∀ i j,
      HasDerivAt (fun τ ↦ Pinv τ i j) (-lam t * Pinv t i j + outerProd (v t) i j) t :=
    fun t ht ↦ hasDerivAt_inv_of_efls ht hP_Pinv (hPinv_P t ht)
      (fun i j ↦ (hPinv_deriv i j t ht).differentiableAt) (fun i j ↦ hP_deriv i j t ht)
  have h0_coerc : ∀ w : EuclideanSpace ℝ (Fin p), P₀⁻¹ * ‖w‖ ^ 2 ≤ quadForm (Pinv 0) w :=
    inv_mul_norm_sq_le_quadForm_of_matOpNorm_le hP₀ (hP_sym 0 le_rfl) (hP_Pinv 0 le_rfl)
      (quadForm_nonneg hP0_pd.posSemidef) hP0_norm
  have hq_deriv : ∀ (w : EuclideanSpace ℝ (Fin p)), ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ quadForm (Pinv τ) w)
        (-lam t * quadForm (Pinv t) w + ⟪w, v t⟫ ^ 2) t := fun w t ht ↦ by
    have h2 := (hasDerivAt_half_quadForm_efls (hPinv_sym t ht) (hPinv_ode t ht)
      (hasDerivAt_const t w)).const_mul 2
    rw [show (fun τ ↦ 2 * ((1 / 2 : ℝ) * quadForm (Pinv τ) w)) = fun τ ↦ quadForm (Pinv τ) w by
      ext τ; ring, map_zero, inner_zero_right] at h2
    exact h2.congr_deriv (by ring)
  have hsphere : ∀ t ≥ (0 : ℝ), ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
      P₀⁻¹ ≤ quadForm (Pinv t) u := fun t ht u hu ↦ by
    have h0u : P₀⁻¹ ≤ quadForm (Pinv 0) u := by
      simpa [show ‖u‖ = 1 by simpa [Metric.mem_sphere] using hu] using h0_coerc u
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact h0u
    · rcases eq_or_lt_of_le hlam₀ with rfl | hlam₀_pos
      · obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ quadForm (Pinv τ) u)
          (fun τ ↦ -lam τ * quadForm (Pinv τ) u + ⟪u, v τ⟫ ^ 2) ht_pos
          (fun τ hτ ↦ (hq_deriv u τ hτ.1).continuousAt.continuousWithinAt)
          fun τ hτ ↦ hq_deriv u τ hτ.1.le
        rw [show lam c = 0 by simp [lam, bgfForgettingFactor_def], neg_zero, zero_mul, zero_add,
          sub_zero] at hc_slope
        have hdiff_nn := ((div_nonneg_iff.mp (hc_slope ▸ sq_nonneg ⟪u, v c⟫)).resolve_right
          (by rintro ⟨_, hle⟩; linarith)).1
        linarith
      · exact bgf_riccati_barrier_sphere hlam₀_pos hP₀ ht_pos hu hP_sym hP_Pinv hPinv_P h0_coerc
          (fun i j τ hτ ↦ (hPinv_deriv i j τ hτ).continuousAt.continuousWithinAt) hq_deriv
  have hcoerc : ∀ t ≥ (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin p),
      P₀⁻¹ * ‖w‖ ^ 2 ≤ quadForm (Pinv t) w := fun t ht w ↦ by
    by_cases hw : w = 0
    · rw [hw, norm_zero, zero_pow two_ne_zero, mul_zero, quadForm_zero_right]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have h1 := hsphere t ht (‖w‖⁻¹ • w) (by simp [norm_smul, inv_mul_cancel₀ hwn.ne'])
      rw [quadForm_smul_right] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖w‖)
      rwa [mul_right_comm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hwn.ne'), one_mul] at hmul
  intro t ht
  have hnorm_t : matOpNorm (P t) ≤ P₀ := by
    simpa [inv_inv] using
      matOpNorm_le_inv_of_quadForm_ge (inv_pos.mpr hP₀) (hPinv_P t ht) (hcoerc t ht)
  exact ⟨hPinv_sym t ht, hPinv_ode t ht, hcoerc t ht, hnorm_t,
    (bgfForgettingFactor_nonneg_and_boundary hlam₀ hP₀ hnorm_t).1⟩

end RiccatiInvariance

/-! ### 2. Continuity and Algebraic Dissipation Helpers -/

section Helpers

private lemma continuousOn_matOpNorm {p : ℕ} {P : ℝ → Matrix (Fin p) (Fin p) ℝ} {s : Set ℝ}
    (hP : ∀ i j, ContinuousOn (fun t ↦ P t i j) s) :
    ContinuousOn (fun t ↦ matOpNorm (P t)) s := by
  have heq : (fun t ↦ matOpNorm (P t)) = fun t ↦
      ‖∑ i : Fin p, ∑ j : Fin p, P t i j •
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.single i j (1 : ℝ)))‖ := by
    ext t; rw [matOpNorm_def]; congr 1; ext x k
    have hlin : ∀ (L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)),
        (L x).ofLp k = (EuclideanSpace.proj (𝕜 := ℝ) k) (L x) := fun _ ↦ rfl
    rw [hlin, hlin]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, map_sum, map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap']
    change (P t *ᵥ x.ofLp) k =
      ∑ i : Fin p, ∑ j : Fin p, P t i j * (Matrix.single i j (1 : ℝ) *ᵥ x.ofLp) k
    simp [Matrix.mulVec, dotProduct, Matrix.single, ite_and]
  rw [heq]
  exact (continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦ (hP i j).smul continuousOn_const).norm

private lemma continuousOn_bgfForgettingFactor {p : ℕ} {P : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {lam₀ P₀ : ℝ} {s : Set ℝ} (hP : ∀ i j, ContinuousOn (fun t ↦ P t i j) s) :
    ContinuousOn (fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))) s := by
  simp_rw [bgfForgettingFactor_def]
  exact continuousOn_const.mul (continuousOn_const.sub ((continuousOn_matOpNorm hP).div_const P₀))

private lemma norm_le_of_quadForm_le {p : ℕ} {Pinv_t : Matrix (Fin p) (Fin p) ℝ}
    {w : EuclideanSpace ℝ (Fin p)} {c_P S B : ℝ}
    (hcP : 0 < c_P) (hcoerc : c_P * ‖w‖ ^ 2 ≤ quadForm Pinv_t w)
    (hq_le : (1 / 2 : ℝ) * quadForm Pinv_t w ≤ S) (hB : Real.sqrt (2 * S / c_P) ≤ B) :
    ‖w‖ ≤ B := by
  rw [← Real.sqrt_sq (norm_nonneg w)]
  exact (Real.sqrt_le_sqrt (by rw [le_div_iff₀ hcP]; linarith)).trans hB

private lemma combine_firstOrder_bounds {m p : ℕ} {s : ℝ → ℝ}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {B_s B_a B_x : ℝ} (hB_s : 0 ≤ B_s)
    (hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) (ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a)
    (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) :
    ∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B :=
  ⟨max B_s (max (B_a + ‖a‖) B_x), le_max_of_le_left hB_s, fun t ht ↦
    ⟨(hs_bd t ht).trans (le_max_left _ _),
      (sub_add_cancel (a_hat t) a ▸ norm_add_le (a_hat t - a) a).trans
        ((add_le_add (ha_bd t ht) le_rfl).trans ((le_max_left _ _).trans (le_max_right _ _))),
      (hx_bd t ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

private lemma combine_higherOrder_bounds {m p : ℕ} {s : ℝ → ℝ}
    {v_hat a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {B_s B_q B_x : ℝ}
    (hB_s : 0 ≤ B_s) (hB_q : 0 ≤ B_q)
    (hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) (hv_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B_q)
    (ha_err : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ 2 * B_q) (hx_bd : ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) :
    ∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t‖ ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B := by
  set B : ℝ := max (max B_s B_x) (2 * B_q + ‖a‖)
  refine ⟨B, le_max_of_le_left (le_max_of_le_left hB_s), fun t ht ↦
    ⟨(hs_bd t ht).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_,
      (hx_bd t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  · exact (sub_add_cancel (v_hat t) a ▸ norm_add_le (v_hat t - a) a).trans
      ((by linarith [hv_bd t ht] : ‖v_hat t - a‖ + ‖a‖ ≤ 2 * B_q + ‖a‖).trans (le_max_right _ _))
  · exact (sub_add_cancel (a_hat t) a ▸ norm_add_le (a_hat t - a) a).trans
      ((add_le_add (ha_err t ht) le_rfl).trans (le_max_right _ _))

private lemma bgf_composite_higherOrder_exists_eps {p : ℕ} {η β μ : ℝ}
    (hη : 0 < η) (hβ : 0 < β) (hμ : (3 * η + 2) / (2 * η * β) < μ) :
    ∃ ε > (0 : ℝ), ∀ (s_t ft : ℝ) (d Y_t : EuclideanSpace ℝ (Fin p)),
      -η * s_t ^ 2 - (1 / 2 : ℝ) * ft ^ 2 - 2 * s_t * ⟪d, Y_t⟫ - ft * ⟪d, Y_t⟫ -
        β * (1 + μ * ‖Y_t‖ ^ 2) * ‖d‖ ^ 2 + ⟪d, Y_t⟫ ^ 2 ≤
      -(ε * η * s_t ^ 2 + (ε / 2) * ft ^ 2 + β * ‖d‖ ^ 2) := by
  have hβμ_gt : 1 + (1 / η + 1 / 2) < β * μ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * η * β)).mp hμ
    rw [show 1 + (1 / η + 1 / 2) = (3 * η + 2) / (2 * η) by field_simp [hη.ne']; ring,
      div_lt_iff₀ (by positivity : 0 < 2 * η)]; nlinarith
  have hgap : 0 < β * μ - 1 := by linarith [show (0 : ℝ) < 1 / η + 1 / 2 by positivity]
  set θ : ℝ := (1 / η + 1 / 2) / (β * μ - 1)
  have hθ_pos : 0 < θ := div_pos (by positivity) hgap
  refine ⟨1 - θ, sub_pos.mpr ((div_lt_one hgap).mpr (by linarith)), fun s_t ft d Y_t ↦ ?_⟩
  set w := ‖d‖ * ‖Y_t‖
  have hsq_Y : ⟪d, Y_t⟫ ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h1s : -2 * s_t * ⟪d, Y_t⟫ ≤ θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2 := by
    have hcs : -2 * s_t * ⟪d, Y_t⟫ ≤ 2 * |s_t| * w := by
      have ha : -(s_t * ⟪d, Y_t⟫) ≤ |s_t| * |⟪d, Y_t⟫| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg s_t, abs_real_inner_le_norm d Y_t]
    have hmul : θ * η * (2 * |s_t| * w) ≤ θ * η * (θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2) := by
      rw [show θ * η * (θ * η * s_t ^ 2 + (1 / (θ * η)) * w ^ 2) =
        (θ * η) ^ 2 * s_t ^ 2 + w ^ 2 by field_simp [(mul_pos hθ_pos hη).ne']]
      nlinarith [sq_nonneg (θ * η * |s_t| - w), sq_abs s_t]
    exact hcs.trans (le_of_mul_le_mul_left hmul (mul_pos hθ_pos hη))
  have h2f : -ft * ⟪d, Y_t⟫ ≤ (θ / 2) * ft ^ 2 + (1 / (2 * θ)) * w ^ 2 := by
    have hcs : -ft * ⟪d, Y_t⟫ ≤ |ft| * w := by
      have ha : -(ft * ⟪d, Y_t⟫) ≤ |ft| * |⟪d, Y_t⟫| := by rw [← abs_mul]; exact neg_le_abs _
      nlinarith [abs_nonneg ft, abs_real_inner_le_norm d Y_t]
    have hmul : (2 * θ) * (|ft| * w) ≤ (2 * θ) * ((θ / 2) * ft ^ 2 + (1 / (2 * θ)) * w ^ 2) := by
      rw [show (2 * θ) * ((θ / 2) * ft ^ 2 + (1 / (2 * θ)) * w ^ 2) =
        θ ^ 2 * ft ^ 2 + w ^ 2 by field_simp [hθ_pos.ne']]
      nlinarith [sq_nonneg (θ * |ft| - w), sq_abs ft]
    exact hcs.trans (le_of_mul_le_mul_left hmul (by positivity))
  have hsum_w : (1 / (θ * η)) * w ^ 2 + (1 / (2 * θ)) * w ^ 2 = (β * μ - 1) * w ^ 2 := by
    rw [← add_mul]; congr 1; dsimp [θ]
    field_simp [hη.ne', hgap.ne', (show (0 : ℝ) < 1 / η + 1 / 2 by positivity).ne']
  have hN_split : β * (1 + μ * ‖Y_t‖ ^ 2) * ‖d‖ ^ 2 = β * ‖d‖ ^ 2 + β * μ * w ^ 2 := by
    dsimp [w]; ring
  linarith [show (1 - θ) * η = η - θ * η by ring, show (1 - θ) / 2 = 1 / 2 - θ / 2 by ring]

private lemma bgf_tyukin_firstOrder_exists_cf {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ D₂ : ℝ}
    (hT : IsTyukinMonotone f α a D₁) (hL : IsTyukinLowerBounded f α a D₂)
    (hD_cond : D₁ < 2 * D₂ ^ 2 ∨ (1 / 2 : ℝ) < D₂) :
    ∃ c_f > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) (a_hat : EuclideanSpace ℝ (Fin p)) (t : ℝ),
      -⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t) + (1 / 2 : ℝ) * ⟪a_hat - a, α x t⟫ ^ 2 ≤
        -c_f * (f x a_hat t - f x a t) ^ 2 := by
  rcases isTyukinMonotone_iff.mp hT with ⟨hD₁, _, hT_lip⟩
  rcases isTyukinLowerBounded_iff.mp hL with ⟨hD₂, hL_bd⟩
  rcases hD_cond with h1 | h2
  · refine ⟨1 / D₁ - 1 / (2 * D₂ ^ 2),
      sub_pos.mpr ((one_div_lt_one_div (by positivity) hD₁).mpr h1), fun x a_hat t ↦ ?_⟩
    have htyuk := hT.sq_div_le_mul_inner x a_hat t
    have hsq : ⟪a_hat - a, α x t⟫ ^ 2 ≤ (1 / D₂ ^ 2) * (f x a_hat t - f x a t) ^ 2 := by
      have h2a := pow_le_pow_left₀ (mul_nonneg hD₂.le (abs_nonneg _)) (hL_bd x a_hat t) 2
      rw [mul_pow, sq_abs, sq_abs, real_inner_comm] at h2a
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hD₂ 2)]; linarith
    have hr : -(1 / D₁) * (f x a_hat t - f x a t) ^ 2 +
        (1 / 2 : ℝ) * ((1 / D₂ ^ 2) * (f x a_hat t - f x a t) ^ 2) =
        -(1 / D₁ - 1 / (2 * D₂ ^ 2)) * (f x a_hat t - f x a t) ^ 2 := by ring
    linarith
  · refine ⟨(D₂ - 1 / 2) / D₁ ^ 2, div_pos (sub_pos.mpr h2) (pow_pos hD₁ 2), fun x a_hat t ↦ ?_⟩
    have hlow_mul := hT.mul_inner_ge_of_lowerBounded hL x a_hat t
    have hsq : (1 / D₁ ^ 2) * (f x a_hat t - f x a t) ^ 2 ≤ ⟪a_hat - a, α x t⟫ ^ 2 := by
      have h2a := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _)) (hT_lip x a_hat t) 2
      rwa [mul_pow, one_div_pow, sq_abs, sq_abs, real_inner_comm] at h2a
    rw [real_inner_comm (a_hat - a) (α x t)] at hlow_mul
    have hmul := mul_le_mul_of_nonneg_left hsq (sub_pos.mpr h2).le
    have heq : (D₂ - 1 / 2) * (1 / D₁ ^ 2 * (f x a_hat t - f x a t) ^ 2) =
        (D₂ - 1 / 2) / D₁ ^ 2 * (f x a_hat t - f x a t) ^ 2 := by ring
    linarith

private lemma bgf_tyukin_higherOrder_exists_cf {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ D₂ β μ : ℝ}
    (hT : IsTyukinMonotone f α a D₁) (hL : IsTyukinLowerBounded f α a D₂)
    (hD₂_gt : (1 / 2 : ℝ) < D₂) (hβ : 0 < β)
    (hμ : (4 * D₂ - 2 + (2 * D₁ + 1) ^ 2) / (β * (4 * D₂ - 1)) < μ) :
    ∃ c_f > 0, ∀ (x : EuclideanSpace ℝ (Fin n)) (a_hat v_hat : EuclideanSpace ℝ (Fin p)) (t : ℝ),
      -⟪a_hat - a, α x t⟫ * (f x a_hat t - f x a t) +
        (1 / 2 : ℝ) * ⟪v_hat - a, α x t⟫ ^ 2 + (1 / 2 : ℝ) * ⟪a_hat - v_hat, α x t⟫ ^ 2 +
        2 * (f x a_hat t - f x a t) * ⟪a_hat - v_hat, α x t⟫ -
        β * μ * (‖a_hat - v_hat‖ * ‖α x t‖) ^ 2 ≤
      -c_f * (f x a_hat t - f x a t) ^ 2 := by
  rcases isTyukinMonotone_iff.mp hT with ⟨hD₁, hT_mon, hT_lip⟩
  rcases isTyukinLowerBounded_iff.mp hL with ⟨_, hL_bd⟩
  have h4D₂_1 : 0 < 4 * D₂ - 1 := by linarith
  have hμ_mul := (div_lt_iff₀ (mul_pos hβ h4D₂_1)).mp hμ
  have hβμ_gt1 : 1 < β * μ := by
    have hnum : 4 * D₂ - 1 < 4 * D₂ - 2 + (2 * D₁ + 1) ^ 2 := by nlinarith [sq_nonneg D₁]
    exact lt_of_mul_lt_mul_right (by linarith : 1 * (4 * D₂ - 1) < (β * μ) * (4 * D₂ - 1)) h4D₂_1.le
  have hgap : 0 < β * μ - 1 := sub_pos.mpr hβμ_gt1
  have hβμ_pos : 0 < β * μ := zero_lt_one.trans hβμ_gt1
  have hbounds : ∀ x a_hat t,
      |f x a_hat t - f x a t| ≤ D₁ * |⟪a_hat - a, α x t⟫| ∧
      D₂ * |⟪a_hat - a, α x t⟫| ≤ |f x a_hat t - f x a t| := fun x a_hat t ↦ by
    have h1 := hT_lip x a_hat t; rw [real_inner_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hD₁.le
    have h3 : D₁ * (1 / D₁ * |f x a_hat t - f x a t|) = |f x a_hat t - f x a t| := by
      field_simp [hD₁.ne']
    have h4 := hL_bd x a_hat t; rw [real_inner_comm] at h4; exact ⟨by linarith, h4⟩
  by_cases hD_ord : D₁ < D₂
  · refine ⟨1, zero_lt_one, fun x a_hat v_hat t ↦ ?_⟩
    obtain ⟨hup, hlow⟩ := hbounds x a_hat t
    have hz0 : ⟪a_hat - a, α x t⟫ = 0 :=
      abs_eq_zero.mp (by nlinarith [abs_nonneg ⟪a_hat - a, α x t⟫])
    have hft0 : f x a_hat t - f x a t = 0 := by
      rw [hz0, abs_zero, mul_zero] at hup; exact abs_eq_zero.mp (le_antisymm hup (abs_nonneg _))
    have hsplit : ⟪v_hat - a, α x t⟫ = ⟪a_hat - a, α x t⟫ - ⟪a_hat - v_hat, α x t⟫ := by
      rw [show v_hat - a = (a_hat - a) - (a_hat - v_hat) by abel, inner_sub_left]
    have hy2_le : ⟪a_hat - v_hat, α x t⟫ ^ 2 ≤ (‖a_hat - v_hat‖ * ‖α x t‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    rw [hsplit, hz0, hft0]; nlinarith [sq_nonneg ⟪a_hat - v_hat, α x t⟫]
  · push Not at hD_ord
    have h2D₁_lt : 2 * D₁ + 1 < 2 * β * μ := by
      have hident : (2 * D₁ + 1) * (4 * D₂ - 1) < 2 * (4 * D₂ - 2 + (2 * D₁ + 1) ^ 2) := by
        have hdiff : 2 * (4 * D₂ - 2 + (2 * D₁ + 1) ^ 2) - (2 * D₁ + 1) * (4 * D₂ - 1) =
            8 * D₁ * (D₁ - D₂) + 10 * D₁ + (4 * D₂ - 1) := by ring
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * D₁) (sub_nonneg.mpr hD_ord)]
      exact lt_of_mul_lt_mul_right
        (by linarith : (2 * D₁ + 1) * (4 * D₂ - 1) < (2 * β * μ) * (4 * D₂ - 1)) h4D₂_1.le
    let θ : ℝ := (D₁ - 1 / 2) / (β * μ - 1)
    let ε : ℝ := 1 - θ
    have hε_pos : 0 < ε := sub_pos.mpr ((div_lt_one hgap).mpr (by linarith))
    have hD₂_sub_pos : 0 < D₂ - 1 / 2 := sub_pos.mpr hD₂_gt
    let c_f : ℝ := ε * (D₂ - 1 / 2) / D₁ ^ 2
    have hθ_mul : θ * (β * μ - 1) = D₁ - 1 / 2 := div_mul_cancel₀ _ hgap.ne'
    refine ⟨c_f, div_pos (mul_pos hε_pos hD₂_sub_pos) (pow_pos hD₁ 2), fun x a_hat v_hat t ↦ ?_⟩
    obtain ⟨hup, hlow⟩ := hbounds x a_hat t
    set ft := f x a_hat t - f x a t
    set z := ⟪a_hat - a, α x t⟫
    set y := ⟪a_hat - v_hat, α x t⟫
    set u := ‖a_hat - v_hat‖ * ‖α x t‖
    have hsplit : ⟪v_hat - a, α x t⟫ = z - y := by
      rw [show v_hat - a = (a_hat - a) - (a_hat - v_hat) by abel, inner_sub_left]
    have hy2_le : y ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    by_cases hz : z = 0
    · have hft0 : ft = 0 := by
        rw [hz, abs_zero, mul_zero] at hup; exact abs_eq_zero.mp (le_antisymm hup (abs_nonneg _))
      rw [hsplit, hz, hft0]; nlinarith [sq_nonneg y]
    · set c : ℝ := ft / z
      have hft_eq : ft = c * z := (div_mul_cancel₀ ft hz).symm
      have hz_abs_pos : 0 < |z| := abs_pos.mpr hz
      have hc_nn : 0 ≤ c := by
        have hmon := hT_mon x a_hat t; change 0 ≤ z * ft at hmon
        rw [hft_eq] at hmon; nlinarith [sq_pos_of_ne_zero hz]
      have hc_abs : |ft| = c * |z| := by rw [hft_eq, abs_mul, abs_of_nonneg hc_nn]
      have hc_lo : D₂ ≤ c := le_of_mul_le_mul_right (by linarith) hz_abs_pos
      have hc_hi : c ≤ D₁ := le_of_mul_le_mul_right (by linarith) hz_abs_pos
      have h2c_pos : 0 < 2 * c - 1 := by linarith
      set Q_zy : ℝ := θ * (c - 1 / 2) * z ^ 2 - (2 * c - 1) * z * y + (β * μ - 1) * y ^ 2
      have h4Q_nn : 0 ≤ 4 * (β * μ - 1) * Q_zy := by
        rw [show 4 * (β * μ - 1) * Q_zy = 2 * (2 * c - 1) * (D₁ - c) * z ^ 2 +
            ((2 * c - 1) * z - 2 * (β * μ - 1) * y) ^ 2 by
          dsimp [Q_zy]
          calc 4 * (β * μ - 1) *
                (θ * (c - 1 / 2) * z ^ 2 - (2 * c - 1) * z * y + (β * μ - 1) * y ^ 2)
              = 4 * (θ * (β * μ - 1)) * (c - 1 / 2) * z ^ 2 -
                  4 * (β * μ - 1) * (2 * c - 1) * z * y + 4 * (β * μ - 1) ^ 2 * y ^ 2 := by ring
            _ = _ := by rw [hθ_mul]; ring]
        exact add_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hc_hi)) (sq_nonneg z))
          (sq_nonneg _)
      have hQ_nn : 0 ≤ Q_zy := nonneg_of_mul_nonneg_right h4Q_nn (by positivity)
      have hf2_le_z2 : (1 / D₁ ^ 2) * ft ^ 2 ≤ z ^ 2 := by
        have h2 := pow_le_pow_left₀ (abs_nonneg _) hup 2
        rw [sq_abs, mul_pow, sq_abs] at h2
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (pow_pos hD₁ 2)]; linarith
      have hcf_le_ez : c_f * ft ^ 2 ≤ ε * (c - 1 / 2) * z ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_left hf2_le_z2 (mul_pos hε_pos hD₂_sub_pos).le
        have h3 : ε * (D₂ - 1 / 2) * z ^ 2 ≤ ε * (c - 1 / 2) * z ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hε_pos.le) (sq_nonneg z)
        linarith [show c_f * ft ^ 2 = ε * (D₂ - 1 / 2) * ((1 / D₁ ^ 2) * ft ^ 2) by
          dsimp [c_f]; ring]
      rw [hsplit]
      calc -z * ft + (1 / 2 : ℝ) * (z - y) ^ 2 + (1 / 2 : ℝ) * y ^ 2 + 2 * ft * y - β * μ * u ^ 2
          ≤ -z * ft + (1 / 2 : ℝ) * (z - y) ^ 2 + (1 / 2 : ℝ) * y ^ 2 +
              2 * ft * y - β * μ * y ^ 2 := by nlinarith
        _ = -ε * (c - 1 / 2) * z ^ 2 - Q_zy := by rw [hft_eq]; dsimp [ε, Q_zy]; ring
        _ ≤ -c_f * ft ^ 2 := by linarith

end Helpers

/-! ### 3. Composite BGF Laws (Propositions E.1–E.2) -/

section BGFComposite

variable {m p : ℕ}

/-- **First-order composite adaptation law with bounded gain forgetting** (Proposition E.1,
label: `prop:bgf_1`): for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded `x_d`,
locally bounded `Y`, `s' = -η s + ⟪Y(x, t), a_hat - a⟫`, `a_hat' = -(s + f̃) P(t) Y(x, t)`, and
BGF Riccati gain `P(t)`, all trajectories `(s, a_hat, x)` remain bounded, `f̃, s ∈ L² ∩ L^∞`,
`s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem bgf_composite_firstOrder_convergence
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {P Pinv Pinv' : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {lam_s η B_d lam₀ P₀ : ℝ}
    (hsys : IsSlidingSystem lam_s x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hη : 0 < η) (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm) (hP0_pd : (P 0).PosDef)
    (hP0_norm : matOpNorm (P 0) ≤ P₀)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (hP_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
      (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
        (P t * outerProd (Y (x t) t) * P t) i j) t)
    (hPinv_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-((s t + ⟪Y (x t) t, a_hat t - a⟫) • Matrix.toEuclideanLin (P t) (Y (x t) t))) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ ⟪Y (x t) t, a_hat t - a⟫ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  set lam : ℝ → ℝ := fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))
  have hric := bgf_riccati_invariance hlam₀ hP₀ hP_sym hP0_pd hP0_norm hP_Pinv hPinv_P
    hP_deriv hPinv_deriv
  set f_tilde : ℝ → ℝ := fun t ↦ ⟪Y (x t) t, a_hat t - a⟫
  set V : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2 + (1 / 2 : ℝ) * quadForm (Pinv τ) (a_hat τ - a)
  set V' : ℝ → ℝ := fun t ↦
    -η * s t ^ 2 - (1 / 2 : ℝ) * f_tilde t ^ 2 - (lam t / 2) * quadForm (Pinv t) (a_hat t - a)
  set g : ℝ → ℝ := fun t ↦ η * s t ^ 2 + (1 / 2 : ℝ) * f_tilde t ^ 2
  have hcP : 0 < P₀⁻¹ := inv_pos.mpr hP₀
  have hPinv_nn : ∀ t ≥ (0 : ℝ), ∀ w, 0 ≤ quadForm (Pinv t) w := fun t ht w ↦
    (by positivity : 0 ≤ P₀⁻¹ * ‖w‖ ^ 2).trans ((hric t ht).2.2.1 w)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦
    add_nonneg (by positivity) (mul_nonneg (by norm_num) (hPinv_nn t ht _))
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2) (s t * (-η * s t + f_tilde t)) t := by
      refine (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
    have h2 := hasDerivAt_half_quadForm_efls (hric t ht).1 (hric t ht).2.1
      ((ha_deriv t ht).sub_const a)
    refine (h1.fun_add h2).congr_deriv ?_
    simp only [map_neg, map_smul, toEuclideanLin_left_inv (hPinv_P t ht),
      inner_neg_right, inner_smul_right, real_inner_comm (Y (x t) t) (a_hat t - a)]
    dsimp [V', lam, f_tilde]; ring
  have hs_c : ContinuousOn s (Ici (0 : ℝ)) :=
    fun t ht ↦ (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_c : ContinuousOn a_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (ha_deriv t ht).continuousAt.continuousWithinAt
  have hf_c : ContinuousOn f_tilde (Ici (0 : ℝ)) := hY_cont.inner (ha_c.sub continuousOn_const)
  have hV'_c : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((continuousOn_const.mul (hs_c.pow 2)).sub (continuousOn_const.mul (hf_c.pow 2))).sub
      (((continuousOn_bgfForgettingFactor fun i j t ht ↦
          (hP_deriv i j t ht).continuousAt.continuousWithinAt).div_const 2).mul
        (continuousOn_quadForm_timeVarying
          (fun i j t ht ↦ (hPinv_deriv i j t ht).continuousAt.continuousWithinAt)
          (ha_c.sub continuousOn_const)))
  have hg_c : ContinuousOn g (Ici (0 : ℝ)) :=
    (continuousOn_const.mul (hs_c.pow 2)).add (continuousOn_const.mul (hf_c.pow 2))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn hV_nn hV_deriv hV'_c hg_c
    (fun t _ ↦ by dsimp [g]; positivity) fun t ht ↦ by
      have hnn := mul_nonneg (div_nonneg (hric t ht).2.2.2.2 zero_le_two)
        (hPinv_nn t ht (a_hat t - a))
      dsimp only [V', g]; linarith
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hη (hs_c.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ (1 / 2 : ℝ) * f_tilde t ^ 2 by positivity]) hg_int
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (by norm_num : (0 : ℝ) < 1 / 2) (hf_c.pow 2)
      (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ η * s t ^ 2 by positivity]) hg_int
  have hVt_le : ∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) * s t ^ 2 +
      (1 / 2 : ℝ) * quadForm (Pinv t) (a_hat t - a) ≤ V 0 := hV_le
  have hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ Real.sqrt (2 * V 0) := fun t ht ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [hVt_le t ht, hPinv_nn t ht (a_hat t - a)])
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ Real.sqrt (2 * V 0 / P₀⁻¹) := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _)
      (by linarith [hVt_le t ht, sq_nonneg (s t)]) le_rfl
  obtain ⟨⟨B_x, _, hx_bd⟩, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc (Real.sqrt_nonneg _) hs_bd
      (Real.sqrt_nonneg _) ha_bd hs_deriv hs_L2
  exact ⟨combine_firstOrder_bounds (Real.sqrt_nonneg _) hs_bd ha_bd hx_bd,
    hf_bd, hf_L2, hs_L2, hs_lim, hx_lim⟩

/-- **Higher-order composite adaptation law with bounded gain forgetting** (Proposition E.2,
label: `prop:bgf_2`): for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded `x_d`,
locally bounded `Y`, `s' = -η s + f̃`, `v_hat' = -(s + f̃) P(t) Y(x, t)`,
`a_hat' = β N(t) P(t) (v_hat - a_hat)` with `N(t) = 1 + μ ‖Y(x, t)‖^2` and
`μ > (3 η + 2) / (2 η β)`, and BGF Riccati gain `P(t)`, all trajectories `(s, v_hat, a_hat, x)`
remain bounded, `f̃, s ∈ L² ∩ L^∞`, `a_hat - v_hat ∈ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem bgf_composite_higherOrder_convergence
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {P Pinv Pinv' : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {lam_s η β μ B_d lam₀ P₀ : ℝ}
    (hsys : IsSlidingSystem lam_s x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hη : 0 < η) (hβ : 0 < β) (hμ : (3 * η + 2) / (2 * η * β) < μ)
    (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm) (hP0_pd : (P 0).PosDef)
    (hP0_norm : matOpNorm (P 0) ≤ P₀)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (hP_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
      (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
        (P t * outerProd (Y (x t) t) * P t) i j) t)
    (hPinv_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat
      (-((s t + ⟪Y (x t) t, a_hat t - a⟫) • Matrix.toEuclideanLin (P t) (Y (x t) t))) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      ((β * (1 + μ * ‖Y (x t) t‖ ^ 2)) • Matrix.toEuclideanLin (P t) (v_hat t - a_hat t)) t)
    (hY_cont : ContinuousOn (fun t ↦ Y (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t‖ ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    IntegrableOn (fun t ↦ ⟪Y (x t) t, a_hat t - a⟫ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  set lam : ℝ → ℝ := fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))
  have hric := bgf_riccati_invariance hlam₀ hP₀ hP_sym hP0_pd hP0_norm hP_Pinv hPinv_P
    hP_deriv hPinv_deriv
  obtain ⟨ε, hε_pos, hpw_le⟩ := bgf_composite_higherOrder_exists_eps (p := p) hη hβ hμ
  set f_tilde : ℝ → ℝ := fun t ↦ ⟪Y (x t) t, a_hat t - a⟫
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖Y (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * s τ ^ 2 + (1 / 2 : ℝ) * quadForm (Pinv τ) (v_hat τ - a) +
    (1 / 2 : ℝ) * quadForm (Pinv τ) (v_hat τ - a_hat τ)
  set V' : ℝ → ℝ := fun t ↦ -η * s t ^ 2 - (1 / 2 : ℝ) * f_tilde t ^ 2 -
    2 * s t * ⟪v_hat t - a_hat t, Y (x t) t⟫ - f_tilde t * ⟪v_hat t - a_hat t, Y (x t) t⟫ -
    β * N t * ‖v_hat t - a_hat t‖ ^ 2 + ⟪v_hat t - a_hat t, Y (x t) t⟫ ^ 2 -
    (lam t / 2) * (quadForm (Pinv t) (v_hat t - a) + quadForm (Pinv t) (v_hat t - a_hat t))
  set g : ℝ → ℝ := fun t ↦ ε * η * s t ^ 2 + (ε / 2) * f_tilde t ^ 2 + β * ‖a_hat t - v_hat t‖ ^ 2
  have hcP : 0 < P₀⁻¹ := inv_pos.mpr hP₀
  have hPinv_nn : ∀ t ≥ (0 : ℝ), ∀ w, 0 ≤ quadForm (Pinv t) w := fun t ht w ↦
    (by positivity : 0 ≤ P₀⁻¹ * ‖w‖ ^ 2).trans ((hric t ht).2.2.1 w)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦ by
    have := hPinv_nn t ht (v_hat t - a); have := hPinv_nn t ht (v_hat t - a_hat t)
    dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := (((hs_deriv t ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring :
      (1 / 2 : ℝ) * (2 * s t ^ (2 - 1) * (-η * s t + f_tilde t)) = s t * (-η * s t + f_tilde t))
    have h2 := hasDerivAt_half_quadForm_efls (hric t ht).1 (hric t ht).2.1
      ((hv_deriv t ht).sub_const a)
    have h3 := hasDerivAt_half_quadForm_efls (w := fun τ ↦ v_hat τ - a_hat τ)
      (hric t ht).1 (hric t ht).2.1 ((hv_deriv t ht).sub (ha_deriv t ht))
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    have hv_split : ⟪v_hat t - a, Y (x t) t⟫ = ⟪v_hat t - a_hat t, Y (x t) t⟫ + f_tilde t := by
      rw [show v_hat t - a = (v_hat t - a_hat t) + (a_hat t - a) by abel,
        inner_add_left, real_inner_comm (Y (x t) t) (a_hat t - a)]
    have hterm2 : ⟪v_hat t - a, Matrix.toEuclideanLin (Pinv t)
        (-((s t + f_tilde t) • Matrix.toEuclideanLin (P t) (Y (x t) t)))⟫ =
        -(s t + f_tilde t) * (⟪v_hat t - a_hat t, Y (x t) t⟫ + f_tilde t) := by
      rw [map_neg, map_smul, toEuclideanLin_left_inv (hPinv_P t ht), inner_neg_right,
        inner_smul_right, hv_split]; ring
    have hterm3 : ⟪v_hat t - a_hat t, Matrix.toEuclideanLin (Pinv t)
        (-((s t + f_tilde t) • Matrix.toEuclideanLin (P t) (Y (x t) t)) -
          (β * N t) • Matrix.toEuclideanLin (P t) (v_hat t - a_hat t))⟫ =
        -(s t + f_tilde t) * ⟪v_hat t - a_hat t, Y (x t) t⟫ -
          β * N t * ‖v_hat t - a_hat t‖ ^ 2 := by
      rw [map_sub, map_neg, map_smul, map_smul, toEuclideanLin_left_inv (hPinv_P t ht),
        toEuclideanLin_left_inv (hPinv_P t ht), inner_sub_right, inner_neg_right,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    change s t * (-η * s t + f_tilde t) + _ + _ = V' t
    rw [hterm2, hterm3, hv_split]; dsimp [V', lam]; ring
  have hs_c : ContinuousOn s (Ici (0 : ℝ)) :=
    fun t ht ↦ (hs_deriv t ht).continuousAt.continuousWithinAt
  have ha_c : ContinuousOn a_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_c : ContinuousOn v_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt
  have hf_c : ContinuousOn f_tilde (Ici (0 : ℝ)) := hY_cont.inner (ha_c.sub continuousOn_const)
  have hPinv_c : ∀ i j, ContinuousOn (fun t ↦ Pinv t i j) (Ici (0 : ℝ)) := fun i j t ht ↦
    (hPinv_deriv i j t ht).continuousAt.continuousWithinAt
  have hlam_c : ContinuousOn lam (Ici (0 : ℝ)) := continuousOn_bgfForgettingFactor
    fun i j t ht ↦ (hP_deriv i j t ht).continuousAt.continuousWithinAt
  have hN_c : ContinuousOn N (Ici (0 : ℝ)) :=
    continuousOn_const.add (continuousOn_const.mul (hY_cont.norm.pow 2))
  have hV'_c : ContinuousOn V' (Ici (0 : ℝ)) :=
    (((((((continuousOn_const.mul (hs_c.pow 2)).sub (continuousOn_const.mul (hf_c.pow 2))).sub
      ((continuousOn_const.mul hs_c).mul ((hv_c.sub ha_c).inner hY_cont))).sub
      (hf_c.mul ((hv_c.sub ha_c).inner hY_cont))).sub
      ((continuousOn_const.mul hN_c).mul ((hv_c.sub ha_c).norm.pow 2))).add
      (((hv_c.sub ha_c).inner hY_cont).pow 2)).sub
      ((hlam_c.div_const 2).mul
        ((continuousOn_quadForm_timeVarying hPinv_c (hv_c.sub continuousOn_const)).add
          (continuousOn_quadForm_timeVarying hPinv_c (hv_c.sub ha_c)))))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
    hV'_c (((continuousOn_const.mul (hs_c.pow 2)).add (continuousOn_const.mul (hf_c.pow 2))).add
      (continuousOn_const.mul ((ha_c.sub hv_c).norm.pow 2)))
    (fun t _ ↦ by dsimp [g]; positivity) fun t ht ↦ by
      have hstep := hpw_le (s t) (f_tilde t) (v_hat t - a_hat t) (Y (x t) t)
      have hlam_term := mul_nonneg (div_nonneg (hric t ht).2.2.2.2 zero_le_two)
        (add_nonneg (hPinv_nn t ht (v_hat t - a)) (hPinv_nn t ht (v_hat t - a_hat t)))
      dsimp only [V', g, N]; rw [norm_sub_rev (a_hat t) (v_hat t)]; linarith
  have hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (mul_pos hε_pos hη) (hs_c.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]; linarith [show 0 ≤ (ε / 2) * f_tilde t ^ 2 + β * ‖a_hat t - v_hat t‖ ^ 2 by
          positivity]) hg_int
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul (half_pos hε_pos) (hf_c.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 + β * ‖a_hat t - v_hat t‖ ^ 2 by positivity])
      hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hβ ((ha_c.sub hv_c).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by
        dsimp [g]; linarith [show 0 ≤ ε * η * s t ^ 2 + (ε / 2) * f_tilde t ^ 2 by positivity])
      hg_int
  set B_s : ℝ := Real.sqrt (2 * V 0); set B_q : ℝ := Real.sqrt (2 * V 0 / P₀⁻¹)
  have hVt_le : ∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) * s t ^ 2 + (1 / 2 : ℝ) * quadForm (Pinv t) (v_hat t - a)
      + (1 / 2 : ℝ) * quadForm (Pinv t) (v_hat t - a_hat t) ≤ V 0 := hV_le
  have hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ B_s := fun t ht ↦ by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt
      (by linarith [hVt_le t ht, hPinv_nn t ht (v_hat t - a), hPinv_nn t ht (v_hat t - a_hat t)])
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B_q := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _)
      (by linarith [hVt_le t ht, sq_nonneg (s t), hPinv_nn t ht (v_hat t - a_hat t)]) le_rfl
  have hva_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a_hat t‖ ≤ B_q := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _)
      (by linarith [hVt_le t ht, sq_nonneg (s t), hPinv_nn t ht (v_hat t - a)]) le_rfl
  have ha_err : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ 2 * B_q := fun t ht ↦ by
    calc ‖a_hat t - a‖ = ‖(v_hat t - a) - (v_hat t - a_hat t)‖ := by congr 1; abel
      _ ≤ ‖v_hat t - a‖ + ‖v_hat t - a_hat t‖ := norm_sub_le _ _
      _ ≤ 2 * B_q := by linarith [hv_bd t ht, hva_bd t ht]
  obtain ⟨⟨B_x, _, hx_bd⟩, _, hf_bd, hs_lim, hx_lim⟩ :=
    linearSliding_bootstrap hη hsys hB_d hx_d hY_loc (Real.sqrt_nonneg _) hs_bd
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) ha_err hs_deriv hs_L2
  exact ⟨combine_higherOrder_bounds (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs_bd hv_bd ha_err
    hx_bd, hf_bd, hf_L2, hs_L2, hdiff_L2, hs_lim, hx_lim⟩

end BGFComposite

/-! ### 4. Nonlinear Tyukin BGF Laws (Propositions E.3–E.4) -/

section BGFNonlinear

/-- **Single-layer bi-Lipschitz sufficient condition for `IsTyukinLowerBounded`** (Assumption E.1,
label: `assmp:lower_bound`): for `f(x, θ, t) = λ(x, t) * f_m(x, ⟪φ(x, t), θ⟫, t)` and
`α(x, t) = λ(x, t) • φ(x, t)`, if `m_lo * |u - v| ≤ |f_m(x, u, t) - f_m(x, v, t)|` (`m_lo > 0`),
then `IsTyukinLowerBounded` holds with constant `D₂ = m_lo`. -/
theorem isTyukinLowerBounded_of_singleLayer {n p : ℕ}
    {lam : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    {f_m : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ}
    {m_lo : ℝ} (hm : 0 < m_lo) (hlo : ∀ x t u v, m_lo * |u - v| ≤ |f_m x u t - f_m x v t|)
    (a : EuclideanSpace ℝ (Fin p)) :
    IsTyukinLowerBounded
      (fun x θ t ↦ lam x t * f_m x ⟪φ x t, θ⟫ t)
      (fun x t ↦ lam x t • φ x t) a m_lo := by
  rw [isTyukinLowerBounded_iff]; refine ⟨hm, fun x a_hat t ↦ ?_⟩
  rw [← mul_sub, abs_mul, inner_smul_left, RCLike.conj_to_real, abs_mul, inner_sub_right]
  have h2 := mul_le_mul_of_nonneg_left (hlo x t ⟪φ x t, a_hat⟫ ⟪φ x t, a⟫) (abs_nonneg (lam x t))
  exact (by ring : m_lo * (|lam x t| * |⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫|) =
    |lam x t| * (m_lo * |⟪φ x t, a_hat⟫ - ⟪φ x t, a⟫|)).trans_le h2

/-- **First-order Tyukin adaptation law with bounded gain forgetting (Proposition E.3,
label: `prop:bgf_3`)**:
for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded `x_d`, uniformly-in-time
locally bounded `f`, `IsTyukinMonotone f α a D₁`, and `IsTyukinLowerBounded f α a D₂` assuming
`D₁ < 2 * D₂ ^ 2 ∨ 1 / 2 < D₂`, with `a_hat' = -f̃ P(t) α(x, t)` and BGF Riccati gain `P(t)`,
`(s, a_hat, x)` remain bounded, `f̃, s ∈ L² ∩ L^∞`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem bgf_tyukin_firstOrder_convergence {m p : ℕ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {P Pinv Pinv' : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ D₂ lam_s η B_d lam₀ P₀ : ℝ}
    (hsys : IsSlidingSystem lam_s x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hT : IsTyukinMonotone f α a D₁) (hL : IsTyukinLowerBounded f α a D₂)
    (hD_cond : D₁ < 2 * D₂ ^ 2 ∨ (1 / 2 : ℝ) < D₂)
    (hη : 0 < η) (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm) (hP0_pd : (P 0).PosDef)
    (hP0_norm : matOpNorm (P 0) ≤ P₀)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (hP_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
      (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
        (P t * outerProd (α (x t) t) * P t) i j) t)
    (hPinv_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (-((f (x t) (a_hat t) t - f (x t) a t) • Matrix.toEuclideanLin (P t) (α (x t) t))) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  set lam : ℝ → ℝ := fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))
  have hric := bgf_riccati_invariance hlam₀ hP₀ hP_sym hP0_pd hP0_norm hP_Pinv hPinv_P
    hP_deriv hPinv_deriv
  obtain ⟨c_f, hcf_pos, hcf_le⟩ := bgf_tyukin_firstOrder_exists_cf hT hL hD_cond
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set V : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * quadForm (Pinv τ) (a_hat τ - a)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t + (1 / 2 : ℝ) * ⟪a_hat t - a, α (x t) t⟫ ^ 2 -
      (lam t / 2) * quadForm (Pinv t) (a_hat t - a)
  set g : ℝ → ℝ := fun t ↦ c_f * f_tilde t ^ 2
  have hcP : 0 < P₀⁻¹ := inv_pos.mpr hP₀
  have hPinv_nn : ∀ t ≥ (0 : ℝ), ∀ w, 0 ≤ quadForm (Pinv t) w := fun t ht w ↦
    (by positivity : 0 ≤ P₀⁻¹ * ‖w‖ ^ 2).trans ((hric t ht).2.2.1 w)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦ mul_nonneg (by norm_num) (hPinv_nn t ht _)
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    refine (hasDerivAt_half_quadForm_efls (hric t ht).1 (hric t ht).2.1
      ((ha_deriv t ht).sub_const a)).congr_deriv ?_
    simp only [map_neg, map_smul, toEuclideanLin_left_inv (hPinv_P t ht),
      inner_neg_right, inner_smul_right]
    dsimp [V', lam, f_tilde]; ring
  have ha_c : ContinuousOn a_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (ha_deriv t ht).continuousAt.continuousWithinAt
  have hV'_c : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((((ha_c.sub continuousOn_const).inner hα_cont).neg.mul hf_cont).add
      (continuousOn_const.mul (((ha_c.sub continuousOn_const).inner hα_cont).pow 2))).sub
      (((continuousOn_bgfForgettingFactor fun i j t ht ↦
          (hP_deriv i j t ht).continuousAt.continuousWithinAt).div_const 2).mul
        (continuousOn_quadForm_timeVarying
          (fun i j t ht ↦ (hPinv_deriv i j t ht).continuousAt.continuousWithinAt)
          (ha_c.sub continuousOn_const)))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
    hV'_c (continuousOn_const.mul (hf_cont.pow 2)) (fun t _ ↦ by dsimp [g]; positivity)
    fun t ht ↦ by
      have hnn := mul_nonneg (div_nonneg (hric t ht).2.2.2.2 zero_le_two)
        (hPinv_nn t ht (a_hat t - a))
      dsimp only [V', g, f_tilde]; linarith [hcf_le (x t) (a_hat t) t]
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hcf_pos (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun _ _ ↦ le_rfl) hg_int
  have ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ Real.sqrt (2 * V 0 / P₀⁻¹) := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _) (hV_le t ht) le_rfl
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, ⟨B_x, _, hx_bd⟩, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d ha_bd hf_loc hs_deriv hf_cont hf_L2
  exact ⟨combine_firstOrder_bounds hB_s_nn hs_bd ha_bd hx_bd, hf_bd, hf_L2, hs_L2, hs_lim, hx_lim⟩

/-- **Higher-order Tyukin momentum law with bounded gain forgetting (Proposition E.4,
label: `prop:bgf_4`)**:
for an `(m + 1)`-st order sliding system `(x, x_d, s)` with bounded `x_d`, uniformly-in-time
locally bounded `f`, `IsTyukinMonotone f α a D₁`, and `IsTyukinLowerBounded f α a D₂` with
`1 / 2 < D₂`, `v_hat' = -f̃ P(t) α(x, t)`, `a_hat' = β N(t) P(t) (v_hat - a_hat)` where
`N(t) = 1 + μ ‖α(x, t)‖^2` and `μ > (4 D₂ - 2 + (2 D₁ + 1)^2) / (β (4 D₂ - 1))`, and BGF Riccati
gain `P(t)`, all trajectories `(s, v_hat, a_hat, x)` remain bounded, `f̃, s ∈ L² ∩ L^∞`,
`a_hat - v_hat ∈ L²`, `s(t) → 0`, and `x(t) - x_d(t) → 0`. -/
theorem bgf_tyukin_higherOrder_convergence {m p : ℕ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    {a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin p)} {P Pinv Pinv' : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {a : EuclideanSpace ℝ (Fin p)} {D₁ D₂ lam_s η β μ B_d lam₀ P₀ : ℝ}
    (hsys : IsSlidingSystem lam_s x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hT : IsTyukinMonotone f α a D₁) (hL : IsTyukinLowerBounded f α a D₂)
    (hD₂_gt : (1 / 2 : ℝ) < D₂) (hη : 0 < η) (hβ : 0 < β)
    (hμ : (4 * D₂ - 2 + (2 * D₁ + 1) ^ 2) / (β * (4 * D₂ - 1)) < μ)
    (hlam₀ : 0 ≤ lam₀) (hP₀ : 0 < P₀)
    (hP_sym : ∀ t ≥ (0 : ℝ), (P t).IsSymm) (hP0_pd : (P 0).PosDef)
    (hP0_norm : matOpNorm (P 0) ≤ P₀)
    (hP_Pinv : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1) (hPinv_P : ∀ t ≥ (0 : ℝ), Pinv t * P t = 1)
    (hP_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
      (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
        (P t * outerProd (α (x t) t) * P t) i j) t)
    (hPinv_deriv : ∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t)
    (hs_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hv_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat
      (-((f (x t) (a_hat t) t - f (x t) a t) • Matrix.toEuclideanLin (P t) (α (x t) t))) t)
    (ha_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • Matrix.toEuclideanLin (P t) (v_hat t - a_hat t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hα_cont : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ))) :
    (∃ B ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ),
      |s t| ≤ B ∧ ‖v_hat t‖ ≤ B ∧ ‖a_hat t‖ ≤ B ∧ ‖x t‖ ≤ B) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  set lam : ℝ → ℝ := fun t ↦ bgfForgettingFactor lam₀ P₀ (matOpNorm (P t))
  have hric := bgf_riccati_invariance hlam₀ hP₀ hP_sym hP0_pd hP0_norm hP_Pinv hPinv_P
    hP_deriv hPinv_deriv
  obtain ⟨c_f, hcf_pos, hcf_le⟩ := bgf_tyukin_higherOrder_exists_cf hT hL hD₂_gt hβ hμ
  set f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  set N : ℝ → ℝ := fun t ↦ 1 + μ * ‖α (x t) t‖ ^ 2
  set V : ℝ → ℝ := fun τ ↦
    (1 / 2 : ℝ) * quadForm (Pinv τ) (v_hat τ - a) +
      (1 / 2 : ℝ) * quadForm (Pinv τ) (a_hat τ - v_hat τ)
  set V' : ℝ → ℝ := fun t ↦
    -⟪a_hat t - a, α (x t) t⟫ * f_tilde t +
      (1 / 2 : ℝ) * ⟪v_hat t - a, α (x t) t⟫ ^ 2 +
      (1 / 2 : ℝ) * ⟪a_hat t - v_hat t, α (x t) t⟫ ^ 2 -
      β * N t * ‖a_hat t - v_hat t‖ ^ 2 + 2 * f_tilde t * ⟪a_hat t - v_hat t, α (x t) t⟫ -
      (lam t / 2) * (quadForm (Pinv t) (v_hat t - a) + quadForm (Pinv t) (a_hat t - v_hat t))
  set g : ℝ → ℝ := fun t ↦ c_f * f_tilde t ^ 2 + β * ‖a_hat t - v_hat t‖ ^ 2
  have hcP : 0 < P₀⁻¹ := inv_pos.mpr hP₀
  have hPinv_nn : ∀ t ≥ (0 : ℝ), ∀ w, 0 ≤ quadForm (Pinv t) w := fun t ht w ↦
    (by positivity : 0 ≤ P₀⁻¹ * ‖w‖ ^ 2).trans ((hric t ht).2.2.1 w)
  have hV_nn : ∀ t ≥ (0 : ℝ), 0 ≤ V t := fun t ht ↦ by
    have hq1 := hPinv_nn t ht (v_hat t - a); have hq2 := hPinv_nn t ht (a_hat t - v_hat t)
    dsimp [V]; positivity
  have hV_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_half_quadForm_efls (hric t ht).1 (hric t ht).2.1
      ((hv_deriv t ht).sub_const a)
    have h2 := hasDerivAt_half_quadForm_efls (w := fun τ ↦ a_hat τ - v_hat τ)
      (hric t ht).1 (hric t ht).2.1 ((ha_deriv t ht).sub (hv_deriv t ht))
    refine (h1.fun_add h2).congr_deriv ?_
    have hsplit_inner : ⟪v_hat t - a, α (x t) t⟫ =
        ⟪a_hat t - a, α (x t) t⟫ - ⟪a_hat t - v_hat t, α (x t) t⟫ := by
      rw [show v_hat t - a = (a_hat t - a) - (a_hat t - v_hat t) by abel, inner_sub_left]
    simp only [map_sub, map_neg, map_smul, toEuclideanLin_left_inv (hPinv_P t ht)]
    rw [show v_hat t - a_hat t = -(a_hat t - v_hat t) by abel, smul_neg, sub_neg_eq_add,
      inner_neg_right, inner_smul_right, inner_add_right, inner_neg_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [V', N, lam, f_tilde]; rw [hsplit_inner]; ring
  have ha_c : ContinuousOn a_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (ha_deriv t ht).continuousAt.continuousWithinAt
  have hv_c : ContinuousOn v_hat (Ici (0 : ℝ)) :=
    fun t ht ↦ (hv_deriv t ht).continuousAt.continuousWithinAt
  have hPinv_c : ∀ i j, ContinuousOn (fun t ↦ Pinv t i j) (Ici (0 : ℝ)) := fun i j t ht ↦
    (hPinv_deriv i j t ht).continuousAt.continuousWithinAt
  have hV'_c : ContinuousOn V' (Ici (0 : ℝ)) :=
    ((((((((ha_c.sub continuousOn_const).inner hα_cont).neg.mul hf_cont).add
      (continuousOn_const.mul (((hv_c.sub continuousOn_const).inner hα_cont).pow 2))).add
      (continuousOn_const.mul (((ha_c.sub hv_c).inner hα_cont).pow 2))).sub
      ((continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
        (hα_cont.norm.pow 2)))).mul ((ha_c.sub hv_c).norm.pow 2))).add
      ((continuousOn_const.mul hf_cont).mul ((ha_c.sub hv_c).inner hα_cont))).sub
      (((continuousOn_bgfForgettingFactor fun i j t ht ↦
          (hP_deriv i j t ht).continuousAt.continuousWithinAt).div_const 2).mul
        ((continuousOn_quadForm_timeVarying hPinv_c (hv_c.sub continuousOn_const)).add
          (continuousOn_quadForm_timeVarying hPinv_c (ha_c.sub hv_c)))))
  obtain ⟨hV_le, hg_int, _⟩ := lyapunov_nonneg_antitone_and_integrableOn (g := g) hV_nn hV_deriv
    hV'_c ((continuousOn_const.mul (hf_cont.pow 2)).add
      (continuousOn_const.mul ((ha_c.sub hv_c).norm.pow 2)))
    (fun t _ ↦ by dsimp [g]; positivity) fun t ht ↦ by
      have hq_step := hcf_le (x t) (a_hat t) (v_hat t) t
      have hN_split : β * N t * ‖a_hat t - v_hat t‖ ^ 2 =
          β * ‖a_hat t - v_hat t‖ ^ 2 + β * μ * (‖a_hat t - v_hat t‖ * ‖α (x t) t‖) ^ 2 := by
        dsimp [N]; ring
      have hlam_term := mul_nonneg (div_nonneg (hric t ht).2.2.2.2 zero_le_two)
        (add_nonneg (hPinv_nn t ht (v_hat t - a)) (hPinv_nn t ht (a_hat t - v_hat t)))
      dsimp only [V', g, f_tilde]; linarith
  have hf_L2 : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hcf_pos (hf_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ β * ‖a_hat t - v_hat t‖ ^ 2 by positivity]) hg_int
  have hdiff_L2 : IntegrableOn (fun t ↦ ‖a_hat t - v_hat t‖ ^ 2) (Ici (0 : ℝ)) volume :=
    integrableOn_of_le_const_mul hβ ((ha_c.sub hv_c).norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      (fun t _ ↦ by dsimp [g]; linarith [show 0 ≤ c_f * f_tilde t ^ 2 by positivity]) hg_int
  set B_q : ℝ := Real.sqrt (2 * V 0 / P₀⁻¹)
  have hVt_le : ∀ t ≥ (0 : ℝ), (1 / 2 : ℝ) * quadForm (Pinv t) (v_hat t - a) +
      (1 / 2 : ℝ) * quadForm (Pinv t) (a_hat t - v_hat t) ≤ V 0 := hV_le
  have hv_bd : ∀ t ≥ (0 : ℝ), ‖v_hat t - a‖ ≤ B_q := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _)
      (by linarith [hVt_le t ht, hPinv_nn t ht (a_hat t - v_hat t)]) le_rfl
  have hav_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - v_hat t‖ ≤ B_q := fun t ht ↦
    norm_le_of_quadForm_le hcP ((hric t ht).2.2.1 _)
      (by linarith [hVt_le t ht, hPinv_nn t ht (v_hat t - a)]) le_rfl
  have ha_err : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ 2 * B_q := fun t ht ↦ by
    calc ‖a_hat t - a‖ = ‖(a_hat t - v_hat t) + (v_hat t - a)‖ := by congr 1; abel
      _ ≤ ‖a_hat t - v_hat t‖ + ‖v_hat t - a‖ := norm_add_le _ _
      _ ≤ 2 * B_q := by linarith [hav_bd t ht, hv_bd t ht]
  obtain ⟨⟨B_s, hB_s_nn, hs_bd⟩, ⟨B_x, _, hx_bd⟩, hf_bd, hs_L2, hs_lim, hx_lim⟩ :=
    errorModel_convergence_of_integrableOn hη hsys hB_d hx_d ha_err hf_loc hs_deriv hf_cont hf_L2
  exact ⟨combine_higherOrder_bounds hB_s_nn (Real.sqrt_nonneg _) hs_bd hv_bd ha_err hx_bd,
    hf_bd, hf_L2, hdiff_L2, hs_L2, hs_lim, hx_lim⟩

private lemma singleLayer_sin_bounds :
    (∀ u v : ℝ, u ≤ v → 2 * u + (1 / 2 : ℝ) * Real.sin u ≤ 2 * v + (1 / 2 : ℝ) * Real.sin v) ∧
    (∀ u v : ℝ,
      |(2 * u + (1 / 2 : ℝ) * Real.sin u) - (2 * v + (1 / 2 : ℝ) * Real.sin v)| ≤
        (5 / 2 : ℝ) * |u - v|) ∧
    (∀ u v : ℝ,
      (3 / 2 : ℝ) * |u - v| ≤
        |(2 * u + (1 / 2 : ℝ) * Real.sin u) - (2 * v + (1 / 2 : ℝ) * Real.sin v)|) := by
  refine ⟨fun u v huv ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · have h1 := Real.abs_sin_sub_sin_le u v
    rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h1
    linarith [le_abs_self (Real.sin u - Real.sin v)]
  · calc |(2 * u + (1 / 2 : ℝ) * Real.sin u) - (2 * v + (1 / 2 : ℝ) * Real.sin v)|
        = |2 * (u - v) + (1 / 2 : ℝ) * (Real.sin u - Real.sin v)| := by ring_nf
      _ ≤ |2 * (u - v)| + |(1 / 2 : ℝ) * (Real.sin u - Real.sin v)| := abs_add_le _ _
      _ = 2 * |u - v| + (1 / 2 : ℝ) * |Real.sin u - Real.sin v| := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (5 / 2 : ℝ) * |u - v| := by linarith [Real.abs_sin_sub_sin_le u v]
  · set diff := (2 * u + (1 / 2 : ℝ) * Real.sin u) - (2 * v + (1 / 2 : ℝ) * Real.sin v)
    have htri : |2 * (u - v)| ≤ |diff| + |-(1 / 2 : ℝ) * (Real.sin u - Real.sin v)| := by
      have heq : 2 * (u - v) = diff + (-(1 / 2 : ℝ) * (Real.sin u - Real.sin v)) := by
        dsimp [diff]; ring
      rw [heq]; exact abs_add_le _ _
    rw [abs_mul, abs_of_pos zero_lt_two, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith [Real.abs_sin_sub_sin_le u v]

private lemma posDef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun z hz ↦ ?_⟩
  simp only [Matrix.one_mulVec, dotProduct, star_trivial, Fin.sum_univ_two]
  by_contra hle
  have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  apply hz; ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hz0, hz1]

private lemma witness_riccati_facts :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 / (1 + t), 1]
    let Pinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 + t, 1]
    let Pinv' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
    P 1 ≠ P 0 ∧ (∀ t ≥ (0 : ℝ), (P t).IsSymm) ∧ (P 0).PosDef ∧ matOpNorm (P 0) ≤ 1 ∧
      (∀ t ≥ (0 : ℝ), P t * Pinv t = 1) ∧ (∀ t ≥ (0 : ℝ), Pinv t * P t = 1) ∧
      (∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
        (bgfForgettingFactor 0 1 (matOpNorm (P t)) * P t i j -
          (P t * outerProd ((1 : ℝ) • e₀) * P t) i j) t) ∧
      (∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t) := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 / (1 + t), 1]
  set Pinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 + t, 1]
  have hP0_eq : Matrix.diagonal ![1 / (1 + (0 : ℝ)), 1] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp
  have hmul : ∀ t ≥ (0 : ℝ), P t * Pinv t = 1 ∧ Pinv t * P t = 1 := fun t ht ↦ by
    have hpos : 1 + t ≠ 0 := by linarith
    constructor <;> (ext i j; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [P, Pinv, hpos])
  refine ⟨fun heq ↦ by have h00 := congrFun (congrFun heq 0) 0; simp at h00,
    fun t _ ↦ Matrix.isSymm_diagonal _, hP0_eq.symm ▸ posDef_one_fin2, ?_,
    fun t ht ↦ (hmul t ht).1, fun t ht ↦ (hmul t ht).2, ?_, fun i j t _ ↦ ?_⟩
  · rw [hP0_eq, matOpNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [show (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ))) z = z by
      ext k; change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z.ofLp) k = z.ofLp k; rw [Matrix.one_mulVec],
      one_mul]
  · intro i j t ht; have hpos : 1 + t ≠ 0 := by linarith
    by_cases hij : i = 0 ∧ j = 0
    · rcases hij with ⟨rfl, rfl⟩
      rw [show (fun τ ↦ P τ 0 0) = fun τ ↦ (1 + τ)⁻¹ by ext τ; simp [P, one_div],
        show bgfForgettingFactor 0 1 (matOpNorm (P t)) * P t 0 0 -
            (P t * outerProd ((1 : ℝ) • e₀) * P t) 0 0 = -1 / (1 + t) ^ 2 by
          simp only [bgfForgettingFactor_def, zero_mul, P, e₀, Matrix.mul_apply, Fin.sum_univ_two]
          simp [one_div]; field_simp [hpos]]
      exact ((hasDerivAt_id t).const_add 1).inv hpos
    · rw [show (fun τ ↦ P τ i j) = fun _ ↦ P 0 i j by
          ext τ; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
            rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp_all [P],
        show bgfForgettingFactor 0 1 (matOpNorm (P t)) * P t i j -
            (P t * outerProd ((1 : ℝ) • e₀) * P t) i j = 0 by
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
            rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
            simp_all [bgfForgettingFactor_def, P, e₀, Matrix.mul_apply]]
      exact hasDerivAt_const t (P 0 i j)
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · change HasDerivAt (fun τ ↦ 1 + τ) 1 t; simpa using (hasDerivAt_id t).const_add 1
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 0
    · exact hasDerivAt_const t 1

/-- **Intended-domain closed-loop witness for higher-order nonlinear BGF adaptation**:
instantiates every hypothesis of `bgf_tyukin_higherOrder_convergence` on a second-order plant
(`m = 1`, `n = 2`) with `p = 2`, genuinely nonlinear single-layer parameterization
`f(x, θ, t) = 2 * ⟪e₀, θ⟫ + (1 / 2) * sin ⟪e₀, θ⟫` (`D₁ = 5 / 2`, `D₂ = 3 / 2 > 1 / 2`),
nontrivial sliding trajectory `s(t) = e^{-t}`, and exact time-varying Riccati gain solution
`P(t) = diag(1 / (1 + t), 1)`, `P⁻¹(t) = diag(1 + t, 1)` (`λ₀ = 0`, `P₀ = 1`). -/
theorem bgf_tyukin_higherOrder_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (α : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (x x_d : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ)
      (a_hat v_hat : ℝ → EuclideanSpace ℝ (Fin 2))
      (P Pinv Pinv' : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (a : EuclideanSpace ℝ (Fin 2)) (D₁ D₂ lam_s η β μ B_d lam₀ P₀ : ℝ),
      s 0 ≠ 0 ∧ P 1 ≠ P 0 ∧ IsSlidingSystem lam_s x x_d s ∧
      0 ≤ B_d ∧ (∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d) ∧
      IsLocallyBoundedUniformlyInTime f ∧ IsTyukinMonotone f α a D₁ ∧
      IsTyukinLowerBounded f α a D₂ ∧ (1 / 2 : ℝ) < D₂ ∧ 0 < η ∧ 0 < β ∧
      (4 * D₂ - 2 + (2 * D₁ + 1) ^ 2) / (β * (4 * D₂ - 1)) < μ ∧
      0 ≤ lam₀ ∧ 0 < P₀ ∧
      (∀ t ≥ (0 : ℝ), (P t).IsSymm) ∧ (P 0).PosDef ∧ matOpNorm (P 0) ≤ P₀ ∧
      (∀ t ≥ (0 : ℝ), P t * Pinv t = 1) ∧ (∀ t ≥ (0 : ℝ), Pinv t * P t = 1) ∧
      (∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ P τ i j)
        (bgfForgettingFactor lam₀ P₀ (matOpNorm (P t)) * P t i j -
          (P t * outerProd (α (x t) t) * P t) i j) t) ∧
      (∀ i j, ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ Pinv τ i j) (Pinv' t i j) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt v_hat
        (-((f (x t) (a_hat t) t - f (x t) a t) • Matrix.toEuclideanLin (P t) (α (x t) t))) t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt a_hat
        ((β * (1 + μ * ‖α (x t) t‖ ^ 2)) • Matrix.toEuclideanLin (P t) (v_hat t - a_hat t)) t) ∧
      ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)) ∧
      ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ)) ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  let f_m : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ u _ ↦ 2 * u + (1 / 2 : ℝ) * Real.sin u
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun z θ t ↦ (1 : ℝ) * f_m z ⟪φ z t, θ⟫ t
  let α : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun z t ↦ (1 : ℝ) • φ z t
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • e₀ - Real.exp (-t) • e₁
  let x_d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let s : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let a : EuclideanSpace ℝ (Fin 2) := 0; let a_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let v_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 / (1 + t), 1]
  let Pinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.diagonal ![1 + t, 1]
  let Pinv' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 0]
  have hs_exp_d : ∀ t : ℝ, HasDerivAt (fun τ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := fun t ↦ by
    simpa using (hasDerivAt_id t).neg.exp
  have hsys : IsSlidingSystem 2 x x_d s := by
    rw [isSlidingSystem_iff]; refine ⟨zero_lt_two, fun k t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hk : k = 0 := Subsingleton.elim k 0; subst hk
      have h0 : (fun τ ↦ (x τ - x_d τ) (0 : Fin 1).castSucc) = fun τ ↦ Real.exp (-τ) := by
        ext τ; simp [x, x_d, e₀, e₁]
      rw [h0, show (x t - x_d t) (0 : Fin 1).succ = -Real.exp (-t) by simp [x, x_d, e₀, e₁]]
      exact hs_exp_d t
    · rw [Fin.sum_univ_two]; simp [x, x_d, s, e₀, e₁]; ring
  have hf_loc : IsLocallyBoundedUniformlyInTime f := by
    rw [isLocallyBoundedUniformlyInTime_iff]; intro R hR
    refine ⟨2 * R + 1 / 2, by positivity, fun z θ _ hθ t _ ↦ ?_⟩
    have hin : |⟪e₀, θ⟫| ≤ R := by
      have := abs_real_inner_le_norm e₀ θ
      rw [show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], one_mul] at this; exact this.trans hθ
    have hsin : |(1 / 2 : ℝ) * Real.sin ⟪e₀, θ⟫| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
    dsimp [f, f_m, φ]; rw [one_mul]
    calc |2 * ⟪e₀, θ⟫ + (1 / 2 : ℝ) * Real.sin ⟪e₀, θ⟫|
        ≤ |2 * ⟪e₀, θ⟫| + |(1 / 2 : ℝ) * Real.sin ⟪e₀, θ⟫| := abs_add_le _ _
      _ ≤ 2 * R + 1 / 2 := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  obtain ⟨hmon_g, hlip_g, hlo_g⟩ := singleLayer_sin_bounds
  have hT := isTyukinMonotone_of_singleLayer (lam := fun _ _ ↦ (1 : ℝ)) (φ := φ) (f_m := f_m)
    (by norm_num) (fun _ _ u v h ↦ hmon_g u v h) (fun _ _ u v ↦ hlip_g u v) a
  have hL := isTyukinLowerBounded_of_singleLayer (lam := fun _ _ ↦ (1 : ℝ)) (φ := φ) (f_m := f_m)
    (by norm_num) (fun _ _ u v ↦ hlo_g u v) a
  obtain ⟨hP1_ne, hP_sym, hP0_pd, hP0_norm, hP_Pinv, hPinv_P, hP_deriv, hPinv_deriv⟩ :=
    witness_riccati_facts
  have hs_d : ∀ t ≥ (0 : ℝ),
      HasDerivAt s (-(1 : ℝ) * s t + (f (x t) (a_hat t) t - f (x t) a t)) t :=
    fun t _ ↦ by simpa [s, a_hat, a] using hs_exp_d t
  have hv_d : ∀ t ≥ (0 : ℝ), HasDerivAt v_hat
      (-((f (x t) (a_hat t) t - f (x t) a t) • Matrix.toEuclideanLin (P t) (α (x t) t))) t :=
    fun t _ ↦ by simpa [v_hat, a_hat, a] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have ha_d : ∀ t ≥ (0 : ℝ), HasDerivAt a_hat
      (((1 : ℝ) * (1 + (9 : ℝ) * ‖α (x t) t‖ ^ 2)) •
        Matrix.toEuclideanLin (P t) (v_hat t - a_hat t)) t :=
    fun t _ ↦ by simpa [a_hat, v_hat] using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hf_c : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)) := by
    simpa [a_hat, a] using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
  have hα_c : ContinuousOn (fun t ↦ α (x t) t) (Ici (0 : ℝ)) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ) • e₀) (Ici 0))
  have hconv := bgf_tyukin_higherOrder_convergence (P := P) (Pinv := Pinv) (Pinv' := Pinv')
    hsys le_rfl (fun _ _ ↦ by simp [x_d]) hf_loc hT hL (by norm_num) zero_lt_one zero_lt_one
    (by norm_num) le_rfl zero_lt_one hP_sym hP0_pd hP0_norm hP_Pinv hPinv_P hP_deriv hPinv_deriv
    hs_d hv_d ha_d hf_c hα_c
  exact ⟨f, α, x, x_d, s, a_hat, v_hat, P, Pinv, Pinv', a, 5 / 2, 3 / 2, 2, 1, 1, 9, 0, 0, 1,
    by simp [s], hP1_ne, hsys, le_rfl, fun _ _ ↦ by simp [x_d],
    hf_loc, hT, hL, by norm_num, zero_lt_one, zero_lt_one, by norm_num, le_rfl, zero_lt_one,
    hP_sym, hP0_pd, hP0_norm, hP_Pinv, hPinv_P, hP_deriv, hPinv_deriv, hs_d, hv_d, ha_d, hf_c, hα_c,
    hconv.2.2.2.2.2.1, hconv.2.2.2.2.2.2⟩

end BGFNonlinear

end Papers.arxiv_1912_13154
