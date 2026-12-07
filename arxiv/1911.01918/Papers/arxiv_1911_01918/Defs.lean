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

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Moments.Covariance

/-!
# Channel Estimation System Model, MSE Decomposition, and Traditional Estimators

This module formalizes Section 2 and the estimation-theoretic setup of
Section 3.3 (`\eqref{optimal1}`–`\eqref{expected}`, `\eqref{empirical}`) of
`inference.tex` (`arXiv:1911.01918v3`):

- Expected MSE loss `mseLoss` (`\eqref{optimal1}`, `\eqref{expected}`) and empirical MSE loss
  `empiricalLoss` (`\eqref{empirical}`).
- Least-squares (LS) estimator `lsEstimator` and MSE formula `lsEstimator_mse` (`\eqref{ls3}`).
- Repaired LMMSE estimator `lmmseEstimator` (including the pilot symbol `\tau` omitted in literal
  `\eqref{mmse1}`), its literal-formula counterexample `lmmse1_literal_counterexample`, its
  trace MSE formula `lmmseEstimator_mse_eq_trace`, and `lmmse_mse_le_ls_mse`.
- MMSE estimator `mmseEstimator` (`\eqref{mmse}`) via Doob–Dynkin factorization of conditional
  expectation, the orthogonal-principle MSE decomposition `orthogonal_principle`
  (`\eqref{optimal}`), and equivalence `gaussian_condExp_eq_lmmse`
  (`\mathbf{h}_{\mathrm{MMSE}} = \mathbf{h}_{\mathrm{LMMSE}}`) under independent centered
  multivariate Gaussian signal and noise.
- Joint non-vacuity witness `standing_hypotheses_nonvacuity` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `inference.tex` (`arXiv:1911.01918v3`):

- `\eqref{r_train}`, `\eqref{non}`: linear and nonlinear MIMO channel observations.
- `\eqref{ls3}`: `lsEstimator`, `lsEstimator_mse`.
- `\eqref{mmse1}` (repaired): `lmmseMatrix`, `lmmseEstimator`, `lmmseEstimatorLiteral`,
  `lmmse1_literal_counterexample`, `lmmseEstimator_mse_eq_trace`, `lmmse_mse_le_ls_mse`.
- `\eqref{mmse}`, `\eqref{optimal1}`, `\eqref{optimal}`, `\eqref{expected}`, `\eqref{empirical}`:
  `mseLoss`, `empiricalLoss`, `mmseEstimator`, `orthogonal_principle`,
  `gaussian_condExp_eq_lmmse`, `standing_hypotheses_nonvacuity`.

## Formalization Notes

- `\eqref{mmse1}` (`inference.tex:134`) omits the unit-modulus pilot symbol `\tau` (`|\tau|^2 = 1`),
  which is required whenever `\tau ≠ 1` (e.g. `\tau = -1` in `lmmse1_literal_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_1911_01918

section Losses

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Expected mean-squared error `J(f) = \mathbb{E}\{\|f(x) - h\|_2^2\}` of an estimator
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` under joint measure `P`. -/
@[expose] noncomputable def mseLoss (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, ‖f (x ω) - h ω‖ ^ 2 ∂P

lemma mseLoss_def (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    mseLoss P x h f = ∫ ω, ‖f (x ω) - h ω‖ ^ 2 ∂P := rfl

/-- Expected MSE loss is always nonnegative. -/
theorem mseLoss_nonneg (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ mseLoss P x h f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Empirical mean-squared error
`J_{\mathcal{Z}}(f) = |\mathcal{Z}|^{-1} \sum_m \|f(x_m) - h_m\|_2^2`
on a finite training tuple `Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def empiricalLoss {N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ m : Fin N, ‖f (Z m).1 - (Z m).2‖ ^ 2

lemma empiricalLoss_def {N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z f = (N : ℝ)⁻¹ * ∑ m : Fin N, ‖f (Z m).1 - (Z m).2‖ ^ 2 := rfl

@[simp]
lemma empiricalLoss_zero (Z : Fin 0 → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z f = 0 := by
  simp [empiricalLoss]

/-- Empirical MSE loss is always nonnegative. -/
theorem empiricalLoss_nonneg {N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ empiricalLoss Z f := by
  rw [empiricalLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical MSE loss written as division by `N`. -/
lemma empiricalLoss_eq_div {N : ℕ}
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z f = (∑ m : Fin N, ‖f (Z m).1 - (Z m).2‖ ^ 2) / (N : ℝ) := by
  rw [empiricalLoss_def, div_eq_inv_mul]

end Losses

section LinearEstimators

variable {d : ℕ}

/-- Least-squares (LS) channel estimator `\mathbf{h}_{\mathrm{LS}}(\mathbf{x}) = \tau^{-1}
\mathbf{x}` for pilot symbol `\tau`. -/
@[expose] noncomputable def lsEstimator (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  τ⁻¹ • x

lemma lsEstimator_def (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lsEstimator τ x = τ⁻¹ • x := rfl

@[simp]
lemma lsEstimator_apply (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lsEstimator τ x = τ⁻¹ • x := rfl

/-- Repaired LMMSE gain matrix `\tau \mathbf{R} (\mathbf{R} + \sigma_n^2 \mathbf{I}_d)^{-1}`
restoring the pilot factor `\tau` omitted in literal `\eqref{mmse1}`. -/
@[expose] noncomputable def lmmseMatrix (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  τ • (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)

lemma lmmseMatrix_def (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    lmmseMatrix τ σnSq R = τ • (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := rfl

/-- Repaired LMMSE channel estimator `\mathbf{h}_{\mathrm{LMMSE}}(\mathbf{x}) =
\tau \mathbf{R} (\mathbf{R} + \sigma_n^2 \mathbf{I}_d)^{-1} \mathbf{x}`. -/
@[expose] noncomputable def lmmseEstimator (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (lmmseMatrix τ σnSq R).toEuclideanLin x

lemma lmmseEstimator_def (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lmmseEstimator τ σnSq R x = (lmmseMatrix τ σnSq R).toEuclideanLin x := rfl

@[simp]
lemma lmmseEstimator_apply (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lmmseEstimator τ σnSq R x =
      (τ • (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹)).toEuclideanLin x := rfl

lemma measurable_lmmseEstimator (τ σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (lmmseEstimator τ σnSq R) := by
  have hfn : lmmseEstimator τ σnSq R =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseMatrix τ σnSq R)) := by
    ext x i
    rw [lmmseEstimator_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  rw [hfn]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (lmmseMatrix τ σnSq R)).continuous.measurable

/-- Literal `\eqref{mmse1}` expression without `\tau`, retained strictly to state the
`README.md#formalization-notes` counterexample at `\tau = -1`. -/
@[expose] noncomputable def lmmseEstimatorLiteral (σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin x

lemma lmmseEstimatorLiteral_def (σnSq : ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lmmseEstimatorLiteral σnSq R x =
      (R * (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin x := rfl

end LinearEstimators

section MMSEAndOrthogonalPrinciple

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Measurable MMSE estimator `f_o : \mathbb{R}^d \to \mathbb{R}^d` satisfying
`f_o(x) = \mathbb{E}\{h \mid x\}` `P`-almost everywhere (`\eqref{mmse}`), obtained by
Doob–Dynkin factorization of `P[h | m_x]`. -/
noncomputable def mmseEstimator (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  Classical.choose
    ((stronglyMeasurable_condExp (μ := P)
      (m := MeasurableSpace.comap x inferInstance) (f := h)).exists_eq_measurable_comp)

lemma stronglyMeasurable_mmseEstimator (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (mmseEstimator P x h) :=
  (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P)
      (m := MeasurableSpace.comap x inferInstance) (f := h)).exists_eq_measurable_comp)).1

lemma measurable_mmseEstimator (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d)) :
    Measurable (mmseEstimator P x h) :=
  (stronglyMeasurable_mmseEstimator P x h).measurable

lemma mmseEstimator_comp_eq_condExp (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d)) :
    mmseEstimator P x h ∘ x = P[h | MeasurableSpace.comap x inferInstance] :=
  (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P)
      (m := MeasurableSpace.comap x inferInstance) (f := h)).exists_eq_measurable_comp)).2.symm

lemma mmseEstimator_apply_eq_condExp (P : Measure Ω) (x h : Ω → EuclideanSpace ℝ (Fin d))
    (ω : Ω) :
    mmseEstimator P x h (x ω) = P[h | MeasurableSpace.comap x inferInstance] ω :=
  congrFun (mmseEstimator_comp_eq_condExp P x h) ω

omit [IsProbabilityMeasure P] in
lemma memLp_mmseEstimator_comp {x h : Ω → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P) :
    MemLp (fun ω ↦ mmseEstimator P x h (x ω)) 2 P := by
  simpa only [mmseEstimator_apply_eq_condExp] using hh.condExp one_le_two

/-- **Orthogonal principle / Pythagorean MSE decomposition** (`\eqref{optimal}`): for any
`h \in L^2(P)` and any measurable `f` with `f \circ x \in L^2(P)`,
`J(f) = \mathbb{E}\{\|f(x) - f_o(x)\|_2^2\} + J(f_o)`. -/
theorem orthogonal_principle {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x)
    (hh : MemLp h 2 P) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hfx : MemLp (fun ω ↦ f (x ω)) 2 P) :
    mseLoss P x h f =
      (∫ ω, ‖f (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P) +
        mseLoss P x h (mmseEstimator P x h) := by
  have hm : MeasurableSpace.comap x inferInstance ≤ (‹MeasurableSpace Ω›) := hx.comap_le
  have hfm : AEStronglyMeasurable[MeasurableSpace.comap x inferInstance] (fun ω ↦ f (x ω)) P :=
    (hf.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  have hpy := integral_norm_sub_sq_eq_add_norm_condExp_sub_sq hm hh hfm hfx
  rw [mseLoss_def, mseLoss_def]
  simp only [mmseEstimator_apply_eq_condExp]
  have hflip1 : (fun ω ↦ ‖f (x ω) - h ω‖ ^ 2) = fun ω ↦ ‖h ω - f (x ω)‖ ^ 2 := by
    ext ω; rw [norm_sub_rev]
  have hflip2 : (fun ω ↦ ‖P[h | MeasurableSpace.comap x inferInstance] ω - h ω‖ ^ 2) =
      fun ω ↦ ‖h ω - P[h | MeasurableSpace.comap x inferInstance] ω‖ ^ 2 := by
    ext ω; rw [norm_sub_rev]
  have hflip3 : (fun ω ↦ ‖f (x ω) - P[h | MeasurableSpace.comap x inferInstance] ω‖ ^ 2) =
      fun ω ↦ ‖P[h | MeasurableSpace.comap x inferInstance] ω - f (x ω)‖ ^ 2 := by
    ext ω; rw [norm_sub_rev]
  rw [hflip1, hflip2, hflip3, add_comm]
  exact hpy

/-- **Optimality of the MMSE estimator** (`\eqref{optimal}`): `J(f_o) \le J(f)` for every
measurable `f` with `f \circ x \in L^2(P)`. -/
theorem mseLoss_mmseEstimator_le {x h : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x)
    (hh : MemLp h 2 P) {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hfx : MemLp (fun ω ↦ f (x ω)) 2 P) :
    mseLoss P x h (mmseEstimator P x h) ≤ mseLoss P x h f := by
  rw [orthogonal_principle hx hh hf hfx]
  linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖f (x ω) - mmseEstimator P x h (x ω)‖]

/-- If `g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` represents `P[h | \sigma(x)]`
`P`-a.e., then `J(g) = J(f_o)` and `J(f) = \mathbb{E}\{\|f(x) - g(x)\|_2^2\} + J(g)`. -/
theorem orthogonal_principle_of_ae_eq_condExp {x h : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hh : MemLp h 2 P)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : (fun ω ↦ g (x ω)) =ᵐ[P] P[h | MeasurableSpace.comap x inferInstance])
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hfx : MemLp (fun ω ↦ f (x ω)) 2 P) :
    mseLoss P x h f = (∫ ω, ‖f (x ω) - g (x ω)‖ ^ 2 ∂P) + mseLoss P x h g := by
  have h1 : (fun ω ↦ ‖f (x ω) - g (x ω)‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖f (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 := by
    filter_upwards [hg] with ω hω
    rw [mmseEstimator_apply_eq_condExp, hω]
  have h2 : (fun ω ↦ ‖g (x ω) - h ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖mmseEstimator P x h (x ω) - h ω‖ ^ 2 := by
    filter_upwards [hg] with ω hω
    rw [mmseEstimator_apply_eq_condExp, hω]
  rw [mseLoss_def, mseLoss_def, integral_congr_ae h1, integral_congr_ae h2]
  exact orthogonal_principle hx hh hf hfx

end MMSEAndOrthogonalPrinciple

section LinearChannelMSE

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

private lemma integrable_coord_mul_of_memLp {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) (i j : Fin d) :
    Integrable (fun ω ↦ u ω i * v ω j) P := by
  have hui : MemLp (fun ω ↦ u ω i) 2 P :=
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp' hu
  have hvj : MemLp (fun ω ↦ v ω j) 2 P :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp' hv
  exact hui.integrable_mul hvj

/-- Exact trace MSE formula for any linear estimator `x \mapsto G x` under the linear channel
`x = \tau h + n` with uncorrelated zero-mean second moments `R` and `\sigma_n^2 I_d`. -/
theorem linearEstimator_mse_eq_trace {h n : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : MemLp h 2 P) (hn : MemLp n 2 P) {τ σnSq : ℝ}
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0)
    (G : Matrix (Fin d) (Fin d) ℝ) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h G.toEuclideanLin =
      ((τ • G - 1) * R * (τ • G - 1)ᵀ + σnSq • (G * Gᵀ)).trace := by
  classical
  let A : Matrix (Fin d) (Fin d) ℝ := τ • G - 1
  have hpt : ∀ ω, ‖G.toEuclideanLin (τ • h ω + n ω) - h ω‖ ^ 2 =
      ∑ i : Fin d,
        ((∑ j : Fin d, ∑ l : Fin d, (A i j * A i l) * (h ω j * h ω l)) +
          2 * (∑ j : Fin d, ∑ k : Fin d, (A i j * G i k) * (h ω j * n ω k)) +
          (∑ k : Fin d, ∑ m : Fin d, (G i k * G i m) * (n ω k * n ω m))) := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (G.toEuclideanLin (τ • h ω + n ω) - h ω) i =
        (∑ j : Fin d, A i j * h ω j) + (∑ k : Fin d, G i k * n ω k) := by
      have hG : ∀ v : EuclideanSpace ℝ (Fin d), G.toEuclideanLin v i = ∑ j : Fin d, G i j * v j :=
        fun v ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp only [PiLp.sub_apply, hG, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, A,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      have h1 : (∑ j : Fin d, G i j * (τ * h ω j + n ω j)) - h ω i =
          (∑ j : Fin d, (τ * G i j - if i = j then (1 : ℝ) else 0) * h ω j) +
            ∑ k : Fin d, G i k * n ω k := by
        have hite : ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * h ω j = h ω i := by
          simp
        rw [← hite]
        simp_rw [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hmul : ∀ j : Fin d, G i j * (τ * h ω j) = (τ * G i j) * h ω j := fun j ↦ by ring
        simp_rw [hmul]
        abel
      exact h1
    rw [Real.norm_eq_abs, sq_abs, hi]
    have hsq : ∀ (a b : ℝ), (a + b) ^ 2 = a * a + 2 * (a * b) + b * b := fun a b ↦ by ring
    rw [hsq]
    congr 1
    · congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      · congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_hh : ∀ i j l : Fin d, Integrable (fun ω ↦ (A i j * A i l) * (h ω j * h ω l)) P :=
    fun i j l ↦ (integrable_coord_mul_of_memLp hh hh j l).const_mul _
  have hint_hn : ∀ i j k : Fin d, Integrable (fun ω ↦ (A i j * G i k) * (h ω j * n ω k)) P :=
    fun i j k ↦ (integrable_coord_mul_of_memLp hh hn j k).const_mul _
  have hint_nn : ∀ i k m : Fin d, Integrable (fun ω ↦ (G i k * G i m) * (n ω k * n ω m)) P :=
    fun i k m ↦ (integrable_coord_mul_of_memLp hn hn k m).const_mul _
  rw [mseLoss_def]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  swap
  · refine ((integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun l _ ↦ hint_hh i j l).add
      ((integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hint_hn i j k).const_mul 2)).add
      (integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun m _ ↦ hint_nn i k m)
  have hterm : ∀ i : Fin d,
      (∫ ω, ((∑ j : Fin d, ∑ l : Fin d, (A i j * A i l) * (h ω j * h ω l)) +
          2 * (∑ j : Fin d, ∑ k : Fin d, (A i j * G i k) * (h ω j * n ω k)) +
          (∑ k : Fin d, ∑ m : Fin d, (G i k * G i m) * (n ω k * n ω m))) ∂P) =
        (∑ j : Fin d, ∑ l : Fin d, A i j * R j l * A i l) +
          σnSq * (∑ k : Fin d, G i k * G i k) := by
    intro i
    have hi1 : Integrable
        (fun ω ↦ ∑ j : Fin d, ∑ l : Fin d, (A i j * A i l) * (h ω j * h ω l)) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_hh i j l
    have hi2 : Integrable
        (fun ω ↦ 2 * ∑ j : Fin d, ∑ k : Fin d, (A i j * G i k) * (h ω j * n ω k)) P :=
      (integrable_finsetSum _ fun j _ ↦
        integrable_finsetSum _ fun k _ ↦ hint_hn i j k).const_mul 2
    have hi3 : Integrable
        (fun ω ↦ ∑ k : Fin d, ∑ m : Fin d, (G i k * G i m) * (n ω k * n ω m)) P :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_nn i k m
    have hi12 : Integrable (fun ω ↦
        (∑ j : Fin d, ∑ l : Fin d, (A i j * A i l) * (h ω j * h ω l)) +
          2 * (∑ j : Fin d, ∑ k : Fin d, (A i j * G i k) * (h ω j * n ω k))) P :=
      hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint_hh i j l]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_hn i j k]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_nn i k m]
    have hs1 : (∑ j : Fin d, ∫ ω, ∑ l : Fin d, (A i j * A i l) * (h ω j * h ω l) ∂P) =
        ∑ j : Fin d, ∑ l : Fin d, A i j * R j l * A i l := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint_hh i j l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, hh_cov j l]
      ring
    have hs2 : (∑ j : Fin d, ∫ ω, ∑ k : Fin d, (A i j * G i k) * (h ω j * n ω k) ∂P) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ hint_hn i j k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, hhn_unc j k, mul_zero]
    have hs3 : (∑ k : Fin d, ∫ ω, ∑ m : Fin d, (G i k * G i m) * (n ω k * n ω m) ∂P) =
        σnSq * (∑ k : Fin d, G i k * G i k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun m _ ↦ hint_nn i k m]
      simp_rw [integral_const_mul, hn_cov k]
      simp [Finset.sum_ite_eq, mul_comm]
    rw [hs1, hs2, mul_zero, add_zero, hs3]
  simp_rw [hterm]
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.mul_sum]

/-- **LS estimator MSE** (`\eqref{ls3}`): under `x = \tau h + n` with `|\tau|^2 = 1` and noise
second moment `\sigma_n^2 I_d`, `J_{\mathrm{LS}} = d \sigma_n^2`. -/
theorem lsEstimator_mse {h n : Ω → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P)
    (hn : MemLp n 2 P) {τ σnSq : ℝ} (hτ : τ ^ 2 = 1)
    {R : Matrix (Fin d) (Fin d) ℝ}
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lsEstimator τ) = (d : ℝ) * σnSq := by
  have hls : lsEstimator τ = (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin := by
    ext x i
    simp
  rw [hls, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc]
  have hτ0 : τ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hτ
    exact zero_ne_one hτ
  have hτinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ0
  have hτinv2 : τ⁻¹ * τ⁻¹ = 1 := by
    have : τ⁻¹ * τ⁻¹ = (τ ^ 2)⁻¹ := by ring
    rw [this, hτ, inv_one]
  have hA : τ • (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) - 1 = 0 := by
    rw [smul_smul, hτinv, one_smul, sub_self]
  have hG : (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      (τ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hτinv2, one_smul, Matrix.mul_one]
  rw [hA, Matrix.zero_mul, Matrix.zero_mul, zero_add, hG, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Helper: `R + \sigma_n^2 I_d` is positive definite whenever `R.PosSemidef` and
`0 < \sigma_n^2`. -/
lemma posDef_cov_add_noise {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    {σnSq : ℝ} (hσ : 0 < σnSq) :
    (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [add_comm]
  exact ((Matrix.PosDef.one (R := ℝ) (n := Fin d)).smul hσ).add_posSemidef hR

/-- **Repaired LMMSE MSE trace identities** (`\eqref{mmse1}`):
`J_{\mathrm{LMMSE}} = \mathrm{tr}\{\mathbf{R}(\mathbf{I}_d + \sigma_n^{-2}\mathbf{R})^{-1}\}
= \mathrm{tr}\{\mathbf{R} - \mathbf{R}(\mathbf{R} + \sigma_n^2 \mathbf{I}_d)^{-1}\mathbf{R}\}`. -/
theorem lmmseEstimator_mse_eq_trace {h n : Ω → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P)
    (hn : MemLp n 2 P) {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseEstimator τ σnSq R) =
        (R * (1 + σnSq⁻¹ • R)⁻¹).trace ∧
      mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseEstimator τ σnSq R) =
        (R - R * (R + σnSq • 1)⁻¹ * R).trace := by
  let M : Matrix (Fin d) (Fin d) ℝ := R + σnSq • 1
  have hM_pd : M.PosDef := posDef_cov_add_noise hR hσ
  have hM_unit : IsUnit M.det := hM_pd.det_pos.ne'.isUnit
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hinv_M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hR_symm : Rᵀ = R := hR.isHermitian.eq
  have hM_symm : Mᵀ = M := hM_pd.isHermitian.eq
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_symm]
  have hR_comm : R * M⁻¹ = M⁻¹ * R := by
    have hMR : M * R = R * M := by
      simp [M, add_mul, mul_add]
    calc
      R * M⁻¹ = (M⁻¹ * M) * (R * M⁻¹) := by rw [hinv_M, Matrix.one_mul]
      _ = M⁻¹ * (M * R) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * (R * M) * M⁻¹ := by rw [hMR]
      _ = M⁻¹ * R * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ * R := by rw [hM_inv, Matrix.mul_one]
  have hsub : R * M⁻¹ - 1 = -(σnSq • M⁻¹) := by
    calc
      R * M⁻¹ - 1 = (M - σnSq • 1) * M⁻¹ - 1 := by simp [M]
      _ = M * M⁻¹ - (σnSq • 1) * M⁻¹ - 1 := by rw [Matrix.sub_mul]
      _ = 1 - σnSq • M⁻¹ - 1 := by rw [hM_inv, Matrix.smul_mul, Matrix.one_mul]
      _ = -(σnSq • M⁻¹) := by abel
  have hlmmse_fn : lmmseEstimator τ σnSq R = (lmmseMatrix τ σnSq R).toEuclideanLin := rfl
  rw [hlmmse_fn, linearEstimator_mse_eq_trace hh hn hh_cov hn_cov hhn_unc]
  have hAG : τ • lmmseMatrix τ σnSq R - 1 = -(σnSq • M⁻¹) := by
    rw [lmmseMatrix_def, smul_smul, ← sq, hτ, one_smul]
    exact hsub
  have hG_prod : lmmseMatrix τ σnSq R * (lmmseMatrix τ σnSq R)ᵀ =
      (R * M⁻¹) * (M⁻¹ * R) := by
    rw [lmmseMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq, hτ, one_smul, Matrix.transpose_mul, hMinv_symm, hR_symm]
  have hmse_mat :
      (τ • lmmseMatrix τ σnSq R - 1) * R * (τ • lmmseMatrix τ σnSq R - 1)ᵀ +
          σnSq • (lmmseMatrix τ σnSq R * (lmmseMatrix τ σnSq R)ᵀ) =
        σnSq • (R * M⁻¹) := by
    rw [hAG, hG_prod]
    have hT : (-(σnSq • M⁻¹))ᵀ = -(σnSq • M⁻¹) := by
      rw [Matrix.transpose_neg, Matrix.transpose_smul, hMinv_symm]
    rw [hT]
    calc
      (-(σnSq • M⁻¹)) * R * (-(σnSq • M⁻¹)) + σnSq • (R * M⁻¹ * (M⁻¹ * R))
          = (σnSq * σnSq) • (M⁻¹ * R * M⁻¹) + σnSq • (M⁻¹ * R * (M⁻¹ * R)) := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul, hR_comm]
      _ = σnSq • (M⁻¹ * R * (σnSq • M⁻¹) + M⁻¹ * R * (M⁻¹ * R)) := by
            rw [← smul_smul, ← smul_add]
            congr 1
            simp only [Matrix.mul_smul]
      _ = σnSq • (M⁻¹ * R * (σnSq • M⁻¹ + R * M⁻¹)) := by
            rw [hR_comm, ← Matrix.mul_add]
      _ = σnSq • (M⁻¹ * R * (M * M⁻¹)) := by
            congr 2
            simp only [M, add_mul, Matrix.smul_mul, Matrix.one_mul, add_comm]
      _ = σnSq • (R * M⁻¹) := by rw [hM_inv, Matrix.mul_one, hR_comm]
  have hscale : 1 + σnSq⁻¹ • R = σnSq⁻¹ • M := by
    simp only [M, smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, add_comm]
  have hscale_inv : (1 + σnSq⁻¹ • R)⁻¹ = σnSq • M⁻¹ := by
    rw [hscale]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, hM_inv]
  have hid1 : σnSq • (R * M⁻¹) = R * (1 + σnSq⁻¹ • R)⁻¹ := by
    rw [hscale_inv, Matrix.mul_smul]
  have hid2 : σnSq • (R * M⁻¹) = R - R * M⁻¹ * R := by
    calc
      σnSq • (R * M⁻¹) = R * M⁻¹ * (σnSq • 1) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = R * M⁻¹ * (M - R) := by simp [M]
      _ = R * M⁻¹ * M - R * M⁻¹ * R := by rw [Matrix.mul_sub]
      _ = R * (M⁻¹ * M) - R * M⁻¹ * R := by simp only [Matrix.mul_assoc]
      _ = R - R * M⁻¹ * R := by rw [hinv_M, Matrix.mul_one]
  rw [hmse_mat]
  exact ⟨by rw [hid1], by rw [hid2]⟩

/-- **LMMSE beats or equals LS in MSE**:
`J_{\mathrm{LMMSE}} \le J_{\mathrm{LS}}` (`inference.tex:138`). -/
theorem lmmse_mse_le_ls_mse {h n : Ω → EuclideanSpace ℝ (Fin d)} (hh : MemLp h 2 P)
    (hn : MemLp n 2 P) {τ σnSq : ℝ} (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j)
    (hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0)
    (hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0) :
    mseLoss P (fun ω ↦ τ • h ω + n ω) h (lmmseEstimator τ σnSq R) ≤
      mseLoss P (fun ω ↦ τ • h ω + n ω) h (lsEstimator τ) := by
  let M : Matrix (Fin d) (Fin d) ℝ := R + σnSq • 1
  have hM_pd : M.PosDef := posDef_cov_add_noise hR hσ
  have hM_unit : IsUnit M.det := hM_pd.det_pos.ne'.isUnit
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
  have hlmmse := (lmmseEstimator_mse_eq_trace hh hn hτ hσ hR hh_cov hn_cov hhn_unc).2
  have hls := lsEstimator_mse hh hn hτ hh_cov hn_cov hhn_unc
  rw [hlmmse, hls]
  have hdiff_mat : σnSq • (1 : Matrix (Fin d) (Fin d) ℝ) - (R - R * M⁻¹ * R) =
      σnSq ^ 2 • M⁻¹ := by
    have h1 : R - R * M⁻¹ * R = σnSq • (R * M⁻¹) := by
      have hinv_M : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
      calc
        R - R * M⁻¹ * R = R * (M⁻¹ * M) - R * M⁻¹ * R := by rw [hinv_M, Matrix.mul_one]
        _ = R * M⁻¹ * M - R * M⁻¹ * R := by rw [← Matrix.mul_assoc]
        _ = R * M⁻¹ * (M - R) := by rw [Matrix.mul_sub]
        _ = R * M⁻¹ * (σnSq • 1) := by simp [M]
        _ = σnSq • (R * M⁻¹) := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [h1, show σnSq • (1 : Matrix (Fin d) (Fin d) ℝ) - σnSq • (R * M⁻¹) =
        σnSq • (1 - R * M⁻¹) from (smul_sub _ _ _).symm]
    have h2 : 1 - R * M⁻¹ = σnSq • M⁻¹ := by
      calc
        1 - R * M⁻¹ = M * M⁻¹ - R * M⁻¹ := by rw [hM_inv]
        _ = (M - R) * M⁻¹ := by rw [Matrix.sub_mul]
        _ = (σnSq • 1) * M⁻¹ := by simp [M]
        _ = σnSq • M⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    rw [h2, smul_smul, pow_two]
  have htrace_diff : (d : ℝ) * σnSq - (R - R * M⁻¹ * R).trace = σnSq ^ 2 * M⁻¹.trace := by
    have hd : (d : ℝ) * σnSq = (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).trace := by
      simp [Matrix.trace_smul, mul_comm]
    rw [hd, ← Matrix.trace_sub, hdiff_mat, Matrix.trace_smul, smul_eq_mul]
  have htrace_nonneg : 0 ≤ M⁻¹.trace :=
    Finset.sum_nonneg fun i _ ↦ hM_pd.inv.posSemidef.diag_nonneg
  linarith [mul_nonneg (sq_nonneg σnSq) htrace_nonneg]

lemma secondMoment_eq_of_hasLaw_multivariateGaussian_zero
    {u : Ω → EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hu : HasLaw u (multivariateGaussian 0 S) P) (i j : Fin d) :
    ∫ ω, u ω i * u ω j ∂P = S i j := by
  have hcov :=
    TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hS
  have hent := congrFun (congrFun hcov i) j
  rw [TauCeti.covMatrix_apply] at hent
  have h0i : ∫ z : EuclideanSpace ℝ (Fin d), z i ∂multivariateGaussian 0 S = 0 :=
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 S i).trans rfl
  have hcov_id : cov[fun z : EuclideanSpace ℝ (Fin d) ↦ z i,
      fun z : EuclideanSpace ℝ (Fin d) ↦ z j; multivariateGaussian 0 S] =
      ∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂multivariateGaussian 0 S := by
    rw [ProbabilityTheory.covariance_eq_sub]
    · simp [h0i]
    · exact (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
        IsGaussian.memLp_two_id
    · exact (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
        IsGaussian.memLp_two_id
  rw [hcov_id] at hent
  have hmap : ∫ ω, u ω i * u ω j ∂P =
      ∫ z : EuclideanSpace ℝ (Fin d), z i * z j ∂multivariateGaussian 0 S := by
    rw [← hu.map_eq, integral_map hu.aemeasurable (by fun_prop)]
  exact hmap.trans hent

lemma uncorr_of_indepFun_hasLaw_multivariateGaussian_zero [IsProbabilityMeasure P]
    {u v : Ω → EuclideanSpace ℝ (Fin d)} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hu : HasLaw u (multivariateGaussian 0 S₁) P)
    (hv : HasLaw v (multivariateGaussian 0 S₂) P)
    (hind : IndepFun u v P) (i j : Fin d) :
    ∫ ω, u ω i * v ω j ∂P = 0 := by
  have hmem_u_map : MemLp id 2 (P.map u) := hu.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_v_map : MemLp id 2 (P.map v) := hv.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_u : MemLp u 2 P := hmem_u_map.comp_of_map hu.aemeasurable
  have hmem_v : MemLp v 2 P := hmem_v_map.comp_of_map hv.aemeasurable
  have hind_ij : IndepFun (fun ω ↦ u ω i) (fun ω ↦ v ω j) P :=
    hind.comp
      (ContinuousLinearMap.continuous
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))).measurable
      (ContinuousLinearMap.continuous
        (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))).measurable
  have hint_u : Integrable (fun ω ↦ u ω i) P :=
    ((EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
      hmem_u).integrable one_le_two
  have hint_v : Integrable (fun ω ↦ v ω j) P :=
    ((EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).comp_memLp'
      hmem_v).integrable one_le_two
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind_ij
    hint_u.aestronglyMeasurable hint_v.aestronglyMeasurable]
  have h0u : ∫ ω, u ω i ∂P = 0 := by
    have hmap : ∫ ω, u ω i ∂P =
        ∫ z : EuclideanSpace ℝ (Fin d), z i ∂multivariateGaussian 0 S₁ := by
      rw [← hu.map_eq, integral_map hu.aemeasurable (by fun_prop)]
    rw [hmap]
    exact (TauCeti.Probability.integral_eval_multivariateGaussian 0 S₁ i).trans rfl
  rw [h0u, zero_mul]

/-- **Counterexample to literal `\eqref{mmse1}` (`inference.tex:134`)**: when `\tau = -1` on
`EuclideanSpace ℝ (Fin 1)` with `R = 1` and `\sigma_n^2 = 1`, omitting `\tau` yields MSE `5/2`,
strictly worse than the true LMMSE MSE `1/2`. -/
theorem lmmse1_literal_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h n : Ω → EuclideanSpace ℝ (Fin 1)),
      HasLaw h (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
      HasLaw n (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P ∧
      IndepFun h n P ∧
      mseLoss P (fun ω ↦ (-1 : ℝ) • h ω + n ω) h
        (lmmseEstimator (-1) 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 / 2 ∧
      mseLoss P (fun ω ↦ (-1 : ℝ) • h ω + n ω) h
        (lmmseEstimatorLiteral 1 (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 5 / 2 := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := μ₀.prod μ₀
  let h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    Prod.fst
  let n : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    Prod.snd
  have hfst : HasLaw h μ₀ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw n μ₀ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind : IndepFun h n P := (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hmem_h_map : MemLp id 2 (P.map h) := hfst.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_n_map : MemLp id 2 (P.map n) := hsnd.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_h : MemLp h 2 P := hmem_h_map.comp_of_map hfst.aemeasurable
  have hmem_n : MemLp n 2 P := hmem_n_map.comp_of_map hsnd.aemeasurable
  have hpsd1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
    (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).posSemidef
  have hh_cov : ∀ i j : Fin 1, ∫ ω, h ω i * h ω j ∂P = (1 : Matrix (Fin 1) (Fin 1) ℝ) i j :=
    secondMoment_eq_of_hasLaw_multivariateGaussian_zero hpsd1 hfst
  have hn_cov : ∀ i j : Fin 1,
      ∫ ω, n ω i * n ω j ∂P = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa using secondMoment_eq_of_hasLaw_multivariateGaussian_zero hpsd1 hsnd 0 0
  have hunc : ∀ i j : Fin 1, ∫ ω, h ω i * n ω j ∂P = 0 :=
    uncorr_of_indepFun_hasLaw_multivariateGaussian_zero hfst hsnd hind
  have hinv2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 : ℝ) • 1)⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.mul_apply, Matrix.add_apply]
    norm_num
  refine ⟨EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), inferInstance, P,
    inferInstance, h, n, hfst, ?_, hind, ?_, ?_⟩
  · simpa only [one_smul] using hsnd
  · have hmse := (lmmseEstimator_mse_eq_trace hmem_h hmem_n (by norm_num : (-1 : ℝ) ^ 2 = 1)
      zero_lt_one hpsd1 hh_cov hn_cov hunc).2
    rw [hmse, hinv2]
    simp [Matrix.trace]
    norm_num
  · have hlit : lmmseEstimatorLiteral 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        ((1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 + (1 : ℝ) • 1)⁻¹).toEuclideanLin := rfl
    rw [hlit, linearEstimator_mse_eq_trace hmem_h hmem_n hh_cov hn_cov hunc, hinv2]
    simp [Matrix.trace, Matrix.mul_apply]
    norm_num

end LinearChannelMSE

section GaussianEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private lemma mem_block_fromBlocks_posSemidef
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hS₁.isHermitian.fromBlocks (by simp) hS₂.isHermitian, fun x ↦ ?_⟩
  have hq : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ x =
      (star (fun i ↦ x (Sum.inl i)) ⬝ᵥ S₁ *ᵥ fun i ↦ x (Sum.inl i)) +
        (star (fun i ↦ x (Sum.inr i)) ⬝ᵥ S₂ *ᵥ fun i ↦ x (Sum.inr i)) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, mul_add]
  rw [hq]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₁).2 _)
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₂).2 _)

/-- **Joint Gaussian MMSE = LMMSE equivalence** (`inference.tex:147, 241`):
when `h \sim \mathcal{N}(0, R)` and `n \sim \mathcal{N}(0, \sigma_n^2 I_d)` are independent
measurable random vectors under `x = \tau h + n` with `|\tau|^2 = 1` and `\sigma_n^2 > 0`,
`\mathbb{E}\{h \mid x\}` equals `\mathbf{h}_{\mathrm{LMMSE}}(x)` `P`-almost everywhere, and
`J(\mathbf{f}_o) = J_{\mathrm{LMMSE}}`. -/
theorem gaussian_condExp_eq_lmmse
    {h n : Ω → EuclideanSpace ℝ (Fin d)} {τ σnSq : ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hτ : τ ^ 2 = 1) (hσ : 0 < σnSq) (hR : R.PosSemidef)
    (hh : HasLaw h (multivariateGaussian 0 R) P)
    (hn : HasLaw n (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (hind : IndepFun h n P) (hhm : Measurable h) (hnm : Measurable n) :
    let x := fun ω ↦ τ • h ω + n ω
    (fun ω ↦ lmmseEstimator τ σnSq R (x ω)) =ᵐ[P]
        P[h | MeasurableSpace.comap x inferInstance] ∧
      mseLoss P x h (lmmseEstimator τ σnSq R) = (R * (1 + σnSq⁻¹ • R)⁻¹).trace ∧
      mseLoss P x h (mmseEstimator P x h) = mseLoss P x h (lmmseEstimator τ σnSq R) := by
  classical
  dsimp only
  let x : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ τ • h ω + n ω
  let A : Matrix (Fin d) (Fin d) ℝ := lmmseMatrix τ σnSq R
  let e : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ h ω - A.toEuclideanLin (x ω)
  let B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks R 0 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hS₂ : (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    ((Matrix.PosDef.one (R := ℝ) (n := Fin d)).smul hσ).posSemidef
  have hB_psd : B.PosSemidef := mem_block_fromBlocks_posSemidef hR hS₂
  have hB_prod : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
      EuclideanSpace.sumEquivProd =
      (multivariateGaussian 0 R).prod
        (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    have hindB := (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hB_psd).mpr (by ext i j; simp [B])
    have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map
      (μ := multivariateGaussian 0 B) (by fun_prop) (by fun_prop)).mp hindB
    have hfstB : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = multivariateGaussian 0 R := by
      have hcomp :
          (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1) =
          fun z ↦ WithLp.toLp 2 fun i : Fin d ↦ z (Sum.inl i) := by
        ext z i; rfl
      rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian 0 hB_psd Sum.inl]
      congr 1
    have hsndB : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
        (fun z ↦ (EuclideanSpace.sumEquivProd z).2) =
        multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hcomp :
          (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2) =
          fun z ↦ WithLp.toLp 2 fun i : Fin d ↦ z (Sum.inr i) := by
        ext z i; rfl
      rw [hcomp, TauCeti.Probability.map_comp_multivariateGaussian 0 hB_psd Sum.inr]
      congr 1
    rw [← hfstB, ← hsndB]
    exact hmap_eq
  have hhn_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (h ω, n ω))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B) P := by
    have hpair : HasLaw (fun ω ↦ (h ω, n ω))
        ((multivariateGaussian 0 R).prod
          (multivariateGaussian 0 (σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)))) P :=
      (indepFun_iff_hasLaw_prodMk_prod hh hn).mp hind
    have hpair_meas : Measurable (fun ω ↦ (h ω, n ω)) := hhm.prodMk hnm
    refine ⟨(EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp
      hpair_meas).aemeasurable, ?_⟩
    have hcomp_eq : P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm (h ω, n ω)) =
        (P.map (fun ω ↦ (h ω, n ω))).map EuclideanSpace.sumEquivProd.symm := by
      rw [Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable hpair_meas]
      rfl
    rw [hcomp_eq, hpair.map_eq, ← hB_prod,
      Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
        EuclideanSpace.sumEquivProd.continuous.measurable]
    simp
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks ((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) (-A) (τ • 1) 1
  have hsymm_inl : ∀ (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (EuclideanSpace.sumEquivProd.symm (u, v)) (Sum.inl j) = u j := fun _ _ _ ↦ rfl
  have hsymm_inr : ∀ (u v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (EuclideanSpace.sumEquivProd.symm (u, v)) (Sum.inr j) = v j := fun _ _ _ ↦ rfl
  have hex_eq : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω)) =
      fun ω ↦ L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) := by
    ext ω a
    rcases a with i | i
    · have hAx : (A.toEuclideanLin (x ω)) i =
          ∑ j : Fin d, A i j * (τ * h ω j + n ω j) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x]
      have hL : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) (Sum.inl i) =
          h ω i - ∑ j : Fin d, A i j * (τ * h ω j + n ω j) := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, WithLp.ofLp_toLp,
          hsymm_inl, hsymm_inr]
        have h1 : ∀ j : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) i j * h ω j =
            (if i = j then h ω j else 0) - τ * A i j * h ω j := fun j ↦ by
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte, Matrix.neg_apply, neg_mul,
          Finset.sum_neg_distrib]
        rw [← sub_eq_add_neg, sub_sub, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simpa [e, hAx, hsymm_inl] using hL.symm
    · have hL : L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) (Sum.inr i) =
          τ * h ω i + n ω i := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, L,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, WithLp.ofLp_toLp, hsymm_inl, hsymm_inr]
      simpa [x, hsymm_inr] using hL.symm
  have hex_law : HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω))
      (multivariateGaussian 0 (L * B * Lᵀ)) P := by
    have hmapL : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) B).map
        (fun z ↦ L.toEuclideanLin z + 0) =
        multivariateGaussian 0 (L * B * Lᵀ) := by
      simpa only [map_zero, add_zero] using
        TauCeti.Probability.map_affine_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hB_psd L 0
    have hcompL : HasLaw (fun z ↦ L.toEuclideanLin z + 0)
        (multivariateGaussian 0 (L * B * Lᵀ)) (multivariateGaussian 0 B) :=
      ⟨by fun_prop, hmapL⟩
    refine (hcompL.fun_comp hhn_law).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (congrFun hex_eq ω).trans (add_zero _).symm
  have hM_pd : (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := posDef_cov_add_noise hR hσ
  have hM_unit : IsUnit (R + σnSq • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
    hM_pd.det_pos.ne'.isUnit
  have hcross_zero : (L * B * Lᵀ).submatrix Sum.inl Sum.inr = 0 := by
    have hLB : L * B = Matrix.fromBlocks
        (((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) * R) (-σnSq • A)
        ((τ • (1 : Matrix (Fin d) (Fin d) ℝ)) * R) (σnSq • 1) := by
      simp only [L, B, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add,
        Matrix.mul_smul, Matrix.mul_one, smul_neg, neg_smul]
    have hLT : Lᵀ = Matrix.fromBlocks ((1 - τ • A)ᵀ) ((τ • 1)ᵀ) (-A)ᵀ 1ᵀ := by
      rw [Matrix.fromBlocks_transpose]
    rw [hLB, hLT, Matrix.fromBlocks_multiply]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have h12 : (((1 : Matrix (Fin d) (Fin d) ℝ) - τ • A) * R) *
          (τ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ +
        (-σnSq • A) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = 0 := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, smul_sub, Matrix.smul_mul, smul_smul,
        ← sq, hτ, one_smul, neg_smul]
      have hA_mul : A * (R + σnSq • 1) = τ • R := by
        simp only [A, lmmseMatrix_def, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hM_unit, Matrix.mul_one]
      have h_eq : τ • R - A * R + -(σnSq • A) = τ • R - A * (R + σnSq • 1) := by
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
        abel
      rw [h_eq, hA_mul, sub_self]
    exact congrFun (congrFun h12 i) j
  have hLBL_psd : (L * B * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB_psd.mul_mul_conjTranspose_same L
  have hind_ex_law : IndepFun
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ (EuclideanSpace.sumEquivProd z).2)
      (multivariateGaussian 0 (L * B * Lᵀ)) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hLBL_psd).mpr hcross_zero
  have hx_meas : Measurable x := (hhm.const_smul τ).add hnm
  have he_meas : Measurable e :=
    hhm.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp hx_meas)
  have hind_ex : IndepFun e x P := by
    let φ : Ω → EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω)
    let π₁ : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (EuclideanSpace.sumEquivProd z).1
    let π₂ : EuclideanSpace ℝ (Fin d ⊕ Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (EuclideanSpace.sumEquivProd z).2
    have hπ₁ : Measurable π₁ := by fun_prop
    have hπ₂ : Measurable π₂ := by fun_prop
    have hex_meas : Measurable φ := by
      rw [show φ = fun ω ↦ L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm (h ω, n ω)) from
        hex_eq]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.measurable.comp
        (EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp (hhm.prodMk hnm))
    have hpair_eq : (fun ω ↦ (e ω, x ω)) = (fun z ↦ (π₁ z, π₂ z)) ∘ φ := by
      funext ω
      exact (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm
    have he_eq : e = π₁ ∘ φ := by
      funext ω
      exact congrArg Prod.fst (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm
    have hx_eq : x = π₂ ∘ φ := by
      funext ω
      exact congrArg Prod.snd (EuclideanSpace.sumEquivProd.apply_symm_apply (e ω, x ω)).symm
    rw [indepFun_iff_map_prod_eq_prod_map_map he_meas.aemeasurable hx_meas.aemeasurable]
    have h1 : P.map (fun ω ↦ (e ω, x ω)) =
        (multivariateGaussian 0 (L * B * Lᵀ)).map (fun z ↦ (π₁ z, π₂ z)) := by
      rw [hpair_eq, ← Measure.map_map (hπ₁.prodMk hπ₂) hex_meas, hex_law.map_eq]
    have h2 : P.map e = (multivariateGaussian 0 (L * B * Lᵀ)).map π₁ := by
      rw [he_eq, ← Measure.map_map hπ₁ hex_meas, hex_law.map_eq]
    have h3 : P.map x = (multivariateGaussian 0 (L * B * Lᵀ)).map π₂ := by
      rw [hx_eq, ← Measure.map_map hπ₂ hex_meas, hex_law.map_eq]
    rw [h1, h2, h3]
    exact (indepFun_iff_map_prod_eq_prod_map_map hπ₁.aemeasurable hπ₂.aemeasurable).mp
      hind_ex_law
  have he_law : HasLaw e (multivariateGaussian 0 ((L * B * Lᵀ).submatrix Sum.inl Sum.inl)) P := by
    have hcomp_e : e = (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
        WithLp.toLp 2 fun i : Fin d ↦ z (Sum.inl i)) ∘
        fun ω ↦ EuclideanSpace.sumEquivProd.symm (e ω, x ω) := by
      ext ω i; rfl
    have hmap_e : HasLaw (fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦
        WithLp.toLp 2 fun i : Fin d ↦ z (Sum.inl i))
        (multivariateGaussian 0 ((L * B * Lᵀ).submatrix Sum.inl Sum.inl))
        (multivariateGaussian 0 (L * B * Lᵀ)) := by
      refine ⟨by fun_prop, ?_⟩
      simpa only [show (WithLp.toLp 2 fun k : Fin d ↦ (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
          (Sum.inl k)) = 0 from rfl] using
        TauCeti.Probability.map_comp_multivariateGaussian
          (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) hLBL_psd Sum.inl
    rw [hcomp_e]
    exact hmap_e.fun_comp hex_law
  have he_int_zero : ∫ ω, e ω ∂P = 0 :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian he_law
  have hh_mem_map : MemLp id 2 (P.map h) := hh.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hn_mem_map : MemLp id 2 (P.map n) := hn.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hh_mem : MemLp h 2 P := hh_mem_map.comp_of_map hh.aemeasurable
  have hn_mem : MemLp n 2 P := hn_mem_map.comp_of_map hn.aemeasurable
  have hx_meas : Measurable x := (hhm.const_smul τ).add hnm
  have he_meas : Measurable e :=
    hhm.sub ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.comp hx_meas)
  have he_cond : P[e | MeasurableSpace.comap x inferInstance] =ᵐ[P] 0 := by
    have hind_m : Indep (MeasurableSpace.comap e inferInstance)
        (MeasurableSpace.comap x inferInstance) P :=
      (IndepFun_iff_Indep e x P).mp hind_ex
    have hsm_e : StronglyMeasurable[MeasurableSpace.comap e inferInstance] e :=
      stronglyMeasurable_iff_measurable.mpr (Measurable.of_comap_le le_rfl)
    have hce := condExp_indep_eq he_meas.comap_le hx_meas.comap_le hsm_e hind_m
    filter_upwards [hce] with ω hω
    rw [hω, he_int_zero]
    rfl
  have hx_mem : MemLp x 2 P := (hh_mem.const_smul τ).add hn_mem
  have hgx_mem : MemLp (fun ω ↦ lmmseEstimator τ σnSq R (x ω)) 2 P := by
    have hfn : (fun ω ↦ lmmseEstimator τ σnSq R (x ω)) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘ x := by
      ext ω i
      simp only [Function.comp_apply]
      rw [lmmseEstimator_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      rfl
    rw [hfn]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hx_mem
  have hgx_sm : StronglyMeasurable[MeasurableSpace.comap x inferInstance]
      (fun ω ↦ lmmseEstimator τ σnSq R (x ω)) :=
    stronglyMeasurable_iff_measurable.mpr
      ((measurable_lmmseEstimator τ σnSq R).comp (Measurable.of_comap_le le_rfl))
  have h_ae_ce : (fun ω ↦ lmmseEstimator τ σnSq R (x ω)) =ᵐ[P]
      P[h | MeasurableSpace.comap x inferInstance] := by
    have hsub := condExp_sub (hh_mem.integrable one_le_two) (hgx_mem.integrable one_le_two)
      (MeasurableSpace.comap x inferInstance)
    have hself := condExp_of_stronglyMeasurable (μ := P) hx_meas.comap_le hgx_sm
      (hgx_mem.integrable one_le_two)
    have he_def : e = h - fun ω ↦ lmmseEstimator τ σnSq R (x ω) := rfl
    filter_upwards [he_cond, hsub] with ω hω1 hω2
    rw [← he_def] at hω2
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) =
        P[h | MeasurableSpace.comap x inferInstance] ω - lmmseEstimator τ σnSq R (x ω) := by
      have h3 := hω1.symm.trans hω2
      simpa only [Pi.zero_apply, Pi.sub_apply, hself] using h3
    exact (sub_eq_zero.mp h0.symm).symm
  have hh_cov : ∀ i j : Fin d, ∫ ω, h ω i * h ω j ∂P = R i j :=
    secondMoment_eq_of_hasLaw_multivariateGaussian_zero hR hh
  have hn_cov : ∀ i j : Fin d, ∫ ω, n ω i * n ω j ∂P = if i = j then σnSq else 0 := by
    intro i j
    rw [secondMoment_eq_of_hasLaw_multivariateGaussian_zero hS₂ hn i j]
    simp [Matrix.smul_apply, Matrix.one_apply]
  have hhn_unc : ∀ i j : Fin d, ∫ ω, h ω i * n ω j ∂P = 0 :=
    uncorr_of_indepFun_hasLaw_multivariateGaussian_zero hh hn hind
  have hmse_lmmse :
      mseLoss P x h (lmmseEstimator τ σnSq R) = (R * (1 + σnSq⁻¹ • R)⁻¹).trace :=
    (lmmseEstimator_mse_eq_trace hh_mem hn_mem hτ hσ hR hh_cov hn_cov hhn_unc).1
  have hmse_mmse :
      mseLoss P x h (mmseEstimator P x h) = mseLoss P x h (lmmseEstimator τ σnSq R) := by
    have horth := orthogonal_principle_of_ae_eq_condExp hx_meas hh_mem h_ae_ce
      (measurable_mmseEstimator P x h) (memLp_mmseEstimator_comp hh_mem)
    have hzero : ∫ ω, ‖mmseEstimator P x h (x ω) - lmmseEstimator τ σnSq R (x ω)‖ ^ 2 ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h_ae_ce] with ω hω
      rw [mmseEstimator_apply_eq_condExp, ← hω, sub_self, norm_zero]
      simp
    rw [horth, hzero, zero_add]
  exact ⟨h_ae_ce, hmse_lmmse, hmse_mmse⟩

/-- **Standing hypotheses non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with `\tau = 1`,
`\sigma_n^2 = 1`, and `R = I_2`, independent centered Gaussian channel and noise vectors jointly
inhabit all §2 linear-channel and Gaussian MMSE/LMMSE hypotheses with
`0 < J_{\mathrm{MMSE}} = J_{\mathrm{LMMSE}} = 1 < 2 = J_{\mathrm{LS}}`. -/
theorem standing_hypotheses_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h n : Ω → EuclideanSpace ℝ (Fin 2)),
      Measurable h ∧ Measurable n ∧ MemLp h 2 P ∧ MemLp n 2 P ∧
      HasLaw h (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P ∧
      HasLaw n (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P ∧
      IndepFun h n P ∧
      0 < mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (mmseEstimator P (fun ω ↦ (1 : ℝ) • h ω + n ω) h) ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
        (mmseEstimator P (fun ω ↦ (1 : ℝ) • h ω + n ω) h) = 1 ∧
      mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h (lsEstimator 1) = 2 := by
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := μ₀.prod μ₀
  let h : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Prod.fst
  let n : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    Prod.snd
  have hfst : HasLaw h μ₀ P := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hsnd : HasLaw n μ₀ P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hind : IndepFun h n P := (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hmem_h_map : MemLp id 2 (P.map h) := hfst.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_n_map : MemLp id 2 (P.map n) := hsnd.map_eq.symm ▸ IsGaussian.memLp_two_id
  have hmem_h : MemLp h 2 P := hmem_h_map.comp_of_map hfst.aemeasurable
  have hmem_n : MemLp n 2 P := hmem_n_map.comp_of_map hsnd.aemeasurable
  have hpsd1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    (Matrix.PosDef.one (R := ℝ) (n := Fin 2)).posSemidef
  have hgauss := gaussian_condExp_eq_lmmse (hτ := (by norm_num : (1 : ℝ) ^ 2 = 1))
    (hσ := zero_lt_one) hpsd1 hfst (by simpa only [one_smul] using hsnd) hind
    measurable_fst measurable_snd
  have hinv2 : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (1 / 2 : ℝ) • 1 := by
    rw [inv_one, one_smul]
    apply Matrix.inv_eq_right_inv
    have hadd : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • 1 := by
      rw [← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
    norm_num
  have hmmse_eq : mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h
      (mmseEstimator P (fun ω ↦ (1 : ℝ) • h ω + n ω) h) = 1 := by
    rw [hgauss.2.2, hgauss.2.1, hinv2, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    norm_num
  have hh_cov : ∀ i j : Fin 2, ∫ ω, h ω i * h ω j ∂P = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j :=
    secondMoment_eq_of_hasLaw_multivariateGaussian_zero hpsd1 hfst
  have hn_cov : ∀ i j : Fin 2,
      ∫ ω, n ω i * n ω j ∂P = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [secondMoment_eq_of_hasLaw_multivariateGaussian_zero hpsd1 hsnd i j]
    simp [Matrix.one_apply]
  have hunc : ∀ i j : Fin 2, ∫ ω, h ω i * n ω j ∂P = 0 :=
    uncorr_of_indepFun_hasLaw_multivariateGaussian_zero hfst hsnd hind
  have hls_eq : mseLoss P (fun ω ↦ (1 : ℝ) • h ω + n ω) h (lsEstimator 1) = 2 := by
    rw [lsEstimator_mse hmem_h hmem_n (by norm_num : (1 : ℝ) ^ 2 = 1) hh_cov hn_cov hunc]
    norm_num
  refine ⟨EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), inferInstance, P,
    inferInstance, h, n, measurable_fst, measurable_snd, hmem_h, hmem_n, hfst,
    by simpa only [one_smul] using hsnd, hind, ?_, hmmse_eq, hls_eq⟩
  linarith

end GaussianEquivalence

end Papers.arxiv_1911_01918
