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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Linear Inverse Problem Models, Equations (1)–(4), and Tikhonov Initialization

Formalization of the linear degradation model, quadratic data-fidelity functional, MAP and
latent-space CSGM objectives, Bayes prior factorization, and Section 3.3 regularized
pseudo-inverse initialization from Sections 1, 2.1, and 3.3 of Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, *Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

## Main declarations

* `Papers.arxiv_1911_06379.LinearDegradationModel`: linear inverse problem model
  $y = A x + \text{noise}$ on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with
  noise standard deviation $\sigma > 0$.
* `Papers.arxiv_1911_06379.LinearDegradationModel.dataFidelity`,
  `Papers.arxiv_1911_06379.LinearDegradationModel.mapObjective`,
  `Papers.arxiv_1911_06379.LinearDegradationModel.boraLatentObjective`,
  `Papers.arxiv_1911_06379.prior_eq_mul_div_posterior`: Equations (1)–(4).
* `Papers.arxiv_1911_06379.tikhonovObjective`, `Papers.arxiv_1911_06379.tikhonovOperator`,
  `Papers.arxiv_1911_06379.regPseudoInverse`: Section 3.3 regularized pseudo-inverse
  $x_0 = (A^T A + \varepsilon I)^{-1} A^T y$ and unique optimality via `Matrix.tikhonovObjective`
  and `Matrix.tikhonovMatrix`.

## Source correspondence

* Section 1, Eq. (1) (`eq:data-term`, `body.tex:8–10`) ↔
  `Papers.arxiv_1911_06379.LinearDegradationModel`,
  `Papers.arxiv_1911_06379.LinearDegradationModel.dataFidelity`.
* Section 1, Eq. (2) (`eq:MAP`, `body.tex:12–14`) ↔
  `Papers.arxiv_1911_06379.LinearDegradationModel.mapObjective`,
  `Papers.arxiv_1911_06379.LinearDegradationModel.isMaxOn_exp_neg_mapObjective_iff_isMinOn`.
* Section 1, Eq. (3) (`eq:Bora`, `body.tex:38–44`) ↔
  `Papers.arxiv_1911_06379.LinearDegradationModel.boraLatentObjective`,
  `Papers.arxiv_1911_06379.LinearDegradationModel.isMinOn_image_boraLatentObjective_iff`.
* Section 2.1, Eq. (4) (`eq:approx-prior`, `body.tex:78–82`) ↔
  `Papers.arxiv_1911_06379.prior_eq_mul_div_posterior`.
* Section 3.3 (`body.tex:360`) ↔ `Papers.arxiv_1911_06379.tikhonovObjective`,
  `Papers.arxiv_1911_06379.regPseudoInverse`,
  `Papers.arxiv_1911_06379.regPseudoInverse_eq_tikhonovMatrix`,
  `Papers.arxiv_1911_06379.isMinOn_univ_tikhonovObjective_iff`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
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

/-- Any strictly positive-definite continuous linear endomorphism on `EuclideanSpace ℝ (Fin n)`
is injective. -/
theorem injective_of_pos_le_inner {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, T u⟫) :
    Function.Injective T.toLinearMap := by
  obtain ⟨c, hc, hle⟩ := hT
  intro u₁ u₂ hu
  have hsub : T (u₁ - u₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hu
  have h1 : c * ‖u₁ - u₂‖ ^ 2 ≤ 0 := by simpa [hsub] using hle (u₁ - u₂)
  have h2 : ‖u₁ - u₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hc
  have h3 : ‖u₁ - u₂‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h3))

/-! ### Section 1: Linear Degradation Model, Equations (1)–(4), and Regularized Pseudo-Inverse -/

/-- Linear degradation model $y = A x + \text{noise}$ for an inverse problem estimating a signal
$x \in \mathbb{R}^n$ from degraded measurements $y \in \mathbb{R}^m$ with Gaussian noise standard
deviation $\sigma > 0$ (Section 1, Equation (1), `eq:data-term`, `body.tex:8–10`). -/
@[ext]
structure LinearDegradationModel (n m : ℕ) where
  /-- Forward linear degradation operator $A : \mathbb{R}^n \to \mathbb{R}^m$. -/
  A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)
  /-- Observed degraded measurement vector $y \in \mathbb{R}^m$. -/
  y : EuclideanSpace ℝ (Fin m)
  /-- Noise standard deviation $\sigma > 0$. -/
  σ : ℝ
  /-- Strict positivity of the noise standard deviation $\sigma$. -/
  σ_pos : 0 < σ

section LinearDegradationModel

variable {n m : ℕ} (M : LinearDegradationModel n m)

theorem LinearDegradationModel.σ_ne_zero : M.σ ≠ 0 := M.σ_pos.ne'

theorem LinearDegradationModel.sq_σ_pos : 0 < M.σ ^ 2 := sq_pos_of_pos M.σ_pos

theorem LinearDegradationModel.two_mul_sq_σ_pos : 0 < 2 * M.σ ^ 2 := mul_pos two_pos M.sq_σ_pos

/-- Matrix representation of the forward operator $M.A$ in the canonical Euclidean basis. -/
@[expose] noncomputable def LinearDegradationModel.matrix : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm M.A.toLinearMap

theorem LinearDegradationModel.matrix_def :
    M.matrix = Matrix.toEuclideanLin.symm M.A.toLinearMap := rfl

@[simp]
theorem LinearDegradationModel.matrix_toEuclideanLin_apply (x : EuclideanSpace ℝ (Fin n)) :
    M.matrix.toEuclideanLin x = M.A x := by
  rw [matrix_def, Matrix.toEuclideanLin.apply_symm_apply]
  rfl

theorem LinearDegradationModel.conjTranspose_matrix_toEuclideanLin_apply
    (y : EuclideanSpace ℝ (Fin m)) :
    M.matrixᴴ.toEuclideanLin y = M.A.adjoint y := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    M.matrix_toEuclideanLin_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic negative log-likelihood data-fidelity functional
$F_{\mathrm{data}}(x, y) = \frac{1}{2\sigma^2}\|A x - y\|^2$ (Equation (1), `eq:data-term`,
`body.tex:8–10`). -/
@[expose] noncomputable def LinearDegradationModel.dataFidelity
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * M.σ ^ 2)) * ‖M.A x - M.y‖ ^ 2

theorem LinearDegradationModel.dataFidelity_def (x : EuclideanSpace ℝ (Fin n)) :
    M.dataFidelity x = (1 / (2 * M.σ ^ 2)) * ‖M.A x - M.y‖ ^ 2 := rfl

/-- The quadratic data-fidelity functional $F_{\mathrm{data}}(x, y)$ is globally nonnegative. -/
theorem LinearDegradationModel.dataFidelity_nonneg (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ M.dataFidelity x := by
  rw [dataFidelity_def]; positivity

/-- The quadratic data-fidelity functional $x \mapsto F_{\mathrm{data}}(x, y)$ is continuous. -/
theorem LinearDegradationModel.continuous_dataFidelity :
    Continuous M.dataFidelity := by
  unfold dataFidelity; fun_prop

/-- The quadratic data-fidelity functional $x \mapsto F_{\mathrm{data}}(x, y)$ is continuously
differentiable ($C^1$). -/
theorem LinearDegradationModel.contDiff_dataFidelity :
    ContDiff ℝ 1 M.dataFidelity := by
  have h : M.dataFidelity = fun x ↦ (1 / (2 * M.σ ^ 2)) * ‖M.A x - M.y‖ ^ 2 := rfl
  rw [h]
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp (M.A.contDiff.sub contDiff_const))

/-- The quadratic data-fidelity functional $x \mapsto F_{\mathrm{data}}(x, y)$ is convex on
$\mathbb{R}^n$ (Section 1, Equation (1), `eq:data-term`, `body.tex:8–10`). -/
theorem LinearDegradationModel.convexOn_dataFidelity :
    ConvexOn ℝ Set.univ M.dataFidelity := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [dataFidelity_def, smul_eq_mul]
  have hid := norm_affine_combo_sq_add_mul_norm_sub_sq M.A M.y x₁ x₂ hab
  have hle : ‖M.A (a • x₁ + b • x₂) - M.y‖ ^ 2 ≤
      a * ‖M.A x₁ - M.y‖ ^ 2 + b * ‖M.A x₂ - M.y‖ ^ 2 := by
    have hnn : 0 ≤ a * b * ‖M.A (x₁ - x₂)‖ ^ 2 := by positivity
    linarith
  have hσ : 0 ≤ 1 / (2 * M.σ ^ 2) := by have := M.two_mul_sq_σ_pos; positivity
  calc
    (1 / (2 * M.σ ^ 2)) * ‖M.A (a • x₁ + b • x₂) - M.y‖ ^ 2
      ≤ (1 / (2 * M.σ ^ 2)) * (a * ‖M.A x₁ - M.y‖ ^ 2 + b * ‖M.A x₂ - M.y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hσ
    _ = a * ((1 / (2 * M.σ ^ 2)) * ‖M.A x₁ - M.y‖ ^ 2) +
          b * ((1 / (2 * M.σ ^ 2)) * ‖M.A x₂ - M.y‖ ^ 2) := by ring

/-- Maximum a posteriori (MAP) variational objective
$x \mapsto F_{\mathrm{data}}(x, y) + G_{\mathrm{prior}}(x)$ (Equation (2), `eq:MAP`,
`body.tex:12–14`). -/
@[expose] noncomputable def LinearDegradationModel.mapObjective
    (Gprior : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  M.dataFidelity x + Gprior x

theorem LinearDegradationModel.mapObjective_def (Gprior : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    M.mapObjective Gprior x = M.dataFidelity x + Gprior x := rfl

/-- Maximizing the unnormalized posterior density $\exp(-(F_{\mathrm{data}}(x, y) +
G_{\mathrm{prior}}(x)))$ over a set $s$ is equivalent to minimizing the MAP variational objective
$F_{\mathrm{data}}(x, y) + G_{\mathrm{prior}}(x)$ over $s$ (Equation (2), `eq:MAP`,
`body.tex:12–14`). -/
theorem LinearDegradationModel.isMaxOn_exp_neg_mapObjective_iff_isMinOn
    (Gprior : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (fun x' ↦ Real.exp (-(M.dataFidelity x' + Gprior x'))) s x ↔
      IsMinOn (M.mapObjective Gprior) s x := by
  simp only [IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter, eventually_principal, mapObjective_def,
    Real.exp_le_exp, neg_le_neg_iff]

/-- Latent-space MAP objective $z \mapsto F_{\mathrm{data}}(G(z), y) + \frac{1}{2}\|z\|^2$ for a
deterministic generator $G : \mathbb{R}^k \to \mathbb{R}^n$ with standard Gaussian latent prior
$Z \sim \mathcal{N}(0, I_k)$ (Equation (3), `eq:Bora`, `body.tex:38–44`). -/
@[expose] noncomputable def LinearDegradationModel.boraLatentObjective {k : ℕ}
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  M.dataFidelity (G z) + (1 / 2 : ℝ) * ‖z‖ ^ 2

theorem LinearDegradationModel.boraLatentObjective_def {k : ℕ}
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    M.boraLatentObjective G z = M.dataFidelity (G z) + (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

/-- Equivalence between minimizing
$x' \mapsto F_{\mathrm{data}}(x', y) + \frac{1}{2}\|G^{-1}(x')\|^2$ over the generator range
$\mathrm{range}(G)$ at $x = G(z)$ and minimizing the latent-space Bora objective
$z' \mapsto F_{\mathrm{data}}(G(z'), y) + \frac{1}{2}\|z'\|^2$ over $\mathbb{R}^k$ at $z$ when
$G^{-1} \circ G = \mathrm{id}$ (Equation (3), `eq:Bora`, `body.tex:38–44`). -/
theorem LinearDegradationModel.isMinOn_image_boraLatentObjective_iff {k : ℕ}
    (G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (Ginv : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (hGinv : Function.LeftInverse Ginv G) (z : EuclideanSpace ℝ (Fin k)) :
    IsMinOn (fun x' ↦ M.dataFidelity x' + (1 / 2 : ℝ) * ‖Ginv x'‖ ^ 2) (Set.range G) (G z) ↔
      IsMinOn (M.boraLatentObjective G) Set.univ z := by
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_range, Set.mem_univ,
    boraLatentObjective_def, forall_exists_index, forall_apply_eq_imp_iff, true_implies]
  simp_rw [hGinv _]

/-- Bayes' rule identity expressing the marginal prior $p_X(x) = \frac{p_\theta(x \mid z) p_Z(z)}
{p(z \mid x)}$ from the joint density factorization $p_\theta(x \mid z) p_Z(z) = p(z \mid x) p_X(x)$
when $p(z \mid x) \ne 0$ (Equation (4), `eq:approx-prior`, `body.tex:78–82`). -/
theorem prior_eq_mul_div_posterior {pX pTheta pZ pZGivenX : ℝ} (hpos : pZGivenX ≠ 0)
    (hJoint : pTheta * pZ = pZGivenX * pX) :
    pX = (pTheta * pZ) / pZGivenX := by
  rw [hJoint, mul_div_cancel_left₀ pX hpos]

/-! ### Section 3.3: Regularized Pseudo-Inverse Initialization via `Matrix.tikhonov*` -/

/-- Tikhonov-regularized least-squares functional
$x \mapsto \frac{1}{2}\|A x - y\|^2 + \frac{\varepsilon}{2}\|x\|^2$ whose unique minimizer is the
regularized pseudo-inverse initialization $x_0 = (A^T A + \varepsilon I)^{-1} A^T y$
(Section 3.3, line 360). -/
@[expose] noncomputable def tikhonovObjective (M : LinearDegradationModel n m) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖M.A x - M.y‖ ^ 2 + (ε / 2) * ‖x‖ ^ 2

theorem tikhonovObjective_def (M : LinearDegradationModel n m) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective M ε x = (1 / 2 : ℝ) * ‖M.A x - M.y‖ ^ 2 + (ε / 2) * ‖x‖ ^ 2 := rfl

/-- Bridge between `tikhonovObjective` and `Matrix.tikhonovObjective`
(`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`). -/
theorem tikhonovObjective_eq_half_matrix (M : LinearDegradationModel n m) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective M ε x = (1 / 2 : ℝ) * M.matrix.tikhonovObjective M.y ε x := by
  rw [tikhonovObjective_def, Matrix.tikhonovObjective_def, M.matrix_toEuclideanLin_apply]
  ring

/-- The continuous linear operator $A^T A + \varepsilon I$ on $\mathbb{R}^n$ appearing in the
regularized pseudo-inverse $(A^T A + \varepsilon I)^{-1} A^T y$ (Section 3.3, line 360). -/
@[expose] noncomputable def tikhonovCLM (M : LinearDegradationModel n m) (ε : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  M.A.adjoint.comp M.A + ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))

@[simp]
theorem tikhonovCLM_apply (M : LinearDegradationModel n m) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovCLM M ε x = M.A.adjoint (M.A x) + ε • x := rfl

/-- Exact quadratic-form evaluation $\langle u, (A^T A + \varepsilon I) u \rangle =
\|A u\|^2 + \varepsilon \|u\|^2$. -/
theorem inner_tikhonovCLM_self (M : LinearDegradationModel n m) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, tikhonovCLM M ε u⟫ = ‖M.A u‖ ^ 2 + ε * ‖u‖ ^ 2 := by
  rw [tikhonovCLM_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Quadratic-form lower bound
$\varepsilon \|u\|^2 \le \langle u, (A^T A + \varepsilon I) u \rangle$
for all $u \in \mathbb{R}^n$ (Section 3.3, `body.tex:360`). -/
theorem mul_norm_sq_le_inner_tikhonovCLM (M : LinearDegradationModel n m) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ε * ‖u‖ ^ 2 ≤ ⟪u, tikhonovCLM M ε u⟫ := by
  rw [inner_tikhonovCLM_self]; linarith [sq_nonneg ‖M.A u‖]

/-- For $\varepsilon > 0$, $A^T A + \varepsilon I$ is a continuous linear equivalence on
$\mathbb{R}^n$ (Section 3.3, line 360). -/
@[expose] noncomputable def tikhonovOperator (M : LinearDegradationModel n m) (ε : ℝ)
    (hε : 0 < ε) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hinj : Function.Injective (tikhonovCLM M ε).toLinearMap :=
    injective_of_pos_le_inner (tikhonovCLM M ε) ⟨ε, hε, mul_norm_sq_le_inner_tikhonovCLM M ε⟩
  (LinearEquiv.ofBijective (tikhonovCLM M ε).toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

@[simp]
theorem tikhonovOperator_apply (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovOperator M ε hε x = tikhonovCLM M ε x := rfl

/-- Applying `tikhonovCLM M ε` to `(tikhonovOperator M ε hε).symm v` recovers `v`. -/
theorem tikhonovCLM_tikhonovOperator_symm (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin n)) :
    tikhonovCLM M ε ((tikhonovOperator M ε hε).symm v) = v :=
  (tikhonovOperator M ε hε).apply_symm_apply v

/-- Regularized pseudo-inverse initialization
$x_0 = A^\dagger y = (A^T A + \varepsilon I)^{-1} A^T y$ for image restoration
(Section 3.3, line 360). -/
@[expose] noncomputable def regPseudoInverse (M : LinearDegradationModel n m) (ε : ℝ)
    (hε : 0 < ε) :
    EuclideanSpace ℝ (Fin n) :=
  (tikhonovOperator M ε hε).symm (M.A.adjoint M.y)

theorem regPseudoInverse_def (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε) :
    regPseudoInverse M ε hε = (tikhonovOperator M ε hε).symm (M.A.adjoint M.y) := rfl

/-- The regularized pseudo-inverse solves the normal equation
$(A^T A + \varepsilon I) x_0 = A^T y$. -/
theorem tikhonovCLM_regPseudoInverse (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε) :
    tikhonovCLM M ε (regPseudoInverse M ε hε) = M.A.adjoint M.y :=
  (tikhonovOperator M ε hε).apply_symm_apply (M.A.adjoint M.y)

/-- Exact identification of `regPseudoInverse M ε hε` with the canonical
`Matrix.tikhonovMatrix` action `(M.matrix.tikhonovMatrix ε).toEuclideanLin M.y`. -/
theorem regPseudoInverse_eq_tikhonovMatrix (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε) :
    regPseudoInverse M ε hε = (M.matrix.tikhonovMatrix ε).toEuclideanLin M.y := by
  set x₀ := (M.matrix.tikhonovMatrix ε).toEuclideanLin M.y
  have hstat := Matrix.tikhonovMatrix_stationary_eq M.matrix M.y hε
  dsimp only at hstat
  change M.matrixᴴ.toEuclideanLin (M.matrix.toEuclideanLin x₀ - M.y) + ε • x₀ = 0 at hstat
  rw [map_sub, M.matrix_toEuclideanLin_apply,
    M.conjTranspose_matrix_toEuclideanLin_apply, M.conjTranspose_matrix_toEuclideanLin_apply]
    at hstat
  have hop : tikhonovOperator M ε hε x₀ = M.A.adjoint M.y := by
    rw [tikhonovOperator_apply, tikhonovCLM_apply]
    calc
      M.A.adjoint (M.A x₀) + ε • x₀
        = (M.A.adjoint (M.A x₀) - M.A.adjoint M.y + ε • x₀) + M.A.adjoint M.y := by abel
      _ = 0 + M.A.adjoint M.y := by rw [hstat]
      _ = M.A.adjoint M.y := zero_add _
  exact ((tikhonovOperator M ε hε).eq_symm_apply.mpr hop).symm

/-- Completion of the square for the Tikhonov objective around `regPseudoInverse M ε hε`, deduced
directly from `Matrix.tikhonovObjective_sub_tikhonovMatrix`. -/
theorem tikhonovObjective_sub_regPseudoInverse (M : LinearDegradationModel n m) (ε : ℝ)
    (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    tikhonovObjective M ε x - tikhonovObjective M ε (regPseudoInverse M ε hε) =
      (1 / 2 : ℝ) * ‖M.A (x - regPseudoInverse M ε hε)‖ ^ 2 +
        (ε / 2) * ‖x - regPseudoInverse M ε hε‖ ^ 2 := by
  rw [tikhonovObjective_eq_half_matrix, tikhonovObjective_eq_half_matrix,
    regPseudoInverse_eq_tikhonovMatrix M ε hε]
  have hid := Matrix.tikhonovObjective_sub_tikhonovMatrix M.matrix M.y hε x
  dsimp only at hid
  rw [← mul_sub, hid, map_sub, M.matrix_toEuclideanLin_apply, M.matrix_toEuclideanLin_apply,
    ← map_sub]
  ring

/-- The regularized pseudo-inverse $x_0 = (A^T A + \varepsilon I)^{-1} A^T y$ is the unique global
minimizer of the Tikhonov objective on $\mathbb{R}^n$ for $\varepsilon > 0$. -/
theorem isMinOn_univ_tikhonovObjective_iff (M : LinearDegradationModel n m) (ε : ℝ) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (tikhonovObjective M ε) Set.univ x ↔ x = regPseudoInverse M ε hε := by
  rw [regPseudoInverse_eq_tikhonovMatrix M ε hε]
  simp only [IsMinOn, IsMinFilter, eventually_principal, Set.mem_univ, true_implies,
    tikhonovObjective_eq_half_matrix]
  have hleast := Matrix.isLeast_tikhonovObjective M.matrix M.y hε
  constructor
  · intro h
    have hle : M.matrix.tikhonovObjective M.y ε x ≤
        M.matrix.tikhonovObjective M.y ε ((M.matrix.tikhonovMatrix ε).toEuclideanLin M.y) := by
      have h0 := h ((M.matrix.tikhonovMatrix ε).toEuclideanLin M.y)
      linarith
    have hge : M.matrix.tikhonovObjective M.y ε ((M.matrix.tikhonovMatrix ε).toEuclideanLin M.y) ≤
        M.matrix.tikhonovObjective M.y ε x :=
      hleast.2 ⟨x, rfl⟩
    exact (Matrix.tikhonovObjective_eq_iff M.matrix M.y hε x).mp (le_antisymm hle hge)
  · rintro rfl x'
    exact mul_le_mul_of_nonneg_left (hleast.2 ⟨x', rfl⟩) (by positivity)

end LinearDegradationModel

end Papers.arxiv_1911_06379
