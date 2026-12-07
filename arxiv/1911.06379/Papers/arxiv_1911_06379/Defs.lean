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

public import Papers.arxiv_1911_06379.InverseModel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Gaussian VAE Models, Couplings, and Joint Posterior Objectives $J_1$ and $J_2$

Formalization of the Gaussian VAE decoder $p_\theta(x \mid z)$ and encoder $q_\phi(z \mid x)$,
their Section 3.1 isotropic and diagonal specializations, matrix positive-definiteness and
`TauCeti.Probability.multivariateGaussianPDFReal` density bridges, coupling terms $H_\theta$ and
$K_\phi$, and exact/approximate joint posterior energies $J_1$ and $J_2$ from Section 2.1 and
Section 3.1 of Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior* (`arXiv:1911.06379v1`).

## Main declarations

* `Papers.arxiv_1911_06379.GaussianDecoder`,
  `Papers.arxiv_1911_06379.isotropicGaussianDecoder`,
  `Papers.arxiv_1911_06379.GaussianDecoder.covMatrix`,
  `Papers.arxiv_1911_06379.GaussianDecoder.coupling`,
  `Papers.arxiv_1911_06379.jpmapEnergy1`: Gaussian decoder, exact coupling $H_\theta(x, z)$,
  exact energy $J_1(x, z)$ (Equations (5)–(7), `eq:JPMAP`, `body.tex:84–95`), and
  `TauCeti.Probability.multivariateGaussianPDFReal` density bridge.
* `Papers.arxiv_1911_06379.GaussianEncoder`,
  `Papers.arxiv_1911_06379.diagCLE`, `Papers.arxiv_1911_06379.diagonalGaussianEncoder`,
  `Papers.arxiv_1911_06379.GaussianEncoder.covMatrix`,
  `Papers.arxiv_1911_06379.GaussianEncoder.coupling`,
  `Papers.arxiv_1911_06379.jpmapEnergy2`: Gaussian encoder, approximate coupling $K_\phi(x, z)$,
  and approximate energy $J_2(x, z)$ (Equations (10)–(13), `eq:autoencoder-approx`,
  `eq:JPMAPapprox`, `body.tex:115–129`).

## Source correspondence

* Section 2.1, Eqs. (5)–(7) (`eq:JPMAP`, `body.tex:84–95`) ↔
  `Papers.arxiv_1911_06379.GaussianDecoder`, `Papers.arxiv_1911_06379.GaussianDecoder.coupling`,
  `Papers.arxiv_1911_06379.jpmapEnergy1`.
* Section 2.1, Eqs. (10)–(13) (`eq:autoencoder-approx`, `eq:JPMAPapprox`, `body.tex:115–129`) ↔
  `Papers.arxiv_1911_06379.GaussianEncoder`,
  `Papers.arxiv_1911_06379.GaussianEncoder.coupling`,
  `Papers.arxiv_1911_06379.jpmapEnergy2`,
  `Papers.arxiv_1911_06379.jpmapEnergy1_eq_jpmapEnergy2_iff`.
* Section 3.1 (`body.tex:277–285`) ↔ `Papers.arxiv_1911_06379.isotropicGaussianDecoder`,
  `Papers.arxiv_1911_06379.diagonalGaussianEncoder`.

## Formalization Notes

* Equation (6) (`eq:JPMAP`, `body.tex:88`) absorbs the standard normal latent constant
  $\frac{k}{2}\log(2\pi)$ from $-\log p_Z(z) = \frac{1}{2}\|z\|^2 + \frac{k}{2}\log(2\pi)$ when
  expressing $J_1(x, z)$, tracked explicitly in
  `Papers.arxiv_1911_06379.exp_neg_jpmapEnergy1_eq_density_prod`.
-/

public section

open Filter Matrix Metric Set Topology WithLp
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1911_06379

/-! ### Gaussian Decoder and Exact Objective $J_1$ (Equations (5)–(7)) -/

/-- Gaussian VAE decoder $p_\theta(x \mid z) = \mathcal{N}(x; \mu_\theta(z), \Sigma_\theta(z))$ with
continuous mean $\mu_\theta : \mathbb{R}^k \to \mathbb{R}^n$ and continuous symmetric invertible
covariance square root $\Sigma_\theta^{1/2}(z)$ (Section 2.1, Equations (7)–(8), and
Section 3.1). -/
@[ext]
structure GaussianDecoder (n k : ℕ) where
  /-- Decoder mean mapping $\mu_\theta : \mathbb{R}^k \to \mathbb{R}^n$. -/
  μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)
  /-- Continuity of the decoder mean mapping $\mu_\theta$. -/
  continuous_μ : Continuous μ
  /-- Symmetric positive-definite square root $\Sigma_\theta^{1/2}(z)$ of the decoder covariance. -/
  covHalf : EuclideanSpace ℝ (Fin k) →
    (EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
  /-- Symmetry (self-adjointness) of $\Sigma_\theta^{1/2}(z)$ for each $z \in \mathbb{R}^k$. -/
  isSymm_covHalf : ∀ z u v, ⟪covHalf z u, v⟫ = ⟪u, covHalf z v⟫
  /-- Continuity of $z \mapsto \Sigma_\theta^{1/2}(z)$ in the operator norm topology. -/
  continuous_covHalf : Continuous (fun z ↦ (covHalf z :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
  /-- Continuity of $z \mapsto \Sigma_\theta^{-1/2}(z)$ in the operator norm topology. -/
  continuous_covInvHalf : Continuous (fun z ↦ ((covHalf z).symm :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))

section GaussianDecoder

variable {n m k : ℕ} (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)

/-- Decoder covariance operator $\Sigma_\theta(z) = \Sigma_\theta^{1/2}(z)^2$ as a continuous
linear equivalence on $\mathbb{R}^n$. -/
@[expose] noncomputable def GaussianDecoder.cov (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (dec.covHalf z).trans (dec.covHalf z)

theorem GaussianDecoder.cov_def (z : EuclideanSpace ℝ (Fin k)) :
    dec.cov z = (dec.covHalf z).trans (dec.covHalf z) := rfl

@[simp]
theorem GaussianDecoder.cov_apply (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    dec.cov z u = dec.covHalf z (dec.covHalf z u) := rfl

/-- Inverse covariance square root $\Sigma_\theta^{-1/2}(z) = (\Sigma_\theta^{1/2}(z))^{-1}$. -/
@[expose] noncomputable def GaussianDecoder.covInvHalf (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (dec.covHalf z).symm

theorem GaussianDecoder.covInvHalf_def (z : EuclideanSpace ℝ (Fin k)) :
    dec.covInvHalf z = (dec.covHalf z).symm := rfl

@[simp]
theorem GaussianDecoder.covHalf_covInvHalf (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    dec.covHalf z (dec.covInvHalf z u) = u :=
  (dec.covHalf z).apply_symm_apply u

@[simp]
theorem GaussianDecoder.covInvHalf_covHalf (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    dec.covInvHalf z (dec.covHalf z u) = u :=
  (dec.covHalf z).symm_apply_apply u

/-- Decoder precision (inverse covariance) operator $\Sigma_\theta^{-1}(z) =
(\Sigma_\theta(z))^{-1}$. -/
@[expose] noncomputable def GaussianDecoder.covInv (z : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (dec.cov z).symm

theorem GaussianDecoder.covInv_def (z : EuclideanSpace ℝ (Fin k)) :
    dec.covInv z = (dec.cov z).symm := rfl

@[simp]
theorem GaussianDecoder.covInv_apply (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    dec.covInv z u = dec.covInvHalf z (dec.covInvHalf z u) := rfl

/-- Determinant $\det \Sigma_\theta(z)$ of the decoder covariance operator. -/
@[expose] noncomputable def GaussianDecoder.covDet (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  LinearMap.det (dec.cov z).toLinearMap

theorem GaussianDecoder.covDet_def (z : EuclideanSpace ℝ (Fin k)) :
    dec.covDet z = LinearMap.det (dec.cov z).toLinearMap := rfl

theorem GaussianDecoder.covDet_eq_sq (z : EuclideanSpace ℝ (Fin k)) :
    dec.covDet z =
      ((dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det) ^ 2 := by
  change LinearMap.det ((dec.covHalf z).toLinearMap.comp (dec.covHalf z).toLinearMap) = _
  rw [LinearMap.det_comp, sq]; rfl

/-- Strict positivity $\det \Sigma_\theta(z) > 0$ for all $z \in \mathbb{R}^k$. -/
theorem GaussianDecoder.covDet_pos (z : EuclideanSpace ℝ (Fin k)) :
    0 < dec.covDet z := by
  rw [dec.covDet_eq_sq]
  apply sq_pos_of_ne_zero
  intro h0
  have hmul : LinearMap.det (dec.covHalf z).toLinearMap *
      LinearMap.det (dec.covHalf z).symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (dec.covHalf z).toLinearMap.comp (dec.covHalf z).symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro u
      exact (dec.covHalf z).apply_symm_apply u
    rw [hcomp, LinearMap.det_id]
  change LinearMap.det (dec.covHalf z).toLinearMap = 0 at h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

theorem GaussianDecoder.covDet_ne_zero (z : EuclideanSpace ℝ (Fin k)) :
    dec.covDet z ≠ 0 :=
  (dec.covDet_pos z).ne'

/-- Continuity of $z \mapsto \det \Sigma_\theta(z)$. -/
theorem GaussianDecoder.continuous_covDet :
    Continuous dec.covDet := by
  have h : dec.covDet = fun z ↦
      ((dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det) ^ 2 :=
    funext dec.covDet_eq_sq
  rw [h]
  exact (ContinuousLinearMap.continuous_det.comp dec.continuous_covHalf).pow 2

/-- Infimal determinant $\inf_{z \in \mathbb{R}^k} \det \Sigma_\theta(z)$ of the decoder
covariance. -/
@[expose] noncomputable def GaussianDecoder.detLowerBound : ℝ :=
  ⨅ z, dec.covDet z

theorem GaussianDecoder.detLowerBound_le (z : EuclideanSpace ℝ (Fin k)) :
    dec.detLowerBound ≤ dec.covDet z :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun w ↦ (dec.covDet_pos w).le⟩ z

/-- Symmetry (self-adjointness) of $\Sigma_\theta^{-1/2}(z)$. -/
theorem GaussianDecoder.isSymm_covInvHalf (z : EuclideanSpace ℝ (Fin k))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪dec.covInvHalf z u, v⟫ = ⟪u, dec.covInvHalf z v⟫ := by
  have hv : v = dec.covHalf z (dec.covInvHalf z v) :=
    ((dec.covHalf z).apply_symm_apply v).symm
  nth_rw 1 [hv]
  rw [← dec.isSymm_covHalf z (dec.covInvHalf z u) (dec.covInvHalf z v)]
  change ⟪dec.covHalf z ((dec.covHalf z).symm u), dec.covInvHalf z v⟫ = _
  rw [(dec.covHalf z).apply_symm_apply u]

/-- Symmetry (self-adjointness) of $\Sigma_\theta(z)$. -/
theorem GaussianDecoder.isSymm_cov (z : EuclideanSpace ℝ (Fin k))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪dec.cov z u, v⟫ = ⟪u, dec.cov z v⟫ := by
  rw [cov_apply, dec.isSymm_covHalf, dec.isSymm_covHalf, ← cov_apply]

/-- Symmetry (self-adjointness) of the precision operator $\Sigma_\theta^{-1}(z)$. -/
theorem GaussianDecoder.isSymm_covInv (z : EuclideanSpace ℝ (Fin k))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪dec.covInv z u, v⟫ = ⟪u, dec.covInv z v⟫ := by
  rw [covInv_apply, isSymm_covInvHalf, isSymm_covInvHalf, ← covInv_apply]

theorem GaussianDecoder.inner_covInv (z : EuclideanSpace ℝ (Fin k))
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, dec.covInv z v⟫ = ⟪dec.covInvHalf z u, dec.covInvHalf z v⟫ := by
  rw [covInv_apply, ← isSymm_covInvHalf]

/-- Exact quadratic-form identity $\langle u, \Sigma_\theta^{-1}(z) u \rangle =
\|\Sigma_\theta^{-1/2}(z) u\|^2$. -/
theorem GaussianDecoder.inner_covInv_self (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, dec.covInv z u⟫ = ‖dec.covInvHalf z u‖ ^ 2 := by
  rw [inner_covInv, real_inner_self_eq_norm_sq]

/-- Operator-norm bound $\|u\| \le \|\Sigma_\theta^{1/2}(z)\| \cdot
\|\Sigma_\theta^{-1/2}(z) u\|$. -/
theorem GaussianDecoder.norm_le_norm_covHalf_mul_norm_covInvHalf
    (z : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ≤ ‖(dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
      ‖dec.covInvHalf z u‖ := by
  have hu : u = (dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (dec.covInvHalf z u) := ((dec.covHalf z).apply_symm_apply u).symm
  nth_rw 1 [hu]
  exact ContinuousLinearMap.le_opNorm _ _

/-- Pointwise strict positive-definiteness of $\Sigma_\theta^{-1}(z)$: for every
$z \in \mathbb{R}^k$, there exists $c > 0$ such that
$c \|u\|^2 \le \langle u, \Sigma_\theta^{-1}(z) u \rangle$ for all $u \in \mathbb{R}^n$. -/
theorem GaussianDecoder.exists_pos_forall_le_inner_covInv (z : EuclideanSpace ℝ (Fin k)) :
    ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, dec.covInv z u⟫ := by
  set M₀ := max 1 ‖(dec.covHalf z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨(M₀ ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hM₀_pos), fun u ↦ ?_⟩
  rw [dec.inner_covInv_self]
  have hle1 : ‖u‖ ≤ M₀ * ‖dec.covInvHalf z u‖ :=
    le_trans (dec.norm_le_norm_covHalf_mul_norm_covInvHalf z u)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hle2 : ‖u‖ ^ 2 ≤ M₀ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 := by
    calc
      ‖u‖ ^ 2 ≤ (M₀ * ‖dec.covInvHalf z u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hle1 2
      _ = M₀ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2 := mul_pow _ _ 2
  calc
    (M₀ ^ 2)⁻¹ * ‖u‖ ^ 2 ≤ (M₀ ^ 2)⁻¹ * (M₀ ^ 2 * ‖dec.covInvHalf z u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr (sq_nonneg M₀))
    _ = ‖dec.covInvHalf z u‖ ^ 2 := inv_mul_cancel_left₀ (sq_pos_of_pos hM₀_pos).ne' _

/-- Canonical matrix representation of the decoder covariance $\Sigma_\theta(z)$. -/
@[expose] noncomputable def GaussianDecoder.covMatrix (z : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
    (dec.cov z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))

theorem GaussianDecoder.covMatrix_def (z : EuclideanSpace ℝ (Fin k)) :
    dec.covMatrix z = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
      (dec.cov z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := rfl

@[simp]
theorem GaussianDecoder.toEuclideanLin_covMatrix (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    (dec.covMatrix z).toEuclideanLin u = dec.cov z u := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), covMatrix_def, StarAlgEquiv.apply_symm_apply]
  rfl

@[simp]
theorem GaussianDecoder.covMatrix_det (z : EuclideanSpace ℝ (Fin k)) :
    (dec.covMatrix z).det = dec.covDet z := by
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ), covMatrix_def, StarAlgEquiv.apply_symm_apply]
  rfl

@[simp]
theorem GaussianDecoder.toEuclideanLin_covMatrix_inv (z : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin n)) :
    (dec.covMatrix z)⁻¹.toEuclideanLin u = dec.covInv z u := by
  have hdet : (dec.covMatrix z).det ≠ 0 := by
    rw [dec.covMatrix_det]; exact dec.covDet_ne_zero z
  have happ := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hdet u
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, dec.toEuclideanLin_covMatrix]
    at happ
  exact (dec.cov z).eq_symm_apply.mpr happ

/-- For every $z \in \mathbb{R}^k$, the decoder covariance matrix `dec.covMatrix z` is positive
definite (`Matrix.PosDef`). -/
theorem GaussianDecoder.covMatrix_posDef (z : EuclideanSpace ℝ (Fin k)) :
    (dec.covMatrix z).PosDef := by
  have hherm : (dec.covMatrix z).IsHermitian := by
    rw [Matrix.IsHermitian]
    apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective
    have h1 : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (dec.covMatrix z)ᴴ =
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (dec.covMatrix z)).adjoint :=
      (Matrix.adjoint_toEuclideanCLM (dec.covMatrix z)).symm
    have hcoe : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (dec.covMatrix z) =
        (dec.cov z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
      rw [covMatrix_def, StarAlgEquiv.apply_symm_apply]
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (dec.covMatrix z)ᴴ =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (dec.covMatrix z)
    rw [h1, hcoe]
    apply ContinuousLinearMap.ext
    intro u
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact dec.isSymm_cov z v u
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hx' : WithLp.toLp 2 x ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  have hinner : star x ⬝ᵥ (dec.covMatrix z) *ᵥ x =
      ⟪WithLp.toLp 2 x, dec.cov z (WithLp.toLp 2 x)⟫ := by
    rw [← dec.toEuclideanLin_covMatrix z (WithLp.toLp 2 x), PiLp.inner_apply]
    simp only [star_trivial, dotProduct, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change x i * ((dec.covMatrix z) *ᵥ x) i = ((dec.covMatrix z) *ᵥ x) i * x i
    ring
  rw [hinner, GaussianDecoder.cov_apply, ← dec.isSymm_covHalf, real_inner_self_eq_norm_sq]
  have hne : dec.covHalf z (WithLp.toLp 2 x) ≠ 0 :=
    fun h0 ↦ hx' ((dec.covHalf z).injective (h0.trans (map_zero _).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Isotropic Gaussian decoder with constant covariance $\Sigma_\theta(z) = \gamma I_n$ for
$\gamma > 0$ (Section 3.1, line 282). -/
noncomputable def isotropicGaussianDecoder {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ) : GaussianDecoder n k where
  μ := μ
  continuous_μ := hμ
  covHalf := fun _ ↦
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt γ) (Real.sqrt_ne_zero'.mpr hγ))
  isSymm_covHalf := fun _ u v ↦ by
    change ⟪Real.sqrt γ • u, v⟫ = ⟪u, Real.sqrt γ • v⟫
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  continuous_covHalf := continuous_const
  continuous_covInvHalf := continuous_const

@[simp]
theorem isotropicGaussianDecoder_μ
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ) :
    (isotropicGaussianDecoder μ hμ γ hγ).μ = μ := by
  unfold isotropicGaussianDecoder; rfl

@[simp]
theorem isotropicGaussianDecoder_covHalf_apply
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin n)) :
    (isotropicGaussianDecoder μ hμ γ hγ).covHalf z u = Real.sqrt γ • u := by
  unfold isotropicGaussianDecoder; rfl

@[simp]
theorem isotropicGaussianDecoder_covInvHalf_apply
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin k)) (u : EuclideanSpace ℝ (Fin n)) :
    (isotropicGaussianDecoder μ hμ γ hγ).covInvHalf z u = (Real.sqrt γ)⁻¹ • u := by
  unfold isotropicGaussianDecoder; rfl

@[simp]
theorem isotropicGaussianDecoder_covDet
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ) (z : EuclideanSpace ℝ (Fin k)) :
    (isotropicGaussianDecoder μ hμ γ hγ).covDet z = γ ^ n := by
  rw [GaussianDecoder.covDet_def]
  have hlin : ((isotropicGaussianDecoder μ hμ γ hγ).cov z).toLinearMap =
      γ • (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    apply LinearMap.ext
    intro u
    change Real.sqrt γ • (Real.sqrt γ • u) = γ • u
    rw [smul_smul, Real.mul_self_sqrt hγ.le]
  rw [hlin, LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]

@[simp]
theorem isotropicGaussianDecoder_detLowerBound
    (μ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hμ : Continuous μ) (γ : ℝ) (hγ : 0 < γ) :
    (isotropicGaussianDecoder μ hμ γ hγ).detLowerBound = γ ^ n := by
  simp [GaussianDecoder.detLowerBound, isotropicGaussianDecoder_covDet]

/-- Negative log-density coupling term of the Gaussian decoder
$H_\theta(x, z) = \frac{1}{2}\left(n \log(2\pi) + \log \det \Sigma_\theta(z) +
\|\Sigma_\theta^{-1/2}(z)(x - \mu_\theta(z))\|^2\right)$ (Equation (7), `body.tex:92–95`). -/
@[expose] noncomputable def GaussianDecoder.coupling (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z) +
    ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2)

theorem GaussianDecoder.coupling_def (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    dec.coupling x z = (1 / 2 : ℝ) * ((n : ℝ) * Real.log (2 * Real.pi) + Real.log (dec.covDet z) +
      ‖dec.covInvHalf z (x - dec.μ z)‖ ^ 2) := rfl

/-- Exact density bridge: $\exp(-H_\theta(x, z))$ equals the canonical `TauCeti` multivariate
Gaussian PDF `TauCeti.Probability.multivariateGaussianPDFReal (dec.μ z) (dec.covMatrix z) x`. -/
theorem GaussianDecoder.exp_neg_coupling_eq_multivariateGaussianPDFReal
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-dec.coupling x z) =
      TauCeti.Probability.multivariateGaussianPDFReal (dec.μ z) (dec.covMatrix z) x := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [dec.coupling_def, Fintype.card_fin, dec.covMatrix_det,
    dec.toEuclideanLin_covMatrix_inv, dec.inner_covInv_self]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos (dec.covDet_pos z)]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Exact joint posterior negative log-density objective
$J_1(x, z) = F_{\mathrm{data}}(x, y) + H_\theta(x, z) + \frac{1}{2}\|z\|^2$
(Equations (5)–(6), `eq:JPMAP`, `body.tex:84–89`). -/
@[expose] noncomputable def jpmapEnergy1 (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  M.dataFidelity x + dec.coupling x z + (1 / 2 : ℝ) * ‖z‖ ^ 2

theorem jpmapEnergy1_def (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec x z = M.dataFidelity x + dec.coupling x z + (1 / 2 : ℝ) * ‖z‖ ^ 2 := rfl

/-- Exact density bridge for the latent standard Gaussian prior:
$\exp(-\frac{1}{2}\|z\|^2) = (2\pi)^{k/2} p_{\mathcal{N}(0, I_k)}(z)$. -/
theorem exp_neg_half_norm_sq_eq_multivariateGaussianPDFReal (z : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) =
      (2 * Real.pi) ^ ((k : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 z := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, Matrix.det_one, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
    LinearMap.id_apply, sub_zero, real_inner_self_eq_norm_sq]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.one_rpow, mul_one, ← mul_assoc, ← Real.rpow_add h2pi]
  have hexp : (k : ℝ) / 2 + -(k : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]
  congr 1
  ring

/-- Joint posterior density identity linking $\exp(-J_1(x, z))$ to the Gaussian likelihood,
decoder density `TauCeti.Probability.multivariateGaussianPDFReal (dec.μ z) (dec.covMatrix z) x`,
and normalized latent prior `TauCeti.Probability.multivariateGaussianPDFReal 0 1 z`
(Equations (5)–(6), `eq:JPMAP`, `body.tex:84–89`). -/
theorem exp_neg_jpmapEnergy1_eq_density_prod
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-jpmapEnergy1 M dec x z) =
      Real.exp (-M.dataFidelity x) *
        TauCeti.Probability.multivariateGaussianPDFReal (dec.μ z) (dec.covMatrix z) x *
        ((2 * Real.pi) ^ ((k : ℝ) / 2) *
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 z) := by
  rw [jpmapEnergy1_def, ← dec.exp_neg_coupling_eq_multivariateGaussianPDFReal,
    ← exp_neg_half_norm_sq_eq_multivariateGaussianPDFReal, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end GaussianDecoder

/-! ### Gaussian Encoder and Approximate Objective $J_2$ (Equations (10)–(13)) -/

/-- Gaussian VAE encoder $q_\phi(z \mid x) = \mathcal{N}(z; \mu_\phi(x), \Sigma_\phi(x))$ together
with the continuous marginal log-prior $\log p_X(x)$ appearing in the approximate joint posterior
objective $J_2(x, z)$ (Section 2.1, Equations (11)–(14), and Section 3.1). -/
@[ext]
structure GaussianEncoder (n k : ℕ) where
  /-- Encoder mean mapping $\mu_\phi : \mathbb{R}^n \to \mathbb{R}^k$. -/
  μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)
  /-- Continuity of the encoder mean mapping $\mu_\phi$. -/
  continuous_μ : Continuous μ
  /-- Symmetric positive-definite square root $\Sigma_\phi^{1/2}(x)$ of the encoder covariance. -/
  covHalf : EuclideanSpace ℝ (Fin n) →
    (EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
  /-- Symmetry (self-adjointness) of $\Sigma_\phi^{1/2}(x)$ for each $x \in \mathbb{R}^n$. -/
  isSymm_covHalf : ∀ x u v, ⟪covHalf x u, v⟫ = ⟪u, covHalf x v⟫
  /-- Continuity of $x \mapsto \Sigma_\phi^{1/2}(x)$ in the operator norm topology. -/
  continuous_covHalf : Continuous (fun x ↦ (covHalf x :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))
  /-- Continuity of $x \mapsto \Sigma_\phi^{-1/2}(x)$ in the operator norm topology. -/
  continuous_covInvHalf : Continuous (fun x ↦ ((covHalf x).symm :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)))
  /-- Marginal log-prior term $\log p_X(x)$ in Equation (13). -/
  logPrior : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Continuity of the marginal log-prior $\log p_X(x)$. -/
  continuous_logPrior : Continuous logPrior

section GaussianEncoder

variable {n m k : ℕ} (M : LinearDegradationModel n m) (dec : GaussianDecoder n k)
  (enc : GaussianEncoder n k)

/-- Encoder covariance operator $\Sigma_\phi(x) = \Sigma_\phi^{1/2}(x)^2$ as a continuous linear
equivalence on $\mathbb{R}^k$. -/
@[expose] noncomputable def GaussianEncoder.cov (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (enc.covHalf x).trans (enc.covHalf x)

theorem GaussianEncoder.cov_def (x : EuclideanSpace ℝ (Fin n)) :
    enc.cov x = (enc.covHalf x).trans (enc.covHalf x) := rfl

@[simp]
theorem GaussianEncoder.cov_apply (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    enc.cov x u = enc.covHalf x (enc.covHalf x u) := rfl

/-- Inverse encoder covariance square root $\Sigma_\phi^{-1/2}(x) = (\Sigma_\phi^{1/2}(x))^{-1}$. -/
@[expose] noncomputable def GaussianEncoder.covInvHalf (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (enc.covHalf x).symm

theorem GaussianEncoder.covInvHalf_def (x : EuclideanSpace ℝ (Fin n)) :
    enc.covInvHalf x = (enc.covHalf x).symm := rfl

@[simp]
theorem GaussianEncoder.covHalf_covInvHalf (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    enc.covHalf x (enc.covInvHalf x u) = u :=
  (enc.covHalf x).apply_symm_apply u

@[simp]
theorem GaussianEncoder.covInvHalf_covHalf (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    enc.covInvHalf x (enc.covHalf x u) = u :=
  (enc.covHalf x).symm_apply_apply u

/-- Encoder precision (inverse covariance) operator $\Sigma_\phi^{-1}(x) =
(\Sigma_\phi(x))^{-1}$. -/
@[expose] noncomputable def GaussianEncoder.covInv (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (enc.cov x).symm

theorem GaussianEncoder.covInv_def (x : EuclideanSpace ℝ (Fin n)) :
    enc.covInv x = (enc.cov x).symm := rfl

@[simp]
theorem GaussianEncoder.covInv_apply (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    enc.covInv x u = enc.covInvHalf x (enc.covInvHalf x u) := rfl

/-- Determinant $\det \Sigma_\phi(x)$ of the encoder covariance operator. -/
@[expose] noncomputable def GaussianEncoder.covDet (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.det (enc.cov x).toLinearMap

theorem GaussianEncoder.covDet_def (x : EuclideanSpace ℝ (Fin n)) :
    enc.covDet x = LinearMap.det (enc.cov x).toLinearMap := rfl

theorem GaussianEncoder.covDet_eq_sq (x : EuclideanSpace ℝ (Fin n)) :
    enc.covDet x =
      ((enc.covHalf x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det) ^ 2 := by
  change LinearMap.det ((enc.covHalf x).toLinearMap.comp (enc.covHalf x).toLinearMap) = _
  rw [LinearMap.det_comp, sq]; rfl

/-- Strict positivity $\det \Sigma_\phi(x) > 0$ for all $x \in \mathbb{R}^n$. -/
theorem GaussianEncoder.covDet_pos (x : EuclideanSpace ℝ (Fin n)) :
    0 < enc.covDet x := by
  rw [enc.covDet_eq_sq]
  apply sq_pos_of_ne_zero
  intro h0
  have hmul : LinearMap.det (enc.covHalf x).toLinearMap *
      LinearMap.det (enc.covHalf x).symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (enc.covHalf x).toLinearMap.comp (enc.covHalf x).symm.toLinearMap =
        LinearMap.id := by
      apply LinearMap.ext
      intro u
      exact (enc.covHalf x).apply_symm_apply u
    rw [hcomp, LinearMap.det_id]
  change LinearMap.det (enc.covHalf x).toLinearMap = 0 at h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

theorem GaussianEncoder.covDet_ne_zero (x : EuclideanSpace ℝ (Fin n)) :
    enc.covDet x ≠ 0 :=
  (enc.covDet_pos x).ne'

/-- Continuity of $x \mapsto \det \Sigma_\phi(x)$. -/
theorem GaussianEncoder.continuous_covDet :
    Continuous enc.covDet := by
  have h : enc.covDet = fun x ↦
      ((enc.covHalf x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det) ^ 2 :=
    funext enc.covDet_eq_sq
  rw [h]
  exact (ContinuousLinearMap.continuous_det.comp enc.continuous_covHalf).pow 2

/-- Symmetry (self-adjointness) of $\Sigma_\phi^{-1/2}(x)$. -/
theorem GaussianEncoder.isSymm_covInvHalf (x : EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪enc.covInvHalf x u, v⟫ = ⟪u, enc.covInvHalf x v⟫ := by
  have hv : v = enc.covHalf x (enc.covInvHalf x v) :=
    ((enc.covHalf x).apply_symm_apply v).symm
  nth_rw 1 [hv]
  rw [← enc.isSymm_covHalf x (enc.covInvHalf x u) (enc.covInvHalf x v)]
  change ⟪enc.covHalf x ((enc.covHalf x).symm u), enc.covInvHalf x v⟫ = _
  rw [(enc.covHalf x).apply_symm_apply u]

/-- Symmetry (self-adjointness) of $\Sigma_\phi(x)$. -/
theorem GaussianEncoder.isSymm_cov (x : EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin k)) :
    ⟪enc.cov x u, v⟫ = ⟪u, enc.cov x v⟫ := by
  rw [cov_apply, enc.isSymm_covHalf, enc.isSymm_covHalf, ← cov_apply]

theorem GaussianEncoder.inner_covInv_self (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    ⟪u, enc.covInv x u⟫ = ‖enc.covInvHalf x u‖ ^ 2 := by
  rw [covInv_apply, ← enc.isSymm_covInvHalf, real_inner_self_eq_norm_sq]

/-- Canonical matrix representation of the encoder covariance $\Sigma_\phi(x)$. -/
@[expose] noncomputable def GaussianEncoder.covMatrix (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k) (Fin k) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).symm
    (enc.cov x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))

theorem GaussianEncoder.covMatrix_def (x : EuclideanSpace ℝ (Fin n)) :
    enc.covMatrix x = (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).symm
      (enc.cov x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) := rfl

@[simp]
theorem GaussianEncoder.toEuclideanLin_covMatrix (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    (enc.covMatrix x).toEuclideanLin u = enc.cov x u := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), covMatrix_def, StarAlgEquiv.apply_symm_apply]
  rfl

@[simp]
theorem GaussianEncoder.covMatrix_det (x : EuclideanSpace ℝ (Fin n)) :
    (enc.covMatrix x).det = enc.covDet x := by
  rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ), covMatrix_def, StarAlgEquiv.apply_symm_apply]
  rfl

@[simp]
theorem GaussianEncoder.toEuclideanLin_covMatrix_inv (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin k)) :
    (enc.covMatrix x)⁻¹.toEuclideanLin u = enc.covInv x u := by
  have hdet : (enc.covMatrix x).det ≠ 0 := by
    rw [enc.covMatrix_det]; exact enc.covDet_ne_zero x
  have happ := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hdet u
  rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, enc.toEuclideanLin_covMatrix]
    at happ
  exact (enc.cov x).eq_symm_apply.mpr happ

/-- For every $x \in \mathbb{R}^n$, the encoder covariance matrix `enc.covMatrix x` is positive
definite (`Matrix.PosDef`). -/
theorem GaussianEncoder.covMatrix_posDef (x : EuclideanSpace ℝ (Fin n)) :
    (enc.covMatrix x).PosDef := by
  have hherm : (enc.covMatrix x).IsHermitian := by
    rw [Matrix.IsHermitian]
    apply (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)).injective
    have h1 : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (enc.covMatrix x)ᴴ =
        ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (enc.covMatrix x)).adjoint :=
      (Matrix.adjoint_toEuclideanCLM (enc.covMatrix x)).symm
    have hcoe : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (enc.covMatrix x) =
        (enc.cov x : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) := by
      rw [covMatrix_def, StarAlgEquiv.apply_symm_apply]
    change (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (enc.covMatrix x)ᴴ =
      (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (enc.covMatrix x)
    rw [h1, hcoe]
    apply ContinuousLinearMap.ext
    intro u
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact enc.isSymm_cov x v u
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun z hz ↦ ?_
  have hz' : WithLp.toLp 2 z ≠ 0 := fun h0 ↦ hz (congrArg WithLp.ofLp h0)
  have hinner : star z ⬝ᵥ (enc.covMatrix x) *ᵥ z =
      ⟪WithLp.toLp 2 z, enc.cov x (WithLp.toLp 2 z)⟫ := by
    rw [← enc.toEuclideanLin_covMatrix x (WithLp.toLp 2 z), PiLp.inner_apply]
    simp only [star_trivial, dotProduct, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change z i * ((enc.covMatrix x) *ᵥ z) i = ((enc.covMatrix x) *ᵥ z) i * z i
    ring
  rw [hinner, GaussianEncoder.cov_apply, ← enc.isSymm_covHalf, real_inner_self_eq_norm_sq]
  have hne : enc.covHalf x (WithLp.toLp 2 z) ≠ 0 :=
    fun h0 ↦ hz' ((enc.covHalf x).injective (h0.trans (map_zero _).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Diagonal continuous linear equivalence on `EuclideanSpace ℝ (Fin k)` scaling each coordinate
$i \in \mathrm{Fin}\,k$ by $d_i \ne 0$. -/
@[expose] noncomputable def diagCLE {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ d i * u i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm]
      invFun := fun u ↦ WithLp.toLp 2 (fun i ↦ (d i)⁻¹ * u i)
      left_inv := fun u ↦ by
        ext i
        change (d i)⁻¹ * (d i * u i) = u i
        rw [← mul_assoc, inv_mul_cancel₀ (hd i), one_mul]
      right_inv := fun u ↦ by
        ext i
        change d i * ((d i)⁻¹ * u i) = u i
        rw [← mul_assoc, mul_inv_cancel₀ (hd i), one_mul] }

@[simp]
theorem diagCLE_apply {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0)
    (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    diagCLE d hd u i = d i * u i := rfl

@[simp]
theorem diagCLE_symm_apply {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0)
    (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (diagCLE d hd).symm u i = (d i)⁻¹ * u i := rfl

@[simp]
theorem det_diagCLE {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagCLE d hd : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det =
      ∏ i : Fin k, d i := by
  have hmat : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (Matrix.diagonal d) =
      (diagCLE d hd : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) := by
    ext u i
    change ((Matrix.diagonal d) *ᵥ u.ofLp) i = d i * u i
    rw [Matrix.mulVec_diagonal]
  rw [← hmat, ContinuousLinearMap.det]
  change ((Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ)) (Matrix.diagonal d)).det = _
  rw [Matrix.det_toEuclideanCLM (𝕜 := ℝ), Matrix.det_diagonal]

/-- Diagonal-covariance Gaussian VAE encoder $q_\phi(z \mid x) =
\mathcal{N}(z; \mu_\phi(x), \mathrm{diag}(\sigma_{\phi,1}(x)^2, \dots, \sigma_{\phi,k}(x)^2))$
(Section 3.1, lines 277–280). -/
noncomputable def diagonalGaussianEncoder {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior) :
    GaussianEncoder n k where
  μ := μ
  continuous_μ := hμ
  covHalf := fun x ↦ diagCLE (σHalf x) (fun i ↦ (hσHalf_pos x i).ne')
  isSymm_covHalf := fun x u v ↦ by
    simp only [PiLp.inner_apply, diagCLE_apply, RCLike.inner_apply, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  continuous_covHalf := by
    rw [continuous_clm_apply]
    intro u
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (hσHalf_cont i).mul continuous_const)
  continuous_covInvHalf := by
    rw [continuous_clm_apply]
    intro u
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦
        ((hσHalf_cont i).inv₀ fun x ↦ (hσHalf_pos x i).ne').mul continuous_const)
  logPrior := logPrior
  continuous_logPrior := hlogPrior

@[simp]
theorem diagonalGaussianEncoder_μ {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior) :
    (diagonalGaussianEncoder μ hμ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior).μ = μ := by
  unfold diagonalGaussianEncoder; rfl

@[simp]
theorem diagonalGaussianEncoder_covHalf_apply {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (diagonalGaussianEncoder μ hμ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior).covHalf x u i =
      σHalf x i * u i := by
  unfold diagonalGaussianEncoder; rfl

@[simp]
theorem diagonalGaussianEncoder_covInvHalf_apply {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    (diagonalGaussianEncoder μ hμ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior).covInvHalf
        x u i =
      (σHalf x i)⁻¹ * u i := by
  unfold diagonalGaussianEncoder; rfl

@[simp]
theorem diagonalGaussianEncoder_covDet {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior)
    (x : EuclideanSpace ℝ (Fin n)) :
    (diagonalGaussianEncoder μ hμ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior).covDet x =
      (∏ i : Fin k, σHalf x i) ^ 2 := by
  rw [GaussianEncoder.covDet_eq_sq]
  change ((diagCLE (σHalf x) (fun i ↦ (hσHalf_pos x i).ne') :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).det) ^ 2 = _
  rw [det_diagCLE]

@[simp]
theorem diagonalGaussianEncoder_logPrior {n k : ℕ}
    (μ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) (hμ : Continuous μ)
    (σHalf : EuclideanSpace ℝ (Fin n) → Fin k → ℝ)
    (hσHalf_cont : ∀ i, Continuous (fun x ↦ σHalf x i))
    (hσHalf_pos : ∀ x i, 0 < σHalf x i)
    (logPrior : EuclideanSpace ℝ (Fin n) → ℝ) (hlogPrior : Continuous logPrior) :
    (diagonalGaussianEncoder μ hμ σHalf hσHalf_cont hσHalf_pos logPrior hlogPrior).logPrior =
      logPrior := by
  unfold diagonalGaussianEncoder; rfl

/-- Negative log-density coupling term of the Gaussian encoder
$K_\phi(x, z) = \frac{1}{2}\left(k \log(2\pi) + \log \det \Sigma_\phi(x) +
\|\Sigma_\phi^{-1/2}(x)(z - \mu_\phi(x))\|^2\right)$ (Equations (11)–(12)). -/
@[expose] noncomputable def GaussianEncoder.coupling (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * ((k : ℝ) * Real.log (2 * Real.pi) + Real.log (enc.covDet x) +
    ‖enc.covInvHalf x (z - enc.μ x)‖ ^ 2)

theorem GaussianEncoder.coupling_def (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    enc.coupling x z = (1 / 2 : ℝ) * ((k : ℝ) * Real.log (2 * Real.pi) + Real.log (enc.covDet x) +
      ‖enc.covInvHalf x (z - enc.μ x)‖ ^ 2) := rfl

/-- Exact density bridge: $\exp(-K_\phi(x, z))$ equals the canonical `TauCeti` multivariate
Gaussian PDF `TauCeti.Probability.multivariateGaussianPDFReal (enc.μ x) (enc.covMatrix x) z`. -/
theorem GaussianEncoder.exp_neg_coupling_eq_multivariateGaussianPDFReal
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-enc.coupling x z) =
      TauCeti.Probability.multivariateGaussianPDFReal (enc.μ x) (enc.covMatrix x) z := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [enc.coupling_def, Fintype.card_fin, enc.covMatrix_det,
    enc.toEuclideanLin_covMatrix_inv, enc.inner_covInv_self]
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Real.rpow_def_of_pos h2pi, Real.rpow_def_of_pos (enc.covDet_pos x)]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Approximate joint posterior objective
$J_2(x, z) = F_{\mathrm{data}}(x, y) + K_\phi(x, z) - \log p_X(x)$
(Equation (13), `eq:JPMAPapprox`, `body.tex:126–129`). -/
@[expose] noncomputable def jpmapEnergy2 (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  M.dataFidelity x + enc.coupling x z - enc.logPrior x

theorem jpmapEnergy2_def (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy2 M enc x z = M.dataFidelity x + enc.coupling x z - enc.logPrior x := rfl

/-- Density factorization identity for the approximate objective $J_2(x, z)$:
$\exp(-J_2(x, z)) = \exp(-F_{\mathrm{data}}(x, y)) \cdot
\mathrm{PDF}_{\mathcal{N}(\mu_\phi(x), \Sigma_\phi(x))}(z) \cdot \exp(\log p_X(x))$. -/
theorem exp_neg_jpmapEnergy2_eq_density_prod
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin k)) :
    Real.exp (-jpmapEnergy2 M enc x z) =
      Real.exp (-M.dataFidelity x) *
        TauCeti.Probability.multivariateGaussianPDFReal (enc.μ x) (enc.covMatrix x) z *
        Real.exp (enc.logPrior x) := by
  rw [jpmapEnergy2_def, ← enc.exp_neg_coupling_eq_multivariateGaussianPDFReal,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Exactness of the autoencoder approximation $J_1(x, z) = J_2(x, z)$ holds if and only if the
decoder and encoder coupling identity $H_\theta(x, z) + \frac{1}{2}\|z\|^2 =
K_\phi(x, z) - \log p_X(x)$ holds (Equation (10), `eq:autoencoder-approx`, and
Assumption 1, `exact-approximation`). -/
theorem jpmapEnergy1_eq_jpmapEnergy2_iff (x : EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin k)) :
    jpmapEnergy1 M dec x z = jpmapEnergy2 M enc x z ↔
      dec.coupling x z + (1 / 2 : ℝ) * ‖z‖ ^ 2 = enc.coupling x z - enc.logPrior x := by
  simp only [jpmapEnergy1_def, jpmapEnergy2_def]
  constructor <;> intro h <;> linarith

end GaussianEncoder

end Papers.arxiv_1911_06379
