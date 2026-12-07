module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.OperatorMonotoneExt
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Definitions for Tensorization of Quantum Chi-Square SDPI (`arXiv:1904.06562`)

Core definitions and definitional/`@[simp]` APIs for Yu Cao and Jianfeng Lu,
*Tensorization of the strong data processing inequality for quantum chi-square divergences*
(`arXiv:1904.06562v2`):

- Weight-function family `IsOperatorKappa` ($\mathcal{K}$) and benchmark members `kappaHalf`,
  `kappaAlpha`, `kappaWYD`, `kappaMax`, `kappaMin`.
- Hilbert–Schmidt inner product `hsInner`, weighted sesquilinear form `opInner`, left/right
  multiplication operator `lrMul`, weight operator `gammaOp`, Petz/Temme metric operators `omegaOp`
  and `mhoOp` (via spectral projectors on the support of positive semidefinite `σ`).
- Quantum $\chi^2_{\kappa}$ divergence `chiSquareDiv` (on `ℝ≥0∞`, finite iff
  `ker σ.mulVecLin ≤ ker ρ.mulVecLin`), its real projection `chiSquareDivReal`, SDPI constant
  `sdpiConst`, contraction coefficient `contractionCoef`, similarity operator `upsilonOp`, SDPI
  ratio `sdpiRatio`, Petz recovery map `petzRecovery`, quantum-classical channels `qcChannel` /
  `IsQCChannel`, and $\kappa$-quantum maximal correlation `kappaMaxCorr`.
- Binary and multipartite tensor product superoperators `tensorMap` / `piTensorMap`, qubit Pauli
  matrices `pauliI`/`pauliX`/`pauliY`/`pauliZ`, and qubit `depolarizingChannel`.
-/

public section

noncomputable section

open Complex Matrix PaperLib
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### Weight-Function Family `Kset` and Explicit Examples -/

/-- The family $\mathcal{K}$ of weight functions $\kappa : (0, \infty) \to (0, \infty)$ such that
$-\kappa$ is operator monotone on $(0, \infty)$, $\kappa(1) = 1$, and $x \kappa(x) = \kappa(x^{-1})$
for all $x > 0$ (`arXiv:1904.06562`, Eq. `eqn::set_K`). -/
def IsOperatorKappa (κ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioi (0 : ℝ), 0 < κ x) ∧
    ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0) (-κ) ∧
    κ 1 = 1 ∧
    ∀ x ∈ Set.Ioi (0 : ℝ), x * κ x = κ x⁻¹

/-- Definitional expansion of `IsOperatorKappa`. -/
theorem isOperatorKappa_def (κ : ℝ → ℝ) :
    IsOperatorKappa κ =
      ((∀ x ∈ Set.Ioi (0 : ℝ), 0 < κ x) ∧
        ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0) (-κ) ∧
        κ 1 = 1 ∧
        ∀ x ∈ Set.Ioi (0 : ℝ), x * κ x = κ x⁻¹) := by
  rfl

/-- Characterization of `IsOperatorKappa`. -/
@[simp, grind =]
theorem isOperatorKappa_iff {κ : ℝ → ℝ} :
    IsOperatorKappa κ ↔
      (∀ x ∈ Set.Ioi (0 : ℝ), 0 < κ x) ∧
        ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0) (-κ) ∧
        κ 1 = 1 ∧
        ∀ x ∈ Set.Ioi (0 : ℝ), x * κ x = κ x⁻¹ := by
  rfl

/-- The symmetric weight function $\kappa_{1/2}(x) = x^{-1/2}$. -/
def kappaHalf (x : ℝ) : ℝ :=
  x ^ (-(1 / 2 : ℝ))

/-- Definitional expansion of `kappaHalf`. -/
theorem kappaHalf_def : kappaHalf = fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- Evaluation of `kappaHalf`. -/
@[simp, grind =]
theorem kappaHalf_apply (x : ℝ) : kappaHalf x = x ^ (-(1 / 2 : ℝ)) := by
  rfl

/-- The mean $\alpha$-divergence weight function $\kappa_{\alpha}(x) = \frac{1}{2}(x^{-\alpha} +
x^{\alpha - 1})$ (`arXiv:1904.06562`, Eq. `eqn::kappa-chi-alpha`). -/
def kappaAlpha (α x : ℝ) : ℝ :=
  (x ^ (-α) + x ^ (α - 1)) / 2

/-- Definitional expansion of `kappaAlpha`. -/
theorem kappaAlpha_def (α : ℝ) : kappaAlpha α = fun x : ℝ ↦ (x ^ (-α) + x ^ (α - 1)) / 2 := by
  rfl

/-- Evaluation of `kappaAlpha`. -/
@[simp, grind =]
theorem kappaAlpha_apply (α x : ℝ) : kappaAlpha α x = (x ^ (-α) + x ^ (α - 1)) / 2 := by
  rfl

/-- The Wigner–Yanase–Dyson metric weight function $\kappa_{\beta}^{\mathrm{WYD}}(x)$
(`arXiv:1904.06562`, Eq. `eqn::kappa_WYD`), extended by its limit $1$ at $x = 1$. -/
def kappaWYD (β x : ℝ) : ℝ :=
  if x = 1 then 1 else (1 - x ^ β) * (1 - x ^ (1 - β)) / (β * (1 - β) * (1 - x) ^ 2)

/-- Definitional expansion of `kappaWYD`. -/
theorem kappaWYD_def (β : ℝ) :
    kappaWYD β = fun x : ℝ ↦
      if x = 1 then 1 else (1 - x ^ β) * (1 - x ^ (1 - β)) / (β * (1 - β) * (1 - x) ^ 2) := by
  rfl

/-- Evaluation of `kappaWYD`. -/
@[simp, grind =]
theorem kappaWYD_apply (β x : ℝ) :
    kappaWYD β x =
      if x = 1 then 1 else (1 - x ^ β) * (1 - x ^ (1 - β)) / (β * (1 - β) * (1 - x) ^ 2) := by
  rfl

/-- Value of `kappaWYD` at `x = 1`. -/
theorem kappaWYD_one (β : ℝ) : kappaWYD β 1 = 1 := by
  simp [kappaWYD_apply]

/-- The largest weight function $\kappa_{\max}(x) = \frac{1 + x}{2x}$ in $\mathcal{K}$. -/
def kappaMax (x : ℝ) : ℝ :=
  (1 + x) / (2 * x)

/-- Definitional expansion of `kappaMax`. -/
theorem kappaMax_def : kappaMax = fun x : ℝ ↦ (1 + x) / (2 * x) := by
  rfl

/-- Evaluation of `kappaMax`. -/
@[simp, grind =]
theorem kappaMax_apply (x : ℝ) : kappaMax x = (1 + x) / (2 * x) := by
  rfl

/-- The smallest weight function $\kappa_{\min}(x) = \frac{2}{1 + x}$ in $\mathcal{K}$. -/
def kappaMin (x : ℝ) : ℝ :=
  2 / (1 + x)

/-- Definitional expansion of `kappaMin`. -/
theorem kappaMin_def : kappaMin = fun x : ℝ ↦ 2 / (1 + x) := by
  rfl

/-- Evaluation of `kappaMin`. -/
@[simp, grind =]
theorem kappaMin_apply (x : ℝ) : kappaMin x = 2 / (1 + x) := by
  rfl

/-! ### Inner Products and Metric Operators $\Omega_{\sigma}^{\kappa}$, $\Gamma_{\sigma}$,
    $\mho_{\sigma}^{\kappa}$ -/

/-- The Hilbert–Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(A^* B)$.
-/
def hsInner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) : ℂ :=
  (Aᴴ * B).trace

/-- Definitional expansion of `hsInner`. -/
theorem hsInner_def {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = (Aᴴ * B).trace := by
  rfl

/-- Evaluation of `hsInner`. -/
@[simp, grind =]
theorem hsInner_apply {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = (Aᴴ * B).trace := by
  rfl

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Compatibility between `hsInner` and the Frobenius inner product on `Matrix m n ℂ`. -/
theorem hsInner_eq_frobenius_inner {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    hsInner A B = ⟪A, B⟫_ℂ := by
  rw [hsInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- The operator-weighted sesquilinear form $\langle A, B \rangle_{\mathscr{T}} =
\langle A, \mathscr{T}(B) \rangle_{\mathrm{HS}}$. -/
def opInner {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (A B : Matrix m n ℂ) : ℂ :=
  hsInner A (T B)

/-- Definitional expansion of `opInner`. -/
theorem opInner_def {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (A B : Matrix m n ℂ) :
    opInner T A B = hsInner A (T B) := by
  rfl

/-- Evaluation of `opInner`. -/
@[simp, grind =]
theorem opInner_apply {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix m n ℂ →ₗ[ℂ] Matrix m n ℂ) (A B : Matrix m n ℂ) :
    opInner T A B = hsInner A (T B) := by
  rfl

/-- The left-right multiplication superoperator $(A \# B)(X) = A X B$
(`arXiv:1904.06562`, Eq. `A#B := L_A R_B`). -/
def lrMul {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    Matrix n p ℂ →ₗ[ℂ] Matrix m q ℂ where
  toFun X := A * X * B
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Definitional expansion of `lrMul`. -/
theorem lrMul_def {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    lrMul A B =
      { toFun := fun X ↦ A * X * B
        map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } := by
  rfl

/-- Evaluation of `lrMul`. -/
@[simp, grind =]
theorem lrMul_apply {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) (X : Matrix n p ℂ) :
    lrMul A B X = A * X * B := by
  rfl

/-- The weight operator $\Gamma_{\sigma} = \sigma^{1/2} \# \sigma^{1/2}$
(`arXiv:1904.06562`, Eq. `eqn::op_gamma`). -/
def gammaOp {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  lrMul (CFC.sqrt σ) (CFC.sqrt σ)

/-- Definitional expansion of `gammaOp`. -/
theorem gammaOp_def {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) :
    gammaOp σ = lrMul (CFC.sqrt σ) (CFC.sqrt σ) := by
  rfl

/-- Evaluation of `gammaOp`. -/
@[simp, grind =]
theorem gammaOp_apply {n : Type*} [Fintype n] [DecidableEq n] (σ X : Matrix n n ℂ) :
    gammaOp σ X = CFC.sqrt σ * X * CFC.sqrt σ := by
  rfl

/-- Finite set of strictly positive real spectral values of a matrix `σ`. -/
def posSpectrumFinset {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) : Finset ℝ := by
  classical
  exact (σ.finite_real_spectrum.inter_of_left (Set.Ioi 0)).toFinset

/-- Definitional expansion of `posSpectrumFinset`. -/
theorem posSpectrumFinset_def {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) :
    posSpectrumFinset σ =
      by classical exact (σ.finite_real_spectrum.inter_of_left (Set.Ioi 0)).toFinset := by
  rfl

/-- Membership characterization for `posSpectrumFinset`. -/
@[simp, grind =]
theorem mem_posSpectrumFinset {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} {r : ℝ} :
    r ∈ posSpectrumFinset σ ↔ 0 < r ∧ r ∈ spectrum ℝ σ := by
  classical
  simp [posSpectrumFinset_def, Set.mem_inter_iff, and_comm]

/-- Spectral projector `cfc (fun t ↦ if t = r then 1 else 0) σ` onto eigenvalue `r`. -/
def spectralProj {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (r : ℝ) :
    Matrix n n ℂ := by
  classical
  exact cfc (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) σ

/-- Definitional expansion of `spectralProj`. -/
theorem spectralProj_def {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (r : ℝ) :
    spectralProj σ r =
      by classical exact cfc (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) σ := by
  rfl

/-- The support-compressed Petz/Temme metric operator
$\Omega_{\sigma}^{\kappa}(X) = \sum_{r, s > 0} \frac{\kappa(r/s)}{s} P_r X P_s$
(`arXiv:1904.06562`, Eq. `eqn::Omega_decomp`, extended by `0` outside the support of PSD `σ`). -/
def omegaOp {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X :=
    by
      classical
      exact if σ.PosSemidef then
        ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
          ((κ (r / s) / s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s)
      else 0
  map_add' X Y := by
    classical
    split_ifs
    · simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c X := by
    classical
    split_ifs
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum, RingHom.id_apply]
    · simp

/-- Definitional expansion of `omegaOp`. -/
theorem omegaOp_def {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (σ : Matrix n n ℂ) :
    omegaOp κ σ =
      { toFun := fun X ↦ by
          classical
          exact if σ.PosSemidef then
            ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
              ((κ (r / s) / s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s)
          else 0
        map_add' := fun X Y ↦ by
          classical
          split_ifs
          · simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
          · simp
        map_smul' := fun c X ↦ by
          classical
          split_ifs
          · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum,
              RingHom.id_apply]
          · simp } := by
  rfl

/-- Evaluation of `omegaOp` on a positive semidefinite matrix `σ`. -/
@[simp, grind =]
theorem omegaOp_apply {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    omegaOp κ σ X =
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((κ (r / s) / s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
  classical
  rw [omegaOp_def]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  rfl

/-- Evaluation of `omegaOp` when `σ` is not positive semidefinite. -/
theorem omegaOp_of_not_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    {σ : Matrix n n ℂ} (hσ : ¬σ.PosSemidef) (X : Matrix n n ℂ) :
    omegaOp κ σ X = 0 := by
  classical
  rw [omegaOp_def]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  rfl

/-- The dual weight operator
$\mho_{\sigma}^{\kappa}(X) = \sum_{r, s > 0} r \kappa(r/s) P_r X P_s$
(`arXiv:1904.06562`, Eq. `eqn::mho_decomp`, defined on the support of `σ`). -/
def mhoOp {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (σ : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X :=
    by
      classical
      exact if σ.PosSemidef then
        ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
          ((r * κ (r / s) : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s)
      else 0
  map_add' X Y := by
    classical
    split_ifs
    · simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c X := by
    classical
    split_ifs
    · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum, RingHom.id_apply]
    · simp

/-- Definitional expansion of `mhoOp`. -/
theorem mhoOp_def {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (σ : Matrix n n ℂ) :
    mhoOp κ σ =
      { toFun := fun X ↦ by
          classical
          exact if σ.PosSemidef then
            ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
              ((r * κ (r / s) : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s)
          else 0
        map_add' := fun X Y ↦ by
          classical
          split_ifs
          · simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
          · simp
        map_smul' := fun c X ↦ by
          classical
          split_ifs
          · simp only [Matrix.mul_smul, Matrix.smul_mul, smul_comm c, Finset.smul_sum,
              RingHom.id_apply]
          · simp } := by
  rfl

/-- Evaluation of `mhoOp` on a positive semidefinite matrix `σ`. -/
@[simp, grind =]
theorem mhoOp_apply {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    mhoOp κ σ X =
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((r * κ (r / s) : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
  classical
  rw [mhoOp_def]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  rfl

/-- Evaluation of `mhoOp` when `σ` is not positive semidefinite. -/
theorem mhoOp_of_not_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    {σ : Matrix n n ℂ} (hσ : ¬σ.PosSemidef) (X : Matrix n n ℂ) :
    mhoOp κ σ X = 0 := by
  classical
  rw [mhoOp_def]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs
  rfl

/-! ### Quantum $\chi^2_{\kappa}$ Divergence, SDPI Constant, Operators $\Upsilon$ and
    $\mathcal{R}$, QC Channels, and Maximal Correlation -/

private lemma ker_mulVecLin_eq_bot_of_posDef {n : Type*} [Fintype n]
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) : LinearMap.ker σ.mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  by_contra hx0
  have hpos := hσ.dotProduct_mulVec_pos hx0
  rw [Matrix.mulVecLin_apply] at hx
  simp [hx] at hpos

/-- The quantum $\chi^2_{\kappa}$ divergence $\chi^2_{\kappa}(\rho \| \sigma)$ in
$\mathbb{R}_{\ge 0} \cup \{\infty\}$ (`arXiv:1904.06562`, Eq. `eqn::chisq`), equal to
$\mathrm{Re}\,\langle \rho - \sigma, \Omega_{\sigma}^{\kappa}(\rho - \sigma)\rangle_{\mathrm{HS}}$
when $\mathrm{supp}(\rho) \subseteq \mathrm{supp}(\sigma)$ (`ker σ.mulVecLin ≤ ker ρ.mulVecLin`),
and $\infty$ otherwise. -/
def chiSquareDiv {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    (ρ σ : Matrix n n ℂ) : ENNReal := by
  classical
  exact if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    ENNReal.ofReal (RCLike.re (hsInner (ρ - σ) (omegaOp κ σ (ρ - σ))))
  else ⊤

/-- Definitional expansion of `chiSquareDiv`. -/
theorem chiSquareDiv_def {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    (ρ σ : Matrix n n ℂ) :
    chiSquareDiv κ ρ σ =
      by
        classical
        exact if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
          ENNReal.ofReal (RCLike.re (hsInner (ρ - σ) (omegaOp κ σ (ρ - σ))))
        else ⊤ := by
  rfl

/-- Evaluation of `chiSquareDiv` under the support condition
`LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin`. -/
@[simp]
theorem chiSquareDiv_of_ker_le {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    {ρ σ : Matrix n n ℂ} (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    chiSquareDiv κ ρ σ = ENNReal.ofReal (RCLike.re (hsInner (ρ - σ) (omegaOp κ σ (ρ - σ)))) := by
  classical
  rw [chiSquareDiv_def]
  split_ifs
  rfl

/-- Evaluation of `chiSquareDiv` outside the support of `σ`. -/
@[simp]
theorem chiSquareDiv_of_not_ker_le {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    {ρ σ : Matrix n n ℂ} (hker : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    chiSquareDiv κ ρ σ = ⊤ := by
  classical
  rw [chiSquareDiv_def]
  split_ifs
  rfl

/-- Evaluation of `chiSquareDiv` when `σ` is positive definite. -/
theorem chiSquareDiv_of_posDef {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    (ρ : Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    chiSquareDiv κ ρ σ = ENNReal.ofReal (RCLike.re (hsInner (ρ - σ) (omegaOp κ σ (ρ - σ)))) := by
  refine chiSquareDiv_of_ker_le κ fun x hx ↦ ?_
  rw [ker_mulVecLin_eq_bot_of_posDef hσ, Submodule.mem_bot] at hx
  rw [hx]
  exact Submodule.zero_mem _

/-- Real-valued projection `(chiSquareDiv κ ρ σ).toReal` of `chiSquareDiv`. -/
def chiSquareDivReal {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    (ρ σ : Matrix n n ℂ) : ℝ :=
  (chiSquareDiv κ ρ σ).toReal

/-- Definitional expansion of `chiSquareDivReal`. -/
theorem chiSquareDivReal_def {n : Type*} [Fintype n] [DecidableEq n] (κ : ℝ → ℝ)
    (ρ σ : Matrix n n ℂ) :
    chiSquareDivReal κ ρ σ = (chiSquareDiv κ ρ σ).toReal := by
  rfl

/-- The strong data processing inequality (SDPI) constant
$\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)$ (`arXiv:1904.06562`, Eq. `eqn::sdpi_const`),
restricted to states with $\mathrm{supp}(\rho) \subseteq \mathrm{supp}(\sigma)$ and
$\mathrm{supp}(\mathcal{E}(\rho)) \subseteq \mathrm{supp}(\mathcal{E}(\sigma))$ (automatically
satisfied whenever $\sigma, \mathcal{E}(\sigma)$ are full-rank). -/
def sdpiConst {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) : ℝ :=
  sSup {r : ℝ | ∃ ρ : Matrix m m ℂ,
    ρ.IsDensityMatrix ∧ ρ ≠ σ ∧
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
    LinearMap.ker (E σ).mulVecLin ≤ LinearMap.ker (E ρ).mulVecLin ∧
    r = chiSquareDivReal κ (E ρ) (E σ) / chiSquareDivReal κ ρ σ}

/-- Definitional expansion of `sdpiConst`. -/
theorem sdpiConst_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    sdpiConst κ E σ =
      sSup {r : ℝ | ∃ ρ : Matrix m m ℂ,
        ρ.IsDensityMatrix ∧ ρ ≠ σ ∧
        LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin ∧
        LinearMap.ker (E σ).mulVecLin ≤ LinearMap.ker (E ρ).mulVecLin ∧
        r = chiSquareDivReal κ (E ρ) (E σ) / chiSquareDivReal κ ρ σ} := by
  rfl

/-- When both `σ` and `E σ` are positive definite, `sdpiConst κ E σ` simplifies directly to the
supremum over all density matrices `ρ ≠ σ`. -/
theorem sdpiConst_eq_sSup_of_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst κ E σ =
      sSup {r : ℝ | ∃ ρ : Matrix m m ℂ,
        ρ.IsDensityMatrix ∧ ρ ≠ σ ∧
        r = chiSquareDivReal κ (E ρ) (E σ) / chiSquareDivReal κ ρ σ} := by
  rw [sdpiConst_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ, hρ, hne, -, -, rfl⟩
    exact ⟨ρ, hρ, hne, rfl⟩
  · rintro ⟨ρ, hρ, hne, rfl⟩
    refine ⟨ρ, hρ, hne, ?_, ?_, rfl⟩
    · intro x hx
      rw [ker_mulVecLin_eq_bot_of_posDef hσ, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _
    · intro x hx
      rw [ker_mulVecLin_eq_bot_of_posDef hEσ, Submodule.mem_bot] at hx
      rw [hx]
      exact Submodule.zero_mem _

/-- The $\chi^2_{\kappa}$ contraction coefficient $\eta_{\chi^2_{\kappa}}(\mathcal{E}) =
\sup_{\sigma \in \mathfrak{D}^+_n} \eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)$
(`arXiv:1904.06562`, Eq. `eqn::contraction_coef`). -/
def contractionCoef {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  sSup {r : ℝ | ∃ σ : Matrix m m ℂ,
    σ.IsDensityMatrix ∧ σ.PosDef ∧ (E σ).PosDef ∧ r = sdpiConst κ E σ}

/-- Definitional expansion of `contractionCoef`. -/
theorem contractionCoef_def {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    contractionCoef κ E =
      sSup {r : ℝ | ∃ σ : Matrix m m ℂ,
        σ.IsDensityMatrix ∧ σ.PosDef ∧ (E σ).PosDef ∧ r = sdpiConst κ E σ} := by
  rfl

/-- The operator $\Upsilon_{\mathcal{E}, \sigma}^{\kappa} = (\Omega_{\sigma}^{\kappa})^{-1} \circ
\mathcal{E}^{\dagger} \circ \Omega_{\mathcal{E}(\sigma)}^{\kappa} \circ \mathcal{E}$
(`arXiv:1904.06562`, Eq. `eqn::op_Upsilon`). -/
def upsilonOp {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  Ring.inverse (omegaOp κ σ) ∘ₗ Matrix.adjointMap E ∘ₗ omegaOp κ (E σ) ∘ₗ E

/-- Definitional expansion of `upsilonOp`. -/
theorem upsilonOp_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    upsilonOp κ E σ =
      Ring.inverse (omegaOp κ σ) ∘ₗ Matrix.adjointMap E ∘ₗ omegaOp κ (E σ) ∘ₗ E := by
  rfl

/-- Evaluation of `upsilonOp`. -/
@[simp, grind =]
theorem upsilonOp_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ A : Matrix m m ℂ) :
    upsilonOp κ E σ A =
      Ring.inverse (omegaOp κ σ) (Matrix.adjointMap E (omegaOp κ (E σ) (E A))) := by
  rfl

/-- The SDPI ratio $\mathsf{R}_{\mathcal{E}, \sigma}^{\kappa}(A) =
\frac{\mathrm{Re}\,\langle \mathcal{E}(A), \Omega_{\mathcal{E}(\sigma)}^{\kappa}
(\mathcal{E}(A))\rangle_{\mathrm{HS}}}
{\mathrm{Re}\,\langle A, \Omega_{\sigma}^{\kappa}(A)\rangle_{\mathrm{HS}}}$
(`arXiv:1904.06562`, Eq. `eqn::sdpi_ratio_R`). -/
def sdpiRatio {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ A : Matrix m m ℂ) : ℝ :=
  RCLike.re (hsInner (E A) (omegaOp κ (E σ) (E A))) / RCLike.re (hsInner A (omegaOp κ σ A))

/-- Definitional expansion of `sdpiRatio`. -/
theorem sdpiRatio_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ A : Matrix m m ℂ) :
    sdpiRatio κ E σ A =
      RCLike.re (hsInner (E A) (omegaOp κ (E σ) (E A))) /
        RCLike.re (hsInner A (omegaOp κ σ A)) := by
  rfl

/-- The Petz recovery map $\mathcal{R}_{\mathcal{E}, \sigma}(A) =
\sigma^{1/2} \mathcal{E}^{\dagger}\!\bigl(\mathcal{E}(\sigma)^{-1/2} A
\mathcal{E}(\sigma)^{-1/2}\bigr) \sigma^{1/2}$ (`arXiv:1904.06562`, Eq. `eqn::petz_recovery`).
-/
def petzRecovery {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
  gammaOp σ ∘ₗ Matrix.adjointMap E ∘ₗ lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹

/-- Definitional expansion of `petzRecovery`. -/
theorem petzRecovery_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    petzRecovery E σ =
      gammaOp σ ∘ₗ Matrix.adjointMap E ∘ₗ lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹ := by
  rfl

/-- Evaluation of `petzRecovery`. -/
@[simp, grind =]
theorem petzRecovery_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) (A : Matrix n n ℂ) :
    petzRecovery E σ A =
      CFC.sqrt σ *
        Matrix.adjointMap E ((CFC.sqrt (E σ))⁻¹ * A * (CFC.sqrt (E σ))⁻¹) *
        CFC.sqrt σ := by
  rfl

/-- Explicit quantum-classical (QC) channel associated with a POVM `F : n → Matrix n n ℂ` and an
orthonormal basis `ψ` of `EuclideanSpace ℂ n` (`arXiv:1904.06562`, Eq. `eqn::qc_channel`):
$\mathcal{E}(A) = \sum_j \mathrm{Tr}(F_j A) |\psi_j\rangle\langle\psi_j|$. -/
def qcChannel {n : Type*} [Fintype n]
    (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := ∑ j : n, (F j * A).trace • Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j))
  map_add' A B := by
    simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, smul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Definitional expansion of `qcChannel`. -/
theorem qcChannel_def {n : Type*} [Fintype n]
    (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    qcChannel F ψ =
      { toFun := fun A ↦ ∑ j : n, (F j * A).trace • Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j))
        map_add' := fun A B ↦ by
          simp only [Matrix.mul_add, trace_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, smul_smul, Finset.smul_sum,
            RingHom.id_apply] } := by
  rfl

/-- Evaluation of `qcChannel`. -/
@[simp, grind =]
theorem qcChannel_apply {n : Type*} [Fintype n]
    (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (A : Matrix n n ℂ) :
    qcChannel F ψ A = ∑ j : n, (F j * A).trace • Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j)) := by
  rfl

/-- Predicate identifying a quantum-classical (QC) channel (`arXiv:1904.06562`, Eq.
`eqn::qc_channel`). -/
def IsQCChannel {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∃ (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)),
    Matrix.IsPOVM F ∧ E = qcChannel F ψ

/-- Definitional expansion of `IsQCChannel`. -/
theorem isQCChannel_def {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsQCChannel E =
      (∃ (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)),
        Matrix.IsPOVM F ∧ E = qcChannel F ψ) := by
  rfl

/-- Characterization of `IsQCChannel`. -/
@[simp, grind =]
theorem isQCChannel_iff {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} :
    IsQCChannel E ↔
      ∃ (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)),
        Matrix.IsPOVM F ∧ E = qcChannel F ψ := by
  rfl

/-- The $\kappa$-quantum maximal correlation $\mu_{\kappa}(\rho_{1,2})$ of a bipartite state
`ρ` (`arXiv:1904.06562`, Def. `defn::max_corr`). -/
def kappaMaxCorr {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (F : Matrix m m ℂ) (G : Matrix n n ℂ),
    opInner (mhoOp κ ρ.partialTraceRight) 1 F = 0 ∧
    opInner (mhoOp κ ρ.partialTraceLeft) 1 G = 0 ∧
    RCLike.re (opInner (mhoOp κ ρ.partialTraceRight) F F) = 1 ∧
    RCLike.re (opInner (mhoOp κ ρ.partialTraceLeft) G G) = 1 ∧
    r = ‖(ρ * (F ⊗ₖ Gᴴ)).trace‖}

/-- Definitional expansion of `kappaMaxCorr`. -/
theorem kappaMaxCorr_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) (ρ : Matrix (m × n) (m × n) ℂ) :
    kappaMaxCorr κ ρ =
      sSup {r : ℝ | ∃ (F : Matrix m m ℂ) (G : Matrix n n ℂ),
        opInner (mhoOp κ ρ.partialTraceRight) 1 F = 0 ∧
        opInner (mhoOp κ ρ.partialTraceLeft) 1 G = 0 ∧
        RCLike.re (opInner (mhoOp κ ρ.partialTraceRight) F F) = 1 ∧
        RCLike.re (opInner (mhoOp κ ρ.partialTraceLeft) G G) = 1 ∧
        r = ‖(ρ * (F ⊗ₖ Gᴴ)).trace‖} := by
  rfl

/-! ### Tensor Product Superoperators and Qubit Examples -/

/-- Binary tensor product `E₁ ⊗ E₂` of linear maps on matrix algebras. -/
def tensorMap {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    Matrix (m₁ × m₂) (m₁ × m₂) ℂ →ₗ[ℂ] Matrix (n₁ × n₂) (n₁ × n₂) ℂ where
  toFun X := ∑ a : m₁, ∑ b : m₁,
    E₁ (Matrix.single a b 1) ⊗ₖ E₂ (X.submatrix (a, ·) (b, ·))
  map_add' X Y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : (X + Y).submatrix (a, ·) (b, ·) =
        X.submatrix (a, ·) (b, ·) + Y.submatrix (a, ·) (b, ·) := rfl
    rw [hsub, map_add, Matrix.kronecker_add]
  map_smul' c X := by
    simp only [Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hsub : (c • X).submatrix (a, ·) (b, ·) = c • X.submatrix (a, ·) (b, ·) := rfl
    rw [hsub, map_smul, Matrix.kronecker_smul]

/-- Definitional expansion of `tensorMap`. -/
theorem tensorMap_def {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) :
    tensorMap E₁ E₂ =
      { toFun := fun X ↦ ∑ a : m₁, ∑ b : m₁,
          E₁ (Matrix.single a b 1) ⊗ₖ E₂ (X.submatrix (a, ·) (b, ·))
        map_add' := fun X Y ↦ by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hsub : (X + Y).submatrix (a, ·) (b, ·) =
              X.submatrix (a, ·) (b, ·) + Y.submatrix (a, ·) (b, ·) := rfl
          rw [hsub, map_add, Matrix.kronecker_add]
        map_smul' := fun c X ↦ by
          simp only [Finset.smul_sum, RingHom.id_apply]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hsub : (c • X).submatrix (a, ·) (b, ·) = c • X.submatrix (a, ·) (b, ·) := rfl
          rw [hsub, map_smul, Matrix.kronecker_smul] } := by
  rfl

/-- Evaluation formula for `tensorMap`. -/
@[simp, grind =]
theorem tensorMap_apply {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (E₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ)
    (E₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    tensorMap E₁ E₂ X =
      ∑ a : m₁, ∑ b : m₁, E₁ (Matrix.single a b 1) ⊗ₖ E₂ (X.submatrix (a, ·) (b, ·)) := by
  rfl

/-- Multipartite tensor product `⨂_{j} E j` of linear maps on finite-dimensional matrix algebras.
-/
def piTensorMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j : ι, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ) :
    Matrix (∀ j, α j) (∀ j, α j) ℂ →ₗ[ℂ] Matrix (∀ j, β j) (∀ j, β j) ℂ where
  toFun X := ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
    X σ τ • Matrix.piKronecker (fun j ↦ E j (Matrix.single (σ j) (τ j) 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional expansion of `piTensorMap`. -/
theorem piTensorMap_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j : ι, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ) :
    piTensorMap E =
      { toFun := fun X ↦ ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
          X σ τ • Matrix.piKronecker (fun j ↦ E j (Matrix.single (σ j) (τ j) 1))
        map_add' := fun X Y ↦ by
          simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c X ↦ by
          simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] } := by
  rfl

/-- Evaluation formula for `piTensorMap`. -/
@[simp, grind =]
theorem piTensorMap_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j : ι, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ)
    (X : Matrix (∀ j, α j) (∀ j, α j) ℂ) :
    piTensorMap E X = ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
      X σ τ • Matrix.piKronecker (fun j ↦ E j (Matrix.single (σ j) (τ j) 1)) := by
  rfl

/-- The $2 \times 2$ identity matrix $\mathbb{I}_2$. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ :=
  1

/-- Definitional expansion of `pauliI`. -/
theorem pauliI_def : pauliI = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- Entrywise characterization of `pauliI`. -/
@[simp, grind =]
theorem pauliI_apply (i j : Fin 2) : pauliI i j = if i = j then 1 else 0 := by
  rw [pauliI_def, Matrix.one_apply]

/-- The Pauli-$X$ matrix $\sigma_X$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Definitional expansion of `pauliX`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by
  rfl

/-- Explicit matrix entries of `pauliX`. -/
@[simp, grind =]
theorem pauliX_eq : pauliX = !![0, 1; 1, 0] := by
  rw [pauliX_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Pauli-$Y$ matrix $\sigma_Y$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- Definitional expansion of `pauliY`. -/
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by
  rfl

/-- Explicit matrix entries of `pauliY`. -/
@[simp, grind =]
theorem pauliY_eq : pauliY = !![0, -I; I, 0] := by
  rw [pauliY_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Pauli-$Z$ matrix $\sigma_Z$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

/-- Definitional expansion of `pauliZ`. -/
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by
  rfl

/-- Explicit matrix entries of `pauliZ`. -/
@[simp, grind =]
theorem pauliZ_eq : pauliZ = !![1, 0; 0, -1] := by
  rw [pauliZ_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The single-qubit depolarizing channel $\mathcal{E}(\rho) = \varepsilon \rho + (1 - \varepsilon)
\mathrm{Tr}(\rho) \frac{\mathbb{I}_2}{2}$ (`arXiv:1904.06562`, §5.2). -/
def depolarizingChannel (ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := (ε : ℂ) • ρ + ((1 - ε : ℝ) : ℂ) • (ρ.trace • ((2⁻¹ : ℂ) • pauliI))
  map_add' ρ₁ ρ₂ := by
    simp only [trace_add, add_smul, smul_add]
    module
  map_smul' c ρ := by
    simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> ring

/-- Definitional expansion of `depolarizingChannel`. -/
theorem depolarizingChannel_def (ε : ℝ) :
    depolarizingChannel ε =
      { toFun := fun ρ ↦ (ε : ℂ) • ρ + ((1 - ε : ℝ) : ℂ) • (ρ.trace • ((2⁻¹ : ℂ) • pauliI))
        map_add' := fun ρ₁ ρ₂ ↦ by
          simp only [trace_add, add_smul, smul_add]
          module
        map_smul' := fun c ρ ↦ by
          simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
          congr 1 <;> congr 1 <;> ring } := by
  rfl

/-- Evaluation of `depolarizingChannel`. -/
@[simp, grind =]
theorem depolarizingChannel_apply (ε : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel ε ρ =
      (ε : ℂ) • ρ + ((1 - ε : ℝ) : ℂ) • (ρ.trace • ((2⁻¹ : ℂ) • pauliI)) := by
  rfl

end Papers.arxiv_1904_06562
