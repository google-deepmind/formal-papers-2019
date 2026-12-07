module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Gromov, Amit Sever, "The
   Holographic Fishchain", arXiv:1903.10508 (v3), https://arxiv.org/abs/1903.10508, DOI:
   https://doi.org/10.1103/PhysRevLett.123.081602. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Core Definitions for the Holographic Fishchain

Canonical carriers, Lagrangians, lightcone maps, $\mathfrak{so}(1,5)$ charge and current
densities, and vector-representation Lax matrices for Gromov and Sever's holographic
fishchain model (`arXiv:1903.10508v3`).

## Main declarations

* `Papers.arxiv_1903_10508.Vec4`: canonical 4D Euclidean space `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_1903_10508.Vec15`: canonical 6D Minkowski space `ℝ × EuclideanSpace ℝ (Fin 5)`
  equipped with `TauCeti.lorentzForm` of signature `(- + + + + +)`.
* `Papers.arxiv_1903_10508.Vec15C`, `Papers.arxiv_1903_10508.lorentzFormC`: complexified
  6D Minkowski space and bilinear form.
* `Papers.arxiv_1903_10508.lightconeProj`, `Papers.arxiv_1903_10508.lightconeLift`:
  embedding-space lightcone projection and lift (`main.tex:236`).
* `Papers.arxiv_1903_10508.polyakovLagrangian4D`,
  `Papers.arxiv_1903_10508.nambuGotoLagrangian4D`,
  `Papers.arxiv_1903_10508.nambuGotoLagrangian6D`,
  `Papers.arxiv_1903_10508.auxLagrangian6D`,
  `Papers.arxiv_1903_10508.dualLagrangian`: Lagrangians Eq. (6), Eq. (7),
  Eq. (9), Eq. (10), and Eq. (2).
* `Papers.arxiv_1903_10508.chargeOp`, `Papers.arxiv_1903_10508.currentOp`,
  `Papers.arxiv_1903_10508.laxL6Op`, `Papers.arxiv_1903_10508.laxV6Op`,
  `Papers.arxiv_1903_10508.monodromy6Op`, `Papers.arxiv_1903_10508.transfer6`:
  $\mathfrak{so}(1,5)$ charges, currents, and representation `6` Lax pair (Eq. (14),
  Eq. (16)).

## Source correspondence

* `main.tex:168` (Eq. (2)): `dualLagrangian`
* `main.tex:205` (Eq. (6)): `polyakovLagrangian4D`
* `main.tex:209` (Eq. (7)): `nambuGotoLagrangian4D`
* `main.tex:236`: `lightconePlus`, `lightconeProj`, `lightconeLift`
* `main.tex:240` (Eq. (9)): `nambuGotoLagrangian6D`
* `main.tex:248` (Eq. (10)): `auxLagrangian6D`
* `main.tex:259` (Eq. (11)): `fishchainPotential`
* `main.tex:276,278` (Eq. (14)): `chargeOp`, `currentOp`, `chargeMat`, `currentMat`
* `main.tex:290-292` (Eq. (16)): `laxL6Op`, `laxV6Op`, `monodromy6Op`, `transfer6`
-/

public section

namespace Papers.arxiv_1903_10508

open Real Matrix

/-! ### Canonical 4D and 6D spaces -/

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Six-dimensional Minkowski space `ℝ^{1,5}` with signature `(- + + + + +)` via
`TauCeti.lorentzForm`, where component `.1` corresponds to index `-1` and `.2 k` (`k : Fin 5`)
corresponds to indices `0, 1, 2, 3, 4`. -/
abbrev Vec15 : Type := ℝ × EuclideanSpace ℝ (Fin 5)

/-- Complexified six-dimensional Minkowski space `ℂ^{1,5}` for saddle-point and spinor
computations, where `.1` corresponds to index `-1` and `.2 k` corresponds to `0, 1, 2, 3, 4`. -/
abbrev Vec15C : Type := ℂ × (Fin 5 → ℂ)

/-- The `(- + + + + +)` Minkowski metric matrix on `Fin 6`. -/
def eta6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), 1, 1, 1, 1, 1]

/-- The `(- + + + + +)` Minkowski metric matrix on `Fin 6` over `ℂ`. -/
def eta6C : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, 1, 1]

lemma eta6_def : eta6 = Matrix.diagonal ![(-1 : ℝ), 1, 1, 1, 1, 1] := by rw [eta6]

lemma eta6C_def : eta6C = Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, 1, 1] := by rw [eta6C]

@[simp]
lemma eta6_sq : eta6 * eta6 = 1 := by
  rw [eta6_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp]
lemma eta6C_sq : eta6C * eta6C = 1 := by
  rw [eta6C_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Coordinate equivalence between `Vec15` and `Fin 6 → ℝ`. -/
def vec15EquivFin6 : Vec15 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X := Fin.cases X.1 (fun k ↦ X.2 k)
  map_add' X Y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' c X := by
    ext i
    cases i using Fin.cases <;> simp
  invFun v := (v 0, WithLp.toLp 2 (fun k ↦ v k.succ))
  left_inv X := by
    ext <;> simp
  right_inv v := by
    ext i
    cases i using Fin.cases <;> simp

/-- Coordinate equivalence between `Vec15C` and `Fin 6 → ℂ`. -/
def vec15CEquivFin6 : Vec15C ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun X := Fin.cases X.1 (fun k ↦ X.2 k)
  map_add' X Y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' c X := by
    ext i
    cases i using Fin.cases <;> simp
  invFun v := (v 0, fun k ↦ v k.succ)
  left_inv X := by
    ext <;> simp
  right_inv v := by
    ext i
    cases i using Fin.cases <;> simp

@[simp]
lemma vec15EquivFin6_zero (X : Vec15) : vec15EquivFin6 X 0 = X.1 := by
  rw [vec15EquivFin6]
  simp

@[simp]
lemma vec15EquivFin6_succ (X : Vec15) (k : Fin 5) :
    vec15EquivFin6 X k.succ = X.2 k := by
  rw [vec15EquivFin6]
  simp

@[simp]
lemma vec15CEquivFin6_zero (X : Vec15C) : vec15CEquivFin6 X 0 = X.1 := by
  rw [vec15CEquivFin6]
  simp

@[simp]
lemma vec15CEquivFin6_succ (X : Vec15C) (k : Fin 5) :
    vec15CEquivFin6 X k.succ = X.2 k := by
  rw [vec15CEquivFin6]
  simp

@[simp]
lemma vec15EquivFin6_symm_fst (v : Fin 6 → ℝ) : (vec15EquivFin6.symm v).1 = v 0 := by
  rw [vec15EquivFin6]
  simp

@[simp]
lemma vec15EquivFin6_symm_snd (v : Fin 6 → ℝ) (k : Fin 5) :
    (vec15EquivFin6.symm v).2 k = v k.succ := by
  rw [vec15EquivFin6]
  simp

@[simp]
lemma vec15CEquivFin6_symm_fst (v : Fin 6 → ℂ) : (vec15CEquivFin6.symm v).1 = v 0 := by
  rw [vec15CEquivFin6]
  simp

@[simp]
lemma vec15CEquivFin6_symm_snd (v : Fin 6 → ℂ) (k : Fin 5) :
    (vec15CEquivFin6.symm v).2 k = v k.succ := by
  rw [vec15CEquivFin6]
  simp

/-- Complexified `(- + + + + +)` Minkowski bilinear form on `Vec15C`. -/
def lorentzFormC : Vec15C →ₗ[ℂ] Vec15C →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦ -X.1 * Y.1 + ∑ k : Fin 5, X.2 k * Y.2 k
      map_add' := fun Y Z ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c Y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm, ← Finset.mul_sum]
        ring }
  map_add' X Y := LinearMap.ext fun Z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c X := LinearMap.ext fun Z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mul_assoc, ← Finset.mul_sum]
    ring

@[simp]
lemma lorentzFormC_apply (X Y : Vec15C) :
    lorentzFormC X Y = -X.1 * Y.1 + ∑ k : Fin 5, X.2 k * Y.2 k := by
  rw [lorentzFormC]
  rfl

lemma lorentzFormC_comm (X Y : Vec15C) : lorentzFormC X Y = lorentzFormC Y X := by
  simp only [lorentzFormC_apply]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Canonical real-to-complex embedding `Vec15 →ₗ[ℝ] Vec15C`. -/
def realToVec15C : Vec15 →ₗ[ℝ] Vec15C where
  toFun X := ((X.1 : ℂ), fun k ↦ (X.2 k : ℂ))
  map_add' X Y := by
    ext <;> simp
  map_smul' c X := by
    ext <;> simp

@[simp]
lemma realToVec15C_fst (X : Vec15) : (realToVec15C X).1 = (X.1 : ℂ) := by
  rw [realToVec15C]
  rfl

@[simp]
lemma realToVec15C_snd (X : Vec15) (k : Fin 5) : (realToVec15C X).2 k = (X.2 k : ℂ) := by
  rw [realToVec15C]
  rfl

lemma lorentzFormC_realToVec15C (X Y : Vec15) :
    lorentzFormC (realToVec15C X) (realToVec15C Y) = (TauCeti.lorentzForm X Y : ℂ) := by
  rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, lorentzFormC_apply, mul_comm, sub_eq_neg_add]

lemma lorentzForm_eq_eta6 (X Y : Vec15) :
    TauCeti.lorentzForm X Y = vec15EquivFin6 X ⬝ᵥ eta6.mulVec (vec15EquivFin6 Y) := by
  rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct, eta6_def]
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    vec15EquivFin6_zero, vec15EquivFin6_succ, Fin.isValue, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

lemma lorentzFormC_eq_eta6C (X Y : Vec15C) :
    lorentzFormC X Y = vec15CEquivFin6 X ⬝ᵥ eta6C.mulVec (vec15CEquivFin6 Y) := by
  rw [eta6C_def]
  simp only [lorentzFormC_apply, mulVec_diagonal, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, vec15CEquivFin6_zero, vec15CEquivFin6_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

/-! ### Embedding space lightcone maps -/

/-- Lightcone coordinate `X⁺ = X⁰ + X⁻¹` (`main.tex:236`). -/
def lightconePlus (X : Vec15) : ℝ := X.2 0 + X.1

lemma lightconePlus_def (X : Vec15) : lightconePlus X = X.2 0 + X.1 := by rw [lightconePlus]

/-- Projective lightcone map `x^μ = X^μ / X⁺` for `μ = 1, ..., 4` (`main.tex:236`). -/
noncomputable def lightconeProj (X : Vec15) : Vec4 :=
  WithLp.toLp 2 (fun μ : Fin 4 ↦ X.2 μ.succ / lightconePlus X)

@[simp]
lemma lightconeProj_apply (X : Vec15) (μ : Fin 4) :
    lightconeProj X μ = X.2 μ.succ / lightconePlus X := by
  rw [lightconeProj]

/-- Canonical lift from `(X⁺, x) ∈ ℝ × ℝ⁴` onto the null lightcone `X² = 0` (`main.tex:236`). -/
noncomputable def lightconeLift (Xp : ℝ) (x : Vec4) : Vec15 :=
  (Xp / 2 * (1 + ‖x‖ ^ 2),
    WithLp.toLp 2 (Fin.cases (Xp / 2 * (1 - ‖x‖ ^ 2)) (fun μ : Fin 4 ↦ Xp * x μ)))

@[simp]
lemma lightconeLift_fst (Xp : ℝ) (x : Vec4) :
    (lightconeLift Xp x).1 = Xp / 2 * (1 + ‖x‖ ^ 2) := by
  rw [lightconeLift]

@[simp]
lemma lightconeLift_snd_zero (Xp : ℝ) (x : Vec4) :
    (lightconeLift Xp x).2 0 = Xp / 2 * (1 - ‖x‖ ^ 2) := by
  rw [lightconeLift]
  simp

@[simp]
lemma lightconeLift_snd_succ (Xp : ℝ) (x : Vec4) (μ : Fin 4) :
    (lightconeLift Xp x).2 μ.succ = Xp * x μ := by
  rw [lightconeLift]
  simp

@[simp]
lemma lightconePlus_lightconeLift (Xp : ℝ) (x : Vec4) :
    lightconePlus (lightconeLift Xp x) = Xp := by
  simp only [lightconePlus_def, lightconeLift_fst, lightconeLift_snd_zero]
  ring

@[simp]
lemma lightconeProj_lightconeLift {Xp : ℝ} (hXp : Xp ≠ 0) (x : Vec4) :
    lightconeProj (lightconeLift Xp x) = x := by
  ext μ
  simp [hXp]

/-! ### Fishchain potentials and Lagrangians -/

/-- Effective string potential `ℒ = 2 ∏_i (-X_i · X_{i+1})^{-1/J}` (`\label{Virasoro}`). -/
noncomputable def fishchainPotential {J : ℕ} [NeZero J] (X : Fin J → Vec15) : ℝ :=
  2 * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) ^ (-(1 : ℝ) / (J : ℝ))

lemma fishchainPotential_def {J : ℕ} [NeZero J] (X : Fin J → Vec15) :
    fishchainPotential X =
      2 * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
  rw [fishchainPotential]

/-- Complexified/branched Virasoro potential condition `(ℒ/2)^J ∏_i (-X_i · X_{i+1}) = 1`
covering all `J`-th roots of unity (`main.tex:218,259`). -/
def IsPotentialBranch {J : ℕ} [NeZero J] (Lval : ℂ) (X : Fin J → Vec15C) : Prop :=
  (Lval / 2) ^ J * ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) = 1

lemma isPotentialBranch_def {J : ℕ} [NeZero J] (Lval : ℂ) (X : Fin J → Vec15C) :
    IsPotentialBranch Lval X =
      ((Lval / 2) ^ J * ∏ i : Fin J, (-lorentzFormC (X i) (X (i + 1))) = 1) := by
  rw [IsPotentialBranch]

/-- Signed real potential branch `ℒ = s * fishchainPotential X` (`s = ±1`)
(`main.tex:218,320`). -/
noncomputable def signedFishchainPotential {J : ℕ} [NeZero J] (s : ℝ)
    (X : Fin J → Vec15) : ℝ :=
  s * fishchainPotential X

lemma signedFishchainPotential_def {J : ℕ} [NeZero J] (s : ℝ) (X : Fin J → Vec15) :
    signedFishchainPotential s X = s * fishchainPotential X := by
  rw [signedFishchainPotential]

/-- Polyakov-type 4D fishchain Lagrangian (`\label{Lpo}`, `main.tex:205`). -/
noncomputable def polyakovLagrangian4D (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (x v : Fin J → Vec4) : ℝ :=
  ((2 * (J : ℝ) - 1) / (2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
      (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) +
    gamma * ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)

lemma polyakovLagrangian4D_def (J : ℕ) [NeZero J] (xi gamma : ℝ) (x v : Fin J → Vec4) :
    polyakovLagrangian4D J xi gamma x v =
      ((2 * (J : ℝ) - 1) / (2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
          (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) +
        gamma * ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := by
  rw [polyakovLagrangian4D]

/-- Nambu-Goto-type 4D fishchain Lagrangian density (`\label{Sng}`, `main.tex:209`),
where the action is `S = ∫ (2 J ξ · ...) dt` = `ξ ∫ (2 J · ...) dt`. -/
noncomputable def nambuGotoLagrangian4D (J : ℕ) [NeZero J] (xi : ℝ) (x v : Fin J → Vec4) : ℝ :=
  2 * (J : ℝ) * xi *
    (∏ i : Fin J, ‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ)))

lemma nambuGotoLagrangian4D_def (J : ℕ) [NeZero J] (xi : ℝ) (x v : Fin J → Vec4) :
    nambuGotoLagrangian4D J xi x v =
      2 * (J : ℝ) * xi *
        (∏ i : Fin J, ‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ))) := by
  rw [nambuGotoLagrangian4D]

/-- Uplifted 6D embedding-space Nambu-Goto Lagrangian (`\label{Lup}`, `main.tex:240`). -/
noncomputable def nambuGotoLagrangian6D (J : ℕ) [NeZero J] (X V : Fin J → Vec15) : ℝ :=
  2 * (J : ℝ) *
    (∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
      (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) ^ ((1 : ℝ) / (2 * (J : ℝ)))

lemma nambuGotoLagrangian6D_def (J : ℕ) [NeZero J] (X V : Fin J → Vec15) :
    nambuGotoLagrangian6D J X V =
      2 * (J : ℝ) *
        (∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
          (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) ^ ((1 : ℝ) / (2 * (J : ℝ))) := by
  rw [nambuGotoLagrangian6D]

/-- Auxiliary-field disentangled 6D fishchain Lagrangian (`\label{actbetas}`, `main.tex:248`). -/
noncomputable def auxLagrangian6D (J : ℕ) [NeZero J] (X V : Fin J → Vec15)
    (alpha : Fin J → ℝ) (gamma : ℝ) (eta : Fin J → ℝ) : ℝ :=
  -∑ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) +
    eta i * TauCeti.lorentzForm (X i) (X i) +
    gamma * ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)))

lemma auxLagrangian6D_def (J : ℕ) [NeZero J] (X V : Fin J → Vec15)
    (alpha : Fin J → ℝ) (gamma : ℝ) (eta : Fin J → ℝ) :
    auxLagrangian6D J X V alpha gamma eta =
      -∑ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) +
        eta i * TauCeti.lorentzForm (X i) (X i) +
        gamma * ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))) := by
  rw [auxLagrangian6D]

/-- Gauge-fixed dual fishchain Lagrangian `∑_i L_i` (`\label{actf}`, `main.tex:168`). -/
noncomputable def dualLagrangian (J : ℕ) [NeZero J] (X V : Fin J → Vec15)
    (eta : Fin J → ℝ) (R2 : ℝ) : ℝ :=
  ∑ i : Fin J, (-TauCeti.lorentzForm (V i) (V i) / 2 - fishchainPotential X / 2 -
    eta i * (TauCeti.lorentzForm (X i) (X i) + R2) + R2)

lemma dualLagrangian_def (J : ℕ) [NeZero J] (X V : Fin J → Vec15)
    (eta : Fin J → ℝ) (R2 : ℝ) :
    dualLagrangian J X V eta R2 =
      ∑ i : Fin J, (-TauCeti.lorentzForm (V i) (V i) / 2 - fishchainPotential X / 2 -
        eta i * (TauCeti.lorentzForm (X i) (X i) + R2) + R2) := by
  rw [dualLagrangian]

/-! ### `SO(1,5)` bivectors, charges, currents, and representation `6` Lax pair -/

/-- Bivector `(A ∧ B)` as a linear operator on `Vec15`: `W ↦ (B · W) A - (A · W) B`,
corresponding to the antisymmetric matrix `A^M B^N - A^N B^M` lowered by `η`. -/
noncomputable def bivectorOp (A B : Vec15) : Vec15 →ₗ[ℝ] Vec15 where
  toFun W := TauCeti.lorentzForm B W • A - TauCeti.lorentzForm A W • B
  map_add' W₁ W₂ := by
    simp only [map_add, add_smul]
    abel
  map_smul' c W := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

@[simp]
lemma bivectorOp_apply (A B W : Vec15) :
    bivectorOp A B W = TauCeti.lorentzForm B W • A - TauCeti.lorentzForm A W • B := by
  rw [bivectorOp]
  rfl

/-- Complexified bivector `(A ∧ B)` as a `ℂ`-linear operator on `Vec15C`:
`W ↦ (B · W) A - (A · W) B`. -/
def bivectorOpC (A B : Vec15C) : Vec15C →ₗ[ℂ] Vec15C where
  toFun W := lorentzFormC B W • A - lorentzFormC A W • B
  map_add' W₁ W₂ := by
    simp only [map_add, add_smul]
    abel
  map_smul' c W := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul]

@[simp]
lemma bivectorOpC_apply (A B W : Vec15C) :
    bivectorOpC A B W = lorentzFormC B W • A - lorentzFormC A W • B := by
  rw [bivectorOpC]
  rfl

/-- Upper-index antisymmetric `6 × 6` bivector matrix `A^M B^N - A^N B^M`. -/
def bivectorMat (A B : Vec15) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun M N ↦ vec15EquivFin6 A M * vec15EquivFin6 B N -
    vec15EquivFin6 A N * vec15EquivFin6 B M

/-- Complexified upper-index antisymmetric `6 × 6` bivector matrix `A^M B^N - A^N B^M`. -/
def bivectorMatC (A B : Vec15C) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun M N ↦ vec15CEquivFin6 A M * vec15CEquivFin6 B N -
    vec15CEquivFin6 A N * vec15CEquivFin6 B M

@[simp]
lemma bivectorMat_apply (A B : Vec15) (M N : Fin 6) :
    bivectorMat A B M N = vec15EquivFin6 A M * vec15EquivFin6 B N -
      vec15EquivFin6 A N * vec15EquivFin6 B M := by
  rw [bivectorMat]
  rfl

@[simp]
lemma bivectorMatC_apply (A B : Vec15C) (M N : Fin 6) :
    bivectorMatC A B M N = vec15CEquivFin6 A M * vec15CEquivFin6 B N -
      vec15CEquivFin6 A N * vec15CEquivFin6 B M := by
  rw [bivectorMatC]
  rfl

lemma bivectorMat_skew (A B : Vec15) (M N : Fin 6) :
    bivectorMat A B M N = -bivectorMat A B N M := by
  simp only [bivectorMat_apply]
  ring

lemma bivectorMatC_skew (A B : Vec15C) (M N : Fin 6) :
    bivectorMatC A B M N = -bivectorMatC A B N M := by
  simp only [bivectorMatC_apply]
  ring

/-- Site `SO(1,5)` charge operator `q_i = 2 Ẋ_i^{[M} X_i^{N]} = Ẋ_i ∧ X_i` (`main.tex:276`). -/
noncomputable def chargeOp (X V : Vec15) : Vec15 →ₗ[ℝ] Vec15 := bivectorOp V X

/-- Site `SO(1,5)` charge operator in `ℂ^{1,5}`. -/
def chargeOpC (X V : Vec15C) : Vec15C →ₗ[ℂ] Vec15C := bivectorOpC V X

/-- Upper-index charge matrix `q_i^{MN} = 2 Ẋ_i^{[M} X_i^{N]}` (`main.tex:276`). -/
def chargeMat (X V : Vec15) : Matrix (Fin 6) (Fin 6) ℝ := bivectorMat V X

/-- Complexified upper-index charge matrix `q_i^{MN}` (`main.tex:276`). -/
def chargeMatC (X V : Vec15C) : Matrix (Fin 6) (Fin 6) ℂ := bivectorMatC V X

/-- Site `SO(1,5)` current operator `j_i = 2 X_{i-1}^{[M} X_i^{N]} / (X_{i-1} · X_i)`
(`\label{qcons}`, `main.tex:278`). -/
noncomputable def currentOp (Xprev X : Vec15) : Vec15 →ₗ[ℝ] Vec15 :=
  (TauCeti.lorentzForm Xprev X)⁻¹ • bivectorOp Xprev X

/-- Complexified site `SO(1,5)` current operator (`\label{qcons}`, `main.tex:278`). -/
noncomputable def currentOpC (Xprev X : Vec15C) : Vec15C →ₗ[ℂ] Vec15C :=
  (lorentzFormC Xprev X)⁻¹ • bivectorOpC Xprev X

/-- Upper-index current matrix `j_i^{MN}` (`\label{qcons}`, `main.tex:278`). -/
noncomputable def currentMat (Xprev X : Vec15) : Matrix (Fin 6) (Fin 6) ℝ :=
  (TauCeti.lorentzForm Xprev X)⁻¹ • bivectorMat Xprev X

/-- Complexified upper-index current matrix `j_i^{MN}` (`\label{qcons}`, `main.tex:278`). -/
noncomputable def currentMatC (Xprev X : Vec15C) : Matrix (Fin 6) (Fin 6) ℂ :=
  (lorentzFormC Xprev X)⁻¹ • bivectorMatC Xprev X

lemma chargeOp_def (X V : Vec15) : chargeOp X V = bivectorOp V X := by rw [chargeOp]

lemma chargeOpC_def (X V : Vec15C) : chargeOpC X V = bivectorOpC V X := by rw [chargeOpC]

lemma chargeMat_def (X V : Vec15) : chargeMat X V = bivectorMat V X := by rw [chargeMat]

lemma chargeMatC_def (X V : Vec15C) : chargeMatC X V = bivectorMatC V X := by rw [chargeMatC]

lemma currentOp_def (Xprev X : Vec15) :
    currentOp Xprev X = (TauCeti.lorentzForm Xprev X)⁻¹ • bivectorOp Xprev X := by
  rw [currentOp]

lemma currentOpC_def (Xprev X : Vec15C) :
    currentOpC Xprev X = (lorentzFormC Xprev X)⁻¹ • bivectorOpC Xprev X := by
  rw [currentOpC]

lemma currentMat_def (Xprev X : Vec15) :
    currentMat Xprev X = (TauCeti.lorentzForm Xprev X)⁻¹ • bivectorMat Xprev X := by
  rw [currentMat]

lemma currentMatC_def (Xprev X : Vec15C) :
    currentMatC Xprev X = (lorentzFormC Xprev X)⁻¹ • bivectorMatC Xprev X := by
  rw [currentMatC]

@[simp]
lemma chargeOp_apply (X V W : Vec15) :
    chargeOp X V W = TauCeti.lorentzForm X W • V - TauCeti.lorentzForm V W • X := by
  rw [chargeOp_def, bivectorOp_apply]

@[simp]
lemma chargeOpC_apply (X V W : Vec15C) :
    chargeOpC X V W = lorentzFormC X W • V - lorentzFormC V W • X := by
  rw [chargeOpC_def, bivectorOpC_apply]

@[simp]
lemma chargeMat_apply (X V : Vec15) (M N : Fin 6) :
    chargeMat X V M N = vec15EquivFin6 V M * vec15EquivFin6 X N -
      vec15EquivFin6 V N * vec15EquivFin6 X M := by
  rw [chargeMat_def, bivectorMat_apply]

@[simp]
lemma chargeMatC_apply (X V : Vec15C) (M N : Fin 6) :
    chargeMatC X V M N = vec15CEquivFin6 V M * vec15CEquivFin6 X N -
      vec15CEquivFin6 V N * vec15CEquivFin6 X M := by
  rw [chargeMatC_def, bivectorMatC_apply]

@[simp]
lemma currentOp_apply (Xprev X W : Vec15) :
    currentOp Xprev X W =
      (TauCeti.lorentzForm Xprev X)⁻¹ •
        (TauCeti.lorentzForm X W • Xprev - TauCeti.lorentzForm Xprev W • X) := by
  rw [currentOp_def, LinearMap.smul_apply, bivectorOp_apply]

@[simp]
lemma currentOpC_apply (Xprev X W : Vec15C) :
    currentOpC Xprev X W =
      (lorentzFormC Xprev X)⁻¹ •
        (lorentzFormC X W • Xprev - lorentzFormC Xprev W • X) := by
  rw [currentOpC_def, LinearMap.smul_apply, bivectorOpC_apply]

@[simp]
lemma currentMat_apply (Xprev X : Vec15) (M N : Fin 6) :
    currentMat Xprev X M N = (TauCeti.lorentzForm Xprev X)⁻¹ *
      (vec15EquivFin6 Xprev M * vec15EquivFin6 X N -
        vec15EquivFin6 Xprev N * vec15EquivFin6 X M) := by
  rw [currentMat_def, Matrix.smul_apply, bivectorMat_apply, smul_eq_mul]

@[simp]
lemma currentMatC_apply (Xprev X : Vec15C) (M N : Fin 6) :
    currentMatC Xprev X M N = (lorentzFormC Xprev X)⁻¹ *
      (vec15CEquivFin6 Xprev M * vec15CEquivFin6 X N -
        vec15CEquivFin6 Xprev N * vec15CEquivFin6 X M) := by
  rw [currentMatC_def, Matrix.smul_apply, bivectorMatC_apply, smul_eq_mul]

/-- Total `SO(1,5)` charge operator `𝒬 = ∑_i q_i` (`main.tex:280`). -/
noncomputable def totalChargeOp {J : ℕ} (X V : Fin J → Vec15) : Vec15 →ₗ[ℝ] Vec15 :=
  ∑ i : Fin J, chargeOp (X i) (V i)

/-- Complexified total `SO(1,5)` charge operator `𝒬 = ∑_i q_i` (`main.tex:280`). -/
def totalChargeOpC {J : ℕ} (X V : Fin J → Vec15C) : Vec15C →ₗ[ℂ] Vec15C :=
  ∑ i : Fin J, chargeOpC (X i) (V i)

/-- Total upper-index `SO(1,5)` charge matrix `𝒬^{MN} = ∑_i q_i^{MN}` (`main.tex:280`). -/
def totalChargeMatC {J : ℕ} (X V : Fin J → Vec15C) : Matrix (Fin 6) (Fin 6) ℂ :=
  ∑ i : Fin J, chargeMatC (X i) (V i)

lemma totalChargeOp_def {J : ℕ} (X V : Fin J → Vec15) :
    totalChargeOp X V = ∑ i : Fin J, chargeOp (X i) (V i) := by rw [totalChargeOp]

lemma totalChargeOpC_def {J : ℕ} (X V : Fin J → Vec15C) :
    totalChargeOpC X V = ∑ i : Fin J, chargeOpC (X i) (V i) := by rw [totalChargeOpC]

lemma totalChargeMatC_def {J : ℕ} (X V : Fin J → Vec15C) :
    totalChargeMatC X V = ∑ i : Fin J, chargeMatC (X i) (V i) := by rw [totalChargeMatC]

/-- Spacelike Lax operator `𝕃^6_i(u) = u² I + u q_i + ½ q_i²` in irrep `6`
(`\label{LV6}`, `main.tex:292`). -/
noncomputable def laxL6Op (X V : Vec15) (u : ℝ) : Vec15 →ₗ[ℝ] Vec15 :=
  u ^ 2 • LinearMap.id + u • chargeOp X V + ((1 / 2 : ℝ) • (chargeOp X V * chargeOp X V))

/-- Timelike connection `𝕍^6_i(u) = (ℒ / (2u)) j_i` in irrep `6`
(`\label{LV6}`, `main.tex:292`). -/
noncomputable def laxV6Op (Lval u : ℝ) (Xprev X : Vec15) : Vec15 →ₗ[ℝ] Vec15 :=
  (Lval / (2 * u)) • currentOp Xprev X

/-- Complexified spacelike Lax operator `𝕃^6_i(u)` in irrep `6` (`\label{LV6}`). -/
noncomputable def laxL6OpC (X V : Vec15C) (u : ℂ) : Vec15C →ₗ[ℂ] Vec15C :=
  u ^ 2 • LinearMap.id + u • chargeOpC X V + ((1 / 2 : ℂ) • (chargeOpC X V * chargeOpC X V))

/-- Complexified timelike connection `𝕍^6_i(u)` in irrep `6` (`\label{LV6}`). -/
noncomputable def laxV6OpC (Lval u : ℂ) (Xprev X : Vec15C) : Vec15C →ₗ[ℂ] Vec15C :=
  (Lval / (2 * u)) • currentOpC Xprev X

lemma laxL6Op_def (X V : Vec15) (u : ℝ) :
    laxL6Op X V u =
      u ^ 2 • LinearMap.id + u • chargeOp X V + ((1 / 2 : ℝ) • (chargeOp X V * chargeOp X V)) := by
  rw [laxL6Op]

lemma laxV6Op_def (Lval u : ℝ) (Xprev X : Vec15) :
    laxV6Op Lval u Xprev X = (Lval / (2 * u)) • currentOp Xprev X := by
  rw [laxV6Op]

lemma laxL6OpC_def (X V : Vec15C) (u : ℂ) :
    laxL6OpC X V u = u ^ 2 • LinearMap.id + u • chargeOpC X V +
      ((1 / 2 : ℂ) • (chargeOpC X V * chargeOpC X V)) := by
  rw [laxL6OpC]

lemma laxV6OpC_def (Lval u : ℂ) (Xprev X : Vec15C) :
    laxV6OpC Lval u Xprev X = (Lval / (2 * u)) • currentOpC Xprev X := by
  rw [laxV6OpC]

/-- Ordered monodromy `Ω^6(u) = 𝕃^6_J(u) ⋯ 𝕃^6_2(u) 𝕃^6_1(u)` (`main.tex:290`). -/
noncomputable def monodromy6Op {J : ℕ} (X V : Fin J → Vec15) (u : ℝ) : Vec15 →ₗ[ℝ] Vec15 :=
  (List.finRange J).foldl (fun acc i ↦ laxL6Op (X i) (V i) u * acc) LinearMap.id

/-- Transfer matrix `𝕋^6(u) = tr Ω^6(u)` (`main.tex:290`). -/
noncomputable def transfer6 {J : ℕ} (X V : Fin J → Vec15) (u : ℝ) : ℝ :=
  LinearMap.trace ℝ Vec15 (monodromy6Op X V u)

/-- Complexified ordered monodromy `Ω^6(u)` in irrep `6` (`main.tex:290`). -/
noncomputable def monodromy6OpC {J : ℕ} (X V : Fin J → Vec15C) (u : ℂ) : Vec15C →ₗ[ℂ] Vec15C :=
  (List.finRange J).foldl (fun acc i ↦ laxL6OpC (X i) (V i) u * acc) LinearMap.id

/-- Complexified transfer matrix `𝕋^6(u) = tr Ω^6(u)` (`main.tex:290`). -/
noncomputable def transfer6C {J : ℕ} (X V : Fin J → Vec15C) (u : ℂ) : ℂ :=
  LinearMap.trace ℂ Vec15C (monodromy6OpC X V u)

lemma monodromy6Op_def {J : ℕ} (X V : Fin J → Vec15) (u : ℝ) :
    monodromy6Op X V u =
      (List.finRange J).foldl (fun acc i ↦ laxL6Op (X i) (V i) u * acc) LinearMap.id := by
  rw [monodromy6Op]

lemma transfer6_def {J : ℕ} (X V : Fin J → Vec15) (u : ℝ) :
    transfer6 X V u = LinearMap.trace ℝ Vec15 (monodromy6Op X V u) := by
  rw [transfer6]

lemma monodromy6OpC_def {J : ℕ} (X V : Fin J → Vec15C) (u : ℂ) :
    monodromy6OpC X V u =
      (List.finRange J).foldl (fun acc i ↦ laxL6OpC (X i) (V i) u * acc) LinearMap.id := by
  rw [monodromy6OpC]

lemma transfer6C_def {J : ℕ} (X V : Fin J → Vec15C) (u : ℂ) :
    transfer6C X V u = LinearMap.trace ℂ Vec15C (monodromy6OpC X V u) := by
  rw [transfer6C]

end Papers.arxiv_1903_10508
