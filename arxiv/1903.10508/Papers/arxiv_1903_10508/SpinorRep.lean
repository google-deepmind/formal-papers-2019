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

public import Papers.arxiv_1903_10508.Defs
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.LowRank.Six.GeneralLinear
public import TauCeti.RepresentationTheory.Spin.Exceptional.Six.ExteriorSquare
public import TauCeti.RepresentationTheory.Spin.Exceptional.Six.Hyperbolic

import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Spinor Representation `4` and `4 ⊗ 4 → 6` Projection for `SO(1,5)`

Explicit `ℂ`-linear isometry between complexified 6D Minkowski space `Vec15C` and the exterior
square `⋀[ℂ]^2 (Fin 4 → ℂ)` (and `TauCeti.SplitEvenSpace ℂ 3`), realization of the even Clifford
algebra `CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)` as `M₄(ℂ) × M₄(ℂ)` (compatible with
`TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ`), the 6D `σ`-matrices `Σ_{MN}` satisfying the
`so(1,5)` commutation relations, and the `4 ⊗ 4 → 6` intertwining between `sl(4, ℂ)` derivations
on `⋀[ℂ]^2 (Fin 4 → ℂ)` and `so(1,5)` vector operators on `Vec15C` (`main.tex:295`).
All results use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1903_10508.vec15CEquivSplit`,
  `Papers.arxiv_1903_10508.vec15CEquivWedge`: canonical `ℂ`-linear isometries from
  `(Vec15C, lorentzFormC)` to `TauCeti.SplitEvenSpace ℂ 3` and `⋀[ℂ]^2 (Fin 4 → ℂ)`.
* `Papers.arxiv_1903_10508.spinorA`, `Papers.arxiv_1903_10508.spinorB`: chiral `4 × 4`
  antisymmetric Weyl matrices satisfying `A(X) B(Y) + A(Y) B(X) = (X · Y) I₄`.
* `Papers.arxiv_1903_10508.cliffordToMatrix8`,
  `Papers.arxiv_1903_10508.evenCliffordEquivMatrixProd`: explicit `8 × 8` Dirac representation
  of `CliffordAlgebra (TauCeti.splitEvenForm ℂ 3)` and algebra isomorphism of its even subalgebra
  onto `Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ`.
* `Papers.arxiv_1903_10508.sigma6Mat`: 6D `σ`-matrices `Σ_{MN}` (`main.tex:295`) with
  antisymmetry, tracelessness, and exact `so(1,5)` commutation relations.
* `Papers.arxiv_1903_10508.spinorRepMat`, `Papers.arxiv_1903_10508.spinorBivectorMat`:
  spinor-representation map `F ↦ -(i/2) ∑_{M,N} F^{MN} Σ_{MN}`.
* `Papers.arxiv_1903_10508.ext2Deriv`,
  `Papers.arxiv_1903_10508.ext2Deriv_spinorBivectorMat`,
  `Papers.arxiv_1903_10508.exteriorPower_map_add_smul_id`: exterior-square derivation and exact
  `4 ⊗ 4 → 6` intertwining with `bivectorOpC`.

## Source correspondence

* `main.tex:295`: 6D `σ`-matrices `Σ_{MN}`, irrep `4` generators, and `4 ⊗ 4 → 6` projection.
-/

public section

namespace Papers.arxiv_1903_10508

open Matrix Complex

/-! ### Standard basis of `Vec15C` and hyperbolic isometry to `⋀²(ℂ⁴)` -/

/-- Standard basis vector `e_M` of `Vec15C` for `M : Fin 6`. -/
def stdVec15C (M : Fin 6) : Vec15C :=
  vec15CEquivFin6.symm (Pi.single M 1)

lemma stdVec15C_def (M : Fin 6) : stdVec15C M = vec15CEquivFin6.symm (Pi.single M 1) := by
  rw [stdVec15C]

@[simp]
lemma vec15CEquivFin6_stdVec15C (M : Fin 6) :
    vec15CEquivFin6 (stdVec15C M) = Pi.single M 1 := by
  rw [stdVec15C_def, LinearEquiv.apply_symm_apply]

lemma sum_vec15CEquivFin6_smul_stdVec15C (X : Vec15C) :
    ∑ M : Fin 6, vec15CEquivFin6 X M • stdVec15C M = X := by
  apply vec15CEquivFin6.injective
  rw [map_sum]
  ext N
  simp [Finset.sum_apply, Pi.single_apply]

lemma lorentzFormC_stdVec15C (M N : Fin 6) :
    lorentzFormC (stdVec15C M) (stdVec15C N) = eta6C M N := by
  rw [lorentzFormC_eq_eta6C, vec15CEquivFin6_stdVec15C, vec15CEquivFin6_stdVec15C, eta6C_def]
  fin_cases M <;> fin_cases N <;> simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]

private lemma dual_fin3_eval (f : Module.Dual ℂ (Fin 3 → ℂ)) (v : Fin 3 → ℂ) :
    f v = f (Pi.single 0 1) * v 0 + f (Pi.single 1 1) * v 1 + f (Pi.single 2 1) * v 2 := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul, mul_comm]

private noncomputable def vec15CToSplitDual (X : Vec15C) : Module.Dual ℂ (Fin 3 → ℂ) where
  toFun v :=
    (X.2 0 - X.1) / 2 * v 0 + (X.2 1 + I * X.2 2) / 2 * v 1 + (X.2 3 + I * X.2 4) / 2 * v 2
  map_add' u v := by simp only [Pi.add_apply]; ring
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Explicit `ℂ`-linear equivalence `Vec15C ≃ₗ[ℂ] SplitEvenSpace ℂ 3` sending the
`(- + + + + +)` Minkowski form to the canonical hyperbolic split form on three planes. -/
noncomputable def vec15CEquivSplit : Vec15C ≃ₗ[ℂ] TauCeti.SplitEvenSpace ℂ 3 where
  toFun X :=
    (vec15CToSplitDual X, ![X.2 0 + X.1, X.2 1 - I * X.2 2, X.2 3 - I * X.2 4])
  map_add' X Y := by
    apply Prod.ext
    · apply LinearMap.ext fun v ↦ ?_
      simp only [vec15CToSplitDual, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    · ext i; fin_cases i <;> simp <;> ring
  map_smul' c X := by
    apply Prod.ext
    · apply LinearMap.ext fun v ↦ ?_
      simp only [vec15CToSplitDual, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · ext i; fin_cases i <;> simp <;> ring
  invFun p :=
    let α0 := p.1 (Pi.single 0 1)
    let α1 := p.1 (Pi.single 1 1)
    let α2 := p.1 (Pi.single 2 1)
    (p.2 0 / 2 - α0,
      ![p.2 0 / 2 + α0, α1 + p.2 1 / 2, -I * α1 + (I / 2) * p.2 1,
        α2 + p.2 2 / 2, -I * α2 + (I / 2) * p.2 2])
  left_inv X := by
    apply Prod.ext
    · simp only [vec15CToSplitDual, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
        Matrix.cons_val_zero, Fin.isValue]
      norm_num; ring
    · ext k
      fin_cases k <;>
        simp [vec15CToSplitDual] <;>
        ring_nf <;> simp [I_sq]
  right_inv p := by
    apply Prod.ext
    · apply LinearMap.ext fun v ↦ ?_
      rw [dual_fin3_eval p.1 v]
      simp [vec15CToSplitDual]
      ring_nf; simp [I_sq]; ring
    · ext i
      fin_cases i <;> simp <;> ring_nf <;> simp [I_sq] <;> ring

lemma vec15CEquivSplit_fst_apply (X : Vec15C) (v : Fin 3 → ℂ) :
    (vec15CEquivSplit X).1 v =
      (X.2 0 - X.1) / 2 * v 0 + (X.2 1 + I * X.2 2) / 2 * v 1 +
        (X.2 3 + I * X.2 4) / 2 * v 2 := by
  rw [vec15CEquivSplit]; rfl

lemma vec15CEquivSplit_snd_zero (X : Vec15C) :
    (vec15CEquivSplit X).2 0 = X.2 0 + X.1 := by
  rw [vec15CEquivSplit]; rfl

lemma vec15CEquivSplit_snd_one (X : Vec15C) :
    (vec15CEquivSplit X).2 1 = X.2 1 - I * X.2 2 := by
  rw [vec15CEquivSplit]; rfl

lemma vec15CEquivSplit_snd_two (X : Vec15C) :
    (vec15CEquivSplit X).2 2 = X.2 3 - I * X.2 4 := by
  rw [vec15CEquivSplit]; rfl

/-- `vec15CEquivSplit` is an exact isometry from `lorentzFormC` to the polarization of
`TauCeti.splitEvenForm ℂ 3`. -/
theorem polar_splitEvenForm_vec15CEquivSplit (X Y : Vec15C) :
    QuadraticMap.polar (TauCeti.splitEvenForm ℂ 3)
      (vec15CEquivSplit X) (vec15CEquivSplit Y) = lorentzFormC X Y := by
  rw [TauCeti.polar_splitEvenForm, vec15CEquivSplit_fst_apply, vec15CEquivSplit_fst_apply,
    vec15CEquivSplit_snd_zero, vec15CEquivSplit_snd_one, vec15CEquivSplit_snd_two,
    vec15CEquivSplit_snd_zero, vec15CEquivSplit_snd_one, vec15CEquivSplit_snd_two,
    lorentzFormC_apply]
  simp only [Fin.sum_univ_five, Fin.isValue]
  ring_nf; simp only [I_sq]; ring

/-- `TauCeti.splitEvenForm ℂ 3` evaluates on `vec15CEquivSplit X` to `½ (X · X)`. -/
theorem splitEvenForm_vec15CEquivSplit (X : Vec15C) :
    TauCeti.splitEvenForm ℂ 3 (vec15CEquivSplit X) = (1 / 2 : ℂ) * lorentzFormC X X := by
  have h := polar_splitEvenForm_vec15CEquivSplit X X
  rw [TauCeti.polar_splitEvenForm, ← two_mul, ← TauCeti.splitEvenForm_apply] at h
  linear_combination h / 2

/-- Canonical `ℂ`-linear isometry `Vec15C ≃ₗ[ℂ] ⋀[ℂ]^2 (Fin 4 → ℂ)` built from
`TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ`. -/
noncomputable def vec15CEquivWedge : Vec15C ≃ₗ[ℂ] ⋀[ℂ]^2 (Fin 4 → ℂ) :=
  vec15CEquivSplit.trans
    (TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm.toLinearEquiv

lemma vec15CEquivWedge_def :
    vec15CEquivWedge =
      vec15CEquivSplit.trans
        (TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm.toLinearEquiv := by
  rw [vec15CEquivWedge]

/-- `vec15CEquivWedge` is an exact isometry between `lorentzFormC` and
`TauCeti.spinSixWedgeForm ℂ` (`main.tex:295`). -/
theorem spinSixWedgeForm_vec15CEquivWedge (X Y : Vec15C) :
    TauCeti.spinSixWedgeForm ℂ (vec15CEquivWedge X) (vec15CEquivWedge Y) = lorentzFormC X Y := by
  rw [vec15CEquivWedge_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  have hiso := (TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm.map_app
    (vec15CEquivSplit X) (vec15CEquivSplit Y)
  have hsym := (TauCeti.spinSixWedgeForm_isSymm ℂ).eq
    ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm (vec15CEquivSplit X))
    ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm (vec15CEquivSplit Y))
  change TauCeti.spinSixWedgeForm ℂ
    ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm (vec15CEquivSplit X))
    ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm (vec15CEquivSplit Y)) = _
  rw [hsym, hiso, QuadraticMap.polarBilin_apply_apply, polar_splitEvenForm_vec15CEquivSplit,
    lorentzFormC_comm]

/-! ### Chiral 6D Weyl matrices and Clifford algebra representation -/

/-- Upper-right `4 × 4` antisymmetric Weyl matrix `A(p)` for `p ∈ SplitEvenSpace ℂ 3`. -/
def splitA : TauCeti.SplitEvenSpace ℂ 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun p :=
    let α0 := p.1 (Pi.single 0 1)
    let α1 := p.1 (Pi.single 1 1)
    let α2 := p.1 (Pi.single 2 1)
    let β0 := p.2 0
    let β1 := p.2 1
    let β2 := p.2 2
    !![0, α0, -α1, α2;
       -α0, 0, β2, β1;
       α1, -β2, 0, β0;
       -α2, -β1, -β0, 0]
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Lower-left `4 × 4` antisymmetric Pfaffian-dual Weyl matrix `B(p)` for
`p ∈ SplitEvenSpace ℂ 3`. -/
def splitB : TauCeti.SplitEvenSpace ℂ 3 →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun p :=
    let α0 := p.1 (Pi.single 0 1)
    let α1 := p.1 (Pi.single 1 1)
    let α2 := p.1 (Pi.single 2 1)
    let β0 := p.2 0
    let β1 := p.2 1
    let β2 := p.2 2
    !![0, -β0, β1, -β2;
       β0, 0, -α2, -α1;
       -β1, α2, 0, -α0;
       β2, α1, α0, 0]
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

lemma splitA_def (p : TauCeti.SplitEvenSpace ℂ 3) :
    splitA p =
      let α0 := p.1 (Pi.single 0 1)
      let α1 := p.1 (Pi.single 1 1)
      let α2 := p.1 (Pi.single 2 1)
      let β0 := p.2 0
      let β1 := p.2 1
      let β2 := p.2 2
      !![0, α0, -α1, α2;
         -α0, 0, β2, β1;
         α1, -β2, 0, β0;
         -α2, -β1, -β0, 0] := by
  rw [splitA]; rfl

lemma splitB_def (p : TauCeti.SplitEvenSpace ℂ 3) :
    splitB p =
      let α0 := p.1 (Pi.single 0 1)
      let α1 := p.1 (Pi.single 1 1)
      let α2 := p.1 (Pi.single 2 1)
      let β0 := p.2 0
      let β1 := p.2 1
      let β2 := p.2 2
      !![0, -β0, β1, -β2;
         β0, 0, -α2, -α1;
         -β1, α2, 0, -α0;
         β2, α1, α0, 0] := by
  rw [splitB]; rfl

lemma splitA_transpose (p : TauCeti.SplitEvenSpace ℂ 3) : (splitA p)ᵀ = -splitA p := by
  ext i j; rw [splitA]; fin_cases i <;> fin_cases j <;> simp

lemma splitB_transpose (p : TauCeti.SplitEvenSpace ℂ 3) : (splitB p)ᵀ = -splitB p := by
  ext i j; rw [splitB]; fin_cases i <;> fin_cases j <;> simp

lemma splitA_mul_splitB_self (p : TauCeti.SplitEvenSpace ℂ 3) :
    splitA p * splitB p = TauCeti.splitEvenForm ℂ 3 p • 1 := by
  rw [TauCeti.splitEvenForm_apply, dual_fin3_eval p.1 p.2, splitA, splitB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma splitB_mul_splitA_self (p : TauCeti.SplitEvenSpace ℂ 3) :
    splitB p * splitA p = TauCeti.splitEvenForm ℂ 3 p • 1 := by
  have h := congrArg Matrix.transpose (splitA_mul_splitB_self p)
  rw [Matrix.transpose_mul, splitA_transpose, splitB_transpose, neg_mul_neg,
    Matrix.transpose_smul, Matrix.transpose_one] at h
  exact h

/-- Chiral Weyl matrix `A(X)` on `Vec15C`. -/
noncomputable def spinorA : Vec15C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  splitA.comp vec15CEquivSplit.toLinearMap

/-- Dual chiral Weyl matrix `B(X)` on `Vec15C`. -/
noncomputable def spinorB : Vec15C →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  splitB.comp vec15CEquivSplit.toLinearMap

lemma spinorA_def (X : Vec15C) : spinorA X = splitA (vec15CEquivSplit X) := by
  rw [spinorA]; rfl

lemma spinorB_def (X : Vec15C) : spinorB X = splitB (vec15CEquivSplit X) := by
  rw [spinorB]; rfl

lemma spinorA_transpose (X : Vec15C) : (spinorA X)ᵀ = -spinorA X :=
  splitA_transpose _

lemma spinorB_transpose (X : Vec15C) : (spinorB X)ᵀ = -spinorB X :=
  splitB_transpose _

lemma spinorA_mul_spinorB_self (X : Vec15C) :
    spinorA X * spinorB X = ((1 / 2 : ℂ) * lorentzFormC X X) • 1 := by
  rw [spinorA_def, spinorB_def, splitA_mul_splitB_self, splitEvenForm_vec15CEquivSplit]

lemma spinorB_mul_spinorA_self (X : Vec15C) :
    spinorB X * spinorA X = ((1 / 2 : ℂ) * lorentzFormC X X) • 1 := by
  rw [spinorA_def, spinorB_def, splitB_mul_splitA_self, splitEvenForm_vec15CEquivSplit]

lemma spinorA_mul_spinorB_add (X Y : Vec15C) :
    spinorA X * spinorB Y + spinorA Y * spinorB X = lorentzFormC X Y • 1 := by
  have h1 := spinorA_mul_spinorB_self (X + Y)
  have h2 := spinorA_mul_spinorB_self X
  have h3 := spinorA_mul_spinorB_self Y
  simp only [map_add, add_mul, mul_add, LinearMap.add_apply] at h1
  rw [lorentzFormC_comm Y X] at h1
  ext i j
  have e1 := congrArg (fun M ↦ M i j) h1
  have e2 := congrArg (fun M ↦ M i j) h2
  have e3 := congrArg (fun M ↦ M i j) h3
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3 ⊢
  linear_combination e1 - e2 - e3

lemma spinorB_mul_spinorA_add (X Y : Vec15C) :
    spinorB X * spinorA Y + spinorB Y * spinorA X = lorentzFormC X Y • 1 := by
  have h := congrArg Matrix.transpose (spinorA_mul_spinorB_add X Y)
  simp only [Matrix.transpose_add, Matrix.transpose_mul, spinorA_transpose, spinorB_transpose,
    neg_mul_neg, Matrix.transpose_smul, Matrix.transpose_one, add_comm] at h
  exact h

lemma trace_spinorA_mul_spinorB (X Y : Vec15C) :
    (spinorA X * spinorB Y).trace = 2 * lorentzFormC X Y := by
  have hq : ∀ p q : TauCeti.SplitEvenSpace ℂ 3,
      (splitA p * splitB q).trace = 2 * QuadraticMap.polar (TauCeti.splitEvenForm ℂ 3) p q := by
    intro p q
    rw [TauCeti.polar_splitEvenForm, dual_fin3_eval p.1 q.2, dual_fin3_eval q.1 p.2,
      splitA, splitB]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
    ring
  rw [spinorA_def, spinorB_def, hq, polar_splitEvenForm_vec15CEquivSplit]

/-- `8 × 8` chiral Dirac representation of `CliffordAlgebra (TauCeti.splitEvenForm ℂ 3)`. -/
noncomputable def cliffordToMatrix8 :
    CliffordAlgebra (TauCeti.splitEvenForm ℂ 3) →ₐ[ℂ]
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ :=
  CliffordAlgebra.lift (TauCeti.splitEvenForm ℂ 3)
    ⟨{ toFun := fun p ↦ Matrix.fromBlocks 0 (splitA p) (splitB p) 0
       map_add' := fun p q ↦ by simp [Matrix.fromBlocks_add]
       map_smul' := fun c p ↦ by simp [Matrix.fromBlocks_smul] },
     fun p ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_multiply,
         Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, splitA_mul_splitB_self,
         splitB_mul_splitA_self, Algebra.algebraMap_eq_smul_one]
       rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]⟩

@[simp]
lemma cliffordToMatrix8_ι (p : TauCeti.SplitEvenSpace ℂ 3) :
    cliffordToMatrix8 (CliffordAlgebra.ι (TauCeti.splitEvenForm ℂ 3) p) =
      Matrix.fromBlocks 0 (splitA p) (splitB p) 0 := by
  rw [cliffordToMatrix8, CliffordAlgebra.lift_ι_apply]; rfl

private def evenChiralHom :
    CliffordAlgebra.EvenHom (TauCeti.splitEvenForm ℂ 3)
      (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) where
  bilin :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (splitA p * splitB q, splitB p * splitA q)
          map_add' := fun q₁ q₂ ↦ by simp [mul_add]
          map_smul' := fun c q ↦ by simp }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by simp [add_mul]
      map_smul' := fun c p ↦ LinearMap.ext fun q ↦ by simp }
  contract p := by
    apply Prod.ext <;>
      simp [splitA_mul_splitB_self, splitB_mul_splitA_self, Algebra.algebraMap_eq_smul_one]
  contract_mid p₁ p₂ p₃ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_mul_mk, Prod.smul_mk]
    apply Prod.ext
    · calc splitA p₁ * splitB p₂ * (splitA p₂ * splitB p₃)
          = splitA p₁ * (splitB p₂ * splitA p₂) * splitB p₃ := by simp only [Matrix.mul_assoc]
        _ = TauCeti.splitEvenForm ℂ 3 p₂ • (splitA p₁ * splitB p₃) := by
            rw [splitB_mul_splitA_self, mul_smul_comm, mul_one, smul_mul_assoc]
    · calc splitB p₁ * splitA p₂ * (splitB p₂ * splitA p₃)
          = splitB p₁ * (splitA p₂ * splitB p₂) * splitA p₃ := by simp only [Matrix.mul_assoc]
        _ = TauCeti.splitEvenForm ℂ 3 p₂ • (splitB p₁ * splitA p₃) := by
            rw [splitA_mul_splitB_self, mul_smul_comm, mul_one, smul_mul_assoc]

/-- Explicit algebra homomorphism from `CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)` onto
`M₄(ℂ) × M₄(ℂ)` given by the two chiral half-spin representations. -/
noncomputable def evenCliffordToMatrixProd :
    CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3) →ₐ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  CliffordAlgebra.even.lift (TauCeti.splitEvenForm ℂ 3) evenChiralHom

@[simp]
lemma evenCliffordToMatrixProd_even_ι (p q : TauCeti.SplitEvenSpace ℂ 3) :
    evenCliffordToMatrixProd
      ((CliffordAlgebra.even.ι (TauCeti.splitEvenForm ℂ 3)).bilin p q) =
      (splitA p * splitB q, splitB p * splitA q) := by
  rw [evenCliffordToMatrixProd, CliffordAlgebra.even.lift_ι]; rfl

private def diagBlockAlgHom :
    (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) →ₐ[ℂ]
      Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ where
  toFun P := Matrix.fromBlocks P.1 0 0 P.2
  map_one' := by simp [← Matrix.fromBlocks_one]
  map_mul' P Q := by simp [Matrix.fromBlocks_multiply]
  map_zero' := by simp [← Matrix.fromBlocks_zero]
  map_add' P Q := by simp [Matrix.fromBlocks_add]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]

private lemma diagBlockAlgHom_comp_evenCliffordToMatrixProd :
    diagBlockAlgHom.comp evenCliffordToMatrixProd =
      cliffordToMatrix8.comp (CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)).val := by
  apply CliffordAlgebra.even.algHom_ext
  apply CliffordAlgebra.EvenHom.ext
  apply LinearMap.ext; intro p
  apply LinearMap.ext; intro q
  change diagBlockAlgHom (evenCliffordToMatrixProd
      ((CliffordAlgebra.even.ι (TauCeti.splitEvenForm ℂ 3)).bilin p q)) =
    cliffordToMatrix8 (CliffordAlgebra.ι (TauCeti.splitEvenForm ℂ 3) p *
      CliffordAlgebra.ι (TauCeti.splitEvenForm ℂ 3) q)
  rw [evenCliffordToMatrixProd_even_ι, map_mul, cliffordToMatrix8_ι, cliffordToMatrix8_ι,
    Matrix.fromBlocks_multiply]
  simp [diagBlockAlgHom]

lemma evenCliffordToMatrixProd_injective : Function.Injective evenCliffordToMatrixProd := by
  have hsimple : IsSimpleRing (CliffordAlgebra (TauCeti.splitEvenForm ℂ 3)) :=
    (TauCeti.splitEvenPolarization ℂ 3).isSimpleRing_cliffordAlgebra
      ⟨3, by rw [TauCeti.finrank_splitEvenSpace]⟩
  have hinj : Function.Injective (diagBlockAlgHom.comp evenCliffordToMatrixProd) := by
    rw [diagBlockAlgHom_comp_evenCliffordToMatrixProd]
    exact cliffordToMatrix8.toRingHom.injective.comp Subtype.val_injective
  intro a b hab
  exact hinj (by simp [AlgHom.comp_apply, hab])

/-- Explicit algebra isomorphism
`CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3) ≃ₐ[ℂ] M₄(ℂ) × M₄(ℂ)`, compatible with
`TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ`. -/
noncomputable def evenCliffordEquivMatrixProd :
    CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3) ≃ₐ[ℂ]
      Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ :=
  AlgEquiv.ofBijective evenCliffordToMatrixProd <| by
    have hfin : Module.finrank ℂ (CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)) =
        Module.finrank ℂ (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) :=
      (TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ).toLinearEquiv.finrank_eq
    have : FiniteDimensional ℂ (CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)) :=
      (TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ).symm.toLinearEquiv.finiteDimensional
    exact ⟨evenCliffordToMatrixProd_injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := evenCliffordToMatrixProd.toLinearMap) hfin).mp
        evenCliffordToMatrixProd_injective⟩

@[simp]
lemma evenCliffordEquivMatrixProd_apply (x : CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)) :
    evenCliffordEquivMatrixProd x = evenCliffordToMatrixProd x := by
  rw [evenCliffordEquivMatrixProd]; rfl

/-- Algebra automorphism comparing `TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ` with the explicit
chiral realization `evenCliffordEquivMatrixProd`. -/
noncomputable def hyperbolicSixToChiralEquiv :
    (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) ≃ₐ[ℂ]
      (Matrix (Fin 4) (Fin 4) ℂ × Matrix (Fin 4) (Fin 4) ℂ) :=
  (TauCeti.hyperbolicSixEvenEquivMatrixProd ℂ).symm.trans evenCliffordEquivMatrixProd

/-! ### 6D `σ`-matrices `Σ_{MN}` and `so(1,5)` Lie algebra -/

/-- Spinor bivector generator `S(A, B) = ½ (A(A) B(B) - A(B) B(A)) ∈ sl(4, ℂ)`. -/
noncomputable def spinorBivectorMat (A B : Vec15C) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • (spinorA A * spinorB B - spinorA B * spinorB A)

lemma spinorBivectorMat_def (A B : Vec15C) :
    spinorBivectorMat A B = (1 / 2 : ℂ) • (spinorA A * spinorB B - spinorA B * spinorB A) := by
  rw [spinorBivectorMat]

lemma spinorBivectorMat_skew (A B : Vec15C) :
    spinorBivectorMat A B = -spinorBivectorMat B A := by
  rw [spinorBivectorMat_def, spinorBivectorMat_def, ← smul_neg, neg_sub]

@[simp]
lemma spinorBivectorMat_self (A : Vec15C) : spinorBivectorMat A A = 0 := by
  rw [spinorBivectorMat_def, sub_self, smul_zero]

lemma spinorBivectorMat_add_left (A₁ A₂ B : Vec15C) :
    spinorBivectorMat (A₁ + A₂) B = spinorBivectorMat A₁ B + spinorBivectorMat A₂ B := by
  simp only [spinorBivectorMat_def, map_add, add_mul, mul_add, ← smul_add]; congr 1; abel

lemma spinorBivectorMat_add_right (A B₁ B₂ : Vec15C) :
    spinorBivectorMat A (B₁ + B₂) = spinorBivectorMat A B₁ + spinorBivectorMat A B₂ := by
  simp only [spinorBivectorMat_def, map_add, add_mul, mul_add, ← smul_add]; congr 1; abel

lemma spinorBivectorMat_smul_left (c : ℂ) (A B : Vec15C) :
    spinorBivectorMat (c • A) B = c • spinorBivectorMat A B := by
  simp only [spinorBivectorMat_def, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm c]

lemma spinorBivectorMat_smul_right (c : ℂ) (A B : Vec15C) :
    spinorBivectorMat A (c • B) = c • spinorBivectorMat A B := by
  simp only [spinorBivectorMat_def, map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    smul_comm c]

lemma spinorBivectorMat_eq_sub_scalar (A B : Vec15C) :
    spinorBivectorMat A B = spinorA A * spinorB B - ((1 / 2 : ℂ) * lorentzFormC A B) • 1 := by
  have hba : spinorA B * spinorB A = lorentzFormC A B • 1 - spinorA A * spinorB B :=
    eq_sub_of_add_eq' (spinorA_mul_spinorB_add A B)
  rw [spinorBivectorMat_def, hba]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

lemma spinorBivectorMat_eq_of_orth {A B : Vec15C} (h : lorentzFormC A B = 0) :
    spinorBivectorMat A B = spinorA A * spinorB B := by
  rw [spinorBivectorMat_eq_sub_scalar, h, mul_zero, zero_smul, sub_zero]

@[simp]
lemma trace_spinorBivectorMat (A B : Vec15C) : (spinorBivectorMat A B).trace = 0 := by
  rw [spinorBivectorMat_def, Matrix.trace_smul, Matrix.trace_sub, trace_spinorA_mul_spinorB,
    trace_spinorA_mul_spinorB, lorentzFormC_comm B A, sub_self, smul_zero]

/-- 6D `σ`-matrices `Σ_{MN}` in the fundamental `4` representation of `SO(1,5)`
(`main.tex:295`). -/
noncomputable def sigma6Mat (M N : Fin 6) : Matrix (Fin 4) (Fin 4) ℂ :=
  I • spinorBivectorMat (stdVec15C M) (stdVec15C N)

lemma sigma6Mat_def (M N : Fin 6) :
    sigma6Mat M N = I • spinorBivectorMat (stdVec15C M) (stdVec15C N) := by
  rw [sigma6Mat]

/-- `sigma6Mat M N` is the chiral first factor of `(i/2) [ι(e_M), ι(e_N)]` in the even Clifford
algebra `CliffordAlgebra.even (TauCeti.splitEvenForm ℂ 3)`. -/
theorem sigma6Mat_eq_evenClifford (M N : Fin 6) :
    sigma6Mat M N =
      (I / 2) • (evenCliffordEquivMatrixProd
        ((CliffordAlgebra.even.ι (TauCeti.splitEvenForm ℂ 3)).bilin
            (vec15CEquivSplit (stdVec15C M)) (vec15CEquivSplit (stdVec15C N)) -
          (CliffordAlgebra.even.ι (TauCeti.splitEvenForm ℂ 3)).bilin
            (vec15CEquivSplit (stdVec15C N)) (vec15CEquivSplit (stdVec15C M)))).1 := by
  rw [evenCliffordEquivMatrixProd_apply, map_sub, evenCliffordToMatrixProd_even_ι,
    evenCliffordToMatrixProd_even_ι, Prod.fst_sub, sigma6Mat_def, spinorBivectorMat_def,
    spinorA_def, spinorB_def, spinorA_def, spinorB_def, smul_smul]
  congr 1; ring

lemma sigma6Mat_skew (M N : Fin 6) : sigma6Mat M N = -sigma6Mat N M := by
  rw [sigma6Mat_def, sigma6Mat_def, spinorBivectorMat_skew, smul_neg]

@[simp]
lemma sigma6Mat_self (M : Fin 6) : sigma6Mat M M = 0 := by
  rw [sigma6Mat_def, spinorBivectorMat_self, smul_zero]

@[simp]
lemma trace_sigma6Mat (M N : Fin 6) : (sigma6Mat M N).trace = 0 := by
  rw [sigma6Mat_def, Matrix.trace_smul, trace_spinorBivectorMat, smul_zero]

lemma spinorBivectorMat_commutator (X Y Z W : Vec15C) :
    spinorBivectorMat X Y * spinorBivectorMat Z W -
      spinorBivectorMat Z W * spinorBivectorMat X Y =
      lorentzFormC Y Z • spinorBivectorMat X W - lorentzFormC X Z • spinorBivectorMat Y W -
        lorentzFormC Y W • spinorBivectorMat X Z + lorentzFormC X W • spinorBivectorMat Y Z := by
  have hAB : ∀ U V, spinorA U * spinorB V =
      spinorBivectorMat U V + ((1 / 2 : ℂ) * lorentzFormC U V) • 1 := fun U V ↦ by
    rw [spinorBivectorMat_eq_sub_scalar]; abel
  have hcomm_ab : spinorBivectorMat X Y * spinorBivectorMat Z W -
      spinorBivectorMat Z W * spinorBivectorMat X Y =
      spinorA X * spinorB Y * (spinorA Z * spinorB W) -
        spinorA Z * spinorB W * (spinorA X * spinorB Y) := by
    rw [spinorBivectorMat_eq_sub_scalar X Y, spinorBivectorMat_eq_sub_scalar Z W]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hBYZ : spinorB Y * spinorA Z = lorentzFormC Y Z • 1 - spinorB Z * spinorA Y :=
    eq_sub_of_add_eq (spinorB_mul_spinorA_add Y Z)
  have hAXZ : spinorA X * spinorB Z = lorentzFormC X Z • 1 - spinorA Z * spinorB X :=
    eq_sub_of_add_eq (spinorA_mul_spinorB_add X Z)
  have hBWA : spinorB W * spinorA X = lorentzFormC X W • 1 - spinorB X * spinorA W := by
    rw [lorentzFormC_comm X W]; exact eq_sub_of_add_eq (spinorB_mul_spinorA_add W X)
  have hAWY : spinorA W * spinorB Y = lorentzFormC Y W • 1 - spinorA Y * spinorB W := by
    rw [lorentzFormC_comm Y W]; exact eq_sub_of_add_eq (spinorA_mul_spinorB_add W Y)
  have h_step1 : spinorA X * (spinorB Y * spinorA Z) * spinorB W =
      lorentzFormC Y Z • (spinorA X * spinorB W) -
        lorentzFormC X Z • (spinorA Y * spinorB W) +
        spinorA Z * spinorB X * spinorA Y * spinorB W := by
    rw [hBYZ, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      ← Matrix.mul_assoc, hAXZ, sub_mul, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
    abel
  have h_step2 : spinorA Z * (spinorB W * spinorA X) * spinorB Y =
      lorentzFormC X W • (spinorA Z * spinorB Y) -
        lorentzFormC Y W • (spinorA Z * spinorB X) +
        spinorA Z * spinorB X * spinorA Y * spinorB W := by
    have h1' : spinorA Z * (spinorB W * spinorA X) * spinorB Y =
        lorentzFormC X W • (spinorA Z * spinorB Y) -
          spinorA Z * spinorB X * (spinorA W * spinorB Y) := by
      rw [hBWA, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc]
      simp only [Matrix.mul_assoc]
    rw [h1', hAWY, mul_sub, mul_smul_comm, mul_one]
    simp only [Matrix.mul_assoc]; abel
  have hraw : spinorA X * spinorB Y * (spinorA Z * spinorB W) -
      spinorA Z * spinorB W * (spinorA X * spinorB Y) =
      lorentzFormC Y Z • (spinorA X * spinorB W) -
        lorentzFormC X Z • (spinorA Y * spinorB W) +
        lorentzFormC Y W • (spinorA Z * spinorB X) -
        lorentzFormC X W • (spinorA Z * spinorB Y) := by
    calc spinorA X * spinorB Y * (spinorA Z * spinorB W) -
          spinorA Z * spinorB W * (spinorA X * spinorB Y)
        = spinorA X * (spinorB Y * spinorA Z) * spinorB W -
            spinorA Z * (spinorB W * spinorA X) * spinorB Y := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h_step1, h_step2]; abel
  rw [hcomm_ab, hraw, hAB X W, hAB Y W, hAB Z X, hAB Z Y,
    spinorBivectorMat_skew Z X, spinorBivectorMat_skew Z Y,
    lorentzFormC_comm Z X, lorentzFormC_comm Z Y]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  ring

/-- Exact `so(1,5)` Lorentz Lie algebra commutation relations for the 6D `σ`-matrices `Σ_{MN}`
(`main.tex:295`). -/
theorem sigma6Mat_commutator (M N P Q : Fin 6) :
    sigma6Mat M N * sigma6Mat P Q - sigma6Mat P Q * sigma6Mat M N =
      I • (eta6C N P • sigma6Mat M Q - eta6C M P • sigma6Mat N Q -
        eta6C N Q • sigma6Mat M P + eta6C M Q • sigma6Mat N P) := by
  have hcomm := spinorBivectorMat_commutator (stdVec15C M) (stdVec15C N)
    (stdVec15C P) (stdVec15C Q)
  simp only [lorentzFormC_stdVec15C] at hcomm
  rw [sigma6Mat_def, sigma6Mat_def, sigma6Mat_def, sigma6Mat_def, sigma6Mat_def, sigma6Mat_def]
  calc (I • spinorBivectorMat (stdVec15C M) (stdVec15C N)) *
        (I • spinorBivectorMat (stdVec15C P) (stdVec15C Q)) -
      (I • spinorBivectorMat (stdVec15C P) (stdVec15C Q)) *
        (I • spinorBivectorMat (stdVec15C M) (stdVec15C N))
      = (I * I) • (spinorBivectorMat (stdVec15C M) (stdVec15C N) *
          spinorBivectorMat (stdVec15C P) (stdVec15C Q) -
        spinorBivectorMat (stdVec15C P) (stdVec15C Q) *
          spinorBivectorMat (stdVec15C M) (stdVec15C N)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    _ = I • (eta6C N P • (I • spinorBivectorMat (stdVec15C M) (stdVec15C Q)) -
          eta6C M P • (I • spinorBivectorMat (stdVec15C N) (stdVec15C Q)) -
          eta6C N Q • (I • spinorBivectorMat (stdVec15C M) (stdVec15C P)) +
          eta6C M Q • (I • spinorBivectorMat (stdVec15C N) (stdVec15C P))) := by
        rw [hcomm]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring

/-- Spinor representation `4` contraction `F ↦ -(i/2) ∑_{M,N} F^{MN} Σ_{MN}` (`main.tex:295`). -/
noncomputable def spinorRepMat (F : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(I / 2) • ∑ M : Fin 6, ∑ N : Fin 6, F M N • sigma6Mat M N

lemma spinorRepMat_def (F : Matrix (Fin 6) (Fin 6) ℂ) :
    spinorRepMat F = -(I / 2) • ∑ M : Fin 6, ∑ N : Fin 6, F M N • sigma6Mat M N := by
  rw [spinorRepMat]

lemma spinorRepMat_add (F G : Matrix (Fin 6) (Fin 6) ℂ) :
    spinorRepMat (F + G) = spinorRepMat F + spinorRepMat G := by
  simp only [spinorRepMat_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

lemma spinorRepMat_sub (F G : Matrix (Fin 6) (Fin 6) ℂ) :
    spinorRepMat (F - G) = spinorRepMat F - spinorRepMat G := by
  simp only [spinorRepMat_def, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_sub]

lemma spinorRepMat_smul (c : ℂ) (F : Matrix (Fin 6) (Fin 6) ℂ) :
    spinorRepMat (c • F) = c • spinorRepMat F := by
  rw [spinorRepMat_def, spinorRepMat_def]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm]

@[simp]
lemma trace_spinorRepMat (F : Matrix (Fin 6) (Fin 6) ℂ) : (spinorRepMat F).trace = 0 := by
  rw [spinorRepMat_def, Matrix.trace_smul]
  simp only [Matrix.trace_sum, Matrix.trace_smul, trace_sigma6Mat, smul_zero, Finset.sum_const_zero]

/-- On any upper-index bivector `A ∧ B`, `-(i/2) ∑_{M,N} (A ∧ B)^{MN} Σ_{MN}` equals
`spinorBivectorMat A B`. -/
theorem spinorRepMat_bivectorMatC (A B : Vec15C) :
    spinorRepMat (bivectorMatC A B) = spinorBivectorMat A B := by
  have h1 : spinorBivectorMat A B =
      ∑ M : Fin 6, ∑ N : Fin 6,
        (vec15CEquivFin6 A M * vec15CEquivFin6 B N) •
          spinorBivectorMat (stdVec15C M) (stdVec15C N) := by
    have hsum_left : ∀ (s : Finset (Fin 6)) (f : Fin 6 → Vec15C) (W : Vec15C),
        spinorBivectorMat (∑ M ∈ s, f M) W = ∑ M ∈ s, spinorBivectorMat (f M) W := by
      intro s f W
      induction s using Finset.cons_induction with
      | empty => simp [spinorBivectorMat_def]
      | cons a s ha ih => rw [Finset.sum_cons, spinorBivectorMat_add_left, ih, Finset.sum_cons]
    have hsum_right : ∀ (s : Finset (Fin 6)) (V : Vec15C) (g : Fin 6 → Vec15C),
        spinorBivectorMat V (∑ N ∈ s, g N) = ∑ N ∈ s, spinorBivectorMat V (g N) := by
      intro s V g
      induction s using Finset.cons_induction with
      | empty => simp [spinorBivectorMat_def]
      | cons a s ha ih => rw [Finset.sum_cons, spinorBivectorMat_add_right, ih, Finset.sum_cons]
    conv_lhs =>
      rw [← sum_vec15CEquivFin6_smul_stdVec15C A, ← sum_vec15CEquivFin6_smul_stdVec15C B]
    rw [hsum_left]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [hsum_right]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [spinorBivectorMat_smul_left, spinorBivectorMat_smul_right, smul_smul]
  have h2 : ∑ M : Fin 6, ∑ N : Fin 6,
      (vec15CEquivFin6 A N * vec15CEquivFin6 B M) •
        spinorBivectorMat (stdVec15C M) (stdVec15C N) = -spinorBivectorMat A B := by
    rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [spinorBivectorMat_skew (stdVec15C N) (stdVec15C M), smul_neg]
  rw [spinorRepMat_def]
  have hsigma : ∑ M : Fin 6, ∑ N : Fin 6, bivectorMatC A B M N • sigma6Mat M N =
      I • ∑ M : Fin 6, ∑ N : Fin 6,
        bivectorMatC A B M N • spinorBivectorMat (stdVec15C M) (stdVec15C N) := by
    simp only [sigma6Mat_def, Finset.smul_sum, smul_comm I]
  rw [hsigma, smul_smul]
  have hcoeff : -(I / 2) * I = (1 / 2 : ℂ) := by
    have : I * I = -1 := I_mul_I
    linear_combination -(1 / 2 : ℂ) * this
  rw [hcoeff]
  have hsplit : ∑ M : Fin 6, ∑ N : Fin 6,
      bivectorMatC A B M N • spinorBivectorMat (stdVec15C M) (stdVec15C N) =
      (∑ M : Fin 6, ∑ N : Fin 6,
        (vec15CEquivFin6 A M * vec15CEquivFin6 B N) •
          spinorBivectorMat (stdVec15C M) (stdVec15C N)) -
      (∑ M : Fin 6, ∑ N : Fin 6,
        (vec15CEquivFin6 A N * vec15CEquivFin6 B M) •
          spinorBivectorMat (stdVec15C M) (stdVec15C N)) := by
    simp only [bivectorMatC_apply, sub_smul, Finset.sum_sub_distrib]
  rw [hsplit, ← h1, h2, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-! ### Exterior-square derivation and `4 ⊗ 4 → 6` intertwining -/

private lemma ιMulti_fin2_add_left (a b c : Fin 4 → ℂ) :
    exteriorPower.ιMulti ℂ 2 ![a + b, c] =
      exteriorPower.ιMulti ℂ 2 ![a, c] + exteriorPower.ιMulti ℂ 2 ![b, c] := by
  have h := (exteriorPower.ιMulti ℂ 2).map_update_add ![a, c] 0 a b
  have h0 : Function.update (![a, c]) 0 (a + b) = ![a + b, c] := by ext j; fin_cases j <;> simp
  have h1 : Function.update (![a, c]) 0 a = ![a, c] := by ext j; fin_cases j <;> simp
  have h2 : Function.update (![a, c]) 0 b = ![b, c] := by ext j; fin_cases j <;> simp
  rwa [h0, h1, h2] at h

private lemma ιMulti_fin2_add_right (a b c : Fin 4 → ℂ) :
    exteriorPower.ιMulti ℂ 2 ![a, b + c] =
      exteriorPower.ιMulti ℂ 2 ![a, b] + exteriorPower.ιMulti ℂ 2 ![a, c] := by
  have h := (exteriorPower.ιMulti ℂ 2).map_update_add ![a, b] 1 b c
  have h0 : Function.update (![a, b]) 1 (b + c) = ![a, b + c] := by ext j; fin_cases j <;> simp
  have h1 : Function.update (![a, b]) 1 b = ![a, b] := by ext j; fin_cases j <;> simp
  have h2 : Function.update (![a, b]) 1 c = ![a, c] := by ext j; fin_cases j <;> simp
  rwa [h0, h1, h2] at h

private lemma ιMulti_fin2_smul_left (c : ℂ) (a b : Fin 4 → ℂ) :
    exteriorPower.ιMulti ℂ 2 ![c • a, b] = c • exteriorPower.ιMulti ℂ 2 ![a, b] := by
  have h := (exteriorPower.ιMulti ℂ 2).map_update_smul ![a, b] 0 c a
  have h0 : Function.update (![a, b]) 0 (c • a) = ![c • a, b] := by ext j; fin_cases j <;> simp
  have h1 : Function.update (![a, b]) 0 a = ![a, b] := by ext j; fin_cases j <;> simp
  rwa [h0, h1] at h

private lemma ιMulti_fin2_smul_right (c : ℂ) (a b : Fin 4 → ℂ) :
    exteriorPower.ιMulti ℂ 2 ![a, c • b] = c • exteriorPower.ιMulti ℂ 2 ![a, b] := by
  have h := (exteriorPower.ιMulti ℂ 2).map_update_smul ![a, b] 1 c b
  have h0 : Function.update (![a, b]) 1 (c • b) = ![a, c • b] := by ext j; fin_cases j <;> simp
  have h1 : Function.update (![a, b]) 1 b = ![a, b] := by ext j; fin_cases j <;> simp
  rwa [h0, h1] at h

private noncomputable def ext2DerivAlt (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :
    (Fin 4 → ℂ) [⋀^Fin 2]→ₗ[ℂ] ⋀[ℂ]^2 (Fin 4 → ℂ) where
  toFun v := exteriorPower.ιMulti ℂ 2 ![f (v 0), v 1] + exteriorPower.ιMulti ℂ 2 ![v 0, f (v 1)]
  map_update_add' v i x y := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm, map_add,
        ιMulti_fin2_add_left]
      abel
    · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one, map_add,
        ιMulti_fin2_add_right]
      abel
  map_update_smul' v i c x := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one.symm, map_smul,
        RingHom.id_apply, ιMulti_fin2_smul_left, smul_add]
    · simp only [Function.update_self, Function.update_of_ne Fin.zero_ne_one, map_smul,
        RingHom.id_apply, ιMulti_fin2_smul_right, smul_add]
  map_eq_zero_of_eq' v i j hv hij := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hv
      · exact hv.symm
      · exact absurd rfl hij
    rw [h01]
    have hswap : exteriorPower.ιMulti ℂ 2 ![v 1, f (v 1)] =
        -exteriorPower.ιMulti ℂ 2 ![f (v 1), v 1] := by
      have h := (exteriorPower.ιMulti ℂ 2).map_swap ![f (v 1), v 1]
        (by decide : (0 : Fin 2) ≠ 1)
      have hsw : ![f (v 1), v 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![v 1, f (v 1)] := by
        ext k; fin_cases k <;> simp
      rwa [hsw] at h
    rw [hswap, add_neg_cancel]

/-- Lie-algebra derivation `δ_f : ⋀²(ℂ⁴) →ₗ[ℂ] ⋀²(ℂ⁴)` induced by `f ∈ End(ℂ⁴)`:
`δ_f(u ∧ v) = f(u) ∧ v + u ∧ f(v)`. -/
noncomputable def ext2Deriv (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :
    ⋀[ℂ]^2 (Fin 4 → ℂ) →ₗ[ℂ] ⋀[ℂ]^2 (Fin 4 → ℂ) :=
  exteriorPower.alternatingMapLinearEquiv (ext2DerivAlt f)

@[simp]
lemma ext2Deriv_ιMulti (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (v : Fin 2 → Fin 4 → ℂ) :
    ext2Deriv f (exteriorPower.ιMulti ℂ 2 v) =
      exteriorPower.ιMulti ℂ 2 ![f (v 0), v 1] + exteriorPower.ιMulti ℂ 2 ![v 0, f (v 1)] := by
  rw [ext2Deriv, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

/-- Exterior-square polynomial identity `Λ²(u I + f) = u² I + u δ_f + Λ²(f)`. -/
theorem exteriorPower_map_add_smul_id (f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) (u : ℂ) :
    exteriorPower.map 2 (u • LinearMap.id + f) =
      u ^ 2 • LinearMap.id + u • ext2Deriv f + exteriorPower.map 2 f := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, ext2Deriv_ιMulti, smul_add]
  have hcomp : ((u • (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) + f) ∘ v) =
      ![u • v 0 + f (v 0), u • v 1 + f (v 1)] := by
    ext j; fin_cases j <;> simp
  have hfv : f ∘ v = ![f (v 0), f (v 1)] := by ext j; fin_cases j <;> simp
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> simp
  rw [hcomp, hfv, ιMulti_fin2_add_left, ιMulti_fin2_add_right, ιMulti_fin2_add_right,
    ιMulti_fin2_smul_left, ιMulti_fin2_smul_right, ιMulti_fin2_smul_left,
    ιMulti_fin2_smul_right, smul_smul, ← sq, ← hv]
  abel

/-- If `f² = 0`, then `(δ_f)² = 2 Λ²(f)` on `⋀²(ℂ⁴)`. -/
theorem ext2Deriv_sq_of_sq_eq_zero {f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)} (hf : f * f = 0) :
    ext2Deriv f * ext2Deriv f = (2 : ℂ) • exteriorPower.map 2 f := by
  have hf0 : ∀ x, f (f x) = 0 := fun x ↦ by
    have := congrArg (fun g ↦ g x) hf
    simpa [mul_apply_eq_comp] using this
  apply exteriorPower.linearMap_ext
  ext v
  have hfv : f ∘ v = ![f (v 0), f (v 1)] := by ext j; fin_cases j <;> simp
  simp only [LinearMap.compAlternatingMap_apply, mul_apply_eq_comp, ext2Deriv_ιMulti,
    map_add, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, LinearMap.smul_apply,
    exteriorPower.map_apply_ιMulti, hfv]
  have hz1 : exteriorPower.ιMulti ℂ 2 ![0, v 1] = 0 :=
    (exteriorPower.ιMulti ℂ 2).map_coord_zero (0 : Fin 2) rfl
  have hz2 : exteriorPower.ιMulti ℂ 2 ![v 0, 0] = 0 :=
    (exteriorPower.ιMulti ℂ 2).map_coord_zero (1 : Fin 2) rfl
  rw [hz1, hz2, zero_add, add_zero, two_smul]

private noncomputable def wedgeToSkewMatAlt :
    (Fin 4 → ℂ) [⋀^Fin 2]→ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun v := Matrix.of fun i j ↦ v 0 i * v 1 j - v 1 i * v 0 j
  map_update_add' v i x y := by
    ext a b; fin_cases i <;> simp <;> ring
  map_update_smul' v i c x := by
    ext a b; fin_cases i <;> simp <;> ring
  map_eq_zero_of_eq' v i j hv hij := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hv
      · exact hv.symm
      · exact absurd rfl hij
    ext a b; simp [h01]

/-- Canonical linear map `⋀²(ℂ⁴) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` sending `x ∧ y ↦ x yᵀ - y xᵀ`. -/
noncomputable def wedgeToSkewMat : ⋀[ℂ]^2 (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  exteriorPower.alternatingMapLinearEquiv wedgeToSkewMatAlt

@[simp]
lemma wedgeToSkewMat_ιMulti (v : Fin 2 → Fin 4 → ℂ) (i j : Fin 4) :
    wedgeToSkewMat (exteriorPower.ιMulti ℂ 2 v) i j = v 0 i * v 1 j - v 1 i * v 0 j := by
  rw [wedgeToSkewMat, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl

lemma wedgeToSkewMat_vec15CEquivWedge (X : Vec15C) :
    wedgeToSkewMat (vec15CEquivWedge X) = spinorA X := by
  have heq : wedgeToSkewMat.comp
      (TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm.toLinearEquiv.toLinearMap =
      splitA := by
    apply (TauCeti.splitSixBasis ℂ).ext
    intro idx
    rcases idx with k | k
    · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TauCeti.splitSixBasis_inl]
      change wedgeToSkewMat ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm
          ((Pi.basisFun ℂ (Fin 3)).coord k, 0)) = _
      rw [TauCeti.spinSixWedgeIsometryEquivPolarSplit_symm_apply_inl,
        TauCeti.spinSixWedgeBasis_inl]
      ext i j
      rw [map_smul, Matrix.smul_apply, wedgeToSkewMat_ιMulti, splitA]
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Module.Basis.coord_apply]
    · rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TauCeti.splitSixBasis_inr]
      change wedgeToSkewMat ((TauCeti.spinSixWedgeIsometryEquivPolarSplit ℂ).symm
          (0, Pi.single k 1)) = _
      rw [TauCeti.spinSixWedgeIsometryEquivPolarSplit_symm_apply_inr,
        TauCeti.spinSixWedgeBasis_inr]
      ext i j
      rw [wedgeToSkewMat_ιMulti, splitA]
      fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Pi.single_apply]
  rw [vec15CEquivWedge_def, LinearEquiv.trans_apply, spinorA_def]
  exact congrArg (fun f ↦ f (vec15CEquivSplit X)) heq

lemma spinorA_injective : Function.Injective spinorA := by
  intro X Y h
  apply vec15CEquivSplit.injective
  have hsub : splitA (vec15CEquivSplit X - vec15CEquivSplit Y) = 0 := by
    rw [map_sub]; simpa only [spinorA_def, sub_eq_zero] using h
  set p := vec15CEquivSplit X - vec15CEquivSplit Y
  have hp0 : p = 0 := by
    have e01 : p.1 (Pi.single 0 1) = 0 := by
      simpa [splitA] using congrArg (fun M ↦ M 0 1) hsub
    have e02 : p.1 (Pi.single 1 1) = 0 := by
      simpa [splitA] using congrArg (fun M ↦ M 0 2) hsub
    have e03 : p.1 (Pi.single 2 1) = 0 := by
      simpa [splitA] using congrArg (fun M ↦ M 0 3) hsub
    have e12 : p.2 2 = 0 := by simpa [splitA] using congrArg (fun M ↦ M 1 2) hsub
    have e13 : p.2 1 = 0 := by simpa [splitA] using congrArg (fun M ↦ M 1 3) hsub
    have e23 : p.2 0 = 0 := by simpa [splitA] using congrArg (fun M ↦ M 2 3) hsub
    apply Prod.ext
    · apply LinearMap.ext fun v ↦ ?_
      rw [dual_fin3_eval p.1 v, e01, e02, e03]; simp
    · ext k; fin_cases k <;> simp [e12, e13, e23]
  exact sub_eq_zero.mp hp0

lemma wedgeToSkewMat_exteriorPower_map (M : Matrix (Fin 4) (Fin 4) ℂ) (w : ⋀[ℂ]^2 (Fin 4 → ℂ)) :
    wedgeToSkewMat (exteriorPower.map 2 M.mulVecLin w) = M * wedgeToSkewMat w * Mᵀ := by
  have heq : wedgeToSkewMat.comp (exteriorPower.map 2 M.mulVecLin) =
      { toFun := fun x ↦ M * wedgeToSkewMat x * Mᵀ
        map_add' := fun x y ↦ by simp [map_add, mul_add, add_mul]
        map_smul' := fun c x ↦ by simp } := by
    apply exteriorPower.linearMap_ext
    ext v i j
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, wedgeToSkewMat_ιMulti, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_apply, Matrix.transpose_apply, Function.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  exact congrArg (fun f ↦ f w) heq

lemma wedgeToSkewMat_ext2Deriv (M : Matrix (Fin 4) (Fin 4) ℂ) (w : ⋀[ℂ]^2 (Fin 4 → ℂ)) :
    wedgeToSkewMat (ext2Deriv M.mulVecLin w) = M * wedgeToSkewMat w + wedgeToSkewMat w * Mᵀ := by
  have heq : wedgeToSkewMat.comp (ext2Deriv M.mulVecLin) =
      { toFun := fun x ↦ M * wedgeToSkewMat x + wedgeToSkewMat x * Mᵀ
        map_add' := fun x y ↦ by simp only [map_add, mul_add, add_mul]; abel
        map_smul' := fun c x ↦ by simp [smul_add] } := by
    apply exteriorPower.linearMap_ext
    ext v i j
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, ext2Deriv_ιMulti,
      map_add, Matrix.add_apply, wedgeToSkewMat_ιMulti, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul, Finset.mul_sum,
      mul_sub, sub_mul, Finset.sum_sub_distrib]
    have s1 : ∑ k : Fin 4, M i k * v 0 k * v 1 j = ∑ k : Fin 4, M i k * (v 0 k * v 1 j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have s2 : ∑ k : Fin 4, M i k * v 1 k * v 0 j = ∑ k : Fin 4, M i k * (v 1 k * v 0 j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have s3 : ∑ k : Fin 4, v 0 i * (M j k * v 1 k) = ∑ k : Fin 4, v 0 i * v 1 k * M j k :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have s4 : ∑ k : Fin 4, v 1 i * (M j k * v 0 k) = ∑ k : Fin 4, v 1 i * v 0 k * M j k :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [s1, s2, s3, s4]; ring
  exact congrArg (fun f ↦ f w) heq

/-- Exact intertwining of the spinor bivector generator `spinorBivectorMat A B` on `⋀²(ℂ⁴)`
with the vector bivector operator `bivectorOpC A B` on `Vec15C` (`main.tex:295`). -/
theorem ext2Deriv_spinorBivectorMat (A B : Vec15C) :
    vec15CEquivWedge.symm.toLinearMap ∘ₗ
      ext2Deriv (spinorBivectorMat A B).mulVecLin ∘ₗ
      vec15CEquivWedge.toLinearMap = bivectorOpC A B := by
  refine LinearMap.ext fun W ↦ ?_
  apply spinorA_injective
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, ← wedgeToSkewMat_vec15CEquivWedge,
    LinearEquiv.apply_symm_apply, wedgeToSkewMat_ext2Deriv, wedgeToSkewMat_vec15CEquivWedge]
  have hMT : (spinorBivectorMat A B)ᵀ =
      (1 / 2 : ℂ) • (spinorB B * spinorA A - spinorB A * spinorA B) := by
    rw [spinorBivectorMat_def, Matrix.transpose_smul, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, spinorA_transpose, spinorB_transpose,
      spinorA_transpose, spinorB_transpose, neg_mul_neg, neg_mul_neg]
  rw [hMT, spinorBivectorMat_def, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub]
  have h1 : spinorA A * spinorB B * spinorA W + spinorA W * (spinorB B * spinorA A) =
      (2 * lorentzFormC B W) • spinorA A -
        (spinorA A * spinorB W * spinorA B + spinorA B * spinorB W * spinorA A) := by
    have hBW : spinorB B * spinorA W = lorentzFormC B W • 1 - spinorB W * spinorA B :=
      eq_sub_of_add_eq (spinorB_mul_spinorA_add B W)
    have hWB : spinorA W * spinorB B = lorentzFormC B W • 1 - spinorA B * spinorB W := by
      rw [lorentzFormC_comm B W]; exact eq_sub_of_add_eq (spinorA_mul_spinorB_add W B)
    calc spinorA A * spinorB B * spinorA W + spinorA W * (spinorB B * spinorA A)
        = spinorA A * (spinorB B * spinorA W) + (spinorA W * spinorB B) * spinorA A := by
          simp only [Matrix.mul_assoc]
      _ = spinorA A * (lorentzFormC B W • 1 - spinorB W * spinorA B) +
            (lorentzFormC B W • 1 - spinorA B * spinorB W) * spinorA A := by rw [hBW, hWB]
      _ = (2 * lorentzFormC B W) • spinorA A -
            (spinorA A * spinorB W * spinorA B + spinorA B * spinorB W * spinorA A) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
            Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  have h2 : spinorA B * spinorB A * spinorA W + spinorA W * (spinorB A * spinorA B) =
      (2 * lorentzFormC A W) • spinorA B -
        (spinorA B * spinorB W * spinorA A + spinorA A * spinorB W * spinorA B) := by
    have hAW : spinorB A * spinorA W = lorentzFormC A W • 1 - spinorB W * spinorA A :=
      eq_sub_of_add_eq (spinorB_mul_spinorA_add A W)
    have hWA : spinorA W * spinorB A = lorentzFormC A W • 1 - spinorA A * spinorB W := by
      rw [lorentzFormC_comm A W]; exact eq_sub_of_add_eq (spinorA_mul_spinorB_add W A)
    calc spinorA B * spinorB A * spinorA W + spinorA W * (spinorB A * spinorA B)
        = spinorA B * (spinorB A * spinorA W) + (spinorA W * spinorB A) * spinorA B := by
          simp only [Matrix.mul_assoc]
      _ = spinorA B * (lorentzFormC A W • 1 - spinorB W * spinorA A) +
            (lorentzFormC A W • 1 - spinorA A * spinorB W) * spinorA B := by rw [hAW, hWA]
      _ = (2 * lorentzFormC A W) • spinorA B -
            (spinorA B * spinorB W * spinorA A + spinorA A * spinorB W * spinorA B) := by
          simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
            Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  have hcomb : spinorA A * spinorB B * spinorA W - spinorA B * spinorB A * spinorA W +
      (spinorA W * (spinorB B * spinorA A) - spinorA W * (spinorB A * spinorA B)) =
      (spinorA A * spinorB B * spinorA W + spinorA W * (spinorB B * spinorA A)) -
      (spinorA B * spinorB A * spinorA W + spinorA W * (spinorB A * spinorA B)) := by abel
  rw [hcomb, h1, h2, bivectorOpC_apply, map_sub, map_smul, map_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Papers.arxiv_1903_10508
