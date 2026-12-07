module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Guerrini, R. Lebreton, I. Zappatore,
   "Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of
   Interleaved Reed-Solomon Codes", arXiv:1907.04401 (v1), https://arxiv.org/abs/1907.04401,
   DOI: https://doi.org/10.1109/ISIT.2019.8849582. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Polynomial.Content
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Polynomial Linear System Solving and Kaltofen–Boyer Error Correction

Formalization of Section 2 of E. Guerrini, R. Lebreton, and I. Zappatore,
*Polynomial Linear System Solving with Errors by Simultaneous Polynomial Reconstruction of
Interleaved Reed-Solomon Codes* (`arXiv:1907.04401v1`), under standard Lean axioms.

## Main declarations

* `liftRatFuncMat`, `evalPolyMat`: lifting a polynomial matrix `A` to `RatFunc K` and evaluating
  `A` at a scalar `x : K`.
* `monicNormalize`, `monicGcd`, `tupleGcd`, `IsTupleCoprime`, `isTupleCoprime_iff_isUnit_gcd`,
  `isTupleCoprime_iff_monicGcd_eq_one`: monic normalization, tuple GCD over `K[X]`, and tuple
  coprimality.
* `IsReducedRationalSolution`, `existsUnique_reduced_rational_solution`: reduced polynomial-vector
  rational solution `f / g` of a full-column-rank consistent polynomial linear system and its
  existence and uniqueness.
* `lBK`, `errorSet`, `rankDropSet`, `eval_g_ne_zero_of_not_mem_errorSet`, `errorLocator`,
  `IsKaltSolution`: Kaltofen–Boyer evaluation threshold, error and rank-drop sets, nonvanishing of
  the reduced denominator away from errors and rank drops, error locator polynomial, and the
  homogeneous key system.
* `errorLocator_mul_isKaltSolution`, `kalt_boyer_solution_factorization`,
  `kalt_boyer_reconstruction`, `kalt_boyer_reconstruction_maxDeg`: solution-space factorization and
  unique reconstruction for the Kaltofen–Boyer key equations.

## Source correspondence

* `arXiv:1907.04401v1` (Section 2):
  * Eqs. (1)–(2): `liftRatFuncMat`, `evalPolyMat`, `tupleGcd`, `IsTupleCoprime`,
    `IsReducedRationalSolution`, `existsUnique_reduced_rational_solution`.
  * Eqs. (3)–(4): `lBK`, `errorSet`, `rankDropSet`, `errorLocator`, `IsKaltSolution`,
    `eval_g_ne_zero_of_not_mem_errorSet`, `errorLocator_mul_isKaltSolution`.
  * Theorem 1 (Boyer–Kaltofen): `kalt_boyer_solution_factorization`, `kalt_boyer_reconstruction`,
    `kalt_boyer_reconstruction_maxDeg`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1907_04401

section Matrices

/-- Lifts a matrix of polynomials over `K` entrywise into the rational function field
`RatFunc K`. -/
noncomputable def liftRatFuncMat {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) : Matrix (Fin m) (Fin n) (RatFunc K) :=
  A.map (algebraMap K[X] (RatFunc K))

theorem liftRatFuncMat_def {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) :
    liftRatFuncMat A = A.map (algebraMap K[X] (RatFunc K)) :=
  (rfl)

@[simp, grind =]
theorem liftRatFuncMat_apply {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (i : Fin m) (j : Fin n) :
    liftRatFuncMat A i j = algebraMap K[X] (RatFunc K) (A i j) :=
  (rfl)

@[simp]
theorem liftRatFuncMat_mulVec {K : Type*} [Field K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (v : Fin n → K[X]) :
    liftRatFuncMat A *ᵥ (fun j ↦ algebraMap K[X] (RatFunc K) (v j)) =
      fun i ↦ algebraMap K[X] (RatFunc K) ((A *ᵥ v) i) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Evaluates a matrix of polynomials entrywise at `x : K`. -/
noncomputable def evalPolyMat {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (x : K) : Matrix (Fin m) (Fin n) K :=
  A.map (Polynomial.evalRingHom x)

theorem evalPolyMat_def {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (x : K) :
    evalPolyMat A x = A.map (Polynomial.evalRingHom x) :=
  (rfl)

@[simp, grind =]
theorem evalPolyMat_apply {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (x : K) (i : Fin m) (j : Fin n) :
    evalPolyMat A x i j = (A i j).eval x :=
  (rfl)

@[simp]
theorem evalPolyMat_mulVec {K : Type*} [CommRing K] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (x : K) (v : Fin n → K[X]) :
    evalPolyMat A x *ᵥ (fun j ↦ (v j).eval x) = fun i ↦ ((A *ᵥ v) i).eval x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, evalPolyMat_apply, ← Polynomial.coe_evalRingHom, map_sum,
    map_mul]

end Matrices

section TupleGcd

variable {K : Type*} [Field K]

/-- Normalizes a polynomial over a field to be monic when nonzero, mapping `0` to `0`. -/
noncomputable def monicNormalize (p : K[X]) : K[X] :=
  p * Polynomial.C p.leadingCoeff⁻¹

theorem monicNormalize_def (p : K[X]) :
    monicNormalize p = p * Polynomial.C p.leadingCoeff⁻¹ :=
  (rfl)

@[simp, grind =]
theorem monicNormalize_zero : monicNormalize (0 : K[X]) = 0 := by
  simp [monicNormalize]

@[simp, grind =]
theorem monicNormalize_one : monicNormalize (1 : K[X]) = 1 := by
  simp [monicNormalize]

/-- The monic normalization of a nonzero polynomial is monic. -/
theorem monic_monicNormalize {p : K[X]} (hp : p ≠ 0) : (monicNormalize p).Monic :=
  Polynomial.monic_mul_leadingCoeff_inv hp

@[simp]
theorem monicNormalize_eq_zero_iff {p : K[X]} : monicNormalize p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact monicNormalize_zero⟩
  by_contra hp
  exact (monic_monicNormalize hp).ne_zero h

theorem monicNormalize_ne_zero_iff {p : K[X]} : monicNormalize p ≠ 0 ↔ p ≠ 0 :=
  monicNormalize_eq_zero_iff.not

/-- Every polynomial is associated to its monic normalization. -/
theorem associated_monicNormalize (p : K[X]) : Associated (monicNormalize p) p := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hunit : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)).isUnit.map Polynomial.C
    exact ⟨hunit.unit⁻¹, by simp [monicNormalize, mul_assoc]⟩

@[simp]
theorem monicNormalize_dvd_iff {p q : K[X]} : monicNormalize p ∣ q ↔ p ∣ q :=
  (associated_monicNormalize p).dvd_iff_dvd_left

@[simp]
theorem dvd_monicNormalize_iff {p q : K[X]} : p ∣ monicNormalize q ↔ p ∣ q :=
  (associated_monicNormalize q).dvd_iff_dvd_right

/-- A monic polynomial equals its own monic normalization. -/
theorem monicNormalize_eq_self_of_monic {p : K[X]} (hp : p.Monic) : monicNormalize p = p := by
  simp [monicNormalize, hp.leadingCoeff]

@[simp]
theorem monicNormalize_eq_one_iff {p : K[X]} : monicNormalize p = 1 ↔ IsUnit p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu : IsUnit (monicNormalize p) := h ▸ isUnit_one
    exact ((associated_monicNormalize p).isUnit_iff).mp hu
  · have hp0 : p ≠ 0 := h.ne_zero
    have hdeg : (monicNormalize p).natDegree = 0 := by
      have hdvd : monicNormalize p ∣ p := monicNormalize_dvd_iff.mpr dvd_rfl
      have hle := Polynomial.natDegree_le_of_dvd hdvd hp0
      have h0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h
      omega
    exact Polynomial.eq_one_of_monic_natDegree_zero (monic_monicNormalize hp0) hdeg

/-- The monic greatest common divisor of two polynomials over a field (`0` if both vanish). -/
noncomputable def monicGcd (a b : K[X]) : K[X] :=
  let _ := Classical.decEq K
  monicNormalize (EuclideanDomain.gcd a b)

theorem monicGcd_def [DecidableEq K] (a b : K[X]) :
    monicGcd a b = monicNormalize (EuclideanDomain.gcd a b) := by
  unfold monicGcd
  congr!

/-- Left divisibility for `monicGcd`. -/
theorem monicGcd_dvd_left (a b : K[X]) : monicGcd a b ∣ a := by
  classical
  rw [monicGcd_def, monicNormalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_left a b

/-- Right divisibility for `monicGcd`. -/
theorem monicGcd_dvd_right (a b : K[X]) : monicGcd a b ∣ b := by
  classical
  rw [monicGcd_def, monicNormalize_dvd_iff]
  exact EuclideanDomain.gcd_dvd_right a b

/-- Universal divisibility property of `monicGcd`. -/
theorem dvd_monicGcd {a b d : K[X]} (ha : d ∣ a) (hb : d ∣ b) : d ∣ monicGcd a b := by
  classical
  rw [monicGcd_def, dvd_monicNormalize_iff]
  exact EuclideanDomain.dvd_gcd ha hb

@[simp]
theorem dvd_monicGcd_iff {a b d : K[X]} : d ∣ monicGcd a b ↔ d ∣ a ∧ d ∣ b :=
  ⟨fun h ↦ ⟨h.trans (monicGcd_dvd_left a b), h.trans (monicGcd_dvd_right a b)⟩,
    fun ⟨ha, hb⟩ ↦ dvd_monicGcd ha hb⟩

theorem monicGcd_eq_zero_iff {a b : K[X]} : monicGcd a b = 0 ↔ a = 0 ∧ b = 0 := by
  classical
  rw [monicGcd_def, monicNormalize_eq_zero_iff, EuclideanDomain.gcd_eq_zero_iff]

/-- The monic GCD of two polynomials is monic whenever at least one is nonzero. -/
theorem monic_monicGcd {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) : (monicGcd a b).Monic := by
  refine monic_monicNormalize ?_
  classical
  rw [ne_eq, EuclideanDomain.gcd_eq_zero_iff]
  tauto

/-- `monicGcd a b = 1` if and only if `a` and `b` are coprime. -/
theorem monicGcd_eq_one_iff_isCoprime {a b : K[X]} : monicGcd a b = 1 ↔ IsCoprime a b := by
  classical
  rw [monicGcd_def, monicNormalize_eq_one_iff, EuclideanDomain.gcd_isUnit_iff]

/-- The monic greatest common divisor of a finite tuple `f : Fin n → K[X]` (`0` when all `f i`
vanish, including when `n = 0`). -/
noncomputable def tupleGcd {n : ℕ} (f : Fin n → K[X]) : K[X] :=
  let _ := Classical.decEq K
  monicNormalize (Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) 0)

theorem tupleGcd_def [DecidableEq K] {n : ℕ} (f : Fin n → K[X]) :
    tupleGcd f = monicNormalize (Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) 0) := by
  unfold tupleGcd
  congr!

@[simp]
theorem tupleGcd_zero_fin (f : Fin 0 → K[X]) : tupleGcd f = 0 := by
  classical
  rw [tupleGcd_def, Fin.foldl_zero, monicNormalize_zero]

private lemma dvd_foldl_gcd_iff [DecidableEq K] :
    ∀ {n : ℕ} (f : Fin n → K[X]) (init d : K[X]),
      d ∣ Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) init ↔
        d ∣ init ∧ ∀ i : Fin n, d ∣ f i
  | 0, f, init, d => by simp [Fin.foldl_zero]
  | n + 1, f, init, d => by
    have hgcd : ∀ a b : K[X], d ∣ EuclideanDomain.gcd a b ↔ d ∣ a ∧ d ∣ b := fun a b ↦
      ⟨fun h ↦ ⟨h.trans (EuclideanDomain.gcd_dvd_left a b),
          h.trans (EuclideanDomain.gcd_dvd_right a b)⟩,
        fun ⟨ha, hb⟩ ↦ EuclideanDomain.dvd_gcd ha hb⟩
    rw [Fin.foldl_succ_last, hgcd,
      dvd_foldl_gcd_iff (fun j : Fin n ↦ f j.castSucc) init d, and_assoc, Fin.forall_fin_succ']

@[simp]
theorem dvd_tupleGcd_iff {n : ℕ} {f : Fin n → K[X]} {d : K[X]} :
    d ∣ tupleGcd f ↔ ∀ i : Fin n, d ∣ f i := by
  classical
  rw [tupleGcd_def, dvd_monicNormalize_iff, dvd_foldl_gcd_iff]
  simp

/-- `tupleGcd f` divides each coordinate `f i`. -/
theorem tupleGcd_dvd {n : ℕ} (f : Fin n → K[X]) (i : Fin n) : tupleGcd f ∣ f i :=
  dvd_tupleGcd_iff.mp dvd_rfl i

/-- Any common divisor of all `f i` divides `tupleGcd f`. -/
theorem dvd_tupleGcd {n : ℕ} {f : Fin n → K[X]} {d : K[X]} (h : ∀ i : Fin n, d ∣ f i) :
    d ∣ tupleGcd f :=
  dvd_tupleGcd_iff.mpr h

/-- A nonzero `tupleGcd f` is monic. -/
theorem monic_tupleGcd {n : ℕ} {f : Fin n → K[X]} (hf : tupleGcd f ≠ 0) :
    (tupleGcd f).Monic := by
  classical
  rw [tupleGcd_def] at hf ⊢
  exact monic_monicNormalize (monicNormalize_ne_zero_iff.mp hf)

@[simp]
theorem tupleGcd_eq_zero_iff {n : ℕ} {f : Fin n → K[X]} :
    tupleGcd f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  refine ⟨fun h i ↦ zero_dvd_iff.mp (h ▸ tupleGcd_dvd f i), fun h ↦ ?_⟩
  rw [← zero_dvd_iff]
  exact dvd_tupleGcd fun i ↦ by simp [h i]

private lemma dvd_mul_foldl_gcd [DecidableEq K] :
    ∀ {n : ℕ} (f : Fin n → K[X]) (init a d : K[X]),
      d ∣ a * init → (∀ i : Fin n, d ∣ a * f i) →
        d ∣ a * Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) init
  | 0, _, _, _, _, hinit, _ => by simpa [Fin.foldl_zero] using hinit
  | n + 1, f, init, a, d, hinit, hf => by
    rw [Fin.foldl_succ_last]
    set acc := Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i.castSucc)) init
    have hacc : d ∣ a * acc :=
      dvd_mul_foldl_gcd (fun j : Fin n ↦ f j.castSucc) init a d hinit fun j ↦ hf j.castSucc
    have hlast : d ∣ a * f (Fin.last n) := hf (Fin.last n)
    have hbez := EuclideanDomain.gcd_eq_gcd_ab acc (f (Fin.last n))
    have hmul : a * EuclideanDomain.gcd acc (f (Fin.last n)) =
        (a * acc) * EuclideanDomain.gcdA acc (f (Fin.last n)) +
          (a * f (Fin.last n)) * EuclideanDomain.gcdB acc (f (Fin.last n)) := by
      rw [hbez]
      ring
    rw [hmul]
    exact dvd_add (hacc.mul_right _) (hlast.mul_right _)

/-- If `d` divides `a * f i` for every `i`, then `d` divides `a * tupleGcd f`. -/
theorem dvd_mul_tupleGcd {n : ℕ} {f : Fin n → K[X]} {a d : K[X]}
    (h : ∀ i : Fin n, d ∣ a * f i) : d ∣ a * tupleGcd f := by
  classical
  rw [tupleGcd_def]
  have h0 : d ∣ a * Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) 0 :=
    dvd_mul_foldl_gcd f 0 a d (by simp) h
  have hass : Associated
      (a * monicNormalize (Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) 0))
      (a * Fin.foldl n (fun acc i ↦ EuclideanDomain.gcd acc (f i)) 0) :=
    Associated.mul_left a (associated_monicNormalize _)
  exact hass.dvd_iff_dvd_right.mpr h0

/-- A polynomial tuple `f : Fin n → K[X]` and a polynomial `g : K[X]` are coprime when no
irreducible polynomial divides `g` and every entry `f i`. -/
def IsTupleCoprime {n : ℕ} (f : Fin n → K[X]) (g : K[X]) : Prop :=
  ∀ p : K[X], Irreducible p → p ∣ g → ∃ i : Fin n, ¬ (p ∣ f i)

theorem isTupleCoprime_def {n : ℕ} (f : Fin n → K[X]) (g : K[X]) :
    IsTupleCoprime f g ↔ ∀ p : K[X], Irreducible p → p ∣ g → ∃ i : Fin n, ¬ (p ∣ f i) :=
  Iff.rfl

@[simp, grind =]
theorem isTupleCoprime_iff {n : ℕ} {f : Fin n → K[X]} {g : K[X]} :
    IsTupleCoprime f g ↔ ∀ p : K[X], Irreducible p → p ∣ g → ∃ i : Fin n, ¬ (p ∣ f i) :=
  Iff.rfl

private lemma exists_irreducible_dvd_of_ne_zero_of_not_isUnit {p : K[X]}
    (hp0 : p ≠ 0) (hp1 : ¬ IsUnit p) : ∃ q : K[X], Irreducible q ∧ q ∣ p :=
  WfDvdMonoid.exists_irreducible_factor hp1 hp0

/-- `IsTupleCoprime f g` holds if and only if `EuclideanDomain.gcd (tupleGcd f) g` is a
unit. -/
theorem isTupleCoprime_iff_isUnit_gcd [DecidableEq K] {n : ℕ} (f : Fin n → K[X]) (g : K[X]) :
    IsTupleCoprime f g ↔ IsUnit (EuclideanDomain.gcd (tupleGcd f) g) := by
  refine ⟨fun hcop ↦ ?_, fun hunit p hirr hpg ↦ ?_⟩
  · by_contra hnu
    have hne : EuclideanDomain.gcd (tupleGcd f) g ≠ 0 := by
      intro h0
      rw [EuclideanDomain.gcd_eq_zero_iff] at h0
      have hX : Irreducible (Polynomial.X : K[X]) := by
        simpa using Polynomial.irreducible_X_sub_C (0 : K)
      obtain ⟨i, hi⟩ := hcop Polynomial.X hX (by simp [h0.2])
      exact hi (dvd_tupleGcd_iff.mp (by simp [h0.1]) i)
    obtain ⟨p, hpirr, hpdvd⟩ := exists_irreducible_dvd_of_ne_zero_of_not_isUnit hne hnu
    have hpf : p ∣ tupleGcd f := hpdvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hpg : p ∣ g := hpdvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨i, hi⟩ := hcop p hpirr hpg
    exact hi (dvd_tupleGcd_iff.mp hpf i)
  · by_contra hforall
    push Not at hforall
    have hpf : p ∣ tupleGcd f := dvd_tupleGcd hforall
    have hpdvd : p ∣ EuclideanDomain.gcd (tupleGcd f) g := EuclideanDomain.dvd_gcd hpf hpg
    exact hirr.not_isUnit (isUnit_of_dvd_unit hpdvd hunit)

/-- `IsTupleCoprime f g` holds if and only if `monicGcd (tupleGcd f) g = 1`. -/
theorem isTupleCoprime_iff_monicGcd_eq_one {n : ℕ} (f : Fin n → K[X]) (g : K[X]) :
    IsTupleCoprime f g ↔ monicGcd (tupleGcd f) g = 1 := by
  classical
  rw [isTupleCoprime_iff_isUnit_gcd, monicGcd_def, monicNormalize_eq_one_iff]

/-- `IsTupleCoprime f g` holds if and only if `tupleGcd f` and `g` are coprime in `K[X]`. -/
theorem isTupleCoprime_iff_isCoprime {n : ℕ} (f : Fin n → K[X]) (g : K[X]) :
    IsTupleCoprime f g ↔ IsCoprime (tupleGcd f) g := by
  classical
  rw [isTupleCoprime_iff_isUnit_gcd, EuclideanDomain.gcd_isUnit_iff]

/-- Any polynomial tuple is coprime to `1`. -/
theorem isTupleCoprime_one_right {n : ℕ} (f : Fin n → K[X]) : IsTupleCoprime f 1 := by
  intro p hirr hp
  exact absurd (isUnit_of_dvd_one hp) hirr.not_isUnit

/-- If `f` and `g` are tuple-coprime and `g` divides `a * f i` for all `i`, then `g` divides
`a`. -/
theorem IsTupleCoprime.dvd_of_forall_dvd_mul {n : ℕ} {f : Fin n → K[X]} {g a : K[X]}
    (hcop : IsTupleCoprime f g) (hdvd : ∀ i : Fin n, g ∣ a * f i) : g ∣ a := by
  have hcop' : IsCoprime g (tupleGcd f) :=
    ((isTupleCoprime_iff_isCoprime f g).mp hcop).symm
  exact hcop'.dvd_of_dvd_mul_right (dvd_mul_tupleGcd hdvd)

end TupleGcd

section ReducedSolution

variable {K : Type*} [Field K]

/-- **Eqs. (1)–(2)** (`main.tex:72-90`): `(f, g)` is a reduced
rational solution of the polynomial linear system `A * y = b` when `g` is monic, `GCD(f, g) = 1`,
and `A *ᵥ f = g • b`. -/
def IsReducedRationalSolution {m n : ℕ} (A : Matrix (Fin m) (Fin n) K[X])
    (b : Fin m → K[X]) (f : Fin n → K[X]) (g : K[X]) : Prop :=
  g.Monic ∧ IsTupleCoprime f g ∧ A *ᵥ f = g • b

theorem isReducedRationalSolution_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) K[X])
    (b : Fin m → K[X]) (f : Fin n → K[X]) (g : K[X]) :
    IsReducedRationalSolution A b f g ↔ g.Monic ∧ IsTupleCoprime f g ∧ A *ᵥ f = g • b :=
  Iff.rfl

@[simp, grind =]
theorem isReducedRationalSolution_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) K[X]}
    {b : Fin m → K[X]} {f : Fin n → K[X]} {g : K[X]} :
    IsReducedRationalSolution A b f g ↔ g.Monic ∧ IsTupleCoprime f g ∧ A *ᵥ f = g • b :=
  Iff.rfl

theorem IsReducedRationalSolution.monic {m n : ℕ} {A : Matrix (Fin m) (Fin n) K[X]}
    {b : Fin m → K[X]} {f : Fin n → K[X]} {g : K[X]}
    (h : IsReducedRationalSolution A b f g) : g.Monic :=
  h.1

theorem IsReducedRationalSolution.isTupleCoprime {m n : ℕ} {A : Matrix (Fin m) (Fin n) K[X]}
    {b : Fin m → K[X]} {f : Fin n → K[X]} {g : K[X]}
    (h : IsReducedRationalSolution A b f g) : IsTupleCoprime f g :=
  h.2.1

theorem IsReducedRationalSolution.mulVec_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) K[X]}
    {b : Fin m → K[X]} {f : Fin n → K[X]} {g : K[X]}
    (h : IsReducedRationalSolution A b f g) : A *ᵥ f = g • b :=
  h.2.2

private lemma ratFunc_mulVec_div_eq_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K[X])
    (b : Fin m → K[X]) (f : Fin n → K[X]) {g : K[X]} (hg : g ≠ 0) :
    (liftRatFuncMat A) *ᵥ
        (fun i ↦ algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g) =
      (fun r ↦ algebraMap K[X] (RatFunc K) (b r)) ↔
    A *ᵥ f = g • b := by
  have hg_rf : algebraMap K[X] (RatFunc K) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
  have hrow :
      ((liftRatFuncMat A) *ᵥ
          (fun i ↦ algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g)) =
        (fun r ↦ algebraMap K[X] (RatFunc K) ((A *ᵥ f) r) / algebraMap K[X] (RatFunc K) g) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, liftRatFuncMat_apply, div_eq_mul_inv, ← mul_assoc,
      ← Finset.sum_mul, map_sum, map_mul]
  rw [hrow, funext_iff, funext_iff]
  refine forall_congr' fun r ↦ ?_
  rw [div_eq_iff hg_rf, ← map_mul, (RatFunc.algebraMap_injective K).eq_iff, Pi.smul_apply,
    smul_eq_mul, mul_comm (b r) g]

/-- Equivalence between `IsReducedRationalSolution A b f g` and `f / g` solving the lifted
linear system over `RatFunc K`. -/
theorem isReducedRationalSolution_iff_ratFunc {m n : ℕ} (A : Matrix (Fin m) (Fin n) K[X])
    (b : Fin m → K[X]) (f : Fin n → K[X]) (g : K[X]) :
    IsReducedRationalSolution A b f g ↔
      g.Monic ∧ IsTupleCoprime f g ∧
        (liftRatFuncMat A) *ᵥ
            (fun i ↦ algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g) =
          (fun i ↦ algebraMap K[X] (RatFunc K) (b i)) := by
  refine and_congr_right fun hmon ↦ and_congr_right fun _ ↦ ?_
  exact (ratFunc_mulVec_div_eq_iff A b f hmon.ne_zero).symm

theorem IsReducedRationalSolution.ratFunc_mulVec_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K[X]} {b : Fin m → K[X]} {f : Fin n → K[X]} {g : K[X]}
    (h : IsReducedRationalSolution A b f g) :
    (liftRatFuncMat A) *ᵥ
        (fun i ↦ algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g) =
      (fun i ↦ algebraMap K[X] (RatFunc K) (b i)) :=
  ((isReducedRationalSolution_iff_ratFunc A b f g).mp h).2.2

/-- Two reduced rational solutions of a full-column-rank polynomial linear system coincide. -/
theorem eq_of_isReducedRationalSolution {m n : ℕ} {A : Matrix (Fin m) (Fin n) K[X]}
    {b : Fin m → K[X]} {f₁ f₂ : Fin n → K[X]} {g₁ g₂ : K[X]}
    (hfull : (liftRatFuncMat A).rank = n)
    (h₁ : IsReducedRationalSolution A b f₁ g₁)
    (h₂ : IsReducedRationalSolution A b f₂ g₂) :
    f₁ = f₂ ∧ g₁ = g₂ := by
  have hinj : Function.Injective (liftRatFuncMat A).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (liftRatFuncMat A)).mp (by simpa using hfull)
  have hvec :
      (fun i ↦ algebraMap K[X] (RatFunc K) (f₁ i) / algebraMap K[X] (RatFunc K) g₁) =
        (fun i ↦ algebraMap K[X] (RatFunc K) (f₂ i) / algebraMap K[X] (RatFunc K) g₂) :=
    hinj (h₁.ratFunc_mulVec_eq.trans h₂.ratFunc_mulVec_eq.symm)
  have hcross : ∀ i : Fin n, g₁ * f₂ i = g₂ * f₁ i := by
    intro i
    have hi := congrFun hvec i
    have hg₁ : algebraMap K[X] (RatFunc K) g₁ ≠ 0 := RatFunc.algebraMap_ne_zero h₁.monic.ne_zero
    have hg₂ : algebraMap K[X] (RatFunc K) g₂ ≠ 0 := RatFunc.algebraMap_ne_zero h₂.monic.ne_zero
    rw [div_eq_div_iff hg₁ hg₂, ← map_mul, ← map_mul] at hi
    have hpoly := RatFunc.algebraMap_injective K hi
    simpa [mul_comm, mul_left_comm, mul_assoc] using hpoly.symm
  have hdvd₁₂ : g₁ ∣ g₂ :=
    h₁.isTupleCoprime.dvd_of_forall_dvd_mul fun i ↦ ⟨f₂ i, (hcross i).symm⟩
  have hdvd₂₁ : g₂ ∣ g₁ :=
    h₂.isTupleCoprime.dvd_of_forall_dvd_mul fun i ↦ ⟨f₁ i, hcross i⟩
  have hg_eq : g₁ = g₂ :=
    Polynomial.eq_of_monic_of_associated h₁.monic h₂.monic (associated_of_dvd_dvd hdvd₁₂ hdvd₂₁)
  refine ⟨funext fun i ↦ ?_, hg_eq⟩
  have hi := hcross i
  rw [hg_eq] at hi
  exact (mul_left_cancel₀ h₂.monic.ne_zero hi).symm

/-- **Eqs. (1)–(2)** (`main.tex:72-90`): a consistent
full-column-rank polynomial linear system `A(x) y = b(x)` over a field `K` admits a unique reduced
rational solution `(f, g)` with `g` monic and `GCD(f, g) = 1`. -/
theorem existsUnique_reduced_rational_solution {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K[X]) (b : Fin m → K[X])
    (hfull : (liftRatFuncMat A).rank = n)
    (hcons : ∃ y : Fin n → RatFunc K,
      (liftRatFuncMat A) *ᵥ y = fun i ↦ algebraMap K[X] (RatFunc K) (b i)) :
    ∃! fg : (Fin n → K[X]) × K[X], IsReducedRationalSolution A b fg.1 fg.2 := by
  classical
  obtain ⟨y, hy⟩ := hcons
  let D₀ : K[X] := Finset.univ.lcm fun i : Fin n ↦ (y i).denom
  have hD₀_ne : D₀ ≠ 0 :=
    Finset.lcm_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (y i)
  let N₀ : Fin n → K[X] := fun i ↦ (y i).num * (D₀ / (y i).denom)
  have hfrac₀ : ∀ i : Fin n,
      algebraMap K[X] (RatFunc K) (N₀ i) / algebraMap K[X] (RatFunc K) D₀ = y i := by
    intro i
    have hdvd : (y i).denom ∣ D₀ := Finset.dvd_lcm (Finset.mem_univ i)
    have hD_eq : (y i).denom * (D₀ / (y i).denom) = D₀ :=
      EuclideanDomain.mul_div_cancel' (RatFunc.denom_ne_zero (y i)) hdvd
    have hq_ne : D₀ / (y i).denom ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hD_eq
      exact hD₀_ne hD_eq.symm
    calc
      algebraMap K[X] (RatFunc K) (N₀ i) / algebraMap K[X] (RatFunc K) D₀
          = (algebraMap K[X] (RatFunc K) (y i).num *
              algebraMap K[X] (RatFunc K) (D₀ / (y i).denom)) /
            (algebraMap K[X] (RatFunc K) (y i).denom *
              algebraMap K[X] (RatFunc K) (D₀ / (y i).denom)) := by
            simp [N₀, ← map_mul, hD_eq]
      _ = algebraMap K[X] (RatFunc K) (y i).num /
            algebraMap K[X] (RatFunc K) (y i).denom :=
            mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hq_ne)
      _ = y i := RatFunc.num_div_denom (y i)
  let d : K[X] := monicGcd (tupleGcd N₀) D₀
  have hd_dvd_D : d ∣ D₀ := monicGcd_dvd_right (tupleGcd N₀) D₀
  have hd_ne : d ≠ 0 := fun h0 ↦ hD₀_ne (zero_dvd_iff.mp (h0 ▸ hd_dvd_D))
  have hd_dvd_N : ∀ i : Fin n, d ∣ N₀ i := fun i ↦
    (monicGcd_dvd_left (tupleGcd N₀) D₀).trans (tupleGcd_dvd N₀ i)
  let g₀ : K[X] := D₀ / d
  let f₀ : Fin n → K[X] := fun i ↦ N₀ i / d
  have hg₀_eq : d * g₀ = D₀ := EuclideanDomain.mul_div_cancel' hd_ne hd_dvd_D
  have hf₀_eq : ∀ i : Fin n, d * f₀ i = N₀ i := fun i ↦
    EuclideanDomain.mul_div_cancel' hd_ne (hd_dvd_N i)
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ hD₀_ne (by rw [← hg₀_eq, h0, mul_zero])
  let c : K := g₀.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)
  let g : K[X] := Polynomial.C c * g₀
  let f : Fin n → K[X] := fun i ↦ Polynomial.C c * f₀ i
  have hg_monic : g.Monic := by
    simpa [g, c, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hg₀_ne
  have hcop : IsTupleCoprime f g := by
    intro p hirr hpg
    by_contra hforall
    push Not at hforall
    have hc_unit : IsUnit (Polynomial.C c) := hc_ne.isUnit.map Polynomial.C
    have hpg₀ : p ∣ g₀ := hc_unit.dvd_mul_left.mp hpg
    have hpf₀ : ∀ i : Fin n, p ∣ f₀ i := fun i ↦ hc_unit.dvd_mul_left.mp (hforall i)
    have hpd_D : p * d ∣ D₀ := by
      rw [← hg₀_eq, mul_comm d g₀]
      exact mul_dvd_mul_right hpg₀ d
    have hpd_N : p * d ∣ tupleGcd N₀ := by
      refine dvd_tupleGcd fun i ↦ ?_
      rw [← hf₀_eq i, mul_comm d (f₀ i)]
      exact mul_dvd_mul_right (hpf₀ i) d
    have hpd_d : p * d ∣ d := dvd_monicGcd hpd_N hpd_D
    obtain ⟨r, hr⟩ := hpd_d
    have hr1 : p * r = 1 := by
      apply mul_right_cancel₀ hd_ne
      calc
        (p * r) * d = (p * d) * r := by ring
        _ = d := hr.symm
        _ = 1 * d := (one_mul d).symm
    exact hirr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, hr1⟩)
  have hfrac : ∀ i : Fin n,
      algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g = y i := by
    intro i
    calc
      algebraMap K[X] (RatFunc K) (f i) / algebraMap K[X] (RatFunc K) g
          = (algebraMap K[X] (RatFunc K) (Polynomial.C c) *
              algebraMap K[X] (RatFunc K) (f₀ i)) /
            (algebraMap K[X] (RatFunc K) (Polynomial.C c) *
              algebraMap K[X] (RatFunc K) g₀) := by simp [f, g]
      _ = algebraMap K[X] (RatFunc K) (f₀ i) / algebraMap K[X] (RatFunc K) g₀ :=
            mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc_ne))
      _ = (algebraMap K[X] (RatFunc K) d * algebraMap K[X] (RatFunc K) (f₀ i)) /
            (algebraMap K[X] (RatFunc K) d * algebraMap K[X] (RatFunc K) g₀) :=
            (mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hd_ne)).symm
      _ = algebraMap K[X] (RatFunc K) (N₀ i) / algebraMap K[X] (RatFunc K) D₀ := by
            simp [← map_mul, hf₀_eq, hg₀_eq]
      _ = y i := hfrac₀ i
  have hsol : IsReducedRationalSolution A b f g := by
    rw [isReducedRationalSolution_iff_ratFunc]
    refine ⟨hg_monic, hcop, ?_⟩
    simpa [funext hfrac] using hy
  refine ⟨(f, g), hsol, fun ⟨f', g'⟩ hsol' ↦ ?_⟩
  obtain ⟨hf_eq, hg_eq⟩ := eq_of_isReducedRationalSolution hfull hsol' hsol
  exact Prod.ext hf_eq hg_eq

end ReducedSolution

section KaltofenBoyer

/-- **Eq. (3)** (`main.tex:97-99`): Kaltofen–Boyer evaluation-point
threshold `L_BK = df + dg + 2 * e + t + 1`. -/
def lBK (df dg e t : ℕ) : ℕ :=
  df + dg + 2 * e + t + 1

theorem lBK_def (df dg e t : ℕ) : lBK df dg e t = df + dg + 2 * e + t + 1 :=
  (rfl)

/-- Set of erroneous evaluation indices `l` where `A_eval l *ᵥ f(α l) ≠ g(α l) • b_eval l`. -/
noncomputable def errorSet {K : Type*} [Field K] {m n L : ℕ}
    (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K) :
    Finset (Fin L) :=
  let _ := Classical.decPred fun l : Fin L ↦
    A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) ≠ g.eval (α l) • b_eval l
  Finset.univ.filter fun l ↦
    A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) ≠ g.eval (α l) • b_eval l

theorem errorSet_def {K : Type*} [Field K] {m n L : ℕ}
    (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    [DecidablePred fun l : Fin L ↦
      A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) ≠ g.eval (α l) • b_eval l] :
    errorSet f g α A_eval b_eval =
      Finset.univ.filter fun l ↦
        A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) ≠ g.eval (α l) • b_eval l := by
  unfold errorSet
  congr!

@[simp, grind =]
theorem mem_errorSet {K : Type*} [Field K] {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K} {l : Fin L} :
    l ∈ errorSet f g α A_eval b_eval ↔
      A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) ≠ g.eval (α l) • b_eval l := by
  classical
  simp [errorSet_def]

/-- Set of rank-drop evaluation indices `l` where `A_eval l *ᵥ f(α l) = g(α l) • b_eval l`
and `(A_eval l).rank < n`. -/
noncomputable def rankDropSet {K : Type*} [Field K] {m n L : ℕ}
    (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K) :
    Finset (Fin L) :=
  let _ := Classical.decPred fun l : Fin L ↦
    A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l ∧ (A_eval l).rank < n
  Finset.univ.filter fun l ↦
    A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l ∧ (A_eval l).rank < n

theorem rankDropSet_def {K : Type*} [Field K] {m n L : ℕ}
    (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    [DecidablePred fun l : Fin L ↦
      A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l ∧
        (A_eval l).rank < n] :
    rankDropSet f g α A_eval b_eval =
      Finset.univ.filter fun l ↦
        A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l ∧
          (A_eval l).rank < n := by
  unfold rankDropSet
  congr!

@[simp, grind =]
theorem mem_rankDropSet {K : Type*} [Field K] {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K} {l : Fin L} :
    l ∈ rankDropSet f g α A_eval b_eval ↔
      A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l ∧
        (A_eval l).rank < n := by
  classical
  simp [rankDropSet_def]

/-- The error set and rank-drop set are disjoint. -/
theorem disjoint_errorSet_rankDropSet {K : Type*} [Field K] {m n L : ℕ}
    (f : Fin n → K[X]) (g : K[X]) (α : Fin L → K)
    (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K) :
    Disjoint (errorSet f g α A_eval b_eval) (rankDropSet f g α A_eval b_eval) := by
  rw [Finset.disjoint_left]
  intro l hE hR
  exact (mem_errorSet.mp hE) (mem_rankDropSet.mp hR).1

/-- If `IsTupleCoprime f g`, `A_l *ᵥ f(x) = g(x) • b_l`, and `A_l` has full column rank `n`,
then `g(x) ≠ 0`. -/
theorem eval_ne_zero_of_isTupleCoprime_of_mulVec_eq {K : Type*} [Field K] {m n : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {x : K}
    {A_l : Matrix (Fin m) (Fin n) K} {b_l : Fin m → K}
    (hcop : IsTupleCoprime f g)
    (heq : A_l *ᵥ (fun i ↦ (f i).eval x) = g.eval x • b_l)
    (hrank : A_l.rank = n) :
    g.eval x ≠ 0 := by
  intro hgx
  have hmul : A_l *ᵥ (fun i ↦ (f i).eval x) = A_l *ᵥ 0 := by
    rw [heq, hgx, zero_smul, Matrix.mulVec_zero]
  have hinj : Function.Injective A_l.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective A_l).mp (by simpa using hrank)
  have hf_zero : ∀ i : Fin n, (f i).eval x = 0 := congrFun (hinj hmul)
  have hpg : Polynomial.X - Polynomial.C x ∣ g := Polynomial.dvd_iff_isRoot.mpr hgx
  obtain ⟨i, hi⟩ := hcop (Polynomial.X - Polynomial.C x) (Polynomial.irreducible_X_sub_C x) hpg
  exact hi (Polynomial.dvd_iff_isRoot.mpr (hf_zero i))

/-- At any non-erroneous evaluation index `l` where `A_eval l` has full column rank `n`, the
reduced denominator does not vanish at `α l`. -/
theorem eval_g_ne_zero_of_not_mem_errorSet {K : Type*} [Field K] {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K} {l : Fin L}
    (hcop : IsTupleCoprime f g) (hl : l ∉ errorSet f g α A_eval b_eval)
    (hrank : (A_eval l).rank = n) :
    g.eval (α l) ≠ 0 := by
  have heq : A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l := by
    simpa [mem_errorSet] using hl
  exact eval_ne_zero_of_isTupleCoprime_of_mulVec_eq hcop heq hrank

/-- At any index `l` outside both `errorSet` and `rankDropSet`, the evaluated matrix
`A_eval l` has full column rank `n`. -/
theorem rank_eq_of_not_mem_errorSet_of_not_mem_rankDropSet {K : Type*} [Field K] {m n L : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K} {l : Fin L}
    (hlE : l ∉ errorSet f g α A_eval b_eval)
    (hlR : l ∉ rankDropSet f g α A_eval b_eval) :
    (A_eval l).rank = n := by
  have heq : A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l := by
    simpa [mem_errorSet] using hlE
  have hge : n ≤ (A_eval l).rank := by
    by_contra! hlt
    exact hlR (mem_rankDropSet.mpr ⟨heq, hlt⟩)
  exact le_antisymm (A_eval l).rank_le_width hge

/-- The error locator polynomial `∏ l ∈ E, (X - C (α l))`. -/
noncomputable def errorLocator {K : Type*} [CommRing K] {L : ℕ}
    (α : Fin L → K) (E : Finset (Fin L)) : K[X] :=
  ∏ l ∈ E, (Polynomial.X - Polynomial.C (α l))

theorem errorLocator_def {K : Type*} [CommRing K] {L : ℕ}
    (α : Fin L → K) (E : Finset (Fin L)) :
    errorLocator α E = ∏ l ∈ E, (Polynomial.X - Polynomial.C (α l)) :=
  (rfl)

@[simp]
theorem errorLocator_empty {K : Type*} [CommRing K] {L : ℕ} (α : Fin L → K) :
    errorLocator α ∅ = 1 :=
  Finset.prod_empty

/-- The error locator polynomial is always monic. -/
theorem errorLocator_monic {K : Type*} [CommRing K] {L : ℕ}
    (α : Fin L → K) (E : Finset (Fin L)) : (errorLocator α E).Monic :=
  Polynomial.monic_prod_of_monic E _ fun l _ ↦ Polynomial.monic_X_sub_C (α l)

/-- Over a nontrivial commutative ring, the error locator polynomial is nonzero. -/
theorem errorLocator_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {L : ℕ}
    (α : Fin L → K) (E : Finset (Fin L)) : errorLocator α E ≠ 0 :=
  (errorLocator_monic α E).ne_zero

@[simp, grind =]
theorem natDegree_errorLocator {K : Type*} [CommRing K] [Nontrivial K] {L : ℕ}
    (α : Fin L → K) (E : Finset (Fin L)) :
    (errorLocator α E).natDegree = E.card := by
  rw [errorLocator_def, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

/-- The error locator polynomial vanishes at `α l` for every `l ∈ E`. -/
theorem eval_errorLocator_eq_zero_of_mem {K : Type*} [CommRing K] {L : ℕ}
    (α : Fin L → K) {E : Finset (Fin L)} {l : Fin L} (hl : l ∈ E) :
    (errorLocator α E).eval (α l) = 0 := by
  rw [errorLocator_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hl (by simp)

/-- Over an integral domain, when `α` is injective on `insert l E`, `errorLocator α E` vanishes at
`α l` if and only if `l ∈ E`. -/
theorem eval_errorLocator_eq_zero_iff_of_injOn {K : Type*} [CommRing K] [IsDomain K] {L : ℕ}
    {α : Fin L → K} {E : Finset (Fin L)} {l : Fin L} (hα : Set.InjOn α (insert l E)) :
    (errorLocator α E).eval (α l) = 0 ↔ l ∈ E := by
  refine ⟨fun hev ↦ ?_, eval_errorLocator_eq_zero_of_mem α⟩
  rw [errorLocator_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
  obtain ⟨j, hjE, hj⟩ := hev
  have heq : α l = α j := by
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hj
  have hlj : l = j := hα (Set.mem_insert l E) (Set.mem_insert_of_mem l hjE) heq
  exact hlj ▸ hjE

/-- Over an integral domain, when `α` is injective, `errorLocator α E` vanishes at `α l` if and
only if `l ∈ E`. -/
theorem eval_errorLocator_eq_zero_iff {K : Type*} [CommRing K] [IsDomain K] {L : ℕ}
    {α : Fin L → K} (hα : Function.Injective α) (E : Finset (Fin L)) (l : Fin L) :
    (errorLocator α E).eval (α l) = 0 ↔ l ∈ E :=
  eval_errorLocator_eq_zero_iff_of_injOn hα.injOn

/-- Over an integral domain, if `α` is injective on `E` and `p` vanishes at `α l` for all
`l ∈ E`, then `errorLocator α E` divides `p`. -/
theorem errorLocator_dvd_of_forall_eval_eq_zero_of_injOn {K : Type*} [CommRing K] [IsDomain K]
    {L : ℕ} {α : Fin L → K} {E : Finset (Fin L)} (hα : Set.InjOn α E) {p : K[X]}
    (hp : ∀ l ∈ E, p.eval (α l) = 0) :
    errorLocator α E ∣ p := by
  classical
  revert hα hp
  refine Finset.induction_on E (fun _ _ ↦ by simp) fun a s has ih hα hp ↦ ?_
  have hα_s : Set.InjOn α s := hα.mono (Finset.subset_insert a s)
  have hp_s : ∀ l ∈ s, p.eval (α l) = 0 := fun l hl ↦ hp l (Finset.mem_insert_of_mem hl)
  obtain ⟨q, hq⟩ := ih hα_s hp_s
  have ha_eval : p.eval (α a) = 0 := hp a (Finset.mem_insert_self a s)
  have hprod_ne : (errorLocator α s).eval (α a) ≠ 0 := by
    rw [errorLocator_def, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro j hj hsub
    have heq : α a = α j := by simpa [sub_eq_zero] using hsub
    have haj : a = j := hα (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hj) heq
    exact has (haj ▸ hj)
  have hq_eval : q.eval (α a) = 0 := by
    have hmul : (errorLocator α s).eval (α a) * q.eval (α a) = 0 := by
      simpa [hq, Polynomial.eval_mul] using ha_eval
    exact (mul_eq_zero.mp hmul).resolve_left hprod_ne
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq_eval
  refine ⟨r, ?_⟩
  rw [errorLocator_def, Finset.prod_insert has, ← errorLocator_def, hq, hr]
  ring

/-- Over an integral domain, if `α` is injective and `p` vanishes at `α l` for all `l ∈ E`, then
`errorLocator α E` divides `p`. -/
theorem errorLocator_dvd_of_forall_eval_eq_zero {K : Type*} [CommRing K] [IsDomain K] {L : ℕ}
    {α : Fin L → K} (hα : Function.Injective α) {E : Finset (Fin L)} {p : K[X]}
    (hp : ∀ l ∈ E, p.eval (α l) = 0) :
    errorLocator α E ∣ p :=
  errorLocator_dvd_of_forall_eval_eq_zero_of_injOn hα.injOn hp

/-- **Eq. (4)** (`main.tex:115-127`): homogeneous Kaltofen–Boyer key system
for `(φ, ψ)` with degree bounds `deg(φ_i) ≤ df + e` and `deg(ψ) ≤ dg + e`. -/
def IsKaltSolution {K : Type*} [CommRing K] {m n L : ℕ} (df dg e : ℕ)
    (α : Fin L → K) (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    (φ : Fin n → K[X]) (ψ : K[X]) : Prop :=
  (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
    ψ.natDegree ≤ dg + e ∧
    ∀ l : Fin L, A_eval l *ᵥ (fun i ↦ (φ i).eval (α l)) - ψ.eval (α l) • b_eval l = 0

theorem isKaltSolution_def {K : Type*} [CommRing K] {m n L : ℕ} (df dg e : ℕ)
    (α : Fin L → K) (A_eval : Fin L → Matrix (Fin m) (Fin n) K) (b_eval : Fin L → Fin m → K)
    (φ : Fin n → K[X]) (ψ : K[X]) :
    IsKaltSolution df dg e α A_eval b_eval φ ψ ↔
      (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
        ψ.natDegree ≤ dg + e ∧
        ∀ l : Fin L, A_eval l *ᵥ (fun i ↦ (φ i).eval (α l)) - ψ.eval (α l) • b_eval l = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isKaltSolution_iff {K : Type*} [CommRing K] {m n L : ℕ} {df dg e : ℕ}
    {α : Fin L → K} {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    {φ : Fin n → K[X]} {ψ : K[X]} :
    IsKaltSolution df dg e α A_eval b_eval φ ψ ↔
      (∀ i : Fin n, (φ i).natDegree ≤ df + e) ∧
        ψ.natDegree ≤ dg + e ∧
        ∀ l : Fin L, A_eval l *ᵥ (fun i ↦ (φ i).eval (α l)) - ψ.eval (α l) • b_eval l = 0 :=
  Iff.rfl

theorem IsKaltSolution.natDegree_num_le {K : Type*} [CommRing K] {m n L df dg e : ℕ}
    {α : Fin L → K} {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    {φ : Fin n → K[X]} {ψ : K[X]}
    (h : IsKaltSolution df dg e α A_eval b_eval φ ψ) (i : Fin n) :
    (φ i).natDegree ≤ df + e :=
  h.1 i

theorem IsKaltSolution.natDegree_denom_le {K : Type*} [CommRing K] {m n L df dg e : ℕ}
    {α : Fin L → K} {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    {φ : Fin n → K[X]} {ψ : K[X]}
    (h : IsKaltSolution df dg e α A_eval b_eval φ ψ) :
    ψ.natDegree ≤ dg + e :=
  h.2.1

theorem IsKaltSolution.eval_eq {K : Type*} [CommRing K] {m n L df dg e : ℕ}
    {α : Fin L → K} {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    {φ : Fin n → K[X]} {ψ : K[X]}
    (h : IsKaltSolution df dg e α A_eval b_eval φ ψ) (l : Fin L) :
    A_eval l *ᵥ (fun i ↦ (φ i).eval (α l)) - ψ.eval (α l) • b_eval l = 0 :=
  h.2.2 l

/-- Multiplying `(f, g)` by the error locator of any set `E` containing the error set with
`E.card ≤ e` produces a monic solution to the Kaltofen–Boyer key system. -/
theorem errorLocator_mul_isKaltSolution_of_subset {K : Type*} [Field K] {m n L df dg e : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    {E : Finset (Fin L)} (hsub : errorSet f g α A_eval b_eval ⊆ E) (hE : E.card ≤ e)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hg_monic : g.Monic) (hdg : g.natDegree ≤ dg) :
    IsKaltSolution df dg e α A_eval b_eval
      (fun i ↦ errorLocator α E * f i) (errorLocator α E * g) ∧
      (errorLocator α E * g).Monic := by
  let lam := errorLocator α E
  have hlam_deg : lam.natDegree = E.card := natDegree_errorLocator α E
  refine ⟨⟨fun i ↦ ?_, ?_, fun l ↦ ?_⟩, (errorLocator_monic α E).mul hg_monic⟩
  · change (lam * f i).natDegree ≤ df + e
    exact Polynomial.natDegree_mul_le.trans (by have := hdf i; omega)
  · change (lam * g).natDegree ≤ dg + e
    exact Polynomial.natDegree_mul_le.trans (by omega)
  · have hmul : A_eval l *ᵥ (fun i ↦ (lam * f i).eval (α l)) - (lam * g).eval (α l) • b_eval l =
        lam.eval (α l) • (A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) - g.eval (α l) • b_eval l) := by
      ext r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Polynomial.eval_mul, Finset.mul_sum, mul_sub]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · ring
    rw [hmul]
    by_cases hl : l ∈ errorSet f g α A_eval b_eval
    · rw [eval_errorLocator_eq_zero_of_mem α (hsub hl), zero_smul]
    · have heq : A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) = g.eval (α l) • b_eval l := by
        simpa [mem_errorSet] using hl
      rw [heq, sub_self, smul_zero]

/-- Multiplying `(f, g)` by the error locator `errorLocator α (errorSet ...)` yields a monic
solution to the Kaltofen–Boyer key system whenever `|errorSet| ≤ e`. -/
theorem errorLocator_mul_isKaltSolution {K : Type*} [Field K] {m n L df dg e : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hg_monic : g.Monic) (hdg : g.natDegree ≤ dg)
    (he : (errorSet f g α A_eval b_eval).card ≤ e) :
    IsKaltSolution df dg e α A_eval b_eval
      (fun i ↦ errorLocator α (errorSet f g α A_eval b_eval) * f i)
      (errorLocator α (errorSet f g α A_eval b_eval) * g) ∧
      (errorLocator α (errorSet f g α A_eval b_eval) * g).Monic :=
  errorLocator_mul_isKaltSolution_of_subset Finset.Subset.rfl he hdf hg_monic hdg

/-- **Theorem 1** (`main.tex:130-142`, factorization step): any solution `(φ, ψ)` of the
Kaltofen–Boyer key system Eq. (4) with at least `lBK df dg e t` distinct evaluation points is a
polynomial multiple `Q * (Λ f, Λ g)`. -/
theorem kalt_boyer_solution_factorization {K : Type*} [Field K] {m n L df dg e t : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hg_monic : g.Monic) (hcop : IsTupleCoprime f g)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hdg : g.natDegree ≤ dg)
    (he : (errorSet f g α A_eval b_eval).card ≤ e)
    (ht : (rankDropSet f g α A_eval b_eval).card ≤ t)
    (hL : lBK df dg e t ≤ L) (hα : Function.Injective α)
    {φ : Fin n → K[X]} {ψ : K[X]}
    (hsol : IsKaltSolution df dg e α A_eval b_eval φ ψ) :
    ∃ Q : K[X],
      φ = (fun i ↦ Q * (errorLocator α (errorSet f g α A_eval b_eval) * f i)) ∧
      ψ = Q * (errorLocator α (errorSet f g α A_eval b_eval) * g) := by
  classical
  let E := errorSet f g α A_eval b_eval
  let R := rankDropSet f g α A_eval b_eval
  let G := (Finset.univ : Finset (Fin L)) \ (E ∪ R)
  have hG_card : df + dg + e + 1 ≤ G.card := by
    have hcard_er : (E ∪ R).card ≤ e + t := (Finset.card_union_le E R).trans (add_le_add he ht)
    have hsum : G.card + (E ∪ R).card = L := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin L)) (E ∪ R)
      simpa [G, Finset.univ_inter] using this
    rw [lBK_def] at hL
    omega
  have hcross : ∀ i : Fin n, g * φ i = ψ * f i := by
    intro i
    let P : K[X] := g * φ i - ψ * f i
    have hP_deg : P.natDegree ≤ df + dg + e := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by have := hsol.natDegree_num_le i; omega)
      · exact Polynomial.natDegree_mul_le.trans
          (by have := hdf i; have := hsol.natDegree_denom_le; omega)
    have hP_roots : ∀ l ∈ G, P.eval (α l) = 0 := by
      intro l hlG
      have hlE : l ∉ E := fun h ↦ (Finset.mem_sdiff.mp hlG).2 (Finset.mem_union_left R h)
      have hlR : l ∉ R := fun h ↦ (Finset.mem_sdiff.mp hlG).2 (Finset.mem_union_right E h)
      have heq_fg : A_eval l *ᵥ (fun j ↦ (f j).eval (α l)) = g.eval (α l) • b_eval l := by
        simpa [E, mem_errorSet] using hlE
      have heq_φψ : A_eval l *ᵥ (fun j ↦ (φ j).eval (α l)) = ψ.eval (α l) • b_eval l :=
        sub_eq_zero.mp (hsol.eval_eq l)
      have hrank : (A_eval l).rank = n :=
        rank_eq_of_not_mem_errorSet_of_not_mem_rankDropSet hlE hlR
      have hinj : Function.Injective (A_eval l).mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective (A_eval l)).mp (by simpa using hrank)
      have hmul_eq :
          A_eval l *ᵥ (fun j ↦ g.eval (α l) * (φ j).eval (α l)) =
            A_eval l *ᵥ (fun j ↦ ψ.eval (α l) * (f j).eval (α l)) := by
        calc
          A_eval l *ᵥ (fun j ↦ g.eval (α l) * (φ j).eval (α l))
              = g.eval (α l) • (A_eval l *ᵥ (fun j ↦ (φ j).eval (α l))) := by
                simpa [Pi.smul_def] using Matrix.mulVec_smul (A_eval l) (g.eval (α l)) _
          _ = g.eval (α l) • (ψ.eval (α l) • b_eval l) := by rw [heq_φψ]
          _ = ψ.eval (α l) • (g.eval (α l) • b_eval l) := smul_comm _ _ _
          _ = ψ.eval (α l) • (A_eval l *ᵥ (fun j ↦ (f j).eval (α l))) := by rw [heq_fg]
          _ = A_eval l *ᵥ (fun j ↦ ψ.eval (α l) * (f j).eval (α l)) := by
                simpa [Pi.smul_def] using (Matrix.mulVec_smul (A_eval l) (ψ.eval (α l)) _).symm
      have hcoord := congrFun (hinj hmul_eq) i
      simpa [P, Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero] using hcoord
    have hP_zero : P = 0 := by
      by_contra hP0
      have hsub : (G.image α).val ⊆ P.roots := by
        intro x hx
        obtain ⟨l, hlG, rfl⟩ := Finset.mem_image.mp (Multiset.mem_toFinset.mp (by
          simpa using hx))
        exact (Polynomial.mem_roots hP0).mpr (hP_roots l hlG)
      have hle : (G.image α).card ≤ P.natDegree :=
        Polynomial.card_le_degree_of_subset_roots hsub
      rw [Finset.card_image_of_injective G hα] at hle
      omega
    exact sub_eq_zero.mp hP_zero
  have hg_dvd_ψ : g ∣ ψ :=
    hcop.dvd_of_forall_dvd_mul fun i ↦ ⟨φ i, (hcross i).symm⟩
  obtain ⟨H, hψ_eq⟩ := hg_dvd_ψ
  have hφ_eq : ∀ i : Fin n, φ i = H * f i := by
    intro i
    apply mul_left_cancel₀ hg_monic.ne_zero
    calc
      g * φ i = ψ * f i := hcross i
      _ = g * (H * f i) := by rw [hψ_eq]; ring
  have hH_roots : ∀ l ∈ E, H.eval (α l) = 0 := by
    intro l hlE
    have hv_ne : A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) - g.eval (α l) • b_eval l ≠ 0 :=
      sub_ne_zero.mpr (mem_errorSet.mp hlE)
    have hsmul :
        H.eval (α l) • (A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) - g.eval (α l) • b_eval l) = 0 := by
      have h0 := hsol.eval_eq l
      have hfactor :
          A_eval l *ᵥ (fun i ↦ (φ i).eval (α l)) - ψ.eval (α l) • b_eval l =
            H.eval (α l) •
              (A_eval l *ᵥ (fun i ↦ (f i).eval (α l)) - g.eval (α l) • b_eval l) := by
        ext r
        simp only [hφ_eq, hψ_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
          dotProduct, Polynomial.eval_mul, Finset.mul_sum, mul_sub]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        · ring
      rwa [← hfactor]
    rw [smul_eq_zero] at hsmul
    exact hsmul.resolve_right hv_ne
  obtain ⟨Q, hH_eq⟩ := errorLocator_dvd_of_forall_eval_eq_zero hα hH_roots
  refine ⟨Q, funext fun i ↦ ?_, ?_⟩
  · rw [hφ_eq i, hH_eq]
    ring
  · rw [hψ_eq, hH_eq]
    ring

/-- **Theorem 1** (Kaltofen–Boyer reconstruction, `main.tex:130-142`): any solution `(φ_min, ψ_min)`
with monic `ψ_min` of minimal degree `ψ_min.natDegree` among monic solutions of Eq. (4) equals
`(Λ f, Λ g)`, where `Λ` is the error locator of `errorSet`. -/
theorem kalt_boyer_reconstruction {K : Type*} [Field K] {m n L df dg e t : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hg_monic : g.Monic) (hcop : IsTupleCoprime f g)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hdg : g.natDegree ≤ dg)
    (he : (errorSet f g α A_eval b_eval).card ≤ e)
    (ht : (rankDropSet f g α A_eval b_eval).card ≤ t)
    (hL : lBK df dg e t ≤ L) (hα : Function.Injective α)
    {φ_min : Fin n → K[X]} {ψ_min : K[X]}
    (hsol : IsKaltSolution df dg e α A_eval b_eval φ_min ψ_min)
    (hmonic : ψ_min.Monic)
    (hmin : ∀ (φ' : Fin n → K[X]) (ψ' : K[X]),
      IsKaltSolution df dg e α A_eval b_eval φ' ψ' → ψ'.Monic →
      ψ_min.natDegree ≤ ψ'.natDegree) :
    φ_min = (fun i ↦ errorLocator α (errorSet f g α A_eval b_eval) * f i) ∧
    ψ_min = errorLocator α (errorSet f g α A_eval b_eval) * g := by
  let E := errorSet f g α A_eval b_eval
  let lam := errorLocator α E
  obtain ⟨hlam_sol, hlam_monic⟩ := errorLocator_mul_isKaltSolution hdf hg_monic hdg he
  have hdeg_le : ψ_min.natDegree ≤ (lam * g).natDegree :=
    hmin (fun i ↦ lam * f i) (lam * g) hlam_sol hlam_monic
  obtain ⟨Q, hφ_eq, hψ_eq⟩ :=
    kalt_boyer_solution_factorization hg_monic hcop hdf hdg he ht hL hα hsol
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hψ_eq
    exact hmonic.ne_zero hψ_eq
  have hdeg_eq : ψ_min.natDegree = Q.natDegree + (lam * g).natDegree := by
    rw [hψ_eq, Polynomial.natDegree_mul hQ_ne hlam_monic.ne_zero]
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hψ_eq
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hlam_monic.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    have hlc0 : Q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hQ_deg] using hQ_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, hlc0, Polynomial.C_1]
  rw [hQ_one] at hφ_eq hψ_eq
  simp only [one_mul] at hφ_eq hψ_eq
  exact ⟨hφ_eq, hψ_eq⟩

/-- **Theorem 1** (Kaltofen–Boyer reconstruction, max-degree variant, `main.tex:130-142`): any
solution `(φ_min, ψ_min)` with monic `ψ_min` minimizing `max (max_i deg(φ_i)) (deg(ψ))` among
monic solutions of Eq. (4) equals `(Λ f, Λ g)`. -/
theorem kalt_boyer_reconstruction_maxDeg {K : Type*} [Field K] {m n L df dg e t : ℕ}
    {f : Fin n → K[X]} {g : K[X]} {α : Fin L → K}
    {A_eval : Fin L → Matrix (Fin m) (Fin n) K} {b_eval : Fin L → Fin m → K}
    (hg_monic : g.Monic) (hcop : IsTupleCoprime f g)
    (hdf : ∀ i : Fin n, (f i).natDegree ≤ df) (hdg : g.natDegree ≤ dg)
    (he : (errorSet f g α A_eval b_eval).card ≤ e)
    (ht : (rankDropSet f g α A_eval b_eval).card ≤ t)
    (hL : lBK df dg e t ≤ L) (hα : Function.Injective α)
    {φ_min : Fin n → K[X]} {ψ_min : K[X]}
    (hsol : IsKaltSolution df dg e α A_eval b_eval φ_min ψ_min)
    (hmonic : ψ_min.Monic)
    (hmin : ∀ (φ' : Fin n → K[X]) (ψ' : K[X]),
      IsKaltSolution df dg e α A_eval b_eval φ' ψ' → ψ'.Monic →
      max (Finset.univ.sup fun i ↦ (φ_min i).natDegree) ψ_min.natDegree ≤
        max (Finset.univ.sup fun i ↦ (φ' i).natDegree) ψ'.natDegree) :
    φ_min = (fun i ↦ errorLocator α (errorSet f g α A_eval b_eval) * f i) ∧
    ψ_min = errorLocator α (errorSet f g α A_eval b_eval) * g := by
  let E := errorSet f g α A_eval b_eval
  let lam := errorLocator α E
  obtain ⟨hlam_sol, hlam_monic⟩ := errorLocator_mul_isKaltSolution hdf hg_monic hdg he
  have hmax_le := hmin (fun i ↦ lam * f i) (lam * g) hlam_sol hlam_monic
  obtain ⟨Q, hφ_eq, hψ_eq⟩ :=
    kalt_boyer_solution_factorization hg_monic hcop hdf hdg he ht hL hα hsol
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hψ_eq
    exact hmonic.ne_zero hψ_eq
  have hQ_deg : Q.natDegree = 0 := by
    by_contra hpos
    have hQ_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hpos
    let Mf := Finset.univ.sup fun i : Fin n ↦ (lam * f i).natDegree
    let dg' := (lam * g).natDegree
    let M := max Mf dg'
    have hgt : M < max (Finset.univ.sup fun i ↦ (φ_min i).natDegree) ψ_min.natDegree := by
      rcases le_or_gt Mf dg' with hle | hlt
      · have hM : M = dg' := max_eq_right hle
        have hψ_gt : dg' < ψ_min.natDegree := by
          rw [hψ_eq, Polynomial.natDegree_mul hQ_ne hlam_monic.ne_zero]
          change dg' < Q.natDegree + dg'
          omega
        exact hM ▸ lt_of_lt_of_le hψ_gt (le_max_right _ _)
      · have hM : M = Mf := max_eq_left hlt.le
        have hMf_pos : 0 < Mf := lt_of_le_of_lt (Nat.zero_le dg') hlt
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin n)))
          (Finset.univ_nonempty_iff.mpr (by
            by_contra hempty
            have _ : IsEmpty (Fin n) := not_nonempty_iff.mp hempty
            have h0 : Mf = 0 := by simp [Mf]
            omega))
          (fun i : Fin n ↦ (lam * f i).natDegree)
        have hi₀_ne : lam * f i₀ ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at hi₀
          omega
        have hφ_gt : Mf < (φ_min i₀).natDegree := by
          rw [hφ_eq, Polynomial.natDegree_mul hQ_ne hi₀_ne, ← hi₀]
          omega
        have hsup_gt : Mf < Finset.univ.sup fun i ↦ (φ_min i).natDegree :=
          lt_of_lt_of_le hφ_gt (Finset.le_sup (f := fun i ↦ (φ_min i).natDegree)
            (Finset.mem_univ i₀))
        exact hM ▸ lt_of_lt_of_le hsup_gt (le_max_left _ _)
    exact absurd hmax_le (not_le_of_gt hgt)
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hψ_eq
    rw [hmonic.leadingCoeff, Polynomial.leadingCoeff_mul, hlam_monic.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    have hlc0 : Q.coeff 0 = 1 := by
      simpa [Polynomial.leadingCoeff, hQ_deg] using hQ_lc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, hlc0, Polynomial.C_1]
  rw [hQ_one] at hφ_eq hψ_eq
  simp only [one_mul] at hφ_eq hψ_eq
  exact ⟨hφ_eq, hψ_eq⟩

end KaltofenBoyer

end Papers.arxiv_1907_04401
