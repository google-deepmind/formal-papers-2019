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
public import Papers.arxiv_1903_10508.SpinorRep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Spinor-Representation `4` Integrability

Lax pair, monodromy, nilpotency, exact `4 ⊗ 4 → 6` exterior-square projection, discrete
zero-curvature condition, and conservation of the spinor transfer matrix `𝕋^4(u)`
(`main.tex:286-296`) for Gromov and Sever's holographic fishchain (`arXiv:1903.10508v3`).
Quasi-momenta `p_a(u)`, asymptotics at `∞` and `0`, and the conformal cross-ratio count are
proved in `Papers.arxiv_1903_10508.QuasiMomenta`. All results use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_1903_10508.laxL4Mat`, `Papers.arxiv_1903_10508.laxV4Mat`,
  `Papers.arxiv_1903_10508.monodromy4Mat`, `Papers.arxiv_1903_10508.transfer4`:
  representation `4` spacelike/timelike connections, monodromy `Ω^4(u)`, and transfer matrix
  `𝕋^4(u)` (`main.tex:295`).
* `Papers.arxiv_1903_10508.spinorBivectorMat_sq_eq_zero`,
  `Papers.arxiv_1903_10508.det_laxL4Mat`, `Papers.arxiv_1903_10508.det_monodromy4Mat`:
  nilpotency of the site charge matrix and exact determinant `det Ω^4(u) = u^{4J}`.
* `Papers.arxiv_1903_10508.exteriorPower_laxL4Mat_eq_laxL6OpC`,
  `Papers.arxiv_1903_10508.exteriorPower_monodromy4Mat_eq_monodromy6OpC`,
  `Papers.arxiv_1903_10508.transfer6C_eq_trace_exteriorPower_monodromy4Mat`:
  exact `4 ⊗ 4 → 6` projection recovering `𝕃^6_k(u)`, `Ω^6(u)`, and `𝕋^6(u)`.
* `Papers.arxiv_1903_10508.laxV4Mat_mul_laxL4Mat_sub`,
  `Papers.arxiv_1903_10508.hasDerivAt_laxL4Mat`,
  `Papers.arxiv_1903_10508.hasDerivAt_monodromy4Mat`,
  `Papers.arxiv_1903_10508.hasDerivAt_transfer4_zero`,
  `Papers.arxiv_1903_10508.transfer4_const_on_convex`:
  discrete zero-curvature condition in irrep `4` and conservation of `𝕋^4(u)` (`main.tex:288,295`).

## Source correspondence

* `main.tex:288,295`: irrep `4` Lax pair `𝕃^4_k`, `𝕍^4_k`, `4 ⊗ 4 → 6` projection, zero curvature,
  and conservation of `𝕋^4(u)`.
-/

public section

namespace Papers.arxiv_1903_10508

open Matrix Complex Filter Topology
open scoped Matrix.Norms.Elementwise

/-! ### Representation `4` Lax pair, monodromy, and transfer matrix (`main.tex:295`) -/

/-- Spinor current matrix `j_k^{\bf 4} = (X_{k-1} · X_k)⁻¹ S(X_{k-1}, X_k)` in irrep `4`. -/
noncomputable def spinorCurrentMat (Xm X : Vec15C) : Matrix (Fin 4) (Fin 4) ℂ :=
  (lorentzFormC Xm X)⁻¹ • spinorBivectorMat Xm X

lemma spinorCurrentMat_def (Xm X : Vec15C) :
    spinorCurrentMat Xm X = (lorentzFormC Xm X)⁻¹ • spinorBivectorMat Xm X := by
  rw [spinorCurrentMat]

theorem spinorRepMat_currentMatC (Xm X : Vec15C) :
    spinorRepMat (currentMatC Xm X) = spinorCurrentMat Xm X := by
  rw [currentMatC_def, spinorRepMat_smul, spinorRepMat_bivectorMatC, spinorCurrentMat_def]

/-- Spacelike Lax matrix `𝕃^4_k(u) = u I₄ + S(V_k, X_k)` in irrep `4` (`main.tex:295`). -/
noncomputable def laxL4Mat (u : ℂ) (X V : Vec15C) : Matrix (Fin 4) (Fin 4) ℂ :=
  u • 1 + spinorBivectorMat V X

lemma laxL4Mat_def (u : ℂ) (X V : Vec15C) :
    laxL4Mat u X V = u • 1 + spinorBivectorMat V X := by
  rw [laxL4Mat]

/-- Exact match with `𝕃^4_k = u - (i/2) q_k^{MN} Σ_{MN}` (`main.tex:295`). -/
theorem laxL4Mat_eq_sigma6 (u : ℂ) (X V : Vec15C) :
    laxL4Mat u X V =
      u • 1 - (I / 2) • ∑ M : Fin 6, ∑ N : Fin 6, chargeMatC X V M N • sigma6Mat M N := by
  rw [laxL4Mat_def, ← spinorRepMat_bivectorMatC V X, ← chargeMatC_def X V, spinorRepMat_def,
    neg_smul, sub_eq_add_neg]

/-- Timelike connection `𝕍^4_k(u) = (ℒ / (2u)) j_k^{\bf 4}` in irrep `4` (`main.tex:295`). -/
noncomputable def laxV4Mat (u Lval : ℂ) (Xm X : Vec15C) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Lval / (2 * u)) • ((lorentzFormC Xm X)⁻¹ • spinorBivectorMat Xm X)

lemma laxV4Mat_def (u Lval : ℂ) (Xm X : Vec15C) :
    laxV4Mat u Lval Xm X = (Lval / (2 * u)) • ((lorentzFormC Xm X)⁻¹ • spinorBivectorMat Xm X) := by
  rw [laxV4Mat]

lemma laxV4Mat_eq_spinorCurrentMat (u Lval : ℂ) (Xm X : Vec15C) :
    laxV4Mat u Lval Xm X = (Lval / (2 * u)) • spinorCurrentMat Xm X := by
  rw [laxV4Mat_def, spinorCurrentMat_def]

/-- Exact match with `𝕍^4_k = -(i ℒ / (4u)) j_k^{MN} Σ_{MN}` (`main.tex:295`). -/
theorem laxV4Mat_eq_sigma6 (u Lval : ℂ) (Xm X : Vec15C) :
    laxV4Mat u Lval Xm X =
      -(I * Lval / (4 * u)) •
        ∑ M : Fin 6, ∑ N : Fin 6, currentMatC Xm X M N • sigma6Mat M N := by
  rw [laxV4Mat_eq_spinorCurrentMat, ← spinorRepMat_currentMatC, spinorRepMat_def, smul_smul]
  congr 1; ring

/-- Ordered spinor monodromy `Ω^4(u) = 𝕃^4_J(u) ⋯ 𝕃^4_2(u) 𝕃^4_1(u)` (`main.tex:295`). -/
noncomputable def monodromy4Mat {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (List.finRange J).foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1

lemma monodromy4Mat_def {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) :
    monodromy4Mat u X V =
      (List.finRange J).foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) 1 := by
  rw [monodromy4Mat]

/-- Spinor transfer matrix `𝕋^4(u) = tr Ω^4(u)` (`main.tex:295`). -/
noncomputable def transfer4 {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) : ℂ :=
  (monodromy4Mat u X V).trace

lemma transfer4_def {J : ℕ} (u : ℂ) (X V : Fin J → Vec15C) :
    transfer4 u X V = (monodromy4Mat u X V).trace := by
  rw [transfer4]

/-- Total spinor charge matrix `𝒬^{\bf 4} = ∑_k S(V_k, X_k)` in irrep `4`. -/
noncomputable def spinorTotalChargeMat {J : ℕ} (X V : Fin J → Vec15C) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i : Fin J, spinorBivectorMat (V i) (X i)

lemma spinorTotalChargeMat_def {J : ℕ} (X V : Fin J → Vec15C) :
    spinorTotalChargeMat X V = ∑ i : Fin J, spinorBivectorMat (V i) (X i) := by
  rw [spinorTotalChargeMat]

private lemma spinorRepMat_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 6) (Fin 6) ℂ) :
    spinorRepMat (∑ i ∈ s, F i) = ∑ i ∈ s, spinorRepMat (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, spinorRepMat_def]; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, spinorRepMat_add, ih]

theorem spinorTotalChargeMat_eq_spinorRepMat {J : ℕ} (X V : Fin J → Vec15C) :
    spinorTotalChargeMat X V = spinorRepMat (totalChargeMatC X V) := by
  rw [totalChargeMatC_def, spinorRepMat_sum, spinorTotalChargeMat_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chargeMatC_def, spinorRepMat_bivectorMatC]

/-! ### Nilpotency, determinants, and exact `4 ⊗ 4 → 6` projection (`main.tex:295`) -/

/-- On orthogonal vectors `X · V = 0`, `S(V, X) = A(V) B(X)`. -/
theorem spinorBivectorMat_eq_mul_of_orth {X V : Vec15C} (hXV : lorentzFormC X V = 0) :
    spinorBivectorMat V X = spinorA V * spinorB X :=
  spinorBivectorMat_eq_of_orth (by rw [lorentzFormC_comm, hXV])

/-- Nilpotency `S(V, X)² = 0` on the lightcone `X · X = 0`, `X · V = 0`. -/
theorem spinorBivectorMat_sq_eq_zero {X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) :
    spinorBivectorMat V X ^ 2 = 0 := by
  rw [sq, spinorBivectorMat_eq_mul_of_orth hXV]
  have hBXV : spinorB X * spinorA V = -(spinorB V * spinorA X) := by
    have h := spinorB_mul_spinorA_add X V
    rw [hXV, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hAXB : spinorA X * spinorB X = 0 := by
    rw [spinorA_mul_spinorB_self, hX2, mul_zero, zero_smul]
  calc spinorA V * spinorB X * (spinorA V * spinorB X)
      = spinorA V * (spinorB X * spinorA V) * spinorB X := by simp only [Matrix.mul_assoc]
    _ = -(spinorA V * spinorB V * (spinorA X * spinorB X)) := by
        rw [hBXV]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hAXB, Matrix.mul_zero, neg_zero]

private lemma det_smul_one_add_of_sq_eq_zero {N : Matrix (Fin 4) (Fin 4) ℂ}
    (hN : N ^ 2 = 0) (u : ℂ) : (u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + N).det = u ^ 4 := by
  have hnil : IsNilpotent (Matrix.toLin' N) :=
    ⟨2, by rw [sq, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← sq, hN, map_zero]⟩
  have hcp : N.charpoly = Polynomial.X ^ 4 := by
    rw [← Matrix.charpoly_toLin' N, hnil.charpoly_eq_X_pow_finrank]
    simp
  have heval :
      Polynomial.eval (-u) N.charpoly = ((-u) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - N).det := by
    change (Polynomial.evalRingHom (-u)) N.charmatrix.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
  have hdet1 : ((-u) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - N).det = u ^ 4 := by
    rw [← heval, hcp, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hneg : (-u) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - N =
      (-1 : ℂ) • (u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + N) := by
    ext i j; simp; ring
  rw [hneg, Matrix.det_smul, Fintype.card_fin] at hdet1
  simpa [show (-1 : ℂ) ^ 4 = 1 by norm_num] using hdet1

/-- Determinant of a single spinor Lax matrix on the lightcone: `det 𝕃^4(u) = u⁴`. -/
theorem det_laxL4Mat (u : ℂ) {X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) :
    (laxL4Mat u X V).det = u ^ 4 := by
  rw [laxL4Mat_def]
  exact det_smul_one_add_of_sq_eq_zero (spinorBivectorMat_sq_eq_zero hX2 hXV) u

private lemma det_foldl_mul {α : Type*} (f : α → Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ)
    (l : List α) (init : Matrix (Fin 4) (Fin 4) ℂ) (hf : ∀ a ∈ l, (f a).det = c) :
    (l.foldl (fun acc a ↦ f a * acc) init).det = c ^ l.length * init.det := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (f a * init) (fun b hb ↦ hf b (List.mem_cons_of_mem a hb)),
      Matrix.det_mul, hf a (List.mem_cons_self ..)]
    ring

/-- Determinant of the spinor monodromy on the lightcone: `det Ω^4(u) = u^{4J}` (`main.tex:298`). -/
theorem det_monodromy4Mat {J : ℕ} (u : ℂ) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    (monodromy4Mat u X V).det = u ^ (4 * J) := by
  rw [monodromy4Mat_def, det_foldl_mul (fun i ↦ laxL4Mat u (X i) (V i)) (u ^ 4)
    (List.finRange J) 1 (fun i _ ↦ det_laxL4Mat u (hX2 i) (hXV i)),
    List.length_finRange, Matrix.det_one, mul_one, ← pow_mul]

/-- Exact `4 ⊗ 4 → 6` projection on a single site: `Λ²(𝕃^4_k(u))` conjugated by `vec15CEquivWedge`
equals `𝕃^6_k(u)` (`main.tex:295`). -/
theorem exteriorPower_laxL4Mat_eq_laxL6OpC (u : ℂ) {X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0) :
    vec15CEquivWedge.symm.toLinearMap ∘ₗ
      exteriorPower.map 2 (laxL4Mat u X V).mulVecLin ∘ₗ
      vec15CEquivWedge.toLinearMap = laxL6OpC X V u := by
  set M := spinorBivectorMat V X
  set f : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := M.mulVecLin
  have hL : (laxL4Mat u X V).mulVecLin = u • LinearMap.id + f := by
    ext v i; simp [laxL4Mat_def, M, f]
  have hf2 : f * f = 0 := by
    have hsq : M * M = 0 := by simpa [sq] using spinorBivectorMat_sq_eq_zero hX2 hXV
    rw [show f * f = (M * M).mulVecLin by ext v i; simp [f], hsq]
    ext v i; simp
  have hexp : exteriorPower.map 2 (laxL4Mat u X V).mulVecLin =
      u ^ 2 • LinearMap.id + u • ext2Deriv f + (1 / 2 : ℂ) • (ext2Deriv f * ext2Deriv f) := by
    rw [hL, exteriorPower_map_add_smul_id, ext2Deriv_sq_of_sq_eq_zero hf2, smul_smul]; norm_num
  have hconj_id : vec15CEquivWedge.symm.toLinearMap ∘ₗ
      (LinearMap.id : ⋀[ℂ]^2 (Fin 4 → ℂ) →ₗ[ℂ] ⋀[ℂ]^2 (Fin 4 → ℂ)) ∘ₗ
      vec15CEquivWedge.toLinearMap = LinearMap.id :=
    LinearMap.ext fun W ↦ by simp
  have hconj_deriv : vec15CEquivWedge.symm.toLinearMap ∘ₗ ext2Deriv f ∘ₗ
      vec15CEquivWedge.toLinearMap = chargeOpC X V := by
    rw [chargeOpC_def]; exact ext2Deriv_spinorBivectorMat V X
  have hconj_sq : vec15CEquivWedge.symm.toLinearMap ∘ₗ (ext2Deriv f * ext2Deriv f) ∘ₗ
      vec15CEquivWedge.toLinearMap = chargeOpC X V * chargeOpC X V := by
    rw [← hconj_deriv]
    exact LinearMap.ext fun W ↦ by simp
  rw [hexp, laxL6OpC_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    hconj_id, hconj_deriv, hconj_sq]

private lemma exteriorPower_map_id_fin4 :
    exteriorPower.map 2 (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) = LinearMap.id := by
  apply exteriorPower.linearMap_ext; ext v; simp

private lemma exteriorPower_map_comp_fin4 (f g : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) :
    exteriorPower.map 2 (f ∘ₗ g) = exteriorPower.map 2 f ∘ₗ exteriorPower.map 2 g := by
  apply exteriorPower.linearMap_ext; ext v; simp [exteriorPower.map_apply_ιMulti]

private lemma conj_exteriorPower_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    vec15CEquivWedge.symm.toLinearMap ∘ₗ
      exteriorPower.map 2 (A * B).mulVecLin ∘ₗ vec15CEquivWedge.toLinearMap =
      (vec15CEquivWedge.symm.toLinearMap ∘ₗ
        exteriorPower.map 2 A.mulVecLin ∘ₗ vec15CEquivWedge.toLinearMap) *
      (vec15CEquivWedge.symm.toLinearMap ∘ₗ
        exteriorPower.map 2 B.mulVecLin ∘ₗ vec15CEquivWedge.toLinearMap) := by
  have hmul : (A * B).mulVecLin = A.mulVecLin ∘ₗ B.mulVecLin := by ext v i; simp
  rw [hmul, exteriorPower_map_comp_fin4]
  exact LinearMap.ext fun W ↦ by simp

/-- Exact `4 ⊗ 4 → 6` projection on the full monodromy: `Λ²(Ω^4(u))` conjugated by
`vec15CEquivWedge` equals `Ω^6(u)` (`main.tex:295`). -/
theorem exteriorPower_monodromy4Mat_eq_monodromy6OpC {J : ℕ} (u : ℂ) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    vec15CEquivWedge.symm.toLinearMap ∘ₗ
      exteriorPower.map 2 (monodromy4Mat u X V).mulVecLin ∘ₗ
      vec15CEquivWedge.toLinearMap = monodromy6OpC X V u := by
  rw [monodromy4Mat_def, monodromy6OpC_def]
  have hgen : ∀ (l : List (Fin J)) (init : Matrix (Fin 4) (Fin 4) ℂ),
      vec15CEquivWedge.symm.toLinearMap ∘ₗ
        exteriorPower.map 2
          (l.foldl (fun acc i ↦ laxL4Mat u (X i) (V i) * acc) init).mulVecLin ∘ₗ
        vec15CEquivWedge.toLinearMap =
        l.foldl (fun acc i ↦ laxL6OpC (X i) (V i) u * acc)
          (vec15CEquivWedge.symm.toLinearMap ∘ₗ
            exteriorPower.map 2 init.mulVecLin ∘ₗ vec15CEquivWedge.toLinearMap) := by
    intro l; induction l with
    | nil => intro init; rfl
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (laxL4Mat u (X a) (V a) * init), conj_exteriorPower_mul,
        exteriorPower_laxL4Mat_eq_laxL6OpC u (hX2 a) (hXV a)]
  rw [hgen (List.finRange J) 1]
  have hone : vec15CEquivWedge.symm.toLinearMap ∘ₗ
      exteriorPower.map 2 (1 : Matrix (Fin 4) (Fin 4) ℂ).mulVecLin ∘ₗ
      vec15CEquivWedge.toLinearMap = LinearMap.id := by
    rw [show (1 : Matrix (Fin 4) (Fin 4) ℂ).mulVecLin = LinearMap.id by ext v i; simp,
      exteriorPower_map_id_fin4]
    exact LinearMap.ext fun W ↦ by simp
  rw [hone]

/-- Trace corollary of the `4 ⊗ 4 → 6` projection: `𝕋^6(u) = tr_{⋀²(ℂ⁴)}(Λ² Ω^4(u))`. -/
theorem transfer6C_eq_trace_exteriorPower_monodromy4Mat {J : ℕ} (u : ℂ) {X V : Fin J → Vec15C}
    (hX2 : ∀ i, lorentzFormC (X i) (X i) = 0)
    (hXV : ∀ i, lorentzFormC (X i) (V i) = 0) :
    transfer6C X V u =
      LinearMap.trace ℂ (⋀[ℂ]^2 (Fin 4 → ℂ))
        (exteriorPower.map 2 (monodromy4Mat u X V).mulVecLin) := by
  rw [transfer6C_def, ← exteriorPower_monodromy4Mat_eq_monodromy6OpC u hX2 hXV]
  exact LinearMap.trace_conj' (exteriorPower.map 2 (monodromy4Mat u X V).mulVecLin)
    vec15CEquivWedge.symm

/-! ### Discrete zero-curvature condition in irrep `4` & conservation of `𝕋^4(u)` -/

/-- Half-projector identity `j_{k+1}^{\bf 4} q_k^{\bf 4} = ½ q_k^{\bf 4}` on the lightcone. -/
theorem spinorCurrentMat_mul_spinorBivectorMat {X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) :
    spinorCurrentMat X Xp * spinorBivectorMat V X = (1 / 2 : ℂ) • spinorBivectorMat V X := by
  have hAXB : spinorA X * spinorB X = 0 := by
    rw [spinorA_mul_spinorB_self, hX2, mul_zero, zero_smul]
  have hAXBV : spinorA X * spinorB V = -(spinorA V * spinorB X) := by
    have h := spinorA_mul_spinorB_add X V; rw [hXV, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hBXpV : spinorB Xp * spinorA V = lorentzFormC Xp V • 1 - spinorB V * spinorA Xp :=
    eq_sub_of_add_eq (spinorB_mul_spinorA_add Xp V)
  have hBXXp : spinorB X * spinorA Xp = lorentzFormC X Xp • 1 - spinorB Xp * spinorA X :=
    eq_sub_of_add_eq (spinorB_mul_spinorA_add X Xp)
  have h4 : spinorA X * spinorB Xp * (spinorA V * spinorB X) =
      lorentzFormC X Xp • (spinorA V * spinorB X) := by
    calc spinorA X * spinorB Xp * (spinorA V * spinorB X)
        = spinorA X * (spinorB Xp * spinorA V) * spinorB X := by simp only [Matrix.mul_assoc]
      _ = lorentzFormC Xp V • (spinorA X * spinorB X) -
            (spinorA X * spinorB V) * spinorA Xp * spinorB X := by
          rw [hBXpV]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
            Matrix.mul_assoc]
      _ = spinorA V * (spinorB X * spinorA Xp) * spinorB X := by
          rw [hAXB, smul_zero, zero_sub, hAXBV]
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = lorentzFormC X Xp • (spinorA V * spinorB X) -
            spinorA V * spinorB Xp * (spinorA X * spinorB X) := by
          rw [hBXXp]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
            Matrix.mul_assoc]
      _ = lorentzFormC X Xp • (spinorA V * spinorB X) := by rw [hAXB, Matrix.mul_zero, sub_zero]
  rw [spinorCurrentMat_def, spinorBivectorMat_eq_sub_scalar X Xp,
    spinorBivectorMat_eq_mul_of_orth hXV, smul_mul_assoc, sub_mul, h4, smul_mul_assoc, one_mul,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hXXp, one_smul,
    show (lorentzFormC X Xp)⁻¹ * ((1 / 2 : ℂ) * lorentzFormC X Xp) = 1 / 2 by field_simp]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Right half-projector identity `q_k^{\bf 4} j_k^{\bf 4} = ½ q_k^{\bf 4}` on the lightcone. -/
theorem spinorBivectorMat_mul_spinorCurrentMat {Xm X V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXmX : lorentzFormC Xm X ≠ 0) :
    spinorBivectorMat V X * spinorCurrentMat Xm X = (1 / 2 : ℂ) • spinorBivectorMat V X := by
  have hAXB : spinorA X * spinorB X = 0 := by
    rw [spinorA_mul_spinorB_self, hX2, mul_zero, zero_smul]
  have hBXXm : spinorB X * spinorA Xm = lorentzFormC Xm X • 1 - spinorB Xm * spinorA X := by
    rw [lorentzFormC_comm Xm X]; exact eq_sub_of_add_eq (spinorB_mul_spinorA_add X Xm)
  have h4 : spinorA V * spinorB X * (spinorA Xm * spinorB X) =
      lorentzFormC Xm X • (spinorA V * spinorB X) := by
    calc spinorA V * spinorB X * (spinorA Xm * spinorB X)
        = spinorA V * (spinorB X * spinorA Xm) * spinorB X := by simp only [Matrix.mul_assoc]
      _ = lorentzFormC Xm X • (spinorA V * spinorB X) -
            spinorA V * spinorB Xm * (spinorA X * spinorB X) := by
          rw [hBXXm]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
            Matrix.mul_assoc]
      _ = lorentzFormC Xm X • (spinorA V * spinorB X) := by rw [hAXB, Matrix.mul_zero, sub_zero]
  rw [spinorCurrentMat_def, spinorBivectorMat_eq_sub_scalar Xm X,
    spinorBivectorMat_eq_mul_of_orth hXV, mul_smul_comm, mul_sub, h4, mul_smul_comm, mul_one,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hXmX, one_smul,
    show (lorentzFormC Xm X)⁻¹ * ((1 / 2 : ℂ) * lorentzFormC Xm X) = 1 / 2 by field_simp]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Key algebraic cancellation `j_{k+1}^{\bf 4} q_k^{\bf 4} - q_k^{\bf 4} j_k^{\bf 4} = 0`
in irrep `4` (`main.tex:288,295`). -/
theorem spinorCurrentMat_mul_spinorBivectorMat_sub {Xm X Xp V : Vec15C}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) :
    spinorCurrentMat X Xp * spinorBivectorMat V X -
      spinorBivectorMat V X * spinorCurrentMat Xm X = 0 := by
  rw [spinorCurrentMat_mul_spinorBivectorMat hX2 hXV hXXp,
    spinorBivectorMat_mul_spinorCurrentMat hX2 hXV hXmX, sub_self]

/-- Algebraic discrete zero-curvature bracket in irrep `4` (`main.tex:288,295`). -/
theorem laxV4Mat_mul_laxL4Mat_sub {Xm X Xp V : Vec15C} {u Lval : ℂ}
    (hX2 : lorentzFormC X X = 0) (hXV : lorentzFormC X V = 0)
    (hXXp : lorentzFormC X Xp ≠ 0) (hXmX : lorentzFormC Xm X ≠ 0) (hu : u ≠ 0) :
    laxV4Mat u Lval X Xp * laxL4Mat u X V - laxL4Mat u X V * laxV4Mat u Lval Xm X =
      (Lval / 2) • (spinorCurrentMat X Xp - spinorCurrentMat Xm X) := by
  rw [laxV4Mat_eq_spinorCurrentMat, laxV4Mat_eq_spinorCurrentMat, laxL4Mat_def,
    smul_mul_assoc, mul_smul_comm, ← smul_sub]
  have hsub : spinorCurrentMat X Xp * (u • 1 + spinorBivectorMat V X) -
      (u • 1 + spinorBivectorMat V X) * spinorCurrentMat Xm X =
      u • (spinorCurrentMat X Xp - spinorCurrentMat Xm X) +
        (spinorCurrentMat X Xp * spinorBivectorMat V X -
          spinorBivectorMat V X * spinorCurrentMat Xm X) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
    abel
  rw [hsub, spinorCurrentMat_mul_spinorBivectorMat_sub hX2 hXV hXXp hXmX, add_zero, smul_smul,
    show Lval / (2 * u) * u = Lval / 2 by field_simp]

/-! ### Derivative plumbing and time-independence of `𝕋^4(u)` (`main.tex:288,295`) -/

private noncomputable def matMulCLMR :
    Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ A * B
          map_add' := mul_add A
          map_smul' := fun c B ↦ by
            ext i j; simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
      map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun B ↦ add_mul A₁ A₂ B
      map_smul' := fun c A ↦ ContinuousLinearMap.ext fun B ↦ by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum] }

private lemma hasDerivAt_mat4_mul {A B : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {A' B' : Matrix (Fin 4) (Fin 4) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  have h := matMulCLMR.hasDerivAt_of_bilinear (fun _ ↦ hA) (fun _ ↦ hB)
  exact h.congr_deriv (by change A t * B' + A' * B t = A' * B t + A t * B'; exact add_comm _ _)

private noncomputable def traceMat4CLMR : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] ℂ :=
  ((Matrix.traceLinearMap (Fin 4) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap

private lemma hasDerivAt_mat4_trace {A : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    {A' : Matrix (Fin 4) (Fin 4) ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ (A s).trace) A'.trace t :=
  traceMat4CLMR.hasFDerivAt.comp_hasDerivAt t hA

private lemma hasDerivAt_spinorA {X : ℝ → Vec15C} {X' : Vec15C} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ spinorA (X s)) (spinorA X') t :=
  (spinorA.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX

private lemma hasDerivAt_spinorB {X : ℝ → Vec15C} {X' : Vec15C} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ spinorB (X s)) (spinorB X') t :=
  (spinorB.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX

/-- Time derivative of `spinorBivectorMat (V_i s) (X_i s)` from the fishchain equation of motion
`\label{eomX}` (`main.tex:267,278`). -/
theorem hasDerivAt_spinorBivectorMat_of_eom {J : ℕ} [NeZero J]
    {X V A : Fin J → ℝ → Vec15C} {eta : Fin J → ℝ → ℂ} {Lval : ℝ → ℂ} {i : Fin J} {t : ℝ}
    (hX : HasDerivAt (X i) (V i t) t) (hV : HasDerivAt (V i) (A i t) t)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((lorentzFormC (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (lorentzFormC (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) :
    HasDerivAt (fun s ↦ spinorBivectorMat (V i s) (X i s))
      ((Lval t / 2) •
        (spinorCurrentMat (X i t) (X (i + 1) t) - spinorCurrentMat (X (i - 1) t) (X i t))) t := by
  have hd1 := hasDerivAt_mat4_mul (hasDerivAt_spinorA hV) (hasDerivAt_spinorB hX)
  have hd2 := hasDerivAt_mat4_mul (hasDerivAt_spinorA hX) (hasDerivAt_spinorB hV)
  have hreal_half : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (1 / 2 : ℝ) • M = (1 / 2 : ℂ) • M := fun M ↦ by
    ext a b; simp [Complex.real_smul]
  have hfun : (fun s ↦ spinorBivectorMat (V i s) (X i s)) =
      fun s ↦ ((1 / 2 : ℝ) • (spinorA (V i s) * spinorB (X i s) -
        spinorA (X i s) * spinorB (V i s))) := by
    funext s; rw [spinorBivectorMat_def, hreal_half]
  rw [hfun]
  refine ((hd1.sub hd2).const_smul (1 / 2 : ℝ)).congr_deriv ?_
  have hcomb : (1 / 2 : ℝ) •
      ((spinorA (A i t) * spinorB (X i t) + spinorA (V i t) * spinorB (V i t)) -
        (spinorA (V i t) * spinorB (V i t) + spinorA (X i t) * spinorB (A i t))) =
      spinorBivectorMat (A i t) (X i t) := by
    rw [spinorBivectorMat_def, hreal_half]
    congr 1; abel
  rw [hcomb, heom, sub_eq_add_neg, spinorBivectorMat_add_left,
    spinorBivectorMat_smul_left, spinorBivectorMat_self, smul_zero, zero_add, ← neg_smul,
    spinorBivectorMat_smul_left, spinorBivectorMat_add_left, spinorBivectorMat_smul_left,
    spinorBivectorMat_smul_left, spinorBivectorMat_skew (X (i + 1) t) (X i t),
    lorentzFormC_comm (X (i + 1) t) (X i t), lorentzFormC_comm (X i t) (X (i - 1) t),
    smul_neg, ← spinorCurrentMat_def, ← spinorCurrentMat_def]
  simp only [neg_smul, smul_add, smul_neg, smul_sub, neg_neg]
  abel

/-- Discrete zero-curvature condition `\dot{\mathbb{L}}^{\bf 4}_i = \mathbb{V}^{\bf 4}_{i+1}
\mathbb{L}^{\bf 4}_i - \mathbb{L}^{\bf 4}_i \mathbb{V}^{\bf 4}_i` from charge conservation
`\label{qcons}` (`main.tex:288,295`). -/
theorem hasDerivAt_laxL4Mat {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15C} {Lval u : ℂ}
    {i : Fin J} {t : ℝ}
    (hQ : HasDerivAt (fun s ↦ spinorBivectorMat (V i s) (X i s))
      ((Lval / 2) •
        (spinorCurrentMat (X i t) (X (i + 1) t) - spinorCurrentMat (X (i - 1) t) (X i t))) t)
    (hX2 : lorentzFormC (X i t) (X i t) = 0)
    (hXV : lorentzFormC (X i t) (V i t) = 0)
    (hXXp : lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : lorentzFormC (X (i - 1) t) (X i t) ≠ 0)
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ laxL4Mat u (X i s) (V i s))
      (laxV4Mat u Lval (X i t) (X (i + 1) t) * laxL4Mat u (X i t) (V i t) -
        laxL4Mat u (X i t) (V i t) * laxV4Mat u Lval (X (i - 1) t) (X i t)) t := by
  have hfun : (fun s ↦ laxL4Mat u (X i s) (V i s)) =
      fun s ↦ u • (1 : Matrix (Fin 4) (Fin 4) ℂ) + spinorBivectorMat (V i s) (X i s) :=
    funext fun s ↦ laxL4Mat_def u (X i s) (V i s)
  rw [hfun, laxV4Mat_mul_laxL4Mat_sub hX2 hXV hXXp hXmX hu]
  exact hQ.const_add (u • (1 : Matrix (Fin 4) (Fin 4) ℂ))

/-- Discrete zero-curvature condition in irrep `4` directly from `\label{eomX}`. -/
theorem hasDerivAt_laxL4Mat_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15C}
    {eta : Fin J → ℝ → ℂ} {Lval : ℝ → ℂ} {u : ℂ} {i : Fin J} {t : ℝ}
    (hX : HasDerivAt (X i) (V i t) t) (hV : HasDerivAt (V i) (A i t) t)
    (heom : A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((lorentzFormC (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (lorentzFormC (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hX2 : lorentzFormC (X i t) (X i t) = 0)
    (hXV : lorentzFormC (X i t) (V i t) = 0)
    (hXXp : lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hXmX : lorentzFormC (X (i - 1) t) (X i t) ≠ 0)
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ laxL4Mat u (X i s) (V i s))
      (laxV4Mat u (Lval t) (X i t) (X (i + 1) t) * laxL4Mat u (X i t) (V i t) -
        laxL4Mat u (X i t) (V i t) * laxV4Mat u (Lval t) (X (i - 1) t) (X i t)) t :=
  hasDerivAt_laxL4Mat (hasDerivAt_spinorBivectorMat_of_eom hX hV heom) hX2 hXV hXXp hXmX hu

private lemma finRange_take_succ {J k : ℕ} (hk : k < J) :
    (List.finRange J).take (k + 1) = (List.finRange J).take k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange J).length := by simpa using hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.getElem_finRange]
  rfl

private lemma fin_mk_add_one {J k : ℕ} [NeZero J] (hk : k < J) :
    (⟨k, hk⟩ : Fin J) + 1 = if h : k + 1 < J then ⟨k + 1, h⟩ else 0 := by
  split_ifs with h
  · ext; simp [Fin.val_add, Nat.mod_eq_of_lt h]
  · have hEq : k + 1 = J := by omega
    ext; simp [Fin.val_add, hEq]

/-- Monodromy commutator identity `\dot{\Omega}^{\bf 4} = [\mathbb{V}^{\bf 4}_0, \Omega^{\bf 4}]`
(`main.tex:288-290,295`). -/
theorem hasDerivAt_monodromy4Mat {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15C} {Lval u : ℂ}
    {t : ℝ}
    (hL : ∀ i : Fin J,
      HasDerivAt (fun s ↦ laxL4Mat u (X i s) (V i s))
        (laxV4Mat u Lval (X i t) (X (i + 1) t) * laxL4Mat u (X i t) (V i t) -
          laxL4Mat u (X i t) (V i t) * laxV4Mat u Lval (X (i - 1) t) (X i t)) t) :
    HasDerivAt (fun s ↦ monodromy4Mat u (fun i ↦ X i s) (fun i ↦ V i s))
      (laxV4Mat u Lval (X (-1) t) (X 0 t) * monodromy4Mat u (fun i ↦ X i t) (fun i ↦ V i t) -
        monodromy4Mat u (fun i ↦ X i t) (fun i ↦ V i t) *
          laxV4Mat u Lval (X (-1) t) (X 0 t)) t := by
  let V0 := laxV4Mat u Lval (X (-1) t) (X 0 t)
  let Vmat : Fin J → Matrix (Fin 4) (Fin 4) ℂ :=
    fun i ↦ laxV4Mat u Lval (X (i - 1) t) (X i t)
  have hV0 : Vmat 0 = V0 := by simp [Vmat, V0]
  have hVsucc : ∀ i : Fin J, Vmat (i + 1) = laxV4Mat u Lval (X i t) (X (i + 1) t) := fun i ↦ by
    simp [Vmat]
  let P : ℕ → ℝ → Matrix (Fin 4) (Fin 4) ℂ := fun k s ↦
    ((List.finRange J).take k).foldl (fun acc i ↦ laxL4Mat u (X i s) (V i s) * acc) 1
  have hind : ∀ k (hk : k ≤ J),
      HasDerivAt (P k)
        (Vmat (if h : k < J then ⟨k, h⟩ else 0) * P k t - P k t * V0) t := by
    intro k; induction k with
    | zero =>
      intro _
      have h0pos : 0 < J := Nat.pos_of_ne_zero (NeZero.ne J)
      have hidx : (if h : 0 < J then (⟨0, h⟩ : Fin J) else 0) = 0 := by simp [h0pos]
      rw [hidx, hV0]
      have hP0 : P 0 = fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℂ) := funext fun _ ↦ by simp [P]
      rw [hP0, mul_one, one_mul, sub_self]
      exact hasDerivAt_const t (1 : Matrix (Fin 4) (Fin 4) ℂ)
    | succ k ih =>
      intro hkJ
      have hk : k < J := Nat.lt_of_succ_le hkJ
      let idx : Fin J := ⟨k, hk⟩
      have hPk1 : P (k + 1) = fun s ↦ laxL4Mat u (X idx s) (V idx s) * P k s := funext fun s ↦ by
        simp only [P, finRange_take_succ hk, List.foldl_append, List.foldl_cons, List.foldl_nil,
          idx]
      have hih := ih (Nat.le_of_lt hk)
      simp only [hk, dite_true] at hih
      have hd := hasDerivAt_mat4_mul (hL idx) hih
      rw [← hPk1] at hd
      refine hd.congr_deriv ?_
      rw [(fin_mk_add_one hk).symm, hVsucc idx, hPk1]
      simp only [Vmat, sub_mul, mul_sub, Matrix.mul_assoc]; abel
  have hJ := hind J le_rfl
  simp only [lt_irrefl, dite_false, hV0] at hJ
  have hPJ : P J = fun s ↦ monodromy4Mat u (fun i ↦ X i s) (fun i ↦ V i s) := funext fun s ↦ by
    simp only [P, monodromy4Mat_def]; rw [List.take_of_length_le (by simp)]
  rwa [hPJ] at hJ

/-- Conservation of the spinor transfer matrix: `d/dt 𝕋^4(u) = 0` (`main.tex:290,295`). -/
theorem hasDerivAt_transfer4_zero {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15C} {Lval u : ℂ}
    {t : ℝ}
    (hL : ∀ i : Fin J,
      HasDerivAt (fun s ↦ laxL4Mat u (X i s) (V i s))
        (laxV4Mat u Lval (X i t) (X (i + 1) t) * laxL4Mat u (X i t) (V i t) -
          laxL4Mat u (X i t) (V i t) * laxV4Mat u Lval (X (i - 1) t) (X i t)) t) :
    HasDerivAt (fun s ↦ transfer4 u (fun i ↦ X i s) (fun i ↦ V i s)) 0 t := by
  have hd := hasDerivAt_mat4_trace (hasDerivAt_monodromy4Mat hL)
  refine hd.congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Conservation of `𝕋^4(u)` directly from the fishchain equation of motion `\label{eomX}`. -/
theorem hasDerivAt_transfer4_zero_of_eom {J : ℕ} [NeZero J] {X V A : Fin J → ℝ → Vec15C}
    {eta : Fin J → ℝ → ℂ} {Lval : ℝ → ℂ} {u : ℂ} {t : ℝ}
    (hX : ∀ i, HasDerivAt (X i) (V i t) t) (hV : ∀ i, HasDerivAt (V i) (A i t) t)
    (heom : ∀ i, A i t = (2 * eta i t) • X i t - (Lval t / 2) •
      ((lorentzFormC (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
        (lorentzFormC (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t))
    (hX2 : ∀ i, lorentzFormC (X i t) (X i t) = 0)
    (hXV : ∀ i, lorentzFormC (X i t) (V i t) = 0)
    (hXXp : ∀ i, lorentzFormC (X i t) (X (i + 1) t) ≠ 0)
    (hu : u ≠ 0) :
    HasDerivAt (fun s ↦ transfer4 u (fun i ↦ X i s) (fun i ↦ V i s)) 0 t :=
  hasDerivAt_transfer4_zero fun i ↦
    hasDerivAt_laxL4Mat_of_eom (hX i) (hV i) (heom i) (hX2 i) (hXV i) (hXXp i)
      (by simpa [sub_add_cancel] using hXXp (i - 1)) hu

private lemma const_of_hasDerivAt_zero_on_convex {f : ℝ → ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    f t₁ = f t₂ := by
  have hle := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun _ ↦ 0) (C := 0)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Constancy of `𝕋^4(u)` along any convex time interval on solutions of the zero-curvature
equations (`main.tex:290,295`). -/
theorem transfer4_const_on_convex {J : ℕ} [NeZero J] {X V : Fin J → ℝ → Vec15C}
    {Lval : ℝ → ℂ} {u : ℂ} {s : Set ℝ} (hs : Convex ℝ s)
    (hL : ∀ t ∈ s, ∀ i : Fin J,
      HasDerivAt (fun τ ↦ laxL4Mat u (X i τ) (V i τ))
        (laxV4Mat u (Lval t) (X i t) (X (i + 1) t) * laxL4Mat u (X i t) (V i t) -
          laxL4Mat u (X i t) (V i t) * laxV4Mat u (Lval t) (X (i - 1) t) (X i t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    transfer4 u (fun i ↦ X i t₁) (fun i ↦ V i t₁) =
      transfer4 u (fun i ↦ X i t₂) (fun i ↦ V i t₂) :=
  const_of_hasDerivAt_zero_on_convex hs (fun t ht ↦ hasDerivAt_transfer4_zero (hL t ht)) ht₁ ht₂

end Papers.arxiv_1903_10508
