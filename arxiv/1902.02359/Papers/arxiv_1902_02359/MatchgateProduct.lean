module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Joel J. Wallman, Joseph
   Emerson, "Clifford recompilation for faster classical simulation of quantum circuits",
   arXiv:1902.02359, https://arxiv.org/abs/1902.02359, DOI:
   https://doi.org/10.22331/q-2019-08-05-170. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_02359.Extent

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Matchgate SWAP and Product-Gate CPHASE Extent Optimality (`arXiv:1902.02359`)

This module formalizes the Section 4 generalizations beyond stabilizer/Clifford simulation
(`main.tex:575-603`):
* **Matchgates & SWAP** (Eq. (31), `main.tex:581-588`):
  exact 2-term matchgate decomposition of `SWAP` and analytical dual-witness proof that
  $\Omega_{\mathrm{matchgate}}(\mathrm{SWAP}) = \sqrt{2}$.
* **Product gates & CPHASE** (`main.tex:591-603`):
  formal counterexample for the literal `e^{i\pi 4}` typo at `main.tex:593`, exact 2-term
  product-gate decomposition of `CPHASE` with $e^{i\pi/4}$, analytical proof that
  $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}) = \sqrt{2}$, and the $k$-fold exact optimality
  $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}^{\otimes k}) = (\sqrt{2})^k = 2^{k/2}$ for all $k$,
  answering the question posed at `main.tex:598-603`.

## Main definitions

* `IsMatchgate`, `MatchgateDecomp`, `matchgateExtent`, `swapGate`, `matchgateG`.
* `IsProductUnitary`, `ProductDecomp`, `productExtent`, `cphaseGate`, `cphaseKron`.

## Main results

* `swap_matchgate_decomp` & `matchgateExtent_swap_eq_sqrt_two` — Eq. (31) (`main.tex:583-588`).
* `cphase_literal_typo_counterexample` — counterexample to literal `e^{i\pi 4}` at `main.tex:593`.
* `cphase_product_decomp` & `productExtent_cphase_eq_sqrt_two` (`main.tex:593-595`).
* `productExtent_cphaseKron_eq` — $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}^{\otimes k}) =
  (\sqrt{2})^k$ for all $k \in \mathbb{N}$ (`main.tex:598-603`).
-/

public section

noncomputable section

open Complex Finset Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. Nearest-Neighbor Matchgates and Optimal SWAP Decomposition (`main.tex:578-589`) -/

private def b00 : Fin 2 → ZMod 2 := ![0, 0]
private def b01 : Fin 2 → ZMod 2 := ![0, 1]
private def b10 : Fin 2 → ZMod 2 := ![1, 0]
private def b11 : Fin 2 → ZMod 2 := ![1, 1]

private lemma univ_fin2_zmod2 :
    (Finset.univ : Finset (Fin 2 → ZMod 2)) = {b00, b01, b10, b11} := by
  ext f
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h0 : f 0 = 0 ∨ f 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f 0)
  have h1 : f 1 = 0 ∨ f 1 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (f 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext i; fin_cases i <;> simp [b00, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [b01, h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [b10, h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [b11, h0, h1]

private lemma sum_fin2_zmod2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ZMod 2) → M) :
    ∑ u : Fin 2 → ZMod 2, f u = f b00 + f b01 + f b10 + f b11 := by
  have h01 : b00 ≠ b01 := fun h ↦ by have := congrFun h 1; simp [b00, b01] at this
  have h02 : b00 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b00, b10] at this
  have h03 : b00 ≠ b11 := fun h ↦ by have := congrFun h 0; simp [b00, b11] at this
  have h12 : b01 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b01, b10] at this
  have h13 : b01 ≠ b11 := fun h ↦ by have := congrFun h 0; simp [b01, b11] at this
  have h23 : b10 ≠ b11 := fun h ↦ by have := congrFun h 1; simp [b10, b11] at this
  rw [univ_fin2_zmod2, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  abel

/-- A 2-qubit unitary $U \in U(4)$ is a nearest-neighbor matchgate $G(A, B)$ if it preserves
computational-basis parity (block-diagonal on $\{\ket{00}, \ket{11}\}$ and $\{\ket{01}, \ket{10}\}$)
and its even- and odd-parity $2 \times 2$ blocks have equal determinants $\det A = \det B$
(`main.tex:578-586`). -/
def IsMatchgate (U : QubitUnitary 2) : Prop :=
  (∀ u v : Fin 2 → ZMod 2, u 0 + u 1 ≠ v 0 + v 1 → (U : QubitMatrix 2) u v = 0) ∧
  ((U : QubitMatrix 2) b00 b00 * (U : QubitMatrix 2) b11 b11 -
    (U : QubitMatrix 2) b00 b11 * (U : QubitMatrix 2) b11 b00 =
   (U : QubitMatrix 2) b01 b01 * (U : QubitMatrix 2) b10 b10 -
    (U : QubitMatrix 2) b01 b10 * (U : QubitMatrix 2) b10 b01)

/-- The 2-qubit SWAP gate $\mathrm{SWAP}\ket{a, b} = \ket{b, a}$. -/
def swapGate : QubitUnitary 2 :=
  ⟨Matrix.of fun u v ↦ if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      sum_fin2_zmod2]
    have hu : u = b00 ∨ u = b01 ∨ u = b10 ∨ u = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ u
    have hv : v = b00 ∨ v = b01 ∨ v = b10 ∨ v = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ v
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [b00, b01, b10, b11, Matrix.cons_val_zero, Matrix.cons_val_one,
        funext_iff, Fin.forall_fin_two]⟩

theorem swapGate_apply (u v : Fin 2 → ZMod 2) :
    (swapGate : QubitMatrix 2) u v = if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0 := by
  rfl

/-- Construct the matchgate matrix $G(A, B)$ acting as $A$ on $\{\ket{00}, \ket{11}\}$ and $B$ on
$\{\ket{01}, \ket{10}\}$ (`main.tex:583-586`). -/
def matchgateMatrix (A B : Matrix (Fin 2) (Fin 2) ℂ) : QubitMatrix 2 :=
  Matrix.of fun u v ↦
    if u 0 + u 1 = 0 then
      if v 0 + v 1 = 0 then A (if u 0 = 0 then 0 else 1) (if v 0 = 0 then 0 else 1) else 0
    else
      if v 0 + v 1 = 0 then 0 else B (if u 0 = 0 then 0 else 1) (if v 0 = 0 then 0 else 1)

/-- The $\pm i\mathrm{SWAP}$ matchgates $G(I, \pm iX)$ (`main.tex:583-586`). -/
def iSwapMatchgate (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) : QubitUnitary 2 :=
  ⟨matchgateMatrix 1 (s • !![0, 1; 1, 0]), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hss : s * (starRingEnd ℂ) s = 1 := by
      rcases hs with rfl | rfl <;> simp
    ext u v
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, matchgateMatrix, Matrix.of_apply,
      Matrix.one_apply, sum_fin2_zmod2]
    have hu : u = b00 ∨ u = b01 ∨ u = b10 ∨ u = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ u
    have hv : v = b00 ∨ v = b01 ∨ v = b10 ∨ v = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ v
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [b00, b01, b10, b11, funext_iff, Fin.forall_fin_two, hss,
        (by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0)]⟩

theorem iSwapMatchgate_isMatchgate (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) :
    IsMatchgate (iSwapMatchgate s hs) := by
  have hs2 : s * s = -1 := by rcases hs with rfl | rfl <;> simp
  constructor
  · intro u v hne
    have hu : u = b00 ∨ u = b01 ∨ u = b10 ∨ u = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ u
    have hv : v = b00 ∨ v = b01 ∨ v = b10 ∨ v = b11 := by
      simpa [univ_fin2_zmod2] using Finset.mem_univ v
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      simp [iSwapMatchgate, matchgateMatrix, b00, b01, b10, b11,
        (by decide : (1 : ZMod 2) + 1 = 0)] at hne ⊢
  · simp [iSwapMatchgate, matchgateMatrix, b00, b01, b10, b11,
      (by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0), hs2]

/-- A finite matchgate decomposition $A = \sum_j a_j G_j$ of a 2-qubit operator. -/
@[ext]
structure MatchgateDecomp (A : QubitMatrix 2) where
  /-- Number of matchgate terms. -/
  terms : ℕ
  /-- Expansion coefficients $a_j$. -/
  coeff : Fin terms → ℂ
  /-- Matchgate unitaries $G_j$. -/
  gate : Fin terms → QubitUnitary 2
  /-- Matchgate membership proof. -/
  isMatch : ∀ j, IsMatchgate (gate j)
  /-- Representation identity $A = \sum_j a_j G_j$. -/
  eq_sum : A = ∑ j : Fin terms, coeff j • (gate j : QubitMatrix 2)

/-- $\ell^1$-norm $\sum_j |a_j|$ of a matchgate decomposition. -/
def MatchgateDecomp.l1Norm {A : QubitMatrix 2} (d : MatchgateDecomp A) : ℝ :=
  ∑ j : Fin d.terms, ‖d.coeff j‖

/-- Minimum 1-norm $\Omega_{\mathrm{matchgate}}(A)$ over all matchgate decompositions of $A$. -/
def matchgateExtent (A : QubitMatrix 2) : ℝ :=
  sInf {r : ℝ | ∃ d : MatchgateDecomp A, d.l1Norm = r}

/-- Eq. (31) (`main.tex:583-585`):
$\mathrm{SWAP} = \frac{e^{i\pi/4}}{\sqrt{2}} G(I, -iX) + \frac{e^{-i\pi/4}}{\sqrt{2}} G(I, iX)$
with $\ell^1$-norm $\sqrt{2}$. -/
theorem swap_matchgate_decomp :
    (swapGate : QubitMatrix 2) =
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ)) •
        (iSwapMatchgate (-Complex.I) (Or.inr rfl) : QubitMatrix 2) +
      (Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) / (Real.sqrt 2 : ℂ)) •
        (iSwapMatchgate Complex.I (Or.inl rfl) : QubitMatrix 2) := by
  have hexpP : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      ((Real.sqrt 2 : ℂ) / 2) + Complex.I * ((Real.sqrt 2 : ℂ) / 2) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hexpM : Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) =
      ((Real.sqrt 2 : ℂ) / 2) - Complex.I * ((Real.sqrt 2 : ℂ) / 2) := by
    have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have h1 : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ) =
      (1 + Complex.I) / 2 := by rw [hexpP]; field_simp [hne]
  have h2 : Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) / (Real.sqrt 2 : ℂ) =
      (1 - Complex.I) / 2 := by rw [hexpM]; field_simp [hne]
  ext u v
  have hu : u = b00 ∨ u = b01 ∨ u = b10 ∨ u = b11 := by
    simpa [univ_fin2_zmod2] using Finset.mem_univ u
  have hv : v = b00 ∨ v = b01 ∨ v = b10 ∨ v = b11 := by
    simpa [univ_fin2_zmod2] using Finset.mem_univ v
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    simp only [swapGate_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      iSwapMatchgate, matchgateMatrix, Matrix.of_apply, b00, b01, b10, b11,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      (by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
      (by decide : (0 : ZMod 2) ≠ 1), zero_add, add_zero, ↓reduceIte, Matrix.one_apply,
      h1, h2] <;>
    (apply Complex.ext <;> norm_num)

/-- Exact dual trace bound for matchgates:
$|\mathrm{Tr}(\mathrm{SWAP}^\dagger U)| \le 2\sqrt{2}$ for every matchgate $U$. -/
theorem norm_trace_swap_conjTranspose_mul_matchgate_le {U : QubitUnitary 2}
    (hU : IsMatchgate U) :
    ‖((swapGate : QubitMatrix 2)ᴴ * (U : QubitMatrix 2)).trace‖ ≤ 2 * Real.sqrt 2 := by
  set a00 := (U : QubitMatrix 2) b00 b00
  set a01 := (U : QubitMatrix 2) b00 b11
  set a10 := (U : QubitMatrix 2) b11 b00
  set a11 := (U : QubitMatrix 2) b11 b11
  set c00 := (U : QubitMatrix 2) b01 b01
  set c01 := (U : QubitMatrix 2) b01 b10
  set c10 := (U : QubitMatrix 2) b10 b01
  set c11 := (U : QubitMatrix 2) b10 b10
  have htr : ((swapGate : QubitMatrix 2)ᴴ * (U : QubitMatrix 2)).trace =
      (a00 + a11) + (c01 + c10) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      swapGate_apply, sum_fin2_zmod2]
    simp only [b00, b01, b10, b11, Matrix.cons_val_zero, Matrix.cons_val_one,
      (by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1), and_self, and_false,
      false_and, ↓reduceIte, star_one, star_zero, one_mul, zero_mul, add_zero, zero_add]
    change (U : QubitMatrix 2) b00 b00 + (U : QubitMatrix 2) b10 b01 +
      (U : QubitMatrix 2) b01 b10 + (U : QubitMatrix 2) b11 b11 = _
    ring
  -- Unitarity on the even and odd 2x2 blocks:
  have hpar0 : ∀ u v : Fin 2 → ZMod 2, u 0 + u 1 ≠ v 0 + v 1 → (U : QubitMatrix 2) u v = 0 := hU.1
  have h00_01 : (U : QubitMatrix 2) b00 b01 = 0 := hpar0 b00 b01 (by decide)
  have h00_10 : (U : QubitMatrix 2) b00 b10 = 0 := hpar0 b00 b10 (by decide)
  have h11_01 : (U : QubitMatrix 2) b11 b01 = 0 := hpar0 b11 b01 (by decide)
  have h11_10 : (U : QubitMatrix 2) b11 b10 = 0 := hpar0 b11 b10 (by decide)
  have h01_00 : (U : QubitMatrix 2) b01 b00 = 0 := hpar0 b01 b00 (by decide)
  have h01_11 : (U : QubitMatrix 2) b01 b11 = 0 := hpar0 b01 b11 (by decide)
  have h10_00 : (U : QubitMatrix 2) b10 b00 = 0 := hpar0 b10 b00 (by decide)
  have h10_11 : (U : QubitMatrix 2) b10 b11 = 0 := hpar0 b10 b11 (by decide)
  -- Extract the 2x2 unitarity equations for $A$ and $B$:
  have hUUh := unitary_mul_conjTranspose U
  have hUhU := unitary_conjTranspose_mul U
  have hA_r0 : a00 * star a00 + a01 * star a01 = 1 := by
    have h := congrFun (congrFun hUUh b00) b00
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h00_01, h00_10] using h
  have hA_r1 : a10 * star a10 + a11 * star a11 = 1 := by
    have h := congrFun (congrFun hUUh b11) b11
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h11_01, h11_10] using h
  have hA_r01 : a00 * star a10 + a01 * star a11 = 0 := by
    have h := congrFun (congrFun hUUh b00) b11
    have hne : b00 ≠ b11 := fun h ↦ by have := congrFun h 0; simp [b00, b11] at this
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h00_01, h00_10,
      hne] using h
  have hB_r0 : c00 * star c00 + c01 * star c01 = 1 := by
    have h := congrFun (congrFun hUUh b01) b01
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h01_00, h01_11] using h
  have hB_r1 : c10 * star c10 + c11 * star c11 = 1 := by
    have h := congrFun (congrFun hUUh b10) b10
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h10_00, h10_11] using h
  have hB_r01 : c00 * star c10 + c01 * star c11 = 0 := by
    have h := congrFun (congrFun hUUh b01) b10
    have hne : b01 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b01, b10] at this
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h01_00, h01_11,
      hne] using h
  set d := a00 * a11 - a01 * a10
  have hd_eq : d = c00 * c11 - c01 * c10 := hU.2
  -- Key 2x2 unitary identities: `d * star a00 = a11`, `d * star a11 = a00`,
  -- `d * star c01 = -c10`, `d * star c10 = -c01`!
  have hda00 : d * star a00 = a11 := by
    calc d * star a00 =
      a11 * (a00 * star a00 + a01 * star a01) - a01 * (a10 * star a00 + a11 * star a01) := by
            simp only [d]; ring
      _ = a11 := by
            have hconj := congrArg star hA_r01
            simp only [star_add, star_mul, star_star, star_zero] at hconj
            rw [hA_r0, mul_one]
            have h0 : a10 * star a00 + a11 * star a01 = 0 := by linear_combination hconj
            rw [h0, mul_zero, sub_zero]
  have hda11 : d * star a11 = a00 := by
    calc d * star a11 =
      a00 * (a10 * star a10 + a11 * star a11) - a10 * (a00 * star a10 + a01 * star a11) := by
            simp only [d]; ring
      _ = a00 := by rw [hA_r1, hA_r01]; ring
  have hdc01 : d * star c01 = -c10 := by
    rw [hd_eq]
    calc (c00 * c11 - c01 * c10) * star c01
        = c11 * (c00 * star c01 + c10 * star c11) - c10 * (c01 * star c01 + c11 * star c11) := by
          ring
      _ = -c10 := by
            have hB_c01 : star c00 * c01 + star c10 * c11 = 0 := by
              have h := congrFun (congrFun hUhU b01) b10
              have hne : b01 ≠ b10 := fun h ↦ by have := congrFun h 0; simp [b01, b10] at this
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h00_01, h11_01,
                hne] using h
            have hB_c1 : star c01 * c01 + star c11 * c11 = 1 := by
              have h := congrFun (congrFun hUhU b10) b10
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_fin2_zmod2, h00_10,
                h11_10] using h
            have h1 : c00 * star c01 + c10 * star c11 = 0 := by
              have hc := congrArg star hB_c01
              simp only [star_add, star_mul, star_star, star_zero] at hc
              linear_combination hc
            have h2 : c01 * star c01 + c11 * star c11 = 1 := by linear_combination hB_c1
            rw [h1, h2]; ring
  have hdc10 : d * star c10 = -c01 := by
    rw [hd_eq]
    calc (c00 * c11 - c01 * c10) * star c10
        = c11 * (c00 * star c10 + c01 * star c11) - c01 * (c10 * star c10 + c11 * star c11) := by
          ring
      _ = -c01 := by rw [hB_r01, hB_r1]; ring
  -- Orthogonality of `z = a00 + a11` and `w = c01 + c10`: `z * star w + star z * w = 0`!
  set z := a00 + a11
  set w := c01 + c10
  have hd_norm : ‖d‖ = 1 := by
    have hd_sq : d * star d = 1 := by
      calc
        d * star d = (a00 * star a00 + a01 * star a01) * (a10 * star a10 + a11 * star a11) -
            (a00 * star a10 + a01 * star a11) * (a10 * star a00 + a11 * star a01) := by
              simp only [d, star_sub, star_mul]; ring
        _ = 1 := by rw [hA_r0, hA_r1, hA_r01]; ring
    have hre := congrArg Complex.re hd_sq
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg d]
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd_norm]; norm_num)
  have hdz : d * star z = z := by
    simp only [z, star_add, mul_add, hda00, hda11, add_comm]
  have hdw : d * star w = -w := by
    simp only [w, star_add, mul_add, hdc01, hdc10]; ring
  have horth : z * star w + star z * w = 0 := by
    have h1 : d * (z * star w + star z * w) = 0 := by
      calc d * (z * star w + star z * w) = z * (d * star w) + (d * star z) * w := by ring
        _ = z * (-w) + z * w := by rw [hdw, hdz]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h1).resolve_left hd_ne
  -- Therefore `‖z + w‖² = ‖z‖² + ‖w‖² ≤ 4 + 4 = 8`!
  have hnorm_sq : ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
    have hC : ((‖z + w‖ ^ 2 : ℝ) : ℂ) = ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
      simp only [← Complex.star_def, star_add]
      linear_combination horth
    exact Complex.ofReal_injective hC
  have hle1 : ∀ x y : ℂ, x * star x + y * star y = 1 → ‖x‖ ≤ 1 := fun x y hxy ↦ by
    have hre := congrArg Complex.re hxy
    simp only [Complex.add_re, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hre
    nlinarith [sq_nonneg ‖y‖, norm_nonneg x]
  have ha00_le : ‖a00‖ ≤ 1 := hle1 a00 a01 hA_r0
  have ha11_le : ‖a11‖ ≤ 1 := hle1 a11 a10 (by linear_combination hA_r1)
  have hc01_le : ‖c01‖ ≤ 1 := hle1 c01 c00 (by linear_combination hB_r0)
  have hc10_le : ‖c10‖ ≤ 1 := hle1 c10 c11 hB_r1
  have hz_le : ‖z‖ ≤ 2 := (norm_add_le a00 a11).trans (by linarith)
  have hw_le : ‖w‖ ≤ 2 := (norm_add_le c01 c10).trans (by linarith)
  rw [htr]
  have hsq_le : ‖z + w‖ ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hnorm_sq, hz_le, hw_le, norm_nonneg z, norm_nonneg w]
  nlinarith [norm_nonneg (z + w), Real.sqrt_nonneg 2]

/-- Exact matchgate optimality for SWAP (`main.tex:581-588`):
$\Omega_{\mathrm{matchgate}}(\mathrm{SWAP}) = \sqrt{2}$. -/
theorem matchgateExtent_swap_eq_sqrt_two :
    matchgateExtent (swapGate : QubitMatrix 2) = Real.sqrt 2 := by
  let d : MatchgateDecomp (swapGate : QubitMatrix 2) :=
    ⟨2,
      ![Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ),
        Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) / (Real.sqrt 2 : ℂ)],
      ![iSwapMatchgate (-Complex.I) (Or.inr rfl), iSwapMatchgate Complex.I (Or.inl rfl)],
      fun j ↦ by
        fin_cases j
        · exact iSwapMatchgate_isMatchgate _ (Or.inr rfl)
        · exact iSwapMatchgate_isMatchgate _ (Or.inl rfl),
      by rw [Fin.sum_univ_two]; exact swap_matchgate_decomp⟩
  have hdl1 : d.l1Norm = Real.sqrt 2 := by
    simp only [MatchgateDecomp.l1Norm, d, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_div]
    have h1 : ‖Complex.exp (Complex.I * (Real.pi / 4 : ℝ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ)))‖ = 1 := by
      have : -(Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, h2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  refine le_antisymm ?_ ?_
  · rw [← hdl1]
    exact csInf_le ⟨0, by rintro r ⟨d', rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
      ⟨d, rfl⟩
  · refine le_csInf ⟨d.l1Norm, d, rfl⟩ ?_
    rintro r ⟨d', rfl⟩
    have htr4 : ‖((swapGate : QubitMatrix 2)ᴴ * (swapGate : QubitMatrix 2)).trace‖ = 4 := by
      rw [unitary_conjTranspose_mul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      norm_num
    have hle : 4 ≤ d'.l1Norm * (2 * Real.sqrt 2) := by
      have hmul : (swapGate : QubitMatrix 2)ᴴ * (swapGate : QubitMatrix 2) =
          (swapGate : QubitMatrix 2)ᴴ *
            ∑ j : Fin d'.terms, d'.coeff j • (d'.gate j : QubitMatrix 2) :=
        congrArg ((swapGate : QubitMatrix 2)ᴴ * ·) d'.eq_sum
      rw [← htr4, hmul, Matrix.mul_sum, Matrix.trace_sum]
      calc
        ‖∑ j : Fin d'.terms,
            ((swapGate : QubitMatrix 2)ᴴ * (d'.coeff j • (d'.gate j : QubitMatrix 2))).trace‖
            ≤ ∑ j : Fin d'.terms, ‖d'.coeff j‖ *
                ‖((swapGate : QubitMatrix 2)ᴴ * (d'.gate j : QubitMatrix 2)).trace‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        _ ≤ ∑ j : Fin d'.terms, ‖d'.coeff j‖ * (2 * Real.sqrt 2) :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left
                  (norm_trace_swap_conjTranspose_mul_matchgate_le (d'.isMatch j)) (norm_nonneg _)
        _ = d'.l1Norm * (2 * Real.sqrt 2) := by rw [← Finset.sum_mul]; rfl
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-! ### 2. Product-Gate Decompositions of $\mathrm{CPHASE}^{\otimes k}$ (`main.tex:591-603`) -/

/-- An $n$-qubit unitary is a local product unitary if it factors as a tensor product of $n$
single-qubit unitaries $U = \bigotimes_{q=1}^n V_q$ (`main.tex:595, 602`). -/
def IsProductUnitary {n : ℕ} (U : QubitUnitary n) : Prop :=
  ∃ V : Fin n → QubitUnitary 1, ∀ u v : Fin n → ZMod 2,
    (U : QubitMatrix n) u v =
      ∏ q : Fin n, (V q : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ v q)

/-- A finite decomposition $A = \sum_j a_j V_j$ into $n$-qubit local product unitaries. -/
@[ext]
structure ProductDecomp (n : ℕ) (A : QubitMatrix n) where
  /-- Number of product-unitary terms. -/
  terms : ℕ
  /-- Expansion coefficients $a_j$. -/
  coeff : Fin terms → ℂ
  /-- Local product unitaries $V_j$. -/
  gate : Fin terms → QubitUnitary n
  /-- Product-unitary membership proof. -/
  isProd : ∀ j, IsProductUnitary (gate j)
  /-- Representation identity $A = \sum_j a_j V_j$. -/
  eq_sum : A = ∑ j : Fin terms, coeff j • (gate j : QubitMatrix n)

/-- $\ell^1$-norm $\sum_j |a_j|$ of a product-unitary decomposition. -/
def ProductDecomp.l1Norm {n : ℕ} {A : QubitMatrix n} (d : ProductDecomp n A) : ℝ :=
  ∑ j : Fin d.terms, ‖d.coeff j‖

/-- Minimum 1-norm $\Omega_{\mathrm{prod}}(A)$ over all local product-unitary decompositions. -/
def productExtent (n : ℕ) (A : QubitMatrix n) : ℝ :=
  sInf {r : ℝ | ∃ d : ProductDecomp n A, d.l1Norm = r}

/-- The 2-qubit CPHASE ($CZ$) gate (`main.tex:593`). -/
def cphaseGate : QubitUnitary 2 :=
  czGate (by decide : (0 : Fin 2) ≠ 1)

/-- The $k$-fold parallel $\mathrm{CPHASE}^{\otimes k}$ gate on $2k$ qubits (`main.tex:600`):
$\mathrm{CPHASE}^{\otimes k}\ket{u} = (-1)^{\sum_{r=0}^{k-1} u_{2r} u_{2r+1}} \ket{u}$. -/
def cphaseKron (k : ℕ) : QubitUnitary (2 * k) :=
  ⟨Matrix.diagonal fun u : Fin (2 * k) → ZMod 2 ↦
      ∏ r : Fin k, (-1 : ℂ) ^ (u ⟨2 * r.val, by omega⟩ * u ⟨2 * r.val + 1, by omega⟩).val,
    by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      have h1 : ∀ u : Fin (2 * k) → ZMod 2,
          (∏ r : Fin k, (-1 : ℂ) ^ (u ⟨2 * r.val, by omega⟩ * u ⟨2 * r.val + 1, by omega⟩).val) *
          (∏ r : Fin k,
            (-1 : ℂ) ^ (u ⟨2 * r.val, by omega⟩ * u ⟨2 * r.val + 1, by omega⟩).val) = 1 := by
        intro u
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      ext u v
      by_cases huv : u = v
      · subst huv; simp [h1 u]
      · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]⟩

/-- **Counterexample to the literal `e^{i\pi 4}` typo at `main.tex:593`**:
With literal exponent $i\pi \cdot 4$ (missing `/`),
$\frac{e^{i 4\pi}}{\sqrt{2}}(S_1^\dagger S_2^\dagger - i S_1 S_2) \neq \mathrm{CPHASE}$
(at entry $(00, 00)$, LHS equals $\frac{1 - i}{\sqrt{2}} \neq 1$). -/
theorem cphase_literal_typo_counterexample :
    (Complex.exp (Complex.I * (Real.pi * 4 : ℝ)) / (Real.sqrt 2 : ℂ)) •
      (((phaseGate (0 : Fin 2))⁻¹ * (phaseGate (1 : Fin 2))⁻¹ : QubitUnitary 2) -
        Complex.I • ((phaseGate (0 : Fin 2) * phaseGate (1 : Fin 2) : QubitUnitary 2) :
          QubitMatrix 2)) ≠
    (cphaseGate : QubitMatrix 2) := by
  intro h
  have h00 := congrFun (congrFun h b00) b00
  have hexp4 : Complex.exp (Complex.I * (Real.pi * 4 : ℝ)) = 1 := by
    have : Complex.I * ((Real.pi * 4 : ℝ) : ℂ) = ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hs0 : ((phaseGate (0 : Fin 2) * phaseGate (1 : Fin 2) : QubitUnitary 2) : QubitMatrix 2)
      b00 b00 = 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, phaseGate_apply, b00]
  have hsi0 : (((phaseGate (0 : Fin 2))⁻¹ * (phaseGate (1 : Fin 2))⁻¹ : QubitUnitary 2) :
      QubitMatrix 2) b00 b00 = 1 := by
    simp [Submonoid.coe_mul, Matrix.mul_apply, phaseGate_apply, b00]
  have hcz0 : (cphaseGate : QubitMatrix 2) b00 b00 = 1 := by
    simp [cphaseGate, czGate_apply, b00]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hexp4, hs0, hsi0, hcz0] at h00
  have him := congrArg Complex.im h00
  simp only [one_div, mul_sub, mul_one, Complex.sub_im, Complex.inv_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.one_im] at him
  have hnorm : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  simp only [Complex.inv_re, Complex.ofReal_re, hnorm, neg_zero, zero_div,
    zero_sub] at him
  have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
  apply hne; linarith

/-- Exact product-unitary decomposition of $\mathrm{CPHASE}$ (`main.tex:593`, repaired with
$e^{i\pi/4}$): $\mathrm{CPHASE} =
  \frac{e^{i\pi/4}}{\sqrt{2}}(S_1^\dagger S_2^\dagger - i S_1 S_2)$. -/
theorem cphase_product_decomp :
    (cphaseGate : QubitMatrix 2) =
      (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ)) •
        (((phaseGate (0 : Fin 2))⁻¹ * (phaseGate (1 : Fin 2))⁻¹ : QubitUnitary 2) : QubitMatrix 2) +
      (-Complex.I * Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ)) •
        ((phaseGate (0 : Fin 2) * phaseGate (1 : Fin 2) : QubitUnitary 2) : QubitMatrix 2) := by
  have hexpP : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) =
      ((Real.sqrt 2 : ℂ) / 2) + Complex.I * ((Real.sqrt 2 : ℂ) / 2) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have hdiagS : ∀ (u v : Fin 2 → ZMod 2),
      ((phaseGate (0 : Fin 2) * phaseGate (1 : Fin 2) : QubitUnitary 2) : QubitMatrix 2) u v =
        if u = v then (if u 0 = 0 then 1 else Complex.I) * (if u 1 = 0 then 1 else Complex.I)
        else 0 := fun u v ↦ by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseGate_apply]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v <;> simp [huv]
    · intro x _ hxu; simp [Ne.symm hxu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdiagSi : ∀ (u v : Fin 2 → ZMod 2),
      (((phaseGate (0 : Fin 2))⁻¹ * (phaseGate (1 : Fin 2))⁻¹ : QubitUnitary 2) : QubitMatrix 2)
        u v =
        if u = v then
          (if u 0 = 0 then 1 else -Complex.I) * (if u 1 = 0 then 1 else -Complex.I)
        else 0 := fun u v ↦ by
    simp only [Submonoid.coe_mul, coe_unitary_inv, Matrix.mul_apply, Matrix.conjTranspose_apply,
      phaseGate_apply]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, apply_ite star, star_one, Complex.star_def, Complex.conj_I]
      · simp [huv, Ne.symm huv]
    · intro x _ hxu; simp [hxu]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext u v
  simp only [cphaseGate, czGate_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hdiagS, hdiagSi]
  by_cases huv : u = v
  · subst huv
    have h1c : Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ) =
        (1 + Complex.I) / 2 := by rw [hexpP]; field_simp [hne]
    have h2c : -Complex.I * Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ) =
        (1 - Complex.I) / 2 := by
      rw [hexpP]; field_simp [hne]; ring_nf; rw [Complex.I_sq]; ring
    simp only [↓reduceIte, h1c, h2c]
    have h0 : u 0 = 0 ∨ u 0 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 0)
    have h1 : u 1 = 0 ∨ u 1 = 1 := (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (u 1)
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
      simp only [h0, h1, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0), mul_zero, mul_one,
        ZMod.val_zero, hv1, pow_zero, pow_one] <;>
      (apply Complex.ext <;> norm_num)
  · simp [huv]

/-- Dual trace bound for 2-qubit product unitaries against `CPHASE`:
$|\mathrm{Tr}(\mathrm{CPHASE}^\dagger (U \otimes V))| \le 2\sqrt{2}$ for all $U,
  V \in U(2)$. -/
theorem norm_trace_cphase_conjTranspose_mul_prod_le (U V : QubitUnitary 1) :
    ‖((cphaseGate : QubitMatrix 2)ᴴ *
        (Matrix.of fun u v : Fin 2 → ZMod 2 ↦
          (U : QubitMatrix 1) (fun _ ↦ u 0) (fun _ ↦ v 0) *
          (V : QubitMatrix 1) (fun _ ↦ u 1) (fun _ ↦ v 1))).trace‖ ≤ 2 * Real.sqrt 2 := by
  let z0 : Fin 1 → ZMod 2 := fun _ ↦ 0
  let z1 : Fin 1 → ZMod 2 := fun _ ↦ 1
  set u00 := (U : QubitMatrix 1) z0 z0
  set u11 := (U : QubitMatrix 1) z1 z1
  set v00 := (V : QubitMatrix 1) z0 z0
  set v11 := (V : QubitMatrix 1) z1 z1
  have htr : ((cphaseGate : QubitMatrix 2)ᴴ *
      (Matrix.of fun u v : Fin 2 → ZMod 2 ↦
        (U : QubitMatrix 1) (fun _ ↦ u 0) (fun _ ↦ v 0) *
        (V : QubitMatrix 1) (fun _ ↦ u 1) (fun _ ↦ v 1))).trace =
      u00 * (v00 + v11) + u11 * (v00 - v11) := by
    have hdiag : ∀ u : Fin 2 → ZMod 2,
        ((cphaseGate : QubitMatrix 2)ᴴ *
          Matrix.of fun a b : Fin 2 → ZMod 2 ↦
            (U : QubitMatrix 1) (fun _ ↦ a 0) (fun _ ↦ b 0) *
            (V : QubitMatrix 1) (fun _ ↦ a 1) (fun _ ↦ b 1)) u u =
        ((-1 : ℂ) ^ (u 0 * u 1).val) *
          ((U : QubitMatrix 1) (fun _ ↦ u 0) (fun _ ↦ u 0) *
           (V : QubitMatrix 1) (fun _ ↦ u 1) (fun _ ↦ u 1)) := by
      intro u
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cphaseGate, czGate_apply]
      rw [Finset.sum_eq_single u]
      · simp [Matrix.of_apply]
      · intro x _ hxu; simp [hxu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Matrix.trace, Matrix.diag_apply, sum_fin2_zmod2, hdiag]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [b00, b01, b10, b11, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, mul_one, ZMod.val_zero, hv1, pow_zero, pow_one]
    change 1 * (u00 * v00) + 1 * (u00 * v11) + 1 * (u11 * v00) + (-1) * (u11 * v11) = _
    ring
  have hle1 : ∀ (W : QubitUnitary 1) (x : Fin 1 → ZMod 2), ‖(W : QubitMatrix 1) x x‖ ≤ 1 := by
    intro W x
    have hcol := congrFun (congrFun (unitary_conjTranspose_mul W) x) x
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hcol
    have hre := congrArg Complex.re hcol
    rw [Complex.re_sum, Complex.one_re] at hre
    have hsq : ‖(W : QubitMatrix 1) x x‖ ^ 2 ≤ 1 := by
      rw [← hre]
      have hterm : ∀ y : Fin 1 → ZMod 2,
          ((star ((W : QubitMatrix 1) y x) * (W : QubitMatrix 1) y x).re) =
            ‖(W : QubitMatrix 1) y x‖ ^ 2 := fun y ↦ by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hterm x]
      exact Finset.single_le_sum
        (f := fun y ↦ (star ((W : QubitMatrix 1) y x) * (W : QubitMatrix 1) y x).re)
        (fun y _ ↦ by rw [hterm y]; exact sq_nonneg _)
        (Finset.mem_univ x)
    nlinarith [norm_nonneg ((W : QubitMatrix 1) x x)]
  have hu0 : ‖u00‖ ≤ 1 := hle1 U z0
  have hu1 : ‖u11‖ ≤ 1 := hle1 U z1
  have hv0 : ‖v00‖ ≤ 1 := hle1 V z0
  have hv1 : ‖v11‖ ≤ 1 := hle1 V z1
  -- Parallelogram law: `‖v00 + v11‖² + ‖v00 - v11‖² = 2 (‖v00‖² + ‖v11‖²) ≤ 4`
  have hpara : ‖v00 + v11‖ ^ 2 + ‖v00 - v11‖ ^ 2 = 2 * (‖v00‖ ^ 2 + ‖v11‖ ^ 2) := by
    have hC : ((‖v00 + v11‖ ^ 2 + ‖v00 - v11‖ ^ 2 : ℝ) : ℂ) =
        ((2 * (‖v00‖ ^ 2 + ‖v11‖ ^ 2) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
      simp only [map_add, map_sub]
      ring
    exact Complex.ofReal_injective hC
  -- Cauchy-Schwarz: `‖u00 (v00+v11) + u11 (v00-v11)‖² ≤ (‖u00‖²+‖u11‖²)(‖v00+v11‖²+‖v00-v11‖²) ≤ 8`
  rw [htr]
  have hcs : ‖u00 * (v00 + v11) + u11 * (v00 - v11)‖ ^ 2 ≤
      (‖u00‖ ^ 2 + ‖u11‖ ^ 2) * (‖v00 + v11‖ ^ 2 + ‖v00 - v11‖ ^ 2) := by
    have htri : ‖u00 * (v00 + v11) + u11 * (v00 - v11)‖ ≤
        ‖u00‖ * ‖v00 + v11‖ + ‖u11‖ * ‖v00 - v11‖ := by
      calc ‖u00 * (v00 + v11) + u11 * (v00 - v11)‖
          ≤ ‖u00 * (v00 + v11)‖ + ‖u11 * (v00 - v11)‖ := norm_add_le _ _
        _ = ‖u00‖ * ‖v00 + v11‖ + ‖u11‖ * ‖v00 - v11‖ := by rw [norm_mul, norm_mul]
    have hsq1 : ‖u00 * (v00 + v11) + u11 * (v00 - v11)‖ ^ 2 ≤
        (‖u00‖ * ‖v00 + v11‖ + ‖u11‖ * ‖v00 - v11‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u00‖ * ‖v00 - v11‖ - ‖u11‖ * ‖v00 + v11‖)]
  have hsq_le : ‖u00 * (v00 + v11) + u11 * (v00 - v11)‖ ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu_sq : ‖u00‖ ^ 2 + ‖u11‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg u00, norm_nonneg u11]
    have hv_sq : ‖v00 + v11‖ ^ 2 + ‖v00 - v11‖ ^ 2 ≤ 4 := by
      nlinarith [hpara, norm_nonneg v00, norm_nonneg v11]
    nlinarith [sq_nonneg ‖u00‖, sq_nonneg ‖u11‖, sq_nonneg ‖v00 + v11‖, sq_nonneg ‖v00 - v11‖]
  nlinarith [norm_nonneg (u00 * (v00 + v11) + u11 * (v00 - v11)), Real.sqrt_nonneg 2]

/-- Exact $k$-fold product-gate optimality (`main.tex:593-603`):
for ALL $k \in \mathbb{N}$, $\Omega_{\mathrm{prod}}(\mathrm{CPHASE}^{\otimes k}) = (\sqrt{2})^k$
(giving $\sqrt{2}$ for $k = 1$ and ruling out any decomposition of $\mathrm{CPHASE}^{\otimes k}$
with $\|a\|_1 < 2^{k/2}$ for all $k$). -/
theorem productExtent_cphaseKron_eq (k : ℕ) :
    productExtent (2 * k) (cphaseKron k : QubitMatrix (2 * k)) = (Real.sqrt 2) ^ k := by
  classical
  -- Step 1: Upper bound via $2^k$-term product decomposition from the 2-term CPHASE expansion:
  let sGate (b : Bool) : QubitUnitary 1 :=
    if b then phaseGate (0 : Fin 1) else (phaseGate (0 : Fin 1))⁻¹
  let coeff2 (b : Bool) : ℂ :=
    if b then -Complex.I * Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ)
    else Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) / (Real.sqrt 2 : ℂ)
  have hnorm_c2 : ∀ b : Bool, ‖coeff2 b‖ = (Real.sqrt 2)⁻¹ := by
    intro b
    have h1 : ‖Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    cases b <;>
      simp only [coeff2, ↓reduceIte, Bool.false_eq_true, norm_div, norm_mul, norm_neg,
        Complex.norm_I, one_mul, h1, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div]
  have hpair_id : ∀ (a b : ZMod 2),
      ((-1 : ℂ) ^ (a * b).val) =
        ∑ s : Bool, coeff2 s *
          ((sGate s : QubitMatrix 1) (fun _ ↦ a) (fun _ ↦ a) *
           (sGate s : QubitMatrix 1) (fun _ ↦ b) (fun _ ↦ b)) := by
    intro a b
    let u : Fin 2 → ZMod 2 := ![a, b]
    have h := congrFun (congrFun cphase_product_decomp u) u
    have hS_diag : ∀ (x : ZMod 2),
        (phaseGate (0 : Fin 1) : QubitMatrix 1) (fun _ ↦ x) (fun _ ↦ x) =
          if x = 0 then 1 else Complex.I := fun x ↦ by simp [phaseGate_apply]
    have hSi_diag : ∀ (x : ZMod 2),
        (((phaseGate (0 : Fin 1))⁻¹ : QubitUnitary 1) : QubitMatrix 1) (fun _ ↦ x) (fun _ ↦ x) =
          if x = 0 then 1 else -Complex.I := fun x ↦ by
      rw [coe_unitary_inv, Matrix.conjTranspose_apply, phaseGate_apply]
      by_cases hx : x = 0 <;> simp [hx]
    have hcz : (cphaseGate : QubitMatrix 2) u u = (-1 : ℂ) ^ (a * b).val := by
      simp [cphaseGate, czGate_apply, u]
    have hS01 : ((phaseGate (0 : Fin 2) * phaseGate (1 : Fin 2) : QubitUnitary 2) : QubitMatrix 2)
        u u = (if a = 0 then 1 else Complex.I) * (if b = 0 then 1 else Complex.I) := by
      simp only [Submonoid.coe_mul, Matrix.mul_apply, phaseGate_apply]
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl
      · intro x _ hxu; simp [Ne.symm hxu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hSi01 : (((phaseGate (0 : Fin 2))⁻¹ * (phaseGate (1 : Fin 2))⁻¹ : QubitUnitary 2) :
        QubitMatrix 2) u u =
        (if a = 0 then 1 else -Complex.I) * (if b = 0 then 1 else -Complex.I) := by
      simp only [Submonoid.coe_mul, coe_unitary_inv, Matrix.mul_apply, Matrix.conjTranspose_apply,
        phaseGate_apply]
      rw [Finset.sum_eq_single u]
      · simp only [↓reduceIte, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      · intro x _ hxu; simp [hxu]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hcz, hS01, hSi01] at h
    rw [h, Fintype.sum_bool]
    simp only [coeff2, sGate, ↓reduceIte, Bool.false_eq_true, hS_diag, hSi_diag]
    ring
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let prodGate (f : Fin k → Bool) : QubitUnitary (2 * k) :=
    ⟨Matrix.of fun u v ↦
        ∏ q : Fin (2 * k),
          (sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ v q),
      by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        ext u v
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
        have hfact : ∀ x : Fin (2 * k) → ZMod 2,
            (∏ q : Fin (2 * k),
              (sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ x q)) *
            star (∏ q : Fin (2 * k),
              (sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ v q) (fun _ ↦ x q)) =
            ∏ q : Fin (2 * k),
              ((sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ x q) *
               star ((sGate (f ⟨q.val / 2,
                 by omega⟩) : QubitMatrix 1) (fun _ ↦ v q) (fun _ ↦ x q))) := by
          intro x; rw [star_prod, ← Finset.prod_mul_distrib]
        simp_rw [hfact]
        rw [← Fintype.prod_sum (fun (q : Fin (2 * k)) (b : ZMod 2) ↦
          (sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ b) *
          star ((sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ v q) (fun _ ↦ b)))]
        have hunit1 : ∀ (W : QubitUnitary 1) (a b : ZMod 2),
            (∑ c : ZMod 2,
              (W : QubitMatrix 1) (fun _ ↦ a) (fun _ ↦ c) *
                star ((W : QubitMatrix 1) (fun _ ↦ b) (fun _ ↦ c))) =
            if a = b then 1 else 0 := by
          intro W a b
          have h := congrFun (congrFun (unitary_mul_conjTranspose W) (fun _ ↦ a)) (fun _ ↦ b)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
          let e1 : ZMod 2 ≃ (Fin 1 → ZMod 2) :=
            { toFun := fun c _ ↦ c, invFun := fun g ↦ g 0,
              left_inv := fun _ ↦ rfl, right_inv := fun g ↦ funext fun i ↦ by fin_cases i; rfl }
          rw [Fintype.sum_equiv e1
            (fun c ↦ (W : QubitMatrix 1) (fun _ ↦ a) (fun _ ↦ c) *
              star ((W : QubitMatrix 1) (fun _ ↦ b) (fun _ ↦ c)))
            (fun g ↦ (W : QubitMatrix 1) (fun _ ↦ a) g * star ((W : QubitMatrix 1) (fun _ ↦ b) g))
            (fun _ ↦ rfl), h]
          refine if_congr ?_ rfl rfl
          constructor
          · intro heq; exact congrFun heq 0
          · intro heq; rw [heq]
        simp_rw [hunit1]
        by_cases huv : u = v
        · subst huv; simp
        · obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp huv
          simp only [huv, ↓reduceIte]
          exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])⟩
  have hdecomp_eq : (cphaseKron k : QubitMatrix (2 * k)) =
      ∑ j : Fin (2 ^ k), (∏ r : Fin k,
        coeff2 (e j r)) • (prodGate (e j) : QubitMatrix (2 * k)) := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Fintype.sum_equiv e _
      (fun f : Fin k → Bool ↦
        (∏ r : Fin k, coeff2 (f r)) * (prodGate f : QubitMatrix (2 * k)) u v)
      (fun _ ↦ rfl)]
    have hdiag_sGate : ∀ (b : Bool) (x y : ZMod 2),
        (sGate b : QubitMatrix 1) (fun _ ↦ x) (fun _ ↦ y) =
          if x = y then (sGate b : QubitMatrix 1) (fun _ ↦ x) (fun _ ↦ x) else 0 := by
      intro b x y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (fun _ : Fin 1 ↦ x) ≠ (fun _ : Fin 1 ↦ y) := fun h ↦ hxy (congrFun h 0)
        cases b <;> simp [sGate, phaseGate_apply, hxy, hne, hne.symm]
    by_cases huv : u = v
    · subst huv
      have hlhs : (cphaseKron k : QubitMatrix (2 * k)) u u =
          ∏ r : Fin k, (-1 : ℂ) ^ (u ⟨2 * r.val, by omega⟩ * u ⟨2 * r.val + 1, by omega⟩).val := by
        simp [cphaseKron]
      rw [hlhs]
      have hpair_prod : ∀ f : Fin k → Bool,
          (prodGate f : QubitMatrix (2 * k)) u u =
            ∏ r : Fin k,
              ((sGate (f r) : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val, by omega⟩)
                (fun _ ↦ u ⟨2 * r.val, by omega⟩) *
               (sGate (f r) : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)
                (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)) := by
        intro f
        change (∏ q : Fin (2 * k),
            (sGate (f ⟨q.val / 2, by omega⟩) : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ u q)) = _
        let ep : Fin (2 * k) ≃ Fin k × Fin 2 :=
          { toFun := fun q ↦ (⟨q.val / 2, by omega⟩, ⟨q.val % 2, Nat.mod_lt _ (by omega)⟩)
            invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
            left_inv := fun q ↦ Fin.ext (by dsimp; omega)
            right_inv := fun ⟨r, b⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega))
              (Fin.ext (by dsimp; omega)) }
        rw [Fintype.prod_equiv ep _
          (fun p : Fin k × Fin 2 ↦
            (sGate (f p.1) : QubitMatrix 1) (fun _ ↦ u ⟨2 * p.1.val + p.2.val, by omega⟩)
              (fun _ ↦ u ⟨2 * p.1.val + p.2.val, by omega⟩))
          (fun q ↦ by
            have hidx : (⟨2 * (q.val / 2) + q.val % 2, by omega⟩ : Fin (2 * k)) = q :=
              Fin.ext (by dsimp; omega)
            simp only [ep, Equiv.coe_fn_mk, hidx]),
          Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Fin.prod_univ_two]; rfl
      simp_rw [hpair_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun (r : Fin k) (b : Bool) ↦
        coeff2 b *
          ((sGate b : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val, by omega⟩)
            (fun _ ↦ u ⟨2 * r.val, by omega⟩) *
           (sGate b : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)
            (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)))]
      exact Finset.prod_congr rfl fun r _ ↦ hpair_id _ _
    · have hlhs : (cphaseKron k : QubitMatrix (2 * k)) u v = 0 := by
        simp [cphaseKron, Matrix.diagonal_apply_ne _ huv]
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp huv
      have h0 : (prodGate f : QubitMatrix (2 * k)) u v = 0 := by
        change (∏ q : Fin (2 * k), _) = 0
        refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
        rw [hdiag_sGate]; simp [hq₀]
      rw [h0, mul_zero]
  let d : ProductDecomp (2 * k) (cphaseKron k : QubitMatrix (2 * k)) :=
    ⟨2 ^ k, fun j ↦ ∏ r : Fin k, coeff2 (e j r), fun j ↦ prodGate (e j),
      fun j ↦ ⟨fun q ↦ sGate (e j ⟨q.val / 2, by omega⟩), fun _ _ ↦ rfl⟩,
      hdecomp_eq⟩
  have hdl1 : d.l1Norm = (Real.sqrt 2) ^ k := by
    simp only [ProductDecomp.l1Norm, d, norm_prod, hnorm_c2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
    have h2eq : ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2 * Real.sqrt 2) ^ k := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_cast
    rw [h2eq, mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, mul_one]
  refine le_antisymm ?_ ?_
  · rw [← hdl1]
    exact csInf_le ⟨0, by rintro r ⟨d', rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _⟩
      ⟨d, rfl⟩
  · refine le_csInf ⟨d.l1Norm, d, rfl⟩ ?_
    rintro r ⟨d', rfl⟩
    -- Dual trace bound: for ANY $2k$-qubit product unitary $V$,
    -- $|\mathrm{Tr}((\mathrm{CPHASE}^{\otimes k})^\dagger V)| \le (2\sqrt{2})^k$:
    have hdual : ∀ (U : QubitUnitary (2 * k)), IsProductUnitary U →
        ‖((cphaseKron k : QubitMatrix (2 * k))ᴴ * (U : QubitMatrix (2 * k))).trace‖ ≤
          (2 * Real.sqrt 2) ^ k := by
      rintro U ⟨V, hV⟩
      have htr_prod : ((cphaseKron k : QubitMatrix (2 * k))ᴴ * (U : QubitMatrix (2 * k))).trace =
          ∏ r : Fin k,
            ((cphaseGate : QubitMatrix 2)ᴴ *
              (Matrix.of fun a b : Fin 2 → ZMod 2 ↦
                (V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 0) (fun _ ↦ b 0) *
                (V ⟨2 * r.val +
                  1, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 1) (fun _ ↦ b 1))).trace := by
        let ep : (Fin (2 * k) → ZMod 2) ≃ (Fin k → (Fin 2 → ZMod 2)) :=
          { toFun := fun u r i ↦ u ⟨2 * r.val + i.val, by omega⟩
            invFun := fun g q ↦ g ⟨q.val / 2, by omega⟩ ⟨q.val % 2, Nat.mod_lt _ (by omega)⟩
            left_inv := fun u ↦ funext fun q ↦ by
              have hidx : (⟨2 * (q.val / 2) + q.val % 2, by omega⟩ : Fin (2 * k)) = q :=
                Fin.ext (by dsimp; omega)
              exact congrArg u hidx
            right_inv := fun g ↦ funext fun r ↦ funext fun i ↦ by
              have h1 : (2 * r.val + i.val) / 2 = r.val := by omega
              have h2 : (2 * r.val + i.val) % 2 = i.val := by omega
              simp only [Fin.eta, h1, h2] }
        have hdiag_k : ∀ u : Fin (2 * k) → ZMod 2,
            ((cphaseKron k : QubitMatrix (2 * k))ᴴ * (U : QubitMatrix (2 * k))) u u =
              ∏ r : Fin k,
                ((-1 : ℂ) ^ (u ⟨2 * r.val, by omega⟩ * u ⟨2 * r.val + 1, by omega⟩).val *
                 ((V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val, by omega⟩)
                   (fun _ ↦ u ⟨2 * r.val, by omega⟩) *
                  (V ⟨2 * r.val + 1, by omega⟩ : QubitMatrix 1)
                    (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)
                    (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩))) := by
          intro u
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cphaseKron,
            Matrix.diagonal_apply]
          rw [Finset.sum_eq_single u]
          · simp only [↓reduceIte, hV u u, star_prod, star_pow, star_neg, star_one]
            have hsplitU : (∏ q : Fin (2 * k),
                (V q : QubitMatrix 1) (fun _ ↦ u q) (fun _ ↦ u q)) =
                ∏ r : Fin k,
                  ((V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ u ⟨2 * r.val, by omega⟩)
                    (fun _ ↦ u ⟨2 * r.val, by omega⟩) *
                   (V ⟨2 * r.val + 1, by omega⟩ : QubitMatrix 1)
                     (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)
                     (fun _ ↦ u ⟨2 * r.val + 1, by omega⟩)) := by
              let ep2 : Fin (2 * k) ≃ Fin k × Fin 2 :=
                { toFun := fun q ↦ (⟨q.val / 2, by omega⟩, ⟨q.val % 2, Nat.mod_lt _ (by omega)⟩)
                  invFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
                  left_inv := fun q ↦ Fin.ext (by dsimp; omega)
                  right_inv := fun ⟨r, b⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega))
                    (Fin.ext (by dsimp; omega)) }
              rw [Fintype.prod_equiv ep2 _
                (fun p : Fin k × Fin 2 ↦
                  (V ⟨2 * p.1.val + p.2.val, by omega⟩ : QubitMatrix 1)
                    (fun _ ↦ u ⟨2 * p.1.val + p.2.val, by omega⟩)
                    (fun _ ↦ u ⟨2 * p.1.val + p.2.val, by omega⟩))
                (fun q ↦ by
                  have hidx : (⟨2 * (q.val / 2) + q.val % 2, by omega⟩ : Fin (2 * k)) = q :=
                    Fin.ext (by dsimp; omega)
                  simp only [ep2, Equiv.coe_fn_mk, hidx]),
                Fintype.prod_prod_type]
              refine Finset.prod_congr rfl fun r _ ↦ by rw [Fin.prod_univ_two]; rfl
            rw [hsplitU, ← Finset.prod_mul_distrib]
          · intro x _ hxu; simp [hxu]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have htr2 : ∀ r : Fin k,
            ((cphaseGate : QubitMatrix 2)ᴴ *
              (Matrix.of fun a b : Fin 2 → ZMod 2 ↦
                (V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 0) (fun _ ↦ b 0) *
                (V ⟨2 * r.val + 1, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 1) (fun _ ↦ b 1))).trace =
            ∑ w : Fin 2 → ZMod 2,
              ((-1 : ℂ) ^ (w 0 * w 1).val *
               ((V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ w 0) (fun _ ↦ w 0) *
                (V ⟨2 * r.val + 1, by omega⟩ : QubitMatrix 1) (fun _ ↦ w 1) (fun _ ↦ w 1))) := by
          intro r
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cphaseGate,
            czGate_apply]
          rw [Finset.sum_eq_single w]
          · simp [Matrix.of_apply]
          · intro x _ hxw; simp [hxw]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [htr2, Fintype.prod_sum]
        simp only [Matrix.trace, Matrix.diag_apply, hdiag_k]
        exact Fintype.sum_equiv ep _ _ fun u ↦ by
          refine Finset.prod_congr rfl fun r _ ↦ rfl
      rw [htr_prod, norm_prod]
      have hprod_le : ∀ (s : Finset (Fin k)),
          (∏ r ∈ s,
            ‖((cphaseGate : QubitMatrix 2)ᴴ *
              (Matrix.of fun a b : Fin 2 → ZMod 2 ↦
                (V ⟨2 * r.val, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 0) (fun _ ↦ b 0) *
                (V ⟨2 * r.val + 1, by omega⟩ : QubitMatrix 1) (fun _ ↦ a 1)
                  (fun _ ↦ b 1))).trace‖) ≤
          ∏ _r ∈ s, (2 * Real.sqrt 2) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          exact mul_le_mul (norm_trace_cphase_conjTranspose_mul_prod_le _ _) ih
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      simpa using hprod_le Finset.univ
    have htr4k : ‖((cphaseKron k : QubitMatrix (2 * k))ᴴ *
        (cphaseKron k : QubitMatrix (2 * k))).trace‖ = (4 : ℝ) ^ k := by
      rw [unitary_conjTranspose_mul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, pow_mul]
      norm_num
    have hle : (4 : ℝ) ^ k ≤ d'.l1Norm * (2 * Real.sqrt 2) ^ k := by
      have hmul : (cphaseKron k : QubitMatrix (2 * k))ᴴ * (cphaseKron k : QubitMatrix (2 * k)) =
          (cphaseKron k : QubitMatrix (2 * k))ᴴ *
            ∑ j : Fin d'.terms, d'.coeff j • (d'.gate j : QubitMatrix (2 * k)) :=
        congrArg ((cphaseKron k : QubitMatrix (2 * k))ᴴ * ·) d'.eq_sum
      rw [← htr4k, hmul, Matrix.mul_sum, Matrix.trace_sum]
      calc
        ‖∑ j : Fin d'.terms,
            ((cphaseKron k : QubitMatrix (2 * k))ᴴ *
              (d'.coeff j • (d'.gate j : QubitMatrix (2 * k)))).trace‖
            ≤ ∑ j : Fin d'.terms, ‖d'.coeff j‖ *
                ‖((cphaseKron k : QubitMatrix (2 * k))ᴴ *
                  (d'.gate j : QubitMatrix (2 * k))).trace‖ := by
              refine (norm_sum_le _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul]
        _ ≤ ∑ j : Fin d'.terms, ‖d'.coeff j‖ * (2 * Real.sqrt 2) ^ k :=
              Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hdual (d'.gate j) (d'.isProd j)) (norm_nonneg _)
        _ = d'.l1Norm * (2 * Real.sqrt 2) ^ k := by rw [← Finset.sum_mul]; rfl
    have hpos : 0 < (2 * Real.sqrt 2) ^ k := by positivity
    have h4eq : (4 : ℝ) ^ k = (Real.sqrt 2) ^ k * (2 * Real.sqrt 2) ^ k := by
      rw [← mul_pow]
      congr 1
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [h4eq] at hle
    exact le_of_mul_le_mul_right hle hpos

/-- Corollary (`main.tex:593-595`): exact product-gate optimality for a single `CPHASE`,
$\Omega_{\mathrm{prod}}(\mathrm{CPHASE}) = \sqrt{2}$. -/
theorem productExtent_cphase_eq_sqrt_two :
    productExtent 2 (cphaseGate : QubitMatrix 2) = Real.sqrt 2 := by
  have heq : (cphaseGate : QubitMatrix 2) = (cphaseKron 1 : QubitMatrix (2 * 1)) := by
    ext u v
    simp only [cphaseGate, czGate_apply, cphaseKron, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  rw [heq]
  simpa using productExtent_cphaseKron_eq 1

end Papers.arxiv_1902_02359
