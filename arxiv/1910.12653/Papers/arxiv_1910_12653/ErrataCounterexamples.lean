module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Zander, Jürgen Beyerer, "The Mueller
   matrix cone and its application to filtering", arXiv:1910.12653 (v2),
   https://arxiv.org/abs/1910.12653v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1910_12653.ConeGeometry

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Source Discrepancy Counterexamples (Zander–Beyerer, arXiv:1910.12653v2)

Compiling genuine-carrier counterexamples verifying each formalization discrepancy documented in
`README.md#formalization-notes` against `pmetemplate03.tex`:

1. **Equations (2)–(4) (L148–172)**: `paperEquationsMap` omits the imaginary factor `I` on
   `m₀₃` (`h₁₂, h₂₁`), `m₀₁` (`h₂₃, h₃₂`), and `m₀₂` (`h₁₃, h₃₁`), and flips the imaginary signs in
   Equation (4) (`h₀₂, h₂₀, h₁₃, h₃₁`), yielding a non-Hermitian matrix on the genuine
   Mueller–Jones witness `muellerOfJones (1 + Matrix.single 0 1 1)`.
2. **Stokes criterion sufficiency (L95–100)**: `diagonal ![1, -1, -1, -1]` maps `stokesCone` into
   `stokesCone` (`SatisfiesStokesCriterion`) yet fails `(cloudeTransform M).PosSemidef`
   (`¬ IsMuellerMatrix`).
3. **Theorem  wording (L133)**: `idealDepolariser 1` is a physical
   Mueller matrix with `M.rank = 1` and a single nonzero eigenvalue, yet `¬ IsNonDepolarising M`.
4. **Ideal depolariser Cloude eigenvalue (L305)**: `cloudeTransform (idealDepolariser 2) = 1`,
   not `(2 : ℂ) • 1` (factor `d / 2` from the `1 / 2` normalization in Eq. (1)).
5. **Filtering without nonnegative clipping (L299–300, L326–327)**: unclipped `![a 0, 0, 0, 0]`
   when `a 0 < 0` and unclipped `![a 0, c, c, c]` when `c < 0` leave the Mueller cone, whereas
   `nonDepolFilterSpectrum` and `depolNondepolFilterSpectrum` clip with `max _ 0` and are sharp.
6. **Quotient dimension formula (L391) and quadratic `(0, 0)` scaling (L409)**:
   `4 * 1 - 1 ^ 2 = 3 ≠ 7 = 8 * 1 - 1 ^ 2`, and `quadraticMuellerMap 1 e₀₀₀ 0 0 = 1 / 2 ≠ 1`.
-/

noncomputable section

namespace Papers.arxiv_1910_12653

public section

open Matrix Complex Module
open scoped ComplexConjugate ComplexOrder

/-! ### 1. Discrepancy in Printed Equations (2)–(4) (L148–172) -/

/-- Witness Jones matrix `J = I₂ + E₀₁` whose Mueller matrix `muellerOfJones J` is a genuine
non-depolarising physical Mueller matrix on which the literal printed `paperEquationsMap` fails to
be Hermitian and disagrees with `cloudeTransform` (including flipped Eq. (4) imaginary signs). -/
def errataJonesWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.single 0 1 (1 : ℂ)

theorem paperEquationsMap_counterexample :
    let M := muellerOfJones errataJonesWitness
    IsMuellerMatrix M ∧ ¬(paperEquationsMap M).IsHermitian ∧
      paperEquationsMap M ≠ cloudeTransform M := by
  intro M
  have hM_mueller : IsMuellerMatrix M :=
    (isMuellerMatrix_iff_posSemidef M).mpr (posSemidef_cloudeTransform_muellerOfJones _)
  have hM01 : M 0 1 = 1 := by
    have htr : (pauliBasis 0 * errataJonesWitness * pauliBasis 1 *
        errataJonesWitnessᴴ).trace = 2 := by
      simp only [pauliBasis_zero, pauliBasis_one, errataJonesWitness, Matrix.one_mul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_single,
        star_one, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.sum_univ_two]
      norm_num
    dsimp only [M]
    rw [muellerOfJones_apply, htr]
    norm_num
  have hnotHerm : ¬(paperEquationsMap M).IsHermitian := by
    intro hHerm
    have h23 : (paperEquationsMap M 2 3).re = (star (paperEquationsMap M 3 2)).re := by
      have hent := congrFun (congrFun hHerm.eq 2) 3
      simpa [Matrix.conjTranspose_apply] using (congrArg Complex.re hent).symm
    have h23_val : (paperEquationsMap M 2 3).re =
        (1 / 2 : ℝ) * (M 0 1 + M 2 3 + M 3 2) := by
      rw [paperEquationsMap_apply]
      simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    have h32_val : (star (paperEquationsMap M 3 2)).re =
        (1 / 2 : ℝ) * (-M 0 1 + M 2 3 + M 3 2) := by
      rw [RCLike.star_def, Complex.conj_re, paperEquationsMap_apply]
      simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [h23_val, h32_val, hM01] at h23
    linarith
  have hne : paperEquationsMap M ≠ cloudeTransform M := fun heq ↦
    hnotHerm (heq ▸ isHermitian_cloudeTransform M)
  exact ⟨hM_mueller, hnotHerm, hne⟩

/-- Counterexample specifically witnessing the flipped imaginary signs in Equation (4) (`L168–171`):
for `M = muellerOfJones errataJonesWitness`, `paperEquationsMap M 0 2 = I` while
`cloudeTransform M 0 2 = -I`, so `paperEquationsMap M 0 2 = -(cloudeTransform M 0 2)`. -/
theorem paperEquationsMap_eq_four_counterexample :
    let M := muellerOfJones errataJonesWitness
    IsMuellerMatrix M ∧ paperEquationsMap M 0 2 = -(cloudeTransform M 0 2) ∧
      paperEquationsMap M 0 2 ≠ cloudeTransform M 0 2 := by
  intro M
  have hM_mueller : IsMuellerMatrix M :=
    (isMuellerMatrix_iff_posSemidef M).mpr (posSemidef_cloudeTransform_muellerOfJones _)
  have hT02 : cloudeTransform M 0 2 = -I := by
    rw [show M = muellerOfJones errataJonesWitness from rfl,
      cloudeTransform_muellerOfJones, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def]
    simp only [jonesVector_apply]
    have htr0 : (pauliBasis 0 * errataJonesWitness).trace = 2 := by
      simp only [pauliBasis_zero, errataJonesWitness, Matrix.one_mul, Matrix.trace_fin_two,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      norm_num
    have htr2 : (pauliBasis 2 * errataJonesWitness).trace = I := by
      simp only [pauliBasis_two, errataJonesWitness, Matrix.trace_fin_two, Matrix.mul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      norm_num
    rw [htr0, htr2]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp [hne]
    rw [hsq]
  have hM02 : M 0 2 = 0 := by
    have htr : (pauliBasis 0 * errataJonesWitness * pauliBasis 2 *
        errataJonesWitnessᴴ).trace = 0 := by
      simp only [pauliBasis_zero, pauliBasis_two, errataJonesWitness, Matrix.one_mul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.sum_univ_two]
      norm_num
    dsimp only [M]
    rw [muellerOfJones_apply, htr, mul_zero, Complex.zero_re]
  have hM20 : M 2 0 = 0 := by
    have htr : (pauliBasis 2 * errataJonesWitness * pauliBasis 0 *
        errataJonesWitnessᴴ).trace = 0 := by
      simp only [pauliBasis_zero, pauliBasis_two, errataJonesWitness, Matrix.mul_one,
        Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one,
        Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.sum_univ_two]
      norm_num
    dsimp only [M]
    rw [muellerOfJones_apply, htr, mul_zero, Complex.zero_re]
  have hM13 : M 1 3 = -1 := by
    have htr : (pauliBasis 1 * errataJonesWitness * pauliBasis 3 *
        errataJonesWitnessᴴ).trace = -2 := by
      simp only [pauliBasis_one, pauliBasis_three, errataJonesWitness, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one, Matrix.trace_fin_two,
        Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      norm_num
    dsimp only [M]
    rw [muellerOfJones_apply, htr]
    norm_num
  have hM31 : M 3 1 = 1 := by
    have htr : (pauliBasis 3 * errataJonesWitness * pauliBasis 1 *
        errataJonesWitnessᴴ).trace = 2 := by
      simp only [pauliBasis_one, pauliBasis_three, errataJonesWitness, Matrix.conjTranspose_add,
        Matrix.conjTranspose_one, Matrix.conjTranspose_single, star_one, Matrix.trace_fin_two,
        Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      norm_num
    dsimp only [M]
    rw [muellerOfJones_apply, htr]
    norm_num
  have hP02 : paperEquationsMap M 0 2 = I := by
    rw [paperEquationsMap_apply]
    simp only [hM02, hM20, hM13, hM31]
    norm_num
    ring
  refine ⟨hM_mueller, ?_, ?_⟩
  · rw [hP02, hT02, neg_neg]
  · rw [hP02, hT02]
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith

/-! ### 2. Stokes Criterion Does Not Imply Physical Mueller Matrix (L95–100) -/

/-- Counterexample showing the Stokes criterion is strictly weaker than `IsMuellerMatrix`:
`diagonal ![1, -1, -1, -1]` preserves `stokesCone` yet has `(0, 0)` Cloude entry `-1 < 0`. -/
theorem stokesCriterion_not_isMuellerMatrix :
    let M : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]
    SatisfiesStokesCriterion M ∧ ¬IsMuellerMatrix M := by
  intro M
  refine ⟨?_, ?_⟩
  · rw [satisfiesStokesCriterion_iff]
    intro s hs
    rw [mem_stokesCone_iff] at hs ⊢
    have hs0 : (M *ᵥ s) 0 = s 0 := by simp [M, Matrix.mulVec_diagonal]
    have hs1 : (M *ᵥ s) 1 = -s 1 := by simp [M, Matrix.mulVec_diagonal]
    have hs2 : (M *ᵥ s) 2 = -s 2 := by simp [M, Matrix.mulVec_diagonal]
    have hs3 : (M *ᵥ s) 3 = -s 3 := by simp [M, Matrix.mulVec_diagonal]
    rw [hs0, hs1, hs2, hs3]
    refine ⟨hs.1, ?_⟩
    simpa only [neg_sq] using hs.2
  · rw [isMuellerMatrix_iff_posSemidef]
    intro hPSD
    have h00 : 0 ≤ (cloudeTransform M) 0 0 := hPSD.diag_nonneg
    have hval : (cloudeTransform M) 0 0 = (-1 : ℂ) := by
      rw [cloudeTransform_apply, cloudeTransformC_apply]
      have hdiag : ∀ i j : Fin 4,
          (pauliBasis 0 * pauliBasis i * pauliBasis 0 * pauliBasis j).trace =
            if i = j then (2 : ℂ) else 0 := fun i j ↦ by
        rw [pauliBasis_zero, Matrix.one_mul, Matrix.mul_one]
        exact trace_pauliBasis_mul_pauliBasis i j
      simp_rw [hdiag]
      simp only [mul_ite, mul_zero, ↓reduceIte, Matrix.map_apply, M, diagonal_apply,
        Fin.sum_univ_four]
      norm_num
    rw [hval] at h00
    have hre := (RCLike.nonneg_iff.mp h00).1
    norm_num at hre

/-! ### 3. Rank-1 Mueller Matrix vs. Rank-1 Coherency Matrix (L133) -/

/-- Counterexample to the literal wording at L133 (*"if the Mueller matrix has only one non-zero
eigenvalue, then it is non-depolarising"*): `idealDepolariser 1 = diagonal ![1, 0, 0, 0]` is a
symmetric physical Mueller matrix of rank `1` with a single nonzero eigenvalue, yet
`¬ IsNonDepolarising (idealDepolariser 1)`. -/
theorem mueller_rank_one_not_nonDepolarising :
    let M := idealDepolariser 1
    IsMuellerMatrix M ∧ M.rank = 1 ∧
      (∃ hM : M.IsHermitian, Fintype.card {i : Fin 4 // hM.eigenvalues i ≠ 0} = 1) ∧
      ¬IsNonDepolarising M := by
  intro M
  have hT : cloudeTransform M = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    cloudeTransform_idealDepolariser 1
  have hM_mueller : IsMuellerMatrix M := by
    rw [isMuellerMatrix_iff_posSemidef, hT]
    exact Matrix.PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hMeq : M = diagonal ![1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hM_rank : M.rank = 1 := by
    rw [hMeq, Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 4 // (![1, 0, 0, 0] : Fin 4 → ℝ) i ≠ 0} = 1 := by
      have heq : {i : Fin 4 // (![1, 0, 0, 0] : Fin 4 → ℝ) i ≠ 0} ≃ Unit :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ ⟨0, by norm_num⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · rfl
            · exact absurd rfl hi
            · exact absurd rfl hi
            · exact absurd rfl hi
          right_inv := fun () ↦ rfl }
      exact Fintype.card_congr heq
    exact hcard
  have hM_herm : M.IsHermitian := by
    rw [hMeq]
    exact Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
  have hM_eig : Fintype.card {i : Fin 4 // hM_herm.eigenvalues i ≠ 0} = 1 := by
    have hr := hM_herm.rank_eq_card_non_zero_eigenvalues₀
    rw [hM_rank] at hr
    let e : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
    have hbij : Fintype.card {i : Fin (Fintype.card (Fin 4)) // hM_herm.eigenvalues₀ i ≠ 0} =
        Fintype.card {i : Fin 4 // hM_herm.eigenvalues i ≠ 0} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun ⟨i, hi⟩ ↦ ⟨e i, by
            dsimp only [e]; rw [hM_herm.eigenvalues_apply_equivOfCardEq i]; exact hi⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨e.symm j, by
            have heq_j := hM_herm.eigenvalues_apply_equivOfCardEq (e.symm j)
            change hM_herm.eigenvalues (e (e.symm j)) = hM_herm.eigenvalues₀ (e.symm j) at heq_j
            rw [Equiv.apply_symm_apply] at heq_j
            rwa [← heq_j]⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j) }
    rw [← hbij, ← hr]
  have hnot_nd : ¬IsNonDepolarising M := by
    intro hND
    rcases (isNonDepolarising_iff).mp hND with ⟨J, hJ⟩
    have hr_le : (cloudeTransform M).rank ≤ 1 := by
      rw [hJ, cloudeTransform_muellerOfJones]
      exact Matrix.rank_vecMulVec_le _ _
    have hr_eq : (cloudeTransform M).rank = 4 := by
      have hne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
      rw [hT, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
        Matrix.rank_one, Fintype.card_fin]
    omega
  exact ⟨hM_mueller, hM_rank, ⟨hM_herm, hM_eig⟩, hnot_nd⟩

/-! ### 4. Ideal Depolariser Eigenvalue `d / 2` vs `d` (L305) -/

/-- Discrepancy at L305: `cloudeTransform (idealDepolariser 2) = 1 ≠ (2 : ℂ) • 1` because of the
`1 / 2` scaling factor in Eq. (1). -/
theorem cloudeTransform_idealDepolariser_ne_d :
    cloudeTransform (idealDepolariser 2) = (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      cloudeTransform (idealDepolariser 2) ≠ (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : cloudeTransform (idealDepolariser 2) = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simpa using cloudeTransform_idealDepolariser 2
  refine ⟨h1, ?_⟩
  intro heq
  rw [h1] at heq
  have h00 := congrFun (congrFun heq 0) 0
  simp at h00

/-! ### 5. Unclipped Eigenvalue Formulas Leave the Cone (L299–300, L326–327) -/

/-- When all coherency eigenvalues are negative (`a = ![-1, -1, -1, -1]`), the unclipped formula
`![a 0, 0, 0, 0]` fails PSD and non-depolarising membership, whereas `nonDepolFilterSpectrum`
returns `0` and is optimal. -/
theorem nonDepol_unclipped_not_mem :
    let M := -idealDepolariser 2
    let a : Fin 4 → ℝ := ![-1, -1, -1, -1]
    cloudeTransform M =
        star ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
          diagonal (fun i ↦ (a i : ℂ)) *
          ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) ∧
      Antitone a ∧
      ¬IsMuellerMatrix (invUnitaryDiag 1 ![a 0, 0, 0, 0]) ∧
      nonDepolFilterSpectrum a = 0 := by
  intro M a
  have hTM : cloudeTransform M =
      star ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
        diagonal (fun i ↦ (a i : ℂ)) *
        ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [map_neg, cloudeTransform_idealDepolariser]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a]
  have ha : Antitone a := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hnot : ¬IsMuellerMatrix (invUnitaryDiag 1 ![a 0, 0, 0, 0]) := by
    rw [isMuellerMatrix_iff_posSemidef, cloudeTransform_invUnitaryDiag]
    intro hPSD
    have h00 := hPSD.diag_nonneg (i := 0)
    simp [a] at h00
    norm_num at h00
  have hzero : nonDepolFilterSpectrum a = 0 := by
    ext i; fin_cases i <;> simp [nonDepolFilterSpectrum_apply, a]
  exact ⟨hTM, ha, hnot, hzero⟩

/-- When `(a 1 + a 2 + a 3) / 3 < 0` (`a = ![2, -1, -1, -1]`), the unclipped spectrum
`![a 0, c, c, c]` lies outside `depolNondepolSpectrumSet` and outside `muellerCone`, whereas
`depolNondepolFilterSpectrum a = ![2, 0, 0, 0]` lies in `depolNondepolSpectrumSet`. -/
theorem depolNondepol_unclipped_not_mem :
    let a : Fin 4 → ℝ := ![2, -1, -1, -1]
    let c : ℝ := (a 1 + a 2 + a 3) / 3
    Antitone a ∧
      ![a 0, c, c, c] ∉ depolNondepolSpectrumSet ∧
      ¬IsMuellerMatrix (invUnitaryDiag 1 ![a 0, c, c, c]) ∧
      depolNondepolFilterSpectrum a = ![2, 0, 0, 0] := by
  intro a c
  have ha : Antitone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢ <;> norm_num
  have hc : c = -1 := by simp [c, a]; norm_num
  have hnot_E : ![a 0, c, c, c] ∉ depolNondepolSpectrumSet := by
    rw [mem_depolNondepolSpectrumSet_iff]
    intro h
    have h1 : 0 ≤ c := by simpa using h.2.2.2
    linarith
  have hnot_M : ¬IsMuellerMatrix (invUnitaryDiag 1 ![a 0, c, c, c]) := by
    rw [isMuellerMatrix_iff_posSemidef, cloudeTransform_invUnitaryDiag]
    intro hPSD
    have h11 := hPSD.diag_nonneg (i := 1)
    simp [hc] at h11
    norm_num at h11
  have hfilt : depolNondepolFilterSpectrum a = ![2, 0, 0, 0] := by
    ext i
    fin_cases i <;> simp [depolNondepolFilterSpectrum_apply, a] <;> norm_num
  exact ⟨ha, hnot_E, hnot_M, hfilt⟩

/-! ### 6. Dimension Formula `4k - k²` (L391) and Quadratic Entry `F(x)₀₀` (L409) -/

/-- Discrepancy at L391: the printed formula `4 * k - k ^ 2` gives `3` at `k = 1`, whereas the
true real dimension of the rank-1 quotient manifold is `8 * 1 - 1 ^ 2 = 7`. -/
theorem dimension_formula_four_k_sub_sq_ne_seven :
    (4 * 1 - 1 ^ 2 : ℕ) ≠
      Module.finrank ℝ (Matrix (Fin 4) (Fin 1) ℂ) -
        Module.finrank ℝ (skewHermitianSubmodule 1) ∧
      Module.finrank ℝ (Matrix (Fin 4) (Fin 1) ℂ) -
        Module.finrank ℝ (skewHermitianSubmodule 1) = 7 := by
  rw [finrank_real_complex_mat_sub_skewHermitian 1]
  decide

/-- Discrepancy at L409: on a unit coordinate vector `e₀₀₀` (`‖e₀₀₀‖² = 1`),
`quadraticMuellerMap 1 e₀₀₀ 0 0 = 1 / 2 ≠ 1`. -/
theorem quadratic_map_upper_left_half_norm_sq :
    let x : Fin 2 → Fin 4 → Fin 1 → ℝ := fun s i j ↦ if s = 0 ∧ i = 0 ∧ j = 0 then 1 else 0
    (∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin 1, x s i j ^ 2) = 1 ∧
      quadraticMuellerMap 1 x 0 0 = 1 / 2 ∧
      quadraticMuellerMap 1 x 0 0 ≠ 1 := by
  intro x
  have hnorm : (∑ s : Fin 2, ∑ i : Fin 4, ∑ j : Fin 1, x s i j ^ 2) = 1 := by
    refine (Finset.sum_eq_single 0 (fun s _ hs ↦ ?_) (by simp)).trans ?_
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [x, hs]
    · refine (Finset.sum_eq_single 0 (fun i _ hi ↦ ?_) (by simp)).trans ?_
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [x, hi]
      · simp [x]
  have hval : quadraticMuellerMap 1 x 0 0 = 1 / 2 := by
    rw [quadraticMuellerMap_zero_zero, hnorm, mul_one]
  exact ⟨hnorm, hval, by rw [hval]; norm_num⟩

end

end Papers.arxiv_1910_12653

end
