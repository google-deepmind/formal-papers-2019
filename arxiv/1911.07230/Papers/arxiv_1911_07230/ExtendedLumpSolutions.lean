/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen-Hui Zhu, Jian-Guo Liu, "Stripe solitons
   and lump solutions to a generalized (3 + 1)-dimensional B-type Kadomtsev-Petviashvili
   equation with variable coefficients in fluid dynamics", arXiv:1911.07230 (revised
   2021-03-30), https://arxiv.org/abs/1911.07230, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125198. Original paper copyright (c) 2021 Wen-Hui Zhu
   and Jian-Guo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07230.BilinearForm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Extended Lump Solutions (Cases (V)–(VII)) for the Variable-Coefficient (3 + 1)-D BKP Equation

Formalizes Cases (V), (VI), and (VII) (Eqs. (9)–(11)) of the quadratic two-wave lump ansatz for
the generalized `(3 + 1)`-dimensional variable-coefficient B-type Kadomtsev–Petviashvili (BKP)
equation (Eq. (1)), proving that each family solves the expanded bilinear BKP equation (Eq. (3))
and, via the Cole–Hopf logarithmic transformation `u = (6 / ρ) (ln ξ)_x`, yields exact lump
solutions of Eq. (1) on positivity domains, together with global positivity theorems when `0 < ϑ₅`
and concrete non-degenerate intended-domain witnesses.

## Main declarations

* `Papers.arxiv_1911_07230.lumpCaseVTheta4`, `Papers.arxiv_1911_07230.lumpCaseVTheta9`,
  `Papers.arxiv_1911_07230.lumpCaseVTau`:
  temporal phase functions and quadratic two-wave `ξ`-function for Case (V) (Eq. (9)).
* `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseV`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseV_solves_bkp`:
  verification that Case (V) solves Eq. (3) globally on `ℝ⁴` and Eq. (1) on positivity domains.
* `Papers.arxiv_1911_07230.lumpCaseVITheta8`, `Papers.arxiv_1911_07230.lumpCaseVITheta4`,
  `Papers.arxiv_1911_07230.lumpCaseVITheta9`, `Papers.arxiv_1911_07230.lumpCaseVIACoeff`,
  `Papers.arxiv_1911_07230.lumpCaseVITau`:
  wave-number constraint, temporal phase functions, variable coefficient `a(t)`, and quadratic
  two-wave `ξ`-function for Case (VI) (Eq. (10)).
* `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseVI`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseVI_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpCaseVITau_pos_of_theta5_pos`:
  verification that Case (VI) solves Eq. (3) and Eq. (1), with global positivity when `0 < ϑ₅`.
* `Papers.arxiv_1911_07230.lumpCaseVIITheta7`, `Papers.arxiv_1911_07230.lumpCaseVIITheta4`,
  `Papers.arxiv_1911_07230.lumpCaseVIITheta9`, `Papers.arxiv_1911_07230.lumpCaseVIIACoeff`,
  `Papers.arxiv_1911_07230.lumpCaseVIITau`:
  wave-number constraint, temporal phase functions, variable coefficient `a(t)`, and quadratic
  two-wave `ξ`-function for Case (VII) (Eq. (11)).
* `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpCaseVII`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpCaseVII_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpCaseVIITau_pos_of_theta5_pos`:
  verification that Case (VII) solves Eq. (3) and Eq. (1), with global positivity when `0 < ϑ₅`.
* `Papers.arxiv_1911_07230.lumpCaseV_witness_nondegenerate`,
  `Papers.arxiv_1911_07230.lumpCaseVI_witness_nondegenerate`,
  `Papers.arxiv_1911_07230.lumpCaseVII_witness_nondegenerate`:
  concrete non-degenerate intended-domain witnesses satisfying all denominator hypotheses,
  positivity, nonzero `a(t)`, and Eq. (1).

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30).
* Eq. (9) (Case (V)): `lumpCaseVTheta4`, `lumpCaseVTheta9`, `lumpCaseVTau`,
  `isExpandedBilinearBkpOn_lumpCaseV`, `coleHopfTransform_lumpCaseV_solves_bkp`.
* Eq. (10) (Case (VI)): `lumpCaseVITheta8`, `lumpCaseVITheta4`, `lumpCaseVITheta9`,
  `lumpCaseVIACoeff`, `lumpCaseVITau`, `isExpandedBilinearBkpOn_lumpCaseVI`,
  `coleHopfTransform_lumpCaseVI_solves_bkp`, `lumpCaseVITau_pos_of_theta5_pos`.
* Eq. (11) (Case (VII)): `lumpCaseVIITheta7`, `lumpCaseVIITheta4`, `lumpCaseVIITheta9`,
  `lumpCaseVIIACoeff`, `lumpCaseVIITau`, `isExpandedBilinearBkpOn_lumpCaseVII`,
  `coleHopfTransform_lumpCaseVII_solves_bkp`, `lumpCaseVIITau_pos_of_theta5_pos`.

## Formalization notes

In `JMAA-18-3844R1-revised.tex`, Eqs. (9)–(11) omit the auxiliary non-vanishing denominator
hypotheses `ϑ₆ ≠ 0` in Case (V), `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0`
in Case (VI), and
`(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ +`
`ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆) ≠ 0` in Case (VII); these are included here and documented with
counterexamples in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

open Filter Set Topology
open scoped ContDiff Interval

/-! ### 1. Private Calculus and Cole–Hopf Helpers -/

private lemma hasDerivAt_integral_add {g : ℝ → ℝ} (hg : Continuous g) (η t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ η + ∫ s in (1 : ℝ)..r, g s) (g t) t :=
  primitive_hasDerivAt_of_continuous hg η t

private lemma hasDerivAt_integral_sub {g : ℝ → ℝ} (hg : Continuous g) (η t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ η - ∫ s in (1 : ℝ)..r, g s) (-g t) t := by
  have hd : HasDerivAt (fun r : ℝ ↦ η - (0 + ∫ s in (1 : ℝ)..r, g s)) (0 - g t) t :=
    (hasDerivAt_const t η).sub (primitive_hasDerivAt_of_continuous hg 0 t)
  simpa using hd

private lemma contDiff1_integral_add {g : ℝ → ℝ} (hg : Continuous g) (η : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ η + ∫ s in (1 : ℝ)..r, g s) := by
  simpa using contDiff_primitive (k := 0) (contDiff_zero.mpr hg) η

private lemma contDiff1_integral_sub {g : ℝ → ℝ} (hg : Continuous g) (η : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ η - ∫ s in (1 : ℝ)..r, g s) := by
  have hcd := (contDiff_const (c := η)).sub (contDiff_primitive (k := 0) (contDiff_zero.mpr hg) 0)
  simpa using hcd

private lemma cancel_two_factors {N M D A Q u C : ℝ} (hD : D ≠ 0) (hu : u ≠ 0) (hC : C ≠ 0)
    (heq : 12 * N * A * (-Q) * C = -4 * M * D * u) :
    12 * (N / D) * A * (-Q / u) = -4 * M / C := by
  rw [eq_div_iff hC]
  apply mul_right_cancel₀ hD
  apply mul_right_cancel₀ hu
  calc
    12 * (N / D) * A * (-Q / u) * C * D * u
      = 12 * ((N / D) * D) * A * ((-Q / u) * u) * C := by ring
    _ = 12 * N * A * (-Q) * C := by rw [div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hu]
    _ = -4 * M * D * u := heq

/-! ### 2. Case (V) Quadratic Two-Wave Lump Solutions -/

/-- Temporal phase function `ϑ₄(t)` for Case (V). -/
@[expose] def lumpCaseVTheta4 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₉ - ∫ s in (1 : ℝ)..t,
    (ϑ₆ ^ 2 * ((ϑ₁ - ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₃ ^ 2) * b s)) /
      (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2)

theorem lumpCaseVTheta4_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b t =
      η₉ - ∫ s in (1 : ℝ)..t,
        (ϑ₆ ^ 2 * ((ϑ₁ - ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₃ ^ 2) * b s)) /
          (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2) := rfl

/-- Temporal phase function `ϑ₉(t)` for Case (V). -/
@[expose] def lumpCaseVTheta9 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₀ - ∫ s in (1 : ℝ)..t,
    ((ϑ₁ ^ 2 + ϑ₃ ^ 2) * ϑ₆ * (ϑ₂ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₃) * ϑ₆ ^ 2) * b s) /
      (ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁)

theorem lumpCaseVTheta9_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b t =
      η₁₀ - ∫ s in (1 : ℝ)..t,
        ((ϑ₁ ^ 2 + ϑ₃ ^ 2) * ϑ₆ * (ϑ₂ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₃) * ϑ₆ ^ 2) * b s) /
          (ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁) := rfl

/-- Quadratic two-wave `ξ`-function for Case (V). -/
@[expose] def lumpCaseVTau (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ : ℝ) (b : ℝ → ℝ) (p : Spacetime) : ℝ :=
  quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-ϑ₁ * ϑ₂ / ϑ₆) (ϑ₃ * ϑ₆ / ϑ₁)
    (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b) (fun _ ↦ 0)
    (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b) p

theorem lumpCaseVTau_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ : ℝ) (b : ℝ → ℝ) (p : Spacetime) :
    lumpCaseVTau ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b p =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-ϑ₁ * ϑ₂ / ϑ₆) (ϑ₃ * ϑ₆ / ϑ₁)
        (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b) (fun _ ↦ 0)
        (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b) p := rfl

/-- Under non-vanishing denominator conditions and continuity of `b`, `lumpCaseVTau` solves the
expanded bilinear BKP equation globally on `ℝ⁴` for arbitrary `a`. -/
theorem isExpandedBilinearBkpOn_lumpCaseV (a b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ : ℝ)
    (hden : ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁ ≠ 0) (h6 : ϑ₆ ≠ 0)
    (hb : Continuous b) :
    IsExpandedBilinearBkpOn a b (lumpCaseVTau ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b) Set.univ := by
  have h1 : ϑ₁ ≠ 0 := by
    intro h0
    apply hden
    rw [h0]
    ring
  have hden4 : ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 ≠ 0 := by
    intro h0
    apply hden
    linear_combination ϑ₁ * h0
  rw [isExpandedBilinearBkpOn_iff]
  intro p _
  have h4 : HasDerivAt (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b)
      (-((ϑ₆ ^ 2 * ((ϑ₁ - ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₃ ^ 2) * b (coordT p))) /
        (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2))) (coordT p) :=
    hasDerivAt_integral_sub (by fun_prop) η₉ (coordT p)
  have h5 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (coordT p) := hasDerivAt_const (coordT p) 0
  have h9 : HasDerivAt (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b)
      (-(((ϑ₁ ^ 2 + ϑ₃ ^ 2) * ϑ₆ * (ϑ₂ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₃) * ϑ₆ ^ 2) * b (coordT p)) /
        (ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁))) (coordT p) :=
    hasDerivAt_integral_sub (by fun_prop) η₁₀ (coordT p)
  have htau : lumpCaseVTau ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-ϑ₁ * ϑ₂ / ϑ₆) (ϑ₃ * ϑ₆ / ϑ₁)
        (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b) (fun _ ↦ 0)
        (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b) :=
    funext (lumpCaseVTau_def ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b)
  rw [htau, expandedBilinearBkpResidual_quadraticAnsatz a b
    ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-ϑ₁ * ϑ₂ / ϑ₆) (ϑ₃ * ϑ₆ / ϑ₁)
    (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b) (fun _ ↦ 0)
    (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b) h4 h5 h9]
  generalize hζ : lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p = ζ
  generalize hς : lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b (coordT p) +
    ϑ₆ * coordX p + -ϑ₁ * ϑ₂ / ϑ₆ * coordY p + ϑ₃ * ϑ₆ / ϑ₁ * coordZ p = ς
  clear hζ hς
  have hden_eq : ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁ =
      ϑ₁ * (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2) := by ring
  have hden4' : ϑ₁ ^ 2 * ϑ₂ ^ 2 + ϑ₆ ^ 2 * (ϑ₁ + ϑ₃) ^ 2 ≠ 0 := by
    convert hden4 using 1
    ring
  rw [hden_eq]
  field_simp [h6, h1, hden4']
  ring

/-- Cole–Hopf transformation of `lumpCaseVTau` solves the variable-coefficient BKP equation at any
positivity point when `ρ ≠ 0` and `b` is continuous. -/
theorem coleHopfTransform_lumpCaseV_solves_bkp (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ : ℝ)
    (hden : ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁ ≠ 0) (h6 : ϑ₆ ≠ 0)
    (hb : Continuous b) {p : Spacetime}
    (hpos : 0 < lumpCaseVTau ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b p) :
    bkpResidual ρ a b (coleHopfTransform ρ (lumpCaseVTau ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ b)) p = 0 := by
  have h4 : ContDiff ℝ 1 (lumpCaseVTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ b) :=
    contDiff1_integral_sub (by fun_prop) η₉
  have h9 : ContDiff ℝ 1 (lumpCaseVTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₀ b) :=
    contDiff1_integral_sub (by fun_prop) η₁₀
  exact coleHopfTransform_quadraticAnsatz_solves_bkp ρ hρ a b ϑ₁ ϑ₂ ϑ₃ ϑ₆
    (-ϑ₁ * ϑ₂ / ϑ₆) (ϑ₃ * ϑ₆ / ϑ₁) h4 contDiff_const h9
    (isExpandedBilinearBkpOn_lumpCaseV a b ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₉ η₁₀ hden h6 hb) hpos

/-! ### 3. Case (VI) Quadratic Two-Wave Lump Solutions -/

/-- Wave-number parameter `ϑ₈` for Case (VI). -/
@[expose] def lumpCaseVITheta8 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ : ℝ) : ℝ :=
  -ϑ₂ * (ϑ₁ + ϑ₂ + ϑ₃) / ϑ₇ - ϑ₆ - ϑ₇

theorem lumpCaseVITheta8_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ : ℝ) :
    lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ =
      -ϑ₂ * (ϑ₁ + ϑ₂ + ϑ₃) / ϑ₇ - ϑ₆ - ϑ₇ := rfl

/-- Temporal phase function `ϑ₄(t)` for Case (VI). -/
@[expose] def lumpCaseVITheta4 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₁ + ∫ s in (1 : ℝ)..t,
    ((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 -
        (ϑ₁ ^ 2 - 2 * ϑ₂ * ϑ₁ - 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 - 2 * ϑ₆ ^ 2) * ϑ₇ ^ 2 +
        2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
        ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ - ϑ₃) * (ϑ₁ + ϑ₂ + ϑ₃)) * b s) /
      ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₂ ^ 2 + ϑ₇ ^ 2))

theorem lumpCaseVITheta4_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b t =
      η₁₁ + ∫ s in (1 : ℝ)..t,
        ((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 -
            (ϑ₁ ^ 2 - 2 * ϑ₂ * ϑ₁ - 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 - 2 * ϑ₆ ^ 2) * ϑ₇ ^ 2 +
            2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
            ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ - ϑ₃) * (ϑ₁ + ϑ₂ + ϑ₃)) * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₂ ^ 2 + ϑ₇ ^ 2)) := rfl

/-- Temporal phase function `ϑ₉(t)` for Case (VI). -/
@[expose] def lumpCaseVITheta9 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₂ + ∫ s in (1 : ℝ)..t,
    (((ϑ₂ + 2 * ϑ₃) * ϑ₇ ^ 4 + 2 * (-ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ ^ 3 +
        ϑ₂ * (-ϑ₁ ^ 2 + 2 * (ϑ₂ + ϑ₃) * ϑ₁ + 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 + 2 * ϑ₆ ^ 2 +
          4 * ϑ₂ * ϑ₃) * ϑ₇ ^ 2 +
        2 * ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ +
        ϑ₂ ^ 3 * (ϑ₁ + ϑ₂ + ϑ₃) ^ 2) * b s) /
      ((ϑ₁ + ϑ₂ + ϑ₃) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2))

theorem lumpCaseVITheta9_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b t =
      η₁₂ + ∫ s in (1 : ℝ)..t,
        (((ϑ₂ + 2 * ϑ₃) * ϑ₇ ^ 4 + 2 * (-ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ ^ 3 +
            ϑ₂ * (-ϑ₁ ^ 2 + 2 * (ϑ₂ + ϑ₃) * ϑ₁ + 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 + 2 * ϑ₆ ^ 2 +
              4 * ϑ₂ * ϑ₃) * ϑ₇ ^ 2 +
            2 * ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ +
            ϑ₂ ^ 3 * (ϑ₁ + ϑ₂ + ϑ₃) ^ 2) * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2)) := rfl

/-- Variable coefficient `a(t)` determined by Case (VI). -/
@[expose] def lumpCaseVIACoeff (ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  -((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 + 2 * (ϑ₆ ^ 2 + ϑ₂ * (ϑ₁ + ϑ₂)) * ϑ₇ ^ 2 +
      2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
      ϑ₂ ^ 2 * (2 * ϑ₁ ^ 2 + 2 * ϑ₂ * ϑ₁ + ϑ₂ ^ 2)) * ϑ₅ * b t) /
    (3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) * (ϑ₂ ^ 2 + ϑ₇ ^ 2))

theorem lumpCaseVIACoeff_def (ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b t =
      -((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 + 2 * (ϑ₆ ^ 2 + ϑ₂ * (ϑ₁ + ϑ₂)) * ϑ₇ ^ 2 +
          2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
          ϑ₂ ^ 2 * (2 * ϑ₁ ^ 2 + 2 * ϑ₂ * ϑ₁ + ϑ₂ ^ 2)) * ϑ₅ * b t) /
        (3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) * (ϑ₂ ^ 2 + ϑ₇ ^ 2)) := rfl

/-- Quadratic two-wave `ξ`-function for Case (VI). -/
@[expose] def lumpCaseVITau (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ : ℝ) (b : ℝ → ℝ) (p : Spacetime) : ℝ :=
  quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ (lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇)
    (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b) (fun _ ↦ ϑ₅)
    (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b) p

theorem lumpCaseVITau_def (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ : ℝ) (b : ℝ → ℝ) (p : Spacetime) :
    lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b p =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ (lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇)
        (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b) (fun _ ↦ ϑ₅)
        (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b) p := rfl

/-- Whenever `0 < ϑ₅`, `lumpCaseVITau` is strictly positive everywhere on `ℝ⁴`. -/
theorem lumpCaseVITau_pos_of_theta5_pos (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ : ℝ)
    (h5 : 0 < ϑ₅) (b : ℝ → ℝ) (p : Spacetime) :
    0 < lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b p := by
  rw [lumpCaseVITau_def, quadraticAnsatzXi_def]
  positivity

/-- Under non-vanishing denominator conditions and continuity of `b`, `lumpCaseVITau` solves the
expanded bilinear BKP equation globally on `ℝ⁴` for `a = lumpCaseVIACoeff`. -/
theorem isExpandedBilinearBkpOn_lumpCaseVI (b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ : ℝ)
    (h7 : ϑ₇ ≠ 0) (hden : (ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0)
    (hb : Continuous b) :
    IsExpandedBilinearBkpOn (lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b) b
      (lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b) Set.univ := by
  have h123 : ϑ₁ + ϑ₂ + ϑ₃ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have h16 : ϑ₁ ^ 2 + ϑ₆ ^ 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have h1267 : ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇ ≠ 0 := right_ne_zero_of_mul hden
  have h27 : ϑ₂ ^ 2 + ϑ₇ ^ 2 ≠ 0 := by positivity
  rw [isExpandedBilinearBkpOn_iff]
  intro p _
  have h4 : HasDerivAt (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b)
      (((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 -
          (ϑ₁ ^ 2 - 2 * ϑ₂ * ϑ₁ - 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 - 2 * ϑ₆ ^ 2) * ϑ₇ ^ 2 +
          2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
          ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ - ϑ₃) * (ϑ₁ + ϑ₂ + ϑ₃)) * b (coordT p)) /
        ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₂ ^ 2 + ϑ₇ ^ 2))) (coordT p) :=
    hasDerivAt_integral_add (by fun_prop) η₁₁ (coordT p)
  have h5 : HasDerivAt (fun _ : ℝ ↦ ϑ₅) 0 (coordT p) := hasDerivAt_const (coordT p) ϑ₅
  have h9 : HasDerivAt (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b)
      ((((ϑ₂ + 2 * ϑ₃) * ϑ₇ ^ 4 + 2 * (-ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ ^ 3 +
          ϑ₂ * (-ϑ₁ ^ 2 + 2 * (ϑ₂ + ϑ₃) * ϑ₁ + 2 * ϑ₂ ^ 2 + ϑ₃ ^ 2 + 2 * ϑ₆ ^ 2 +
            4 * ϑ₂ * ϑ₃) * ϑ₇ ^ 2 +
          2 * ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ * ϑ₇ +
          ϑ₂ ^ 3 * (ϑ₁ + ϑ₂ + ϑ₃) ^ 2) * b (coordT p)) /
        ((ϑ₁ + ϑ₂ + ϑ₃) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2))) (coordT p) :=
    hasDerivAt_integral_add (by fun_prop) η₁₂ (coordT p)
  have htau : lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ (lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇)
        (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b) (fun _ ↦ ϑ₅)
        (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b) :=
    funext (lumpCaseVITau_def ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b)
  rw [htau, expandedBilinearBkpResidual_quadraticAnsatz
    (lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b) b ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ (lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇)
    (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b) (fun _ ↦ ϑ₅)
    (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b) h4 h5 h9]
  generalize hζ : lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p = ζ
  generalize hς : lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b (coordT p) +
    ϑ₆ * coordX p + ϑ₇ * coordY p + lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ * coordZ p = ς
  clear hζ hς
  have ha_term :
      12 * lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b (coordT p) *
          (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) =
        -4 * (ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 + 2 * (ϑ₆ ^ 2 + ϑ₂ * (ϑ₁ + ϑ₂)) * ϑ₇ ^ 2 +
          2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
          ϑ₂ ^ 2 * (2 * ϑ₁ ^ 2 + 2 * ϑ₂ * ϑ₁ + ϑ₂ ^ 2)) * ϑ₅ * b (coordT p) /
          (ϑ₂ ^ 2 + ϑ₇ ^ 2) := by
    have hd : 3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) * (ϑ₂ ^ 2 + ϑ₇ ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h16) h1267) h27
    rw [lumpCaseVIACoeff_def, mul_div_assoc', div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff hd h27]
    ring
  rw [ha_term, lumpCaseVITheta8_def]
  field_simp [h7, h123, h27]
  ring

/-- Cole–Hopf transformation of `lumpCaseVITau` solves the variable-coefficient BKP equation at
any positivity point when `ρ ≠ 0` and `b` is continuous. -/
theorem coleHopfTransform_lumpCaseVI_solves_bkp (ρ : ℝ) (hρ : ρ ≠ 0) (b : ℝ → ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ : ℝ)
    (h7 : ϑ₇ ≠ 0) (hden : (ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0)
    (hb : Continuous b) {p : Spacetime}
    (hpos : 0 < lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b p) :
    bkpResidual ρ (lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b) b
      (coleHopfTransform ρ (lumpCaseVITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ b)) p = 0 := by
  have h4 : ContDiff ℝ 1 (lumpCaseVITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₁ b) :=
    contDiff1_integral_add (by fun_prop) η₁₁
  have h9 : ContDiff ℝ 1 (lumpCaseVITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ η₁₂ b) :=
    contDiff1_integral_add (by fun_prop) η₁₂
  exact coleHopfTransform_quadraticAnsatz_solves_bkp ρ hρ
    (lumpCaseVIACoeff ϑ₁ ϑ₂ ϑ₅ ϑ₆ ϑ₇ b) b ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ (lumpCaseVITheta8 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇)
    h4 contDiff_const h9
    (isExpandedBilinearBkpOn_lumpCaseVI b ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ η₁₁ η₁₂ h7 hden hb) hpos

/-! ### 4. Case (VII) Quadratic Two-Wave Lump Solutions -/

/-- Wave-number parameter `ϑ₇` for Case (VII). -/
@[expose] def lumpCaseVIITheta7 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ : ℝ) : ℝ :=
  -ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) / ϑ₈ - ϑ₆ - ϑ₈

theorem lumpCaseVIITheta7_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ : ℝ) :
    lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ =
      -ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) / ϑ₈ - ϑ₆ - ϑ₈ := rfl

/-- Temporal phase function `ϑ₄(t)` for Case (VII). -/
@[expose] def lumpCaseVIITheta4 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₃ + ∫ s in (1 : ℝ)..t,
    (ϑ₈ ^ 4 * b s - ϑ₈ ^ 2 * ((ϑ₁ ^ 2 - ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s) +
        2 * ϑ₁ * ϑ₃ * ϑ₆ * ϑ₈ * b s) /
      ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2))

theorem lumpCaseVIITheta4_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b t =
      η₁₃ + ∫ s in (1 : ℝ)..t,
        (ϑ₈ ^ 4 * b s - ϑ₈ ^ 2 * ((ϑ₁ ^ 2 - ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s) +
            2 * ϑ₁ * ϑ₃ * ϑ₆ * ϑ₈ * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2)) := rfl

/-- Temporal phase function `ϑ₉(t)` for Case (VII). -/
@[expose] def lumpCaseVIITheta9 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₄ - ∫ s in (1 : ℝ)..t,
    (ϑ₈ * (ϑ₃ * ϑ₁ ^ 2 + 2 * ϑ₆ * ϑ₈ * ϑ₁ + ϑ₃ * (ϑ₃ ^ 2 - ϑ₆ ^ 2 + ϑ₈ ^ 2)) * b s) /
      ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2))

theorem lumpCaseVIITheta9_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b t =
      η₁₄ - ∫ s in (1 : ℝ)..t,
        (ϑ₈ * (ϑ₃ * ϑ₁ ^ 2 + 2 * ϑ₆ * ϑ₈ * ϑ₁ + ϑ₃ * (ϑ₃ ^ 2 - ϑ₆ ^ 2 + ϑ₈ ^ 2)) * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2)) := rfl

/-- Variable coefficient `a(t)` determined by Case (VII). -/
@[expose] def lumpCaseVIIACoeff (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  (ϑ₈ * (ϑ₃ ^ 4 + ϑ₁ ^ 2 * ϑ₃ ^ 2 + 2 * ϑ₁ * ϑ₆ * ϑ₈ * ϑ₃ + ϑ₈ ^ 4 +
      (2 * ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₈ ^ 2) * b t * ϑ₅) /
    (3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₃ ^ 2 + ϑ₈ ^ 2) *
      (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆))

theorem lumpCaseVIIACoeff_def (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b t =
      (ϑ₈ * (ϑ₃ ^ 4 + ϑ₁ ^ 2 * ϑ₃ ^ 2 + 2 * ϑ₁ * ϑ₆ * ϑ₈ * ϑ₃ + ϑ₈ ^ 4 +
          (2 * ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₈ ^ 2) * b t * ϑ₅) /
        (3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₃ ^ 2 + ϑ₈ ^ 2) *
          (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆)) := rfl

/-- Quadratic two-wave `ξ`-function for Case (VII). -/
@[expose] def lumpCaseVIITau (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ : ℝ) (b : ℝ → ℝ) (p : Spacetime) : ℝ :=
  quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) ϑ₈
    (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b) (fun _ ↦ ϑ₅)
    (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b) p

theorem lumpCaseVIITau_def (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ : ℝ) (b : ℝ → ℝ) (p : Spacetime) :
    lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b p =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) ϑ₈
        (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b) (fun _ ↦ ϑ₅)
        (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b) p := rfl

/-- Whenever `0 < ϑ₅`, `lumpCaseVIITau` is strictly positive everywhere on `ℝ⁴`. -/
theorem lumpCaseVIITau_pos_of_theta5_pos (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ : ℝ)
    (h5 : 0 < ϑ₅) (b : ℝ → ℝ) (p : Spacetime) :
    0 < lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b p := by
  rw [lumpCaseVIITau_def, quadraticAnsatzXi_def]
  positivity

/-- Under non-vanishing denominator conditions and continuity of `b`, `lumpCaseVIITau` solves the
expanded bilinear BKP equation globally on `ℝ⁴` for `a = lumpCaseVIIACoeff`. -/
theorem isExpandedBilinearBkpOn_lumpCaseVII (b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ : ℝ)
    (h8 : ϑ₈ ≠ 0)
    (hden : (ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) *
      (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆) ≠ 0)
    (hb : Continuous b) :
    IsExpandedBilinearBkpOn (lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b) b
      (lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b) Set.univ := by
  have h123 : ϑ₁ + ϑ₂ + ϑ₃ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have h16 : ϑ₁ ^ 2 + ϑ₆ ^ 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hden)
  have hquad : ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆ ≠ 0 :=
    right_ne_zero_of_mul hden
  have h38 : ϑ₃ ^ 2 + ϑ₈ ^ 2 ≠ 0 := by positivity
  rw [isExpandedBilinearBkpOn_iff]
  intro p _
  have h4 : HasDerivAt (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b)
      ((ϑ₈ ^ 4 * b (coordT p) - ϑ₈ ^ 2 * ((ϑ₁ ^ 2 - ϑ₃ ^ 2 - ϑ₆ ^ 2) * b (coordT p)) +
          2 * ϑ₁ * ϑ₃ * ϑ₆ * ϑ₈ * b (coordT p)) /
        ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2))) (coordT p) :=
    hasDerivAt_integral_add (by fun_prop) η₁₃ (coordT p)
  have h5 : HasDerivAt (fun _ : ℝ ↦ ϑ₅) 0 (coordT p) := hasDerivAt_const (coordT p) ϑ₅
  have h9 : HasDerivAt (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b)
      (-((ϑ₈ * (ϑ₃ * ϑ₁ ^ 2 + 2 * ϑ₆ * ϑ₈ * ϑ₁ + ϑ₃ * (ϑ₃ ^ 2 - ϑ₆ ^ 2 + ϑ₈ ^ 2)) *
          b (coordT p)) /
        ((ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃ ^ 2 + ϑ₈ ^ 2)))) (coordT p) :=
    hasDerivAt_integral_sub (by fun_prop) η₁₄ (coordT p)
  have htau : lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) ϑ₈
        (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b) (fun _ ↦ ϑ₅)
        (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b) :=
    funext (lumpCaseVIITau_def ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b)
  rw [htau, expandedBilinearBkpResidual_quadraticAnsatz
    (lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b) b ϑ₁ ϑ₂ ϑ₃ ϑ₆
    (lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) ϑ₈
    (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b) (fun _ ↦ ϑ₅)
    (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b) h4 h5 h9]
  generalize hζ : lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p = ζ
  generalize hς : lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b (coordT p) +
    ϑ₆ * coordX p + lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ * coordY p + ϑ₈ * coordZ p = ς
  clear hζ hς
  have ha_term :
      12 * lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b (coordT p) *
          (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) =
        -4 * (ϑ₃ ^ 4 + ϑ₁ ^ 2 * ϑ₃ ^ 2 + 2 * ϑ₁ * ϑ₆ * ϑ₈ * ϑ₃ + ϑ₈ ^ 4 +
          (2 * ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₈ ^ 2) * b (coordT p) * ϑ₅ / (ϑ₃ ^ 2 + ϑ₈ ^ 2) := by
    rw [lumpCaseVIIACoeff_def, lumpCaseVIITheta7_def]
    have h1267 :
        ϑ₁ * ϑ₂ + ϑ₆ * (-ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) / ϑ₈ - ϑ₆ - ϑ₈) =
          -(ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆) / ϑ₈ := by
      field_simp [h8]
      ring
    have hD :
        3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₃ ^ 2 + ϑ₈ ^ 2) *
          (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h16) h38) hquad
    rw [h1267]
    rw [show -4 * (ϑ₃ ^ 4 + ϑ₁ ^ 2 * ϑ₃ ^ 2 + 2 * ϑ₁ * ϑ₆ * ϑ₈ * ϑ₃ + ϑ₈ ^ 4 +
        (2 * ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₈ ^ 2) * b (coordT p) * ϑ₅ =
      -4 * ((ϑ₃ ^ 4 + ϑ₁ ^ 2 * ϑ₃ ^ 2 + 2 * ϑ₁ * ϑ₆ * ϑ₈ * ϑ₃ + ϑ₈ ^ 4 +
        (2 * ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₈ ^ 2) * b (coordT p) * ϑ₅) by ring]
    refine cancel_two_factors hD h8 h38 ?_
    ring
  rw [ha_term, lumpCaseVIITheta7_def]
  field_simp [h8, h123, h38]
  ring

/-- Cole–Hopf transformation of `lumpCaseVIITau` solves the variable-coefficient BKP equation at
any positivity point when `ρ ≠ 0` and `b` is continuous. -/
theorem coleHopfTransform_lumpCaseVII_solves_bkp (ρ : ℝ) (hρ : ρ ≠ 0) (b : ℝ → ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ : ℝ)
    (h8 : ϑ₈ ≠ 0)
    (hden : (ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) *
      (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆) ≠ 0)
    (hb : Continuous b) {p : Spacetime}
    (hpos : 0 < lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b p) :
    bkpResidual ρ (lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b) b
      (coleHopfTransform ρ (lumpCaseVIITau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ b)) p = 0 := by
  have h4 : ContDiff ℝ 1 (lumpCaseVIITheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₃ b) :=
    contDiff1_integral_add (by fun_prop) η₁₃
  have h9 : ContDiff ℝ 1 (lumpCaseVIITheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈ η₁₄ b) :=
    contDiff1_integral_sub (by fun_prop) η₁₄
  exact coleHopfTransform_quadraticAnsatz_solves_bkp ρ hρ
    (lumpCaseVIIACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ b) b ϑ₁ ϑ₂ ϑ₃ ϑ₆
    (lumpCaseVIITheta7 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₈) ϑ₈ h4 contDiff_const h9
    (isExpandedBilinearBkpOn_lumpCaseVII b ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₈ η₁₃ η₁₄ h8 hden hb) hpos

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate intended-domain witness for Case (V) with `ρ = 1`, `a(t) = 1`, `b(t) = 1`,
`(ϑ₁, ϑ₂, ϑ₃, ϑ₆, η₉, η₁₀) = (1, 1, 1, 1, 0, 0)`, and `p = (1, 0, 0, 1)`. -/
theorem lumpCaseV_witness_nondegenerate :
    let a : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun _ ↦ 1
    let ξ : Spacetime → ℝ := lumpCaseVTau 1 1 1 1 0 0 b
    let p : Spacetime := mkSpacetime 1 0 0 1
    (1 : ℝ) ^ 2 * 1 ^ 3 + (1 + 1) ^ 2 * 1 ^ 2 * 1 ≠ 0 ∧
      a (coordT p) ≠ 0 ∧
      0 < ξ p ∧
      bkpResidual 1 a b (coleHopfTransform 1 ξ) p = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · have hpos : 0 < lumpCaseVTau 1 1 1 1 0 0 (fun _ ↦ 1) (mkSpacetime 1 0 0 1) := by
      rw [lumpCaseVTau_def, quadraticAnsatzXi_def, lumpCaseVTheta4_def, lumpCaseVTheta9_def]
      simp [intervalIntegral.integral_same]
    exact hpos
  · have hpos : 0 < lumpCaseVTau 1 1 1 1 0 0 (fun _ ↦ 1) (mkSpacetime 1 0 0 1) := by
      rw [lumpCaseVTau_def, quadraticAnsatzXi_def, lumpCaseVTheta4_def, lumpCaseVTheta9_def]
      simp [intervalIntegral.integral_same]
    exact coleHopfTransform_lumpCaseV_solves_bkp 1 one_ne_zero (fun _ ↦ 1) (fun _ ↦ 1)
      1 1 1 1 0 0 (by norm_num) one_ne_zero continuous_const hpos

/-- Non-degenerate intended-domain witness for Case (VI) with `ρ = 1`, `b(t) = 1`, and
`(ϑ₁, ϑ₂, ϑ₃, ϑ₅, ϑ₆, ϑ₇, η₁₁, η₁₂) = (2, 1, 1, 1, -1, 1, 0, 0)`, establishing all denominator
conditions, nonzero `a(t)`, global positivity of `ξ`, and Eq. (1) everywhere on `ℝ⁴`. -/
theorem lumpCaseVI_witness_nondegenerate :
    let b : ℝ → ℝ := fun _ ↦ 1
    let a : ℝ → ℝ := lumpCaseVIACoeff 2 1 1 (-1) 1 b
    let ξ : Spacetime → ℝ := lumpCaseVITau 2 1 1 1 (-1) 1 0 0 b
    ((2 : ℝ) + 1 + 1) * (2 ^ 2 + (-1) ^ 2) * (2 * 1 + (-1) * 1) ≠ 0 ∧
      (∀ t : ℝ, a t ≠ 0) ∧
      (∀ p : Spacetime, 0 < ξ p) ∧
      (∀ p : Spacetime, bkpResidual 1 a b (coleHopfTransform 1 ξ) p = 0) := by
  dsimp only
  refine ⟨by norm_num, fun t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [lumpCaseVIACoeff_def]
    norm_num
  · exact lumpCaseVITau_pos_of_theta5_pos 2 1 1 1 (-1) 1 0 0 zero_lt_one (fun _ ↦ 1) p
  · exact coleHopfTransform_lumpCaseVI_solves_bkp 1 one_ne_zero (fun _ ↦ 1)
      2 1 1 1 (-1) 1 0 0 one_ne_zero (by norm_num) continuous_const
      (lumpCaseVITau_pos_of_theta5_pos 2 1 1 1 (-1) 1 0 0 zero_lt_one (fun _ ↦ 1) p)

/-- Non-degenerate intended-domain witness for Case (VII) with `ρ = 1`, `b(t) = 1`, and
`(ϑ₁, ϑ₂, ϑ₃, ϑ₅, ϑ₆, ϑ₈, η₁₃, η₁₄) = (2, 1, 1, 1, -1, 1, 0, 0)`, establishing all denominator
conditions, nonzero `a(t)`, global positivity of `ξ`, and Eq. (1) everywhere on `ℝ⁴`. -/
theorem lumpCaseVII_witness_nondegenerate :
    let b : ℝ → ℝ := fun _ ↦ 1
    let a : ℝ → ℝ := lumpCaseVIIACoeff 2 1 1 1 (-1) 1 b
    let ξ : Spacetime → ℝ := lumpCaseVIITau 2 1 1 1 (-1) 1 0 0 b
    ((2 : ℝ) + 1 + 1) * (2 ^ 2 + (-1) ^ 2) *
        ((-1) * 1 ^ 2 + ((-1) ^ 2 - 2 * 1) * 1 + 1 * (2 + 1 + 1) * (-1)) ≠ 0 ∧
      (∀ t : ℝ, a t ≠ 0) ∧
      (∀ p : Spacetime, 0 < ξ p) ∧
      (∀ p : Spacetime, bkpResidual 1 a b (coleHopfTransform 1 ξ) p = 0) := by
  dsimp only
  refine ⟨by norm_num, fun t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [lumpCaseVIIACoeff_def]
    norm_num
  · exact lumpCaseVIITau_pos_of_theta5_pos 2 1 1 1 (-1) 1 0 0 zero_lt_one (fun _ ↦ 1) p
  · exact coleHopfTransform_lumpCaseVII_solves_bkp 1 one_ne_zero (fun _ ↦ 1)
      2 1 1 1 (-1) 1 0 0 one_ne_zero (by norm_num) continuous_const
      (lumpCaseVIITau_pos_of_theta5_pos 2 1 1 1 (-1) 1 0 0 zero_lt_one (fun _ ↦ 1) p)

end Papers.arxiv_1911_07230
