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

/-!
# Side-Condition Disproofs and Counterexamples for the Variable-Coefficient (3 + 1)-D BKP Paper

Formalizes compiling Lean disproofs and concrete counterexamples for the five statement
discrepancies and branch-cut singularities identified in
`JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30):

1. **Erratum 1 (Section 2, Case (III), Eq. (7))**: The stated side condition
   `ϑ₁ * ((ϑ₁ + ϑ₂)^2 * ϑ₆^3 + ϑ₁^2 * ϑ₃^2 * ϑ₆) ≠ 0` omits `ϑ₂ * (ϑ₁^2 + ϑ₆^2) ≠ 0`. At
   `(ϑ₁, ϑ₂, ϑ₃, ϑ₅, ϑ₆) = (1, 0, 1, 1, 1)`, the stated side condition holds (`2 ≠ 0`), yet the
   denominator of `a(t)` vanishes (`= 0`) and, for `b(t) = 1`, no function `a : ℝ → ℝ` makes the
   quadratic ansatz satisfy Eq. (3) at `(0, 0, 0, 1)`.
2. **Erratum 2 (Section 2, Case (V), Eq. (9))**: The stated side condition
   `ϑ₂^2 * ϑ₁^3 + (ϑ₁ + ϑ₃)^2 * ϑ₆^2 * ϑ₁ ≠ 0` omits `ϑ₆ ≠ 0`. At
   `(ϑ₁, ϑ₂, ϑ₃, ϑ₆) = (1, 1, 0, 0)`, the stated side condition holds (`1 ≠ 0`), yet `ϑ₆ = 0`
   causes division by zero in `ϑ₇ = -ϑ₁ * ϑ₂ / ϑ₆` and, for every real choice of `(ϑ₇, ϑ₈)` and
   every coefficient function `a : ℝ → ℝ` with `a 1 ≠ 0`, the quadratic ansatz with `η₉ = η₁₀ = 0`
   and `b = 1` fails Eq. (3) at `(0, 0, 0, 1)`.
3. **Erratum 3 (Section 2, Case (VI), Eq. (10))**: The stated side condition `ϑ₇ ≠ 0` omits
   `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0`. At
   `(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₇) = (1, -1, 0, 1, 1)`, `ϑ₇ = 1 ≠ 0` holds, yet both the denominator of
   `ϑ₄(t), ϑ₉(t)` and the denominator of `a(t)` vanish; moreover, at
   `(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₇) = (1, -1, 1, 1, 1)` where `ϑ₄(t), ϑ₉(t)` are well-defined, `a(t)` still
   divides by zero and no `a : ℝ → ℝ` makes the ansatz satisfy Eq. (3) at `(0, 0, 0, 1)`.
4. **Erratum 4 (Section 2, Case (VII), Eq. (11))**: The stated side condition `ϑ₈ ≠ 0` omits
   `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₆ * ϑ₈^2 + (ϑ₆^2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆)`
   nonzero. At `(1, -1, 0, 1, 1)`, `ϑ₈ = 1 ≠ 0` holds while `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃^2 + ϑ₈^2) = 0`;
   at `(1, 1, -1, 1, 1)`, `ϑ₈ = 1 ≠ 0` and `ϑ₁ + ϑ₂ + ϑ₃ = 1 ≠ 0` hold while the cubic factor in
   the denominator of `a(t)` vanishes and no `a : ℝ → ℝ` solves Eq. (3) at `(0, 0, 0, 1)`.
5. **Erratum 5 (Section 3, Eq. (15) & Eq. (17))**: At the paper's benchmark parameters Eq. (17)
   (`ϑ₁ = 3, ϑ₂ = -1, ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0, ε₁ = 1`), the two inner radicands inside
   `[...]^{0.5}` in Eq. (15) evaluate to `-88 < 0` and `-9 < 0`, so literal `Real.sqrt`
   evaluation gives `0 / 0 = 0` for `ϑ₆` instead of the true cancelled real value `√(88 / 27)`.

## Main declarations

* `Papers.arxiv_1911_07230.caseIII_stated_side_condition_insufficient`:
  disproof that the stated side condition of Case (III) (Eq. (7)) suffices without
  `ϑ₂ * (ϑ₁^2 + ϑ₆^2) ≠ 0`.
* `Papers.arxiv_1911_07230.caseV_stated_side_condition_insufficient`:
  disproof that the stated side condition of Case (V) (Eq. (9)) suffices without `ϑ₆ ≠ 0`.
* `Papers.arxiv_1911_07230.caseVI_stated_side_condition_insufficient`:
  disproof that `ϑ₇ ≠ 0` suffices for Case (VI) (Eq. (10)) without
  `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0`.
* `Papers.arxiv_1911_07230.caseVII_stated_side_condition_insufficient`:
  disproof that `ϑ₈ ≠ 0` suffices for Case (VII) (Eq. (11)) without
  `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₆ * ϑ₈^2 + (ϑ₆^2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆)`
  nonzero.
* `Papers.arxiv_1911_07230.eq15_real_sqrt_fails_at_eq17`:
  disproof showing literal `Real.sqrt` evaluation of Eq. (15) at the benchmark parameters Eq. (17)
  evaluates two negative radicands (`-88` and `-9`) to `0 / 0 = 0` instead of `√(88 / 27)`.

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30).
* Section 2, Case (III), Eq. (7), line 143: `caseIII_stated_side_condition_insufficient`.
* Section 2, Case (V), Eq. (9), line 165: `caseV_stated_side_condition_insufficient`.
* Section 2, Case (VI), Eq. (10), line 179: `caseVI_stated_side_condition_insufficient`.
* Section 2, Case (VII), Eq. (11), line 195: `caseVII_stated_side_condition_insufficient`.
* Section 3, Eq. (15) & Eq. (17), lines 286–303 & 339–342: `eq15_real_sqrt_fails_at_eq17`.

## Formalization notes

All five items above are statement discrepancies or branch-cut singularities in the source
manuscript and are documented in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

private lemma hasDerivAt_const_add_const_integral (η c t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ η + ∫ _s in (1 : ℝ)..r, c) c t :=
  primitive_hasDerivAt_of_continuous (continuous_const (y := c)) η t

private lemma hasDerivAt_const_sub_const_integral (η c t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ η - ∫ _s in (1 : ℝ)..r, c) (-c) t := by
  convert (hasDerivAt_const t η).sub
    (primitive_hasDerivAt_of_continuous (continuous_const (y := c)) 0 t) using 1
  · ext r
    simp
  · ring

/-! ### 1. Erratum 1: Omitted `ϑ₂ * (ϑ₁^2 + ϑ₆^2) ≠ 0` in Case (III) -/

/-- Counterexample showing that the stated non-degeneracy condition
`ϑ₁ * ((ϑ₁ + ϑ₂)^2 * ϑ₆^3 + ϑ₁^2 * ϑ₃^2 * ϑ₆) ≠ 0` of Case (III) is insufficient without
`ϑ₂ * (ϑ₁^2 + ϑ₆^2) ≠ 0`: at `(ϑ₁, ϑ₂, ϑ₃, ϑ₅, ϑ₆) = (1, 0, 1, 1, 1)`, the stated side condition
holds (`2 ≠ 0`), yet the denominator of `a(t)` vanishes and, for `b(t) = 1` and any integration
constants `η₅, η₆`, no coefficient function `a : ℝ → ℝ` makes the quadratic ansatz solve the
expanded bilinear BKP equation at `(0, 0, 0, 1)`. -/
theorem caseIII_stated_side_condition_insufficient (η₅ η₆ : ℝ) :
    (let ϑ₁ : ℝ := 1
    let ϑ₂ : ℝ := 0
    let ϑ₃ : ℝ := 1
    let ϑ₅ : ℝ := 1
    let ϑ₆ : ℝ := 1
    let ϑ₇ : ℝ := ϑ₂ * ϑ₆ / ϑ₁
    let ϑ₈ : ℝ := -ϑ₁ * ϑ₃ / ϑ₆
    let b : ℝ → ℝ := fun _ ↦ 1
    let ϑ₄ : ℝ → ℝ := fun t ↦
      η₅ + ∫ s in (1 : ℝ)..t,
        ((ϑ₁ + ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁ ^ 2 * b s) /
          (ϑ₁ ^ 2 * ϑ₃ ^ 2 + (ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 2)
    let ϑ₉ : ℝ → ℝ := fun t ↦
      η₆ + ∫ s in (1 : ℝ)..t,
        (ϑ₁ * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₃ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₂) * ϑ₆ ^ 2) * b s) /
          ((ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 3 + ϑ₁ ^ 2 * ϑ₃ ^ 2 * ϑ₆)
    let ξ := quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ ϑ₅) ϑ₉
    ϑ₁ * ((ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 3 + ϑ₁ ^ 2 * ϑ₃ ^ 2 * ϑ₆) ≠ 0 ∧
      3 * ϑ₂ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ ^ 2 * ϑ₃ ^ 2 + (ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 2) = 0 ∧
      ∀ a : ℝ → ℝ, expandedBilinearBkpResidual a b ξ (mkSpacetime 0 0 0 1) ≠ 0) := by
  intro ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₇ ϑ₈ b ϑ₄ ϑ₉ ξ
  refine ⟨by norm_num [ϑ₁, ϑ₂, ϑ₃, ϑ₆], by norm_num [ϑ₁, ϑ₂, ϑ₃, ϑ₆], fun a ↦ ?_⟩
  have h4 := hasDerivAt_const_add_const_integral η₅
    (((ϑ₁ + ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁ ^ 2 * 1) /
      (ϑ₁ ^ 2 * ϑ₃ ^ 2 + (ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 2)) 1
  have h9 := hasDerivAt_const_add_const_integral η₆
    ((ϑ₁ * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₃ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₂) * ϑ₆ ^ 2) * 1) /
      ((ϑ₁ + ϑ₂) ^ 2 * ϑ₆ ^ 3 + ϑ₁ ^ 2 * ϑ₃ ^ 2 * ϑ₆)) 1
  have h5 : HasDerivAt (fun _ : ℝ ↦ ϑ₅) 0 1 := hasDerivAt_const 1 ϑ₅
  rw [expandedBilinearBkpResidual_quadraticAnsatz a b ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ ϑ₅) ϑ₉
    h4 h5 h9]
  simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
    ϑ₁, ϑ₂, ϑ₃, ϑ₅, ϑ₆, ϑ₇, ϑ₈, b]
  ring_nf
  norm_num

/-! ### 2. Erratum 2: Omitted `ϑ₆ ≠ 0` in Case (V) -/

/-- Counterexample showing that the stated non-degeneracy condition
`ϑ₂^2 * ϑ₁^3 + (ϑ₁ + ϑ₃)^2 * ϑ₆^2 * ϑ₁ ≠ 0` of Case (V) is insufficient without `ϑ₆ ≠ 0`: at
`(ϑ₁, ϑ₂, ϑ₃, ϑ₆) = (1, 1, 0, 0)`, the stated side condition holds (`1 ≠ 0`), yet `ϑ₆ = 0` causes
division by zero in `ϑ₇ = -ϑ₁ * ϑ₂ / ϑ₆` and, for every real choice of `(ϑ₇, ϑ₈)` and every
coefficient function `a : ℝ → ℝ` with `a 1 ≠ 0`, the quadratic ansatz with `η₉ = η₁₀ = 0` and
`b = 1` has nonzero residual `12 * a 1 ≠ 0` in Eq. (3) at `(0, 0, 0, 1)`. -/
theorem caseV_stated_side_condition_insufficient :
    (let ϑ₁ : ℝ := 1
    let ϑ₂ : ℝ := 1
    let ϑ₃ : ℝ := 0
    let ϑ₆ : ℝ := 0
    let b : ℝ → ℝ := fun _ ↦ 1
    let ϑ₄ : ℝ → ℝ := fun t ↦
      (0 : ℝ) - ∫ s in (1 : ℝ)..t,
        (ϑ₆ ^ 2 * ((ϑ₁ - ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₃ ^ 2) * b s)) /
          (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2)
    let ϑ₉ : ℝ → ℝ := fun t ↦
      (0 : ℝ) - ∫ s in (1 : ℝ)..t,
        ((ϑ₁ ^ 2 + ϑ₃ ^ 2) * ϑ₆ * (ϑ₂ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₃) * ϑ₆ ^ 2) * b s) /
          (ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁)
    ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁ ≠ 0 ∧
      ϑ₆ = 0 ∧
      ∀ (ϑ₇ ϑ₈ : ℝ) (a : ℝ → ℝ), a 1 ≠ 0 →
        expandedBilinearBkpResidual a b
          (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉)
          (mkSpacetime 0 0 0 1) ≠ 0) := by
  intro ϑ₁ ϑ₂ ϑ₃ ϑ₆ b ϑ₄ ϑ₉
  refine ⟨by norm_num [ϑ₁, ϑ₂, ϑ₃, ϑ₆], rfl, fun ϑ₇ ϑ₈ a ha ↦ ?_⟩
  have h4 := hasDerivAt_const_sub_const_integral 0
    ((ϑ₆ ^ 2 * ((ϑ₁ - ϑ₂ + ϑ₃) * (ϑ₁ ^ 2 + ϑ₃ ^ 2) * 1)) /
      (ϑ₁ ^ 2 * ϑ₂ ^ 2 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2)) 1
  have h9 := hasDerivAt_const_sub_const_integral 0
    (((ϑ₁ ^ 2 + ϑ₃ ^ 2) * ϑ₆ * (ϑ₂ * ϑ₁ ^ 2 + (ϑ₁ + ϑ₃) * ϑ₆ ^ 2) * 1) /
      (ϑ₂ ^ 2 * ϑ₁ ^ 3 + (ϑ₁ + ϑ₃) ^ 2 * ϑ₆ ^ 2 * ϑ₁)) 1
  have h5 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
  rw [expandedBilinearBkpResidual_quadraticAnsatz a b ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉
    h4 h5 h9]
  simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
    ϑ₄, ϑ₉, intervalIntegral.integral_same, ϑ₁, ϑ₂, ϑ₃, ϑ₆, b]
  ring_nf
  exact mul_ne_zero ha (by norm_num)

/-! ### 3. Erratum 3: Omitted Denominator Factors in Case (VI) -/

/-- Counterexample showing that `ϑ₇ ≠ 0` alone is insufficient for Case (VI) without
`(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) ≠ 0`: at
`(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₇) = (1, -1, 0, 1, 1)`, `ϑ₇ = 1 ≠ 0` holds yet both the denominator of
`ϑ₄(t), ϑ₉(t)` and the denominator of `a(t)` vanish; moreover, at
`(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₇) = (1, -1, 1, 1, 1)` where `ϑ₄(t), ϑ₉(t)` are well-defined, `a(t)` still
divides by zero and, for `ϑ₅ = 1`, `b(t) = 1`, and any integration constants `η₁₁, η₁₂`, no
coefficient function `a : ℝ → ℝ` solves the expanded bilinear BKP equation at `(0, 0, 0, 1)`. -/
theorem caseVI_stated_side_condition_insufficient (η₁₁ η₁₂ : ℝ) :
    (let ϑ₁ : ℝ := 1
    let ϑ₂ : ℝ := -1
    let ϑ₃₀ : ℝ := 0
    let ϑ₃₁ : ℝ := 1
    let ϑ₅ : ℝ := 1
    let ϑ₆ : ℝ := 1
    let ϑ₇ : ℝ := 1
    let ϑ₈₁ : ℝ := -ϑ₂ * (ϑ₁ + ϑ₂ + ϑ₃₁) / ϑ₇ - ϑ₆ - ϑ₇
    let b : ℝ → ℝ := fun _ ↦ 1
    let ϑ₄₁ : ℝ → ℝ := fun t ↦
      η₁₁ + ∫ s in (1 : ℝ)..t,
        ((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 -
            (ϑ₁ ^ 2 - 2 * ϑ₂ * ϑ₁ - 2 * ϑ₂ ^ 2 + ϑ₃₁ ^ 2 - 2 * ϑ₆ ^ 2) * ϑ₇ ^ 2 +
            2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
            ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ - ϑ₃₁) * (ϑ₁ + ϑ₂ + ϑ₃₁)) * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃₁) * (ϑ₂ ^ 2 + ϑ₇ ^ 2))
    let ϑ₉₁ : ℝ → ℝ := fun t ↦
      η₁₂ + ∫ s in (1 : ℝ)..t,
        (((ϑ₂ + 2 * ϑ₃₁) * ϑ₇ ^ 4 + 2 * (-ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₆ * ϑ₇ ^ 3 +
            ϑ₂ * (-ϑ₁ ^ 2 + 2 * (ϑ₂ + ϑ₃₁) * ϑ₁ + 2 * ϑ₂ ^ 2 + ϑ₃₁ ^ 2 + 2 * ϑ₆ ^ 2 +
              4 * ϑ₂ * ϑ₃₁) * ϑ₇ ^ 2 +
            2 * ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₆ * ϑ₇ +
            ϑ₂ ^ 3 * (ϑ₁ + ϑ₂ + ϑ₃₁) ^ 2) * b s) /
          ((ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2))
    let ξ₁ := quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃₁ ϑ₆ ϑ₇ ϑ₈₁ ϑ₄₁ (fun _ ↦ ϑ₅) ϑ₉₁
    ϑ₇ ≠ 0 ∧
      (ϑ₁ + ϑ₂ + ϑ₃₀) * (ϑ₂ ^ 2 + ϑ₇ ^ 2) = 0 ∧
      3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) * (ϑ₂ ^ 2 + ϑ₇ ^ 2) = 0 ∧
      (ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2) ≠ 0 ∧
      ∀ a : ℝ → ℝ, expandedBilinearBkpResidual a b ξ₁ (mkSpacetime 0 0 0 1) ≠ 0) := by
  intro ϑ₁ ϑ₂ ϑ₃₀ ϑ₃₁ ϑ₅ ϑ₆ ϑ₇ ϑ₈₁ b ϑ₄₁ ϑ₉₁ ξ₁
  refine ⟨by norm_num [ϑ₇], by norm_num [ϑ₁, ϑ₂, ϑ₃₀, ϑ₇],
    by norm_num [ϑ₁, ϑ₂, ϑ₆, ϑ₇], by norm_num [ϑ₁, ϑ₂, ϑ₃₁, ϑ₇], fun a ↦ ?_⟩
  have h4 := hasDerivAt_const_add_const_integral η₁₁
    (((ϑ₇ ^ 4 + 2 * ϑ₆ * ϑ₇ ^ 3 -
        (ϑ₁ ^ 2 - 2 * ϑ₂ * ϑ₁ - 2 * ϑ₂ ^ 2 + ϑ₃₁ ^ 2 - 2 * ϑ₆ ^ 2) * ϑ₇ ^ 2 +
        2 * ϑ₂ * (2 * ϑ₁ + ϑ₂) * ϑ₆ * ϑ₇ +
        ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ - ϑ₃₁) * (ϑ₁ + ϑ₂ + ϑ₃₁)) * 1) /
      ((ϑ₁ + ϑ₂ + ϑ₃₁) * (ϑ₂ ^ 2 + ϑ₇ ^ 2))) 1
  have h9 := hasDerivAt_const_add_const_integral η₁₂
    ((((ϑ₂ + 2 * ϑ₃₁) * ϑ₇ ^ 4 + 2 * (-ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₆ * ϑ₇ ^ 3 +
        ϑ₂ * (-ϑ₁ ^ 2 + 2 * (ϑ₂ + ϑ₃₁) * ϑ₁ + 2 * ϑ₂ ^ 2 + ϑ₃₁ ^ 2 + 2 * ϑ₆ ^ 2 +
          4 * ϑ₂ * ϑ₃₁) * ϑ₇ ^ 2 +
        2 * ϑ₂ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₆ * ϑ₇ +
        ϑ₂ ^ 3 * (ϑ₁ + ϑ₂ + ϑ₃₁) ^ 2) * 1) /
      ((ϑ₁ + ϑ₂ + ϑ₃₁) * ϑ₇ * (ϑ₂ ^ 2 + ϑ₇ ^ 2))) 1
  have h5 : HasDerivAt (fun _ : ℝ ↦ ϑ₅) 0 1 := hasDerivAt_const 1 ϑ₅
  rw [expandedBilinearBkpResidual_quadraticAnsatz a b ϑ₁ ϑ₂ ϑ₃₁ ϑ₆ ϑ₇ ϑ₈₁ ϑ₄₁ (fun _ ↦ ϑ₅) ϑ₉₁
    h4 h5 h9]
  simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
    ϑ₁, ϑ₂, ϑ₃₁, ϑ₅, ϑ₆, ϑ₇, ϑ₈₁, b]
  ring_nf
  norm_num

/-! ### 4. Erratum 4: Omitted Denominator Factors in Case (VII) -/

/-- Counterexample showing that `ϑ₈ ≠ 0` alone is insufficient for Case (VII) without
`(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁^2 + ϑ₆^2) * (ϑ₆ * ϑ₈^2 + (ϑ₆^2 - ϑ₁ * ϑ₂) * ϑ₈ + ϑ₃ * (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₆)`
nonzero: at `(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₈) = (1, -1, 0, 1, 1)`, `ϑ₈ = 1 ≠ 0` holds while
`(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃^2 + ϑ₈^2) = 0`; at `(ϑ₁, ϑ₂, ϑ₃, ϑ₆, ϑ₈) = (1, 1, -1, 1, 1)`,
`ϑ₈ = 1 ≠ 0` and `(ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₃^2 + ϑ₈^2) = 2 ≠ 0` hold while the cubic factor in the
denominator of `a(t)` vanishes and, for `ϑ₅ = 1`, `b(t) = 1`, and any integration constants
`η₁₃, η₁₄`, no coefficient function `a : ℝ → ℝ` solves the expanded bilinear BKP equation at
`(0, 0, 0, 1)`. -/
theorem caseVII_stated_side_condition_insufficient (η₁₃ η₁₄ : ℝ) :
    (let ϑ₁ : ℝ := 1
    let ϑ₂₀ : ℝ := -1
    let ϑ₃₀ : ℝ := 0
    let ϑ₂₁ : ℝ := 1
    let ϑ₃₁ : ℝ := -1
    let ϑ₅ : ℝ := 1
    let ϑ₆ : ℝ := 1
    let ϑ₈ : ℝ := 1
    let ϑ₇₁ : ℝ := -ϑ₃₁ * (ϑ₁ + ϑ₂₁ + ϑ₃₁) / ϑ₈ - ϑ₆ - ϑ₈
    let b : ℝ → ℝ := fun _ ↦ 1
    let ϑ₄₁ : ℝ → ℝ := fun t ↦
      η₁₃ + ∫ s in (1 : ℝ)..t,
        ((ϑ₈ ^ 4 - ϑ₈ ^ 2 * (ϑ₁ ^ 2 - ϑ₃₁ ^ 2 - ϑ₆ ^ 2) + 2 * ϑ₁ * ϑ₃₁ * ϑ₆ * ϑ₈) * b s) /
          ((ϑ₁ + ϑ₂₁ + ϑ₃₁) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2))
    let ϑ₉₁ : ℝ → ℝ := fun t ↦
      η₁₄ - ∫ s in (1 : ℝ)..t,
        (ϑ₈ * (ϑ₃₁ * ϑ₁ ^ 2 + 2 * ϑ₆ * ϑ₈ * ϑ₁ + ϑ₃₁ * (ϑ₃₁ ^ 2 - ϑ₆ ^ 2 + ϑ₈ ^ 2)) * b s) /
          ((ϑ₁ + ϑ₂₁ + ϑ₃₁) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2))
    let ξ₁ := quadraticAnsatzXi ϑ₁ ϑ₂₁ ϑ₃₁ ϑ₆ ϑ₇₁ ϑ₈ ϑ₄₁ (fun _ ↦ ϑ₅) ϑ₉₁
    ϑ₈ ≠ 0 ∧
      (ϑ₁ + ϑ₂₀ + ϑ₃₀) * (ϑ₃₀ ^ 2 + ϑ₈ ^ 2) = 0 ∧
      (ϑ₁ + ϑ₂₁ + ϑ₃₁) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2) ≠ 0 ∧
      ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂₁) * ϑ₈ + ϑ₃₁ * (ϑ₁ + ϑ₂₁ + ϑ₃₁) * ϑ₆ = 0 ∧
      3 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2) *
        (ϑ₆ * ϑ₈ ^ 2 + (ϑ₆ ^ 2 - ϑ₁ * ϑ₂₁) * ϑ₈ + ϑ₃₁ * (ϑ₁ + ϑ₂₁ + ϑ₃₁) * ϑ₆) = 0 ∧
      ∀ a : ℝ → ℝ, expandedBilinearBkpResidual a b ξ₁ (mkSpacetime 0 0 0 1) ≠ 0) := by
  intro ϑ₁ ϑ₂₀ ϑ₃₀ ϑ₂₁ ϑ₃₁ ϑ₅ ϑ₆ ϑ₈ ϑ₇₁ b ϑ₄₁ ϑ₉₁ ξ₁
  refine ⟨by norm_num [ϑ₈], by norm_num [ϑ₁, ϑ₂₀, ϑ₃₀, ϑ₈],
    by norm_num [ϑ₁, ϑ₂₁, ϑ₃₁, ϑ₈], by norm_num [ϑ₁, ϑ₂₁, ϑ₃₁, ϑ₆, ϑ₈],
    by norm_num [ϑ₁, ϑ₂₁, ϑ₃₁, ϑ₆, ϑ₈], fun a ↦ ?_⟩
  have h4 := hasDerivAt_const_add_const_integral η₁₃
    (((ϑ₈ ^ 4 - ϑ₈ ^ 2 * (ϑ₁ ^ 2 - ϑ₃₁ ^ 2 - ϑ₆ ^ 2) + 2 * ϑ₁ * ϑ₃₁ * ϑ₆ * ϑ₈) * 1) /
      ((ϑ₁ + ϑ₂₁ + ϑ₃₁) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2))) 1
  have h9 := hasDerivAt_const_sub_const_integral η₁₄
    ((ϑ₈ * (ϑ₃₁ * ϑ₁ ^ 2 + 2 * ϑ₆ * ϑ₈ * ϑ₁ + ϑ₃₁ * (ϑ₃₁ ^ 2 - ϑ₆ ^ 2 + ϑ₈ ^ 2)) * 1) /
      ((ϑ₁ + ϑ₂₁ + ϑ₃₁) * (ϑ₃₁ ^ 2 + ϑ₈ ^ 2))) 1
  have h5 : HasDerivAt (fun _ : ℝ ↦ ϑ₅) 0 1 := hasDerivAt_const 1 ϑ₅
  rw [expandedBilinearBkpResidual_quadraticAnsatz a b ϑ₁ ϑ₂₁ ϑ₃₁ ϑ₆ ϑ₇₁ ϑ₈ ϑ₄₁ (fun _ ↦ ϑ₅) ϑ₉₁
    h4 h5 h9]
  simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
    ϑ₁, ϑ₂₁, ϑ₃₁, ϑ₅, ϑ₆, ϑ₇₁, ϑ₈, b]
  ring_nf
  norm_num

/-! ### 5. Erratum 5: Literal `Real.sqrt` Failure on Eq. (15) at Benchmark Eq. (17) -/

/-- Counterexample showing that the uncancelled split-radical formula for `ϑ₆` in Section 3
fails under literal real square-root evaluation at the paper's benchmark parameters
`(ϑ₁, ϑ₂, ϑ₁₀, ϑ₁₁, ϑ₁₂, ε₁) = (3, -1, 2, -3, 0, 1)`: the two inner radicands evaluate to
`-88 < 0` and `-9 < 0`, so literal `Real.sqrt` evaluation produces `0 / 0 = 0` for `ϑ₆` instead
of the true cancelled real value `Real.sqrt (88 / 27)` (and subsequently causes division by zero in
`ϑ₇ = -ϑ₁ * ϑ₂ / ϑ₆` and `ϑ₈ = -ϑ₁ * ϑ₃ / ϑ₆`). -/
theorem eq15_real_sqrt_fails_at_eq17 :
    (let ϑ₁ : ℝ := 3
    let ϑ₂ : ℝ := -1
    let ϑ₁₀ : ℝ := 2
    let ϑ₁₁ : ℝ := -3
    let ϑ₁₂ : ℝ := 0
    let ε₁ : ℝ := 1
    let denom : ℝ := 3 * ϑ₁₁ * ϑ₁₂ * (ϑ₁₁ + ϑ₁₂) - ϑ₁₀ ^ 2 * (ϑ₁₁ + 2 * ϑ₁₂)
    let innerFactor : ℝ :=
      (ϑ₁₁ + 2 * ϑ₁₂) * ϑ₁₀ ^ 2 + 2 * ϑ₁₁ * ϑ₁₂ * ϑ₁₀ + 3 * ϑ₁₁ * ϑ₁₂ * (ϑ₁₁ + ϑ₁₂)
    let quartic : ℝ :=
      (5 * ϑ₁₁ ^ 2 + 4 * ϑ₁₂ * ϑ₁₁ + 4 * ϑ₁₂ ^ 2) * ϑ₁₀ ^ 4 -
        6 * ϑ₁₁ * (ϑ₁₁ + 2 * ϑ₁₂) * (2 * ϑ₁₁ ^ 2 + ϑ₁₂ * ϑ₁₁ + ϑ₁₂ ^ 2) * ϑ₁₀ ^ 2 -
        27 * ϑ₁₁ ^ 2 * ϑ₁₂ ^ 2 * (ϑ₁₁ + ϑ₁₂) ^ 2
    let radicandNum : ℝ :=
      -(ϑ₂ ^ 3 * ϑ₁₀ ^ 2 * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) *
        (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) * innerFactor * quartic) /
        (ϑ₁₁ ^ 2 * denom ^ 3)
    let radicandDen : ℝ :=
      (ϑ₂ * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) * innerFactor) / denom
    let ϑ₆Literal : ℝ := ε₁ * Real.sqrt radicandNum / (Real.sqrt 3 * Real.sqrt radicandDen)
    let ϑ₃ : ℝ :=
      ϑ₂ * ((2 * ϑ₁₁ ^ 2 + 3 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) * ϑ₁₀ ^ 2 +
        3 * ϑ₁₁ * ϑ₁₂ ^ 2 * (ϑ₁₁ + ϑ₁₂)) / (ϑ₁₁ * denom)
    radicandNum = -88 ∧
      radicandNum < 0 ∧
      radicandDen = -9 ∧
      radicandDen < 0 ∧
      ϑ₆Literal = 0 ∧
      ϑ₆Literal ≠ Real.sqrt (88 / 27) ∧
      -ϑ₁ * ϑ₂ / ϑ₆Literal = 0 ∧
      -ϑ₁ * ϑ₃ / ϑ₆Literal = 0) := by
  intro ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ ε₁ denom innerFactor quartic radicandNum radicandDen ϑ₆Literal ϑ₃
  have hnum : radicandNum = -88 := by
    norm_num [radicandNum, quartic, innerFactor, denom, ϑ₂, ϑ₁₀, ϑ₁₁, ϑ₁₂]
  have hden : radicandDen = -9 := by
    norm_num [radicandDen, innerFactor, denom, ϑ₂, ϑ₁₀, ϑ₁₁, ϑ₁₂]
  have hsqrt1 : Real.sqrt (-88 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have hsqrt2 : Real.sqrt (-9 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  have h6 : ϑ₆Literal = 0 := by
    simp only [ϑ₆Literal, ε₁, hnum, hden, hsqrt1, hsqrt2]
    ring
  have hpos : (0 : ℝ) < Real.sqrt (88 / 27) := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hnum, by linarith, hden, by linarith, h6, by rw [h6]; exact ne_of_lt hpos,
    by rw [h6, div_zero], by rw [h6, div_zero]⟩

end Papers.arxiv_1911_07230
