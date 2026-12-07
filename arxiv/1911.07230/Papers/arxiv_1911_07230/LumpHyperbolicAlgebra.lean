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

public import Mathlib.Analysis.Real.Sqrt

/-!
# Algebraic Parameter Relations and Polynomial Elimination for Section 4 (Eq. (19))

Defines the wave-number radicands and amplitude parameters `lumpHypRad6`, `lumpHypTheta6`,
`lumpHypRad10`, `lumpHypTheta10`, and `lumpHypAlpha14` from Eq. (19) of Zhu–Liu
(`arXiv:1911.07230`, revised 2021-03-30, Section 4), and proves that all polynomial coefficients
of the reduced lump-hyperbolic bilinear BKP residual vanish under the Eq. (19)
algebraic-differential relations.

## Main declarations

* `Papers.arxiv_1911_07230.lumpHypRad6`, `Papers.arxiv_1911_07230.lumpHypTheta6`,
  `Papers.arxiv_1911_07230.lumpHypRad10`, `Papers.arxiv_1911_07230.lumpHypTheta10`,
  `Papers.arxiv_1911_07230.lumpHypAlpha14`: parameter definitions and `_def` unfolding lemmas
  for Eq. (19).
* `Papers.arxiv_1911_07230.lumpHyp_coeff_ch_quad_zero`,
  `Papers.arxiv_1911_07230.lumpHyp_coeff_lump_quad_and_cross_zero`,
  `Papers.arxiv_1911_07230.lumpHyp_coeff_ch_const_zero`,
  `Papers.arxiv_1911_07230.lumpHyp_coeff_sh_zero`: vanishing of the reduced bilinear BKP
  polynomial coefficients under the Eq. (19) parameter relations.

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30),
  Section 4, Eq. (19).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

/-- Radicand of `ϑ₆` in Eq. (19). -/
@[expose] def lumpHypRad6 (ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  ((ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) * (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)) /
    ((2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2)

/-- Definitional unfolding of `lumpHypRad6`. -/
theorem lumpHypRad6_def (ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ =
      ((ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) * (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)) /
        ((2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2) := rfl

/-- Wave-number parameter `ϑ₆` from Eq. (19). -/
@[expose] def lumpHypTheta6 (ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ := Real.sqrt (lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)

/-- Definitional unfolding of `lumpHypTheta6`. -/
theorem lumpHypTheta6_def (ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ = Real.sqrt (lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) := rfl

/-- Radicand of `ϑ₁₀` in Eq. (19). -/
@[expose] def lumpHypRad10 (ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  (3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 + 6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
      3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) /
    (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2)

/-- Definitional unfolding of `lumpHypRad10`. -/
theorem lumpHypRad10_def (ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ =
      (3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 + 6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
          3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) /
        (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) := rfl

/-- Hyperbolic `x`-wave-number parameter `ϑ₁₀` from Eq. (19). -/
@[expose] def lumpHypTheta10 (ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ := Real.sqrt (lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂)

/-- Definitional unfolding of `lumpHypTheta10`. -/
theorem lumpHypTheta10_def (ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ = Real.sqrt (lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂) := rfl

/-- Hyperbolic amplitude parameter `α₁₄` from Eq. (19). -/
@[expose] def lumpHypAlpha14 (ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ : ℝ) : ℝ :=
  (Real.sqrt 2 * Real.sqrt ϑ₅ * Real.sqrt (ϑ₁ ^ 2 + ϑ₆ ^ 2)) / ϑ₁₀

/-- Definitional unfolding of `lumpHypAlpha14`. -/
theorem lumpHypAlpha14_def (ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ : ℝ) :
    lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ =
      (Real.sqrt 2 * Real.sqrt ϑ₅ * Real.sqrt (ϑ₁ ^ 2 + ϑ₆ ^ 2)) / ϑ₁₀ := rfl

/-- Vanishing of the `(ζ^2 + ς^2) cosh φ` coefficient in the reduced Eq. (19) residual. -/
theorem lumpHyp_coeff_ch_quad_zero
    (a₀ b₀ : ℝ) {ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃' : ℝ} (hsum : ϑ₁₀ + ϑ₁₁ + ϑ₁₂ ≠ 0)
    (h13' : ϑ₁₃' = -(ϑ₁₁ * ϑ₁₀ ^ 3 * a₀ + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b₀) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) :
    a₀ * ϑ₁₀ ^ 3 * ϑ₁₁ + b₀ * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) + (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₁₃' = 0 := by
  rw [h13']; field_simp [hsum]; ring

/-- Vanishing of the `ζ^2 - ς^2` and `ζ ς` coefficients in the reduced Eq. (19) residual. -/
theorem lumpHyp_coeff_lump_quad_and_cross_zero
    (b₀ ϑ₁ : ℝ) {ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄' ϑ₉' : ℝ}
    (h6 : ϑ₆ ≠ 0) (hden4 : (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2 ≠ 0)
    (h7 : ϑ₇ = -(ϑ₁ * ϑ₂) / ϑ₆) (h8 : ϑ₈ = -(ϑ₁ * ϑ₃) / ϑ₆)
    (h4' : ϑ₄' = ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2))
    (h9' : ϑ₉' = ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀) /
      (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) :
    (b₀ * (-ϑ₁ ^ 2 - ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) -
      (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉' = 0) ∧
    (2 * b₀ * (ϑ₁ * ϑ₆ + ϑ₃ * ϑ₈) + (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₉' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₄' = 0) := by
  rw [h7, h8, h4', h9',
    show ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆ = ϑ₆ * ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2) by ring]
  refine ⟨by field_simp [h6, hden4]; ring, by field_simp [h6, hden4]; ring⟩

/-- Vanishing of the `cosh φ` constant-in-`(ζ, ς)` coefficient in the reduced Eq. (19) residual. -/
theorem lumpHyp_coeff_ch_const_zero
    (a₀ b₀ ϑ₁ : ℝ) {ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₄' ϑ₉' : ℝ}
    (h6 : ϑ₆ ≠ 0) (h10 : ϑ₁₀ ≠ 0) (h11 : ϑ₁₁ ≠ 0)
    (hden4 : (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2 ≠ 0)
    (hden_a : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2 ≠ 0)
    (h7 : ϑ₇ = -(ϑ₁ * ϑ₂) / ϑ₆) (h8 : ϑ₈ = -(ϑ₁ * ϑ₃) / ϑ₆)
    (ha : a₀ = -(2 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * b₀) /
      (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ * ϑ₁₁))
    (h4' : ϑ₄' = ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2))
    (h9' : ϑ₉' = ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀) /
      (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) :
    3 * a₀ * ϑ₁₀ * (ϑ₁ * ϑ₂ * ϑ₁₀ + ϑ₁ ^ 2 * ϑ₁₁ + ϑ₆ ^ 2 * ϑ₁₁ + ϑ₆ * ϑ₇ * ϑ₁₀) +
      (b₀ * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) +
        (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉') = 0 := by
  set d₄ := (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2
  set dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2
  have ha_mul : (3 * dA * ϑ₁₀ * ϑ₁₁) * a₀ = -(2 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * b₀) := by
    rw [ha]
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden_a) h10) h11)
  have h4_mul : d₄ * ϑ₄' = (ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀ := by
    rw [h4']; exact mul_div_cancel₀ _ hden4
  have h9_mul : (ϑ₆ * d₄) * ϑ₉' = (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀ := by
    rw [h9', show ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆ = ϑ₆ * d₄ by dsimp only [d₄]; ring]
    exact mul_div_cancel₀ _ (mul_ne_zero h6 hden4)
  have h7_mul : ϑ₆ * ϑ₇ = -(ϑ₁ * ϑ₂) := by rw [h7]; exact mul_div_cancel₀ _ h6
  have h8_mul : ϑ₆ * ϑ₈ = -(ϑ₁ * ϑ₃) := by rw [h8]; exact mul_div_cancel₀ _ h6
  have hd_all : (3 * dA * ϑ₁₀ * ϑ₁₁) * (ϑ₆ ^ 2 * d₄) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden_a) h10) h11)
      (mul_ne_zero (pow_ne_zero 2 h6) hden4)
  apply mul_left_cancel₀ hd_all
  rw [mul_zero]
  have h1 : ((3 * dA * ϑ₁₀ * ϑ₁₁) * (ϑ₆ ^ 2 * d₄)) *
      (3 * a₀ * ϑ₁₀ * (ϑ₁ * ϑ₂ * ϑ₁₀ + ϑ₁ ^ 2 * ϑ₁₁ + ϑ₆ ^ 2 * ϑ₁₁ + ϑ₆ * ϑ₇ * ϑ₁₀) +
        (b₀ * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) +
          (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉')) =
      3 * ϑ₁₀ * ϑ₆ ^ 2 * d₄ * ((3 * dA * ϑ₁₀ * ϑ₁₁) * a₀) *
        (ϑ₁ * ϑ₂ * ϑ₁₀ + ϑ₁ ^ 2 * ϑ₁₁ + ϑ₆ ^ 2 * ϑ₁₁ + (ϑ₆ * ϑ₇) * ϑ₁₀) +
      (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ * b₀ *
        (ϑ₆ ^ 2 * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2) + (ϑ₆ * ϑ₈) ^ 2) +
      (3 * dA * ϑ₁₀ * ϑ₁₁) * ϑ₆ ^ 2 * (ϑ₁ + ϑ₂ + ϑ₃) * (d₄ * ϑ₄') +
      (3 * dA * ϑ₁₀ * ϑ₁₁) * (ϑ₆ ^ 2 + ϑ₆ * ϑ₇ + ϑ₆ * ϑ₈) * ((ϑ₆ * d₄) * ϑ₉') := by ring
  rw [h1, ha_mul, h4_mul, h9_mul, h7_mul, h8_mul]
  dsimp only [d₄, dA]; ring

private def lumpHypShPoly1 (ϑ₁ ϑ₂ ϑ₃ x ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  let d₄ := (ϑ₂ + ϑ₃) ^ 2 + x;
  let dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + x;
  let dS := ϑ₁₀ + ϑ₁₁ + ϑ₁₂;
  -2 * d₄ * (3 * (ϑ₃ ^ 2 - x) * ϑ₁₁ ^ 2 +
        6 * (ϑ₃ ^ 2 - x) * ϑ₁₂ * ϑ₁₁ -
        3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * x) * ϑ₁₂ ^ 2) *
      (3 * ϑ₁ * ϑ₁₁ * dS + ϑ₁₀ * ϑ₂ * dS - (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₁ * ϑ₁₀) +
    (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
      (2 * dS * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂) - (ϑ₁ + ϑ₂ + ϑ₃) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2)) +
    (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - x))

private def lumpHypShPoly2 (ϑ₁ ϑ₂ ϑ₃ x ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  let d₄ := (ϑ₂ + ϑ₃) ^ 2 + x;
  let dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + x;
  let dS := ϑ₁₀ + ϑ₁₁ + ϑ₁₂;
  -2 * d₄ * (3 * (ϑ₃ ^ 2 - x) * ϑ₁₁ ^ 2 +
        6 * (ϑ₃ ^ 2 - x) * ϑ₁₂ * ϑ₁₁ -
        3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * x) * ϑ₁₂ ^ 2) *
      (3 * x * ϑ₁₁ * dS - ϑ₁₀ * ϑ₁ * ϑ₂ * dS -
        (x - ϑ₁ * ϑ₂ - ϑ₁ * ϑ₃) * ϑ₁₁ * ϑ₁₀) +
    (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
      (2 * dS * (x * ϑ₁₀ - ϑ₁ * ϑ₃ * ϑ₁₂) -
        (x - ϑ₁ * ϑ₂ - ϑ₁ * ϑ₃) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2)) +
    (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * ((ϑ₃ ^ 2 - x) * (x + ϑ₁ * (ϑ₂ + ϑ₃)))

private lemma lumpHyp_sh_poly1
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (hden10 : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2 ≠ 0)
    (hden6 : (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2 ≠ 0)
    (h6sq : ϑ₆ ^ 2 = lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (h10sq : ϑ₁₀ ^ 2 = lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂) :
    lumpHypShPoly1 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ = 0 := by
  set d₁₀ := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2
  set d₆ := (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2
  set N₆ := (ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) * (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)
  set R := 3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
    6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ - 3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2
  have hT : d₁₀ * ϑ₁₀ ^ 2 - R = 0 := by
    have hmul : d₁₀ * ϑ₁₀ ^ 2 = R := by
      rw [h10sq]; dsimp only [lumpHypRad10, d₁₀, R]; exact mul_div_cancel₀ _ hden10
    linarith
  have hX : d₆ * (ϑ₆ ^ 2) - N₆ = 0 := by
    have hmul : d₆ * (ϑ₆ ^ 2) = N₆ := by
      rw [h6sq]; dsimp only [lumpHypRad6, d₆, N₆]; exact mul_div_cancel₀ _ hden6
    linarith
  apply mul_left_cancel₀ hden10
  rw [mul_zero]
  set dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2
  have hid : d₁₀ * lumpHypShPoly1 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      3 * dA * (d₁₀ * ϑ₁₁ * (ϑ₁ * (ϑ₁₀ + 2 * ϑ₁₁ + 2 * ϑ₁₂) - (ϑ₂ + ϑ₃) * ϑ₁₀) +
          2 * (d₆ * (ϑ₆ ^ 2) - N₆)) * (d₁₀ * ϑ₁₀ ^ 2 - R) +
        6 * dA * (R + ϑ₁₀ * (ϑ₁₁ + ϑ₁₂) * d₁₀) * (d₆ * (ϑ₆ ^ 2) - N₆) := by
    dsimp only [lumpHypShPoly1, dA, d₁₀, d₆, N₆, R]; ring
  rw [hid, hT, hX]; ring

private lemma lumpHyp_sh_poly2
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (hden10 : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2 ≠ 0)
    (hden6 : (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2 ≠ 0)
    (h6sq : ϑ₆ ^ 2 = lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (h10sq : ϑ₁₀ ^ 2 = lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂) :
    lumpHypShPoly2 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ = 0 := by
  set d₁₀ := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2
  set d₆ := (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2
  set N₆ := (ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) * (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)
  set R := 3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
    6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ - 3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2
  have hT : d₁₀ * ϑ₁₀ ^ 2 - R = 0 := by
    have hmul : d₁₀ * ϑ₁₀ ^ 2 = R := by
      rw [h10sq]; dsimp only [lumpHypRad10, d₁₀, R]; exact mul_div_cancel₀ _ hden10
    linarith
  have hX : d₆ * (ϑ₆ ^ 2) - N₆ = 0 := by
    have hmul : d₆ * (ϑ₆ ^ 2) = N₆ := by
      rw [h6sq]; dsimp only [lumpHypRad6, d₆, N₆]; exact mul_div_cancel₀ _ hden6
    linarith
  apply mul_left_cancel₀ hden10
  rw [mul_zero]
  set dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2
  have hid : d₁₀ * lumpHypShPoly2 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      3 * dA * (d₁₀ * ϑ₁₁ * (ϑ₆ ^ 2 * (ϑ₁₀ + 2 * ϑ₁₁ + 2 * ϑ₁₂) + ϑ₁ * (ϑ₂ + ϑ₃) * ϑ₁₀) -
          2 * ϑ₁ * (d₆ * (ϑ₆ ^ 2) - N₆)) * (d₁₀ * ϑ₁₀ ^ 2 - R) -
        6 * ϑ₁ * dA * (R + ϑ₁₀ * (ϑ₁₁ + ϑ₁₂) * d₁₀) * (d₆ * (ϑ₆ ^ 2) - N₆) := by
    dsimp only [lumpHypShPoly2, dA, d₁₀, d₆, N₆, R]; ring
  rw [hid, hT, hX]; ring

/-- Vanishing of the `ζ sinh φ` and `ς sinh φ` coefficients in the reduced Eq. (19) residual. -/
theorem lumpHyp_coeff_sh_zero
    (a₀ b₀ ϑ₁ : ℝ) {ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄' ϑ₉' ϑ₁₃' : ℝ}
    (h6 : ϑ₆ ≠ 0) (h10 : ϑ₁₀ ≠ 0) (h11 : ϑ₁₁ ≠ 0) (hsum : ϑ₁₀ + ϑ₁₁ + ϑ₁₂ ≠ 0)
    (hden4 : (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2 ≠ 0)
    (hden_a : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2 ≠ 0)
    (hden10 : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2 ≠ 0)
    (hden6 : (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2 ≠ 0)
    (h6sq : ϑ₆ ^ 2 = lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (h10sq : ϑ₁₀ ^ 2 = lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂)
    (h7 : ϑ₇ = -(ϑ₁ * ϑ₂) / ϑ₆) (h8 : ϑ₈ = -(ϑ₁ * ϑ₃) / ϑ₆)
    (ha : a₀ = -(2 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * b₀) /
      (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ * ϑ₁₁))
    (h4' : ϑ₄' = ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2))
    (h9' : ϑ₉' = ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀) /
      (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆))
    (h13' : ϑ₁₃' = -(ϑ₁₁ * ϑ₁₀ ^ 3 * a₀ + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b₀) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) :
    (3 * a₀ * ϑ₁ * ϑ₁₀ ^ 2 * ϑ₁₁ + a₀ * ϑ₁₀ ^ 3 * ϑ₂ +
      2 * b₀ * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂) +
      (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₃' + (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₄' = 0) ∧
    (3 * a₀ * ϑ₆ * ϑ₁₀ ^ 2 * ϑ₁₁ + a₀ * ϑ₁₀ ^ 3 * ϑ₇ +
      2 * b₀ * (ϑ₆ * ϑ₁₀ + ϑ₈ * ϑ₁₂) +
      (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₁₃' + (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₉' = 0) := by
  set d₄ := (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2
  set dA := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2
  set dS := ϑ₁₀ + ϑ₁₁ + ϑ₁₂
  set d₁₀ := ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2
  have ha_mul : (3 * dA * ϑ₁₀ * ϑ₁₁) * a₀ = -(2 * d₁₀ * b₀) := by
    rw [ha]
    exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden_a) h10) h11)
  have h4_mul : d₄ * ϑ₄' = (ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀ := by
    rw [h4']; exact mul_div_cancel₀ _ hden4
  have h9_mul : (ϑ₆ * d₄) * ϑ₉' = (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀ := by
    rw [h9', show ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆ = ϑ₆ * d₄ by dsimp only [d₄]; ring]
    exact mul_div_cancel₀ _ (mul_ne_zero h6 hden4)
  have h13_mul : dS * ϑ₁₃' = -(ϑ₁₁ * ϑ₁₀ ^ 3 * a₀ + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b₀) := by
    rw [h13']; exact mul_div_cancel₀ _ hsum
  have h7_mul : ϑ₆ * ϑ₇ = -(ϑ₁ * ϑ₂) := by rw [h7]; exact mul_div_cancel₀ _ h6
  have h8_mul : ϑ₆ * ϑ₈ = -(ϑ₁ * ϑ₃) := by rw [h8]; exact mul_div_cancel₀ _ h6
  have h10_mul : d₁₀ * ϑ₁₀ ^ 2 = 3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
      6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ - 3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2 := by
    rw [h10sq]; dsimp only [lumpHypRad10, d₁₀]; exact mul_div_cancel₀ _ hden10
  have hd_prod1 : (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ * dS ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hden_a) h10) h11)
      hden4) hsum
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ hd_prod1
    rw [mul_zero]
    have h1 : ((3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ * dS) *
        (3 * a₀ * ϑ₁ * ϑ₁₀ ^ 2 * ϑ₁₁ + a₀ * ϑ₁₀ ^ 3 * ϑ₂ +
          2 * b₀ * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂) +
          (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₃' + dS * ϑ₄') =
        ((3 * dA * ϑ₁₀ * ϑ₁₁) * a₀) *
          (d₄ * dS * (3 * ϑ₁ * ϑ₁₀ ^ 2 * ϑ₁₁ + ϑ₁₀ ^ 3 * ϑ₂) -
            (ϑ₁ + ϑ₂ + ϑ₃) * d₄ * ϑ₁₁ * ϑ₁₀ ^ 3) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
          ((ϑ₁ + ϑ₂ + ϑ₃) * (dS * ϑ₁₃' + ϑ₁₁ * ϑ₁₀ ^ 3 * a₀) +
            dS * (2 * b₀ * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂))) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * (d₄ * ϑ₄') := by ring
    rw [h1, ha_mul, h13_mul, h4_mul]
    have h2a : d₄ * dS * (3 * ϑ₁ * ϑ₁₀ ^ 2 * ϑ₁₁ + ϑ₁₀ ^ 3 * ϑ₂) -
          (ϑ₁ + ϑ₂ + ϑ₃) * d₄ * ϑ₁₁ * ϑ₁₀ ^ 3 =
        d₄ * ϑ₁₀ ^ 2 * (3 * ϑ₁ * ϑ₁₁ * dS + ϑ₁₀ * ϑ₂ * dS - (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₁ * ϑ₁₀) := by ring
    rw [h2a]
    have h3 : -(2 * d₁₀ * b₀) * (d₄ * ϑ₁₀ ^ 2 *
          (3 * ϑ₁ * ϑ₁₁ * dS + ϑ₁₀ * ϑ₂ * dS - (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₁ * ϑ₁₀)) =
        -2 * b₀ * d₄ * (d₁₀ * ϑ₁₀ ^ 2) *
          (3 * ϑ₁ * ϑ₁₁ * dS + ϑ₁₀ * ϑ₂ * dS - (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₁ * ϑ₁₀) := by ring
    rw [h3, h10_mul]
    have h4 : -2 * b₀ * d₄ * (3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
            6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
            3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) *
          (3 * ϑ₁ * ϑ₁₁ * dS + ϑ₁₀ * ϑ₂ * dS - (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₁ * ϑ₁₀) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
          ((ϑ₁ + ϑ₂ + ϑ₃) * (-(ϑ₁₁ * ϑ₁₀ ^ 3 * a₀ + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b₀) +
              ϑ₁₁ * ϑ₁₀ ^ 3 * a₀) +
            dS * (2 * b₀ * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂))) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b₀) =
        b₀ * lumpHypShPoly1 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
      dsimp only [lumpHypShPoly1]; ring
    rw [h4, lumpHyp_sh_poly1 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₁₀ ϑ₁₁ ϑ₁₂ hden10 hden6 h6sq h10sq, mul_zero]
  · apply mul_left_cancel₀ (mul_ne_zero h6 hd_prod1)
    rw [mul_zero]
    have h1 : (ϑ₆ * ((3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ * dS)) *
        (3 * a₀ * ϑ₆ * ϑ₁₀ ^ 2 * ϑ₁₁ + a₀ * ϑ₁₀ ^ 3 * ϑ₇ +
          2 * b₀ * (ϑ₆ * ϑ₁₀ + ϑ₈ * ϑ₁₂) +
          (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₁₃' + dS * ϑ₉') =
        ((3 * dA * ϑ₁₀ * ϑ₁₁) * a₀) *
          (d₄ * dS * (3 * ϑ₆ ^ 2 * ϑ₁₀ ^ 2 * ϑ₁₁ + ϑ₁₀ ^ 3 * (ϑ₆ * ϑ₇)) -
            (ϑ₆ ^ 2 + ϑ₆ * ϑ₇ + ϑ₆ * ϑ₈) * d₄ * ϑ₁₁ * ϑ₁₀ ^ 3) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
          ((ϑ₆ ^ 2 + ϑ₆ * ϑ₇ + ϑ₆ * ϑ₈) * (dS * ϑ₁₃' + ϑ₁₁ * ϑ₁₀ ^ 3 * a₀) +
            dS * (2 * b₀ * (ϑ₆ ^ 2 * ϑ₁₀ + (ϑ₆ * ϑ₈) * ϑ₁₂))) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * ((ϑ₆ * d₄) * ϑ₉') := by ring
    rw [h1, ha_mul, h13_mul, h9_mul, h7_mul, h8_mul]
    have h2a : -(2 * d₁₀ * b₀) * (d₄ * dS * (3 * ϑ₆ ^ 2 * ϑ₁₀ ^ 2 * ϑ₁₁ + ϑ₁₀ ^ 3 * -(ϑ₁ * ϑ₂)) -
          (ϑ₆ ^ 2 + -(ϑ₁ * ϑ₂) + -(ϑ₁ * ϑ₃)) * d₄ * ϑ₁₁ * ϑ₁₀ ^ 3) =
        -2 * b₀ * d₄ * (d₁₀ * ϑ₁₀ ^ 2) *
          (3 * ϑ₆ ^ 2 * ϑ₁₁ * dS - ϑ₁₀ * ϑ₁ * ϑ₂ * dS -
            (ϑ₆ ^ 2 - ϑ₁ * ϑ₂ - ϑ₁ * ϑ₃) * ϑ₁₁ * ϑ₁₀) := by ring
    rw [h2a, h10_mul]
    have h4 : -2 * b₀ * d₄ * (3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
            6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
            3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) *
          (3 * ϑ₆ ^ 2 * ϑ₁₁ * dS - ϑ₁₀ * ϑ₁ * ϑ₂ * dS -
            (ϑ₆ ^ 2 - ϑ₁ * ϑ₂ - ϑ₁ * ϑ₃) * ϑ₁₁ * ϑ₁₀) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * d₄ *
          ((ϑ₆ ^ 2 + -(ϑ₁ * ϑ₂) + -(ϑ₁ * ϑ₃)) *
              (-(ϑ₁₁ * ϑ₁₀ ^ 3 * a₀ + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b₀) + ϑ₁₁ * ϑ₁₀ ^ 3 * a₀) +
            dS * (2 * b₀ * (ϑ₆ ^ 2 * ϑ₁₀ + -(ϑ₁ * ϑ₃) * ϑ₁₂))) +
        (3 * dA * ϑ₁₀ * ϑ₁₁) * dS ^ 2 * ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b₀) =
        b₀ * lumpHypShPoly2 ϑ₁ ϑ₂ ϑ₃ (ϑ₆ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
      dsimp only [lumpHypShPoly2]; ring
    rw [h4, lumpHyp_sh_poly2 ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₁₀ ϑ₁₁ ϑ₁₂ hden10 hden6 h6sq h10sq, mul_zero]

end Papers.arxiv_1911_07230
