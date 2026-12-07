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
public import Papers.arxiv_1911_07230.LumpHyperbolicAlgebra

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lump-Hyperbolic Interaction Solutions for the Generalized (3 + 1)-D BKP Equation

Formalizes Section 4 of the generalized `(3 + 1)`-dimensional variable-coefficient B-type
Kadomtsev–Petviashvili (BKP) paper: the lump-hyperbolic ansatz (Eq. (18)) combining a rational
two-wave lump core with a hyperbolic cosine wave, its exact derivative and polynomial reduction
under the expanded bilinear BKP equation (Eq. (3)), the algebraic-integral parameter family
(Eq. (19)), global positivity and exact solution theorems for Eq. (3) and Eq. (1), the explicit
Cole–Hopf lump-hyperbolic wave solution (Eq. (20)), and the benchmark specialization (Eq. (21))
with constant (`b(t) = 1`, Figs. 6–7) and linear (`b(t) = t`, Fig. 8) variable-coefficient profiles.

## Main declarations

* `Papers.arxiv_1911_07230.lumpHyperbolicXi`, `Papers.arxiv_1911_07230.lumpHyperbolicXi_def`,
  `Papers.arxiv_1911_07230.contDiff_lumpHyperbolicXi`,
  `Papers.arxiv_1911_07230.coordSliceDeriv_lumpHyperbolicXi_idxX`,
  `Papers.arxiv_1911_07230.expandedBilinearBkpResidual_lumpHyperbolicXi`:
  lump-hyperbolic ansatz (Eq. (18)), smoothness, `x`-slice derivative, and algebraic polynomial
  reduction of `expandedBilinearBkpResidual` in `(ζ, ς, cosh φ, sinh φ)`.
* `Papers.arxiv_1911_07230.lumpHypACoeff`,
  `Papers.arxiv_1911_07230.lumpHypTheta4`, `Papers.arxiv_1911_07230.lumpHypTheta9`,
  `Papers.arxiv_1911_07230.lumpHypTheta13`, `Papers.arxiv_1911_07230.lumpHyperbolicTau`:
  variable coefficient `a(t)`, phase integrals, and bilinear potential of Eq. (19).
* `Papers.arxiv_1911_07230.lumpHypAlpha14_pos`, `Papers.arxiv_1911_07230.lumpHyperbolicTau_pos`,
  `Papers.arxiv_1911_07230.contDiff_lumpHyperbolicTau`,
  `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpHyperbolic`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpHyperbolic_solves_bkp`:
  strict positivity of `α₁₄` and `lumpHyperbolicTau` across `ℝ⁴`, `C^(k + 1)` regularity, and exact
  solution theorems for Eq. (3) and Eq. (1) on all of `ℝ⁴`.
* `Papers.arxiv_1911_07230.lumpHyperbolicSol`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpHyperbolic_eq`,
  `Papers.arxiv_1911_07230.lumpHyperbolicSol_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpHypTheta6_eq_div_sqrt`,
  `Papers.arxiv_1911_07230.lumpHypTheta10_eq_div_sqrt`:
  explicit Cole–Hopf lump-hyperbolic solution (Eq. (20)) and split-radical identities (Eq. (19)).
* `Papers.arxiv_1911_07230.lumpHypTheta6_benchmark`,
  `Papers.arxiv_1911_07230.lumpHypTheta10_benchmark`,
  `Papers.arxiv_1911_07230.lumpHypAlpha14_benchmark`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmarkTau`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmarkSol`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmarkTau_pos`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmark_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmark_const_one_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpHyperbolicBenchmark_id_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpHyperbolic_theta2_zero_witness`:
  benchmark specialization (Eq. (21)), closed-form antiderivatives for `b(t) = 1` (Figs. 6–7) and
  `b(t) = t` (Fig. 8), and intended-domain non-vacuity witnesses (including `ϑ₂ = 0`).

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex`
  (`arXiv:1911.07230`, revised 2021-03-30) (Section 4).
* Eq. (18): `lumpHyperbolicXi`, `lumpHyperbolicXi_def`,
  `expandedBilinearBkpResidual_lumpHyperbolicXi`.
* Eq. (19): `lumpHypACoeff`, `lumpHypTheta4`, `lumpHypTheta9`, `lumpHypTheta13`,
  `lumpHyperbolicTau`, `lumpHypTheta6_eq_div_sqrt`, `lumpHypTheta10_eq_div_sqrt`,
  `isExpandedBilinearBkpOn_lumpHyperbolic`,
  `coleHopfTransform_lumpHyperbolic_solves_bkp`.
* Eq. (20): `lumpHyperbolicSol`, `coleHopfTransform_lumpHyperbolic_eq`,
  `lumpHyperbolicSol_solves_bkp`.
* Eq. (21) and Figs. 6–8: `lumpHypTheta6_benchmark`, `lumpHypTheta10_benchmark`,
  `lumpHypAlpha14_benchmark`, `lumpHyperbolicBenchmarkTau`, `lumpHyperbolicBenchmarkSol`,
  `lumpHyperbolicBenchmark_const_one_solves_bkp`,
  `lumpHyperbolicBenchmark_id_solves_bkp`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

open Filter Set Topology
open scoped ContDiff Interval

/-! ### 1. Lump-Hyperbolic Ansatz (Eq. (18)) and Derivative Reduction -/

/-- Lump-hyperbolic interaction ansatz
`ξ = ζ^2 + ς^2 + ϑ₅(t) + α₁₄(t) cosh(ϑ₁₃(t) + ϑ₁₀ x + ϑ₁₁ y + ϑ₁₂ z)` of Eq. (18). -/
@[expose] def lumpHyperbolicXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) : ℝ :=
  quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p +
    α₁₄ (coordT p) *
      Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)

theorem lumpHyperbolicXi_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) :
    lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ p =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p +
        α₁₄ (coordT p) *
          Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := rfl

/-- Smoothness (`C^k`) of `lumpHyperbolicXi` when `ϑ₄, ϑ₅, ϑ₉, ϑ₁₃, α₁₄` are `C^k`. -/
theorem contDiff_lumpHyperbolicXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    {ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ} {k : ℕ∞ω}
    (h4 : ContDiff ℝ k ϑ₄) (h5 : ContDiff ℝ k ϑ₅) (h9 : ContDiff ℝ k ϑ₉)
    (h13 : ContDiff ℝ k ϑ₁₃) (h14 : ContDiff ℝ k α₁₄) :
    ContDiff ℝ k (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) := by
  have hφ : ContDiff ℝ k
      (fun p : Spacetime ↦
        ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) :=
    (((contDiff_comp_coordT h13).add (contDiff_const.mul (contDiff_coordX.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordY.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordZ.of_le le_top))
  exact (contDiff_quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h5 h9).add
    ((contDiff_comp_coordT h14).mul ((Real.contDiff_cosh.of_le le_top).comp hφ))

private lemma hasDerivAt_comp_const_add_zero {f : ℝ → ℝ} {f' : ℝ} (t : ℝ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun h : ℝ ↦ f (t + h)) f' 0 := by
  have hshift : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hf0 : HasDerivAt f f' (t + 0) := by simpa using hf
  convert hf0.comp (0 : ℝ) hshift using 1
  · rfl
  · exact (mul_one f').symm

private lemma hasDerivAt_affine_zero' (a b : ℝ) : HasDerivAt (fun h : ℝ ↦ a + b * h) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a

private lemma coordT_add_smul_of_eq_zero {p v : Spacetime} (hv : coordT v = 0) (h : ℝ) :
    coordT (p + h • v) = coordT p := by
  change coordT p + h * coordT v = coordT p; rw [hv, mul_zero, add_zero]

private lemma lineDeriv_eq_of_shift (g : ℝ → ℝ) {f : Spacetime → ℝ} {g' : ℝ}
    {p v : Spacetime} (hfn : (fun h : ℝ ↦ f (p + h • v)) = g) (hg : HasDerivAt g g' 0) :
    lineDeriv ℝ f p v = g' := by
  rw [lineDeriv, hfn]; exact hg.deriv

private lemma affine_spatial_shift (a b d : ℝ) (c : ℝ → ℝ) {p v : Spacetime}
    (hv : coordT v = 0) (h : ℝ) :
    c (coordT (p + h • v)) + a * coordX (p + h • v) +
      b * coordY (p + h • v) + d * coordZ (p + h • v) =
    (c (coordT p) + a * coordX p + b * coordY p + d * coordZ p) +
      (a * coordX v + b * coordY v + d * coordZ v) * h := by
  rw [show coordX (p + h • v) = coordX p + h * coordX v from rfl,
    show coordY (p + h • v) = coordY p + h * coordY v from rfl,
    show coordZ (p + h • v) = coordZ p + h * coordZ v from rfl,
    coordT_add_smul_of_eq_zero hv h]; ring

private lemma lineDeriv_const_add_cosh_of_dir
    (c₀ c₁ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₁₃ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c₀ + c₁ * Real.cosh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q))
        p v =
      c₁ * (ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v) *
        Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let aφ := ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v
  let φ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  refine lineDeriv_eq_of_shift (fun h ↦ c₀ + c₁ * Real.cosh (φ + aφ * h)) (funext fun h ↦ ?_) ?_
  · dsimp only [aφ, φ]; rw [affine_spatial_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ hv h]
  · have hcomp := (Real.hasDerivAt_cosh (φ + aφ * 0)).comp (0 : ℝ) (hasDerivAt_affine_zero' φ aφ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hcomp.const_mul c₁).const_add c₀

private lemma lineDeriv_sinh_phase_of_dir (c ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₁₃ : ℝ → ℝ)
    {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c * Real.sinh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q))
        p v =
      c * (ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v) *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let aφ := ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v
  let φ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  refine lineDeriv_eq_of_shift (fun h ↦ c * Real.sinh (φ + aφ * h)) (funext fun h ↦ ?_) ?_
  · dsimp only [aφ, φ]; rw [affine_spatial_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ hv h]
  · have hcomp := (Real.hasDerivAt_sinh (φ + aφ * 0)).comp (0 : ℝ) (hasDerivAt_affine_zero' φ aφ)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul c

private lemma lineDeriv_lumpHyperbolicXi_of_dir
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ)
    {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    lineDeriv ℝ (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) p v =
      2 * ((ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v) *
          (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        (ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v) *
          (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) +
      α₁₄ (coordT p) * (ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v) *
        Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let a₁ := ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v
  let a₂ := ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v
  let aφ := ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v
  let Z := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let S := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  let φ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  refine lineDeriv_eq_of_shift
    (fun h ↦ (Z + a₁ * h) ^ 2 + (S + a₂ * h) ^ 2 + ϑ₅ (coordT p) +
      α₁₄ (coordT p) * Real.cosh (φ + aφ * h))
    (funext fun h ↦ ?_) ?_
  · rw [lumpHyperbolicXi_def, quadraticAnsatzXi_def,
      affine_spatial_shift ϑ₁ ϑ₂ ϑ₃ ϑ₄ hv h, affine_spatial_shift ϑ₆ ϑ₇ ϑ₈ ϑ₉ hv h,
      affine_spatial_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ hv h, coordT_add_smul_of_eq_zero hv h]
  · have hd_quad : HasDerivAt (fun h : ℝ ↦ (Z + a₁ * h) ^ 2 + (S + a₂ * h) ^ 2 + ϑ₅ (coordT p))
        (2 * (a₁ * Z + a₂ * S)) 0 := by
      convert (((hasDerivAt_affine_zero' Z a₁).pow 2).add
        ((hasDerivAt_affine_zero' S a₂).pow 2)).add_const (ϑ₅ (coordT p)) using 1; ring
    have hd_hyp : HasDerivAt (fun h : ℝ ↦ α₁₄ (coordT p) * Real.cosh (φ + aφ * h))
        (α₁₄ (coordT p) * aφ * Real.sinh φ) 0 := by
      have hcomp := (Real.hasDerivAt_cosh (φ + aφ * 0)).comp (0 : ℝ) (hasDerivAt_affine_zero' φ aφ)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul (α₁₄ (coordT p))
    exact hd_quad.add hd_hyp

private lemma coordSliceDeriv_lumpHyperbolicXi_spatial
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ)
    {i : Fin 4} (hi : i ≠ idxT) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [i]
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) p =
      (2 * (ϑ₁ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₂ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₃ * (EuclideanSpace.single i (1 : ℝ) idxZ))) *
          (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        (2 * (ϑ₆ * (EuclideanSpace.single i (1 : ℝ) idxX) +
              ϑ₇ * (EuclideanSpace.single i (1 : ℝ) idxY) +
              ϑ₈ * (EuclideanSpace.single i (1 : ℝ) idxZ))) *
          (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) +
        (α₁₄ (coordT p) * (ϑ₁₀ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₁₁ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₁₂ * (EuclideanSpace.single i (1 : ℝ) idxZ))) *
          Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  rw [HirotaBilinear.coordSliceDeriv_singleton,
    lineDeriv_lumpHyperbolicXi_of_dir _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simp [coordT_def, Ne.symm hi])]
  simp only [coordX_def, coordY_def, coordZ_def]; ring

/-- First `x`-slice derivative of `lumpHyperbolicXi` at any spacetime point. -/
theorem coordSliceDeriv_lumpHyperbolicXi_idxX
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxX]
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) p =
      2 * (ϑ₁ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₆ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) +
      α₁₄ (coordT p) * ϑ₁₀ *
        Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  rw [coordSliceDeriv_lumpHyperbolicXi_spatial _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)]
  simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]; ring

private lemma affine_temporal_shift (a b d : ℝ) (c : ℝ → ℝ) (p : Spacetime) (h : ℝ) :
    c (coordT (p + h • EuclideanSpace.single idxT 1)) +
      a * coordX (p + h • EuclideanSpace.single idxT 1) +
      b * coordY (p + h • EuclideanSpace.single idxT 1) +
      d * coordZ (p + h • EuclideanSpace.single idxT 1) =
    c (coordT p + h) + (a * coordX p + b * coordY p + d * coordZ p) := by
  rw [show coordX (p + h • EuclideanSpace.single idxT 1) = coordX p by
      simp [coordX_def, idxX_def, idxT_def],
    show coordY (p + h • EuclideanSpace.single idxT 1) = coordY p by
      simp [coordY_def, idxY_def, idxT_def],
    show coordZ (p + h • EuclideanSpace.single idxT 1) = coordZ p by
      simp [coordZ_def, idxZ_def, idxT_def],
    show coordT (p + h • EuclideanSpace.single idxT 1) = coordT p + h by
      simp [coordT_def, idxT_def] ]
  ring

private lemma lineDeriv_idxT_first_deriv_lumpHyp
    (c₁ c₂ c₃ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) {ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ}
    {p : Spacetime} {ϑ₄' ϑ₉' ϑ₁₃' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p))
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) +
          c₃ * Real.sinh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q))
        p (EuclideanSpace.single idxT 1) =
      c₁ * ϑ₄' + c₂ * ϑ₉' +
        c₃ * ϑ₁₃' *
          Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let sx := ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let sy := ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  let sφ := ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  refine lineDeriv_eq_of_shift
    (fun h ↦ c₁ * (ϑ₄ (coordT p + h) + sx) + c₂ * (ϑ₉ (coordT p + h) + sy) +
      c₃ * Real.sinh (ϑ₁₃ (coordT p + h) + sφ))
    (funext fun h ↦ by
      rw [affine_temporal_shift ϑ₁ ϑ₂ ϑ₃ ϑ₄ p h, affine_temporal_shift ϑ₆ ϑ₇ ϑ₈ ϑ₉ p h,
        affine_temporal_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ p h]) ?_
  have h13s := (hasDerivAt_comp_const_add_zero (coordT p) h13).add_const sφ
  have hsh : HasDerivAt (fun h : ℝ ↦ c₃ * Real.sinh (ϑ₁₃ (coordT p + h) + sφ))
      (c₃ * ϑ₁₃' * Real.cosh (ϑ₁₃ (coordT p) + sφ)) 0 := by
    have hcomp := (Real.hasDerivAt_sinh (ϑ₁₃ (coordT p + 0) + sφ)).comp (0 : ℝ) h13s
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul c₃
  convert ((((hasDerivAt_comp_const_add_zero (coordT p) h4).add_const sx).const_mul c₁).add
    (((hasDerivAt_comp_const_add_zero (coordT p) h9).add_const sy).const_mul c₂)).add hsh using 1
  simp [sφ, add_assoc]

private lemma coordSliceDeriv_lumpHyperbolicXi_idxT_const
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ : ℝ) {ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ}
    {p : Spacetime} {ϑ₄' ϑ₉' ϑ₁₃' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p))
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) :
    HirotaBilinear.coordSliceDeriv [idxT]
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
          ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀)) p =
      2 * ϑ₄' * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        2 * ϑ₉' * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) +
        α₁₄₀ * ϑ₁₃' *
          Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let sx := ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let sy := ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  let sφ := ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  rw [HirotaBilinear.coordSliceDeriv_singleton]
  refine lineDeriv_eq_of_shift
    (fun h ↦ (ϑ₄ (coordT p + h) + sx) ^ 2 + (ϑ₉ (coordT p + h) + sy) ^ 2 + ϑ₅₀ +
      α₁₄₀ * Real.cosh (ϑ₁₃ (coordT p + h) + sφ))
    (funext fun h ↦ by
      rw [lumpHyperbolicXi_def, quadraticAnsatzXi_def,
        affine_temporal_shift ϑ₁ ϑ₂ ϑ₃ ϑ₄ p h, affine_temporal_shift ϑ₆ ϑ₇ ϑ₈ ϑ₉ p h,
        affine_temporal_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ p h]) ?_
  have h4s := (hasDerivAt_comp_const_add_zero (coordT p) h4).add_const sx
  have h9s := (hasDerivAt_comp_const_add_zero (coordT p) h9).add_const sy
  have h13s := (hasDerivAt_comp_const_add_zero (coordT p) h13).add_const sφ
  have hch : HasDerivAt (fun h : ℝ ↦ α₁₄₀ * Real.cosh (ϑ₁₃ (coordT p + h) + sφ))
      (α₁₄₀ * ϑ₁₃' * Real.sinh (ϑ₁₃ (coordT p) + sφ)) 0 := by
    have hcomp := (Real.hasDerivAt_cosh (ϑ₁₃ (coordT p + 0) + sφ)).comp (0 : ℝ) h13s
    simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul α₁₄₀
  convert (((h4s.pow 2).add (h9s.pow 2)).add_const ϑ₅₀).add hch using 1
  simp only [sx, sy, sφ, add_zero, add_assoc, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring

private lemma lineDeriv_first_deriv_lumpHyp_of_dir
    (c₁ c₂ c₃ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ)
    {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) +
          c₃ * Real.sinh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q))
        p v =
      c₁ * (ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v) +
        c₂ * (ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v) +
        c₃ * (ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v) *
          Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let a₁ := ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v
  let a₂ := ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v
  let aφ := ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v
  let Z := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let S := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  let φ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  refine lineDeriv_eq_of_shift
    (fun h ↦ (c₁ * Z + c₂ * S) + (c₁ * a₁ + c₂ * a₂) * h + c₃ * Real.sinh (φ + aφ * h))
    (funext fun h ↦ ?_) ?_
  · rw [affine_spatial_shift ϑ₁ ϑ₂ ϑ₃ ϑ₄ hv h, affine_spatial_shift ϑ₆ ϑ₇ ϑ₈ ϑ₉ hv h,
      affine_spatial_shift ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ hv h]; dsimp only [a₁, a₂, aφ, Z, S, φ]; ring
  · have hcomp := (Real.hasDerivAt_sinh (φ + aφ * 0)).comp (0 : ℝ) (hasDerivAt_affine_zero' φ aφ)
    have hsh : HasDerivAt (fun h : ℝ ↦ c₃ * Real.sinh (φ + aφ * h)) (c₃ * aφ * Real.cosh φ) 0 := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcomp.const_mul c₃
    exact (hasDerivAt_affine_zero' (c₁ * Z + c₂ * S) (c₁ * a₁ + c₂ * a₂)).add hsh

private lemma coordSliceDeriv_lumpHyperbolicXi_spatial_two
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ : ℝ) (ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ)
    {i j : Fin 4} (hi : i ≠ idxT) (hj : j ≠ idxT) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [i, j]
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
          ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀)) p =
      (2 * (ϑ₁ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₂ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₃ * (EuclideanSpace.single i (1 : ℝ) idxZ))) *
          (ϑ₁ * (EuclideanSpace.single j (1 : ℝ) idxX) +
            ϑ₂ * (EuclideanSpace.single j (1 : ℝ) idxY) +
            ϑ₃ * (EuclideanSpace.single j (1 : ℝ) idxZ)) +
        (2 * (ϑ₆ * (EuclideanSpace.single i (1 : ℝ) idxX) +
              ϑ₇ * (EuclideanSpace.single i (1 : ℝ) idxY) +
              ϑ₈ * (EuclideanSpace.single i (1 : ℝ) idxZ))) *
          (ϑ₆ * (EuclideanSpace.single j (1 : ℝ) idxX) +
            ϑ₇ * (EuclideanSpace.single j (1 : ℝ) idxY) +
            ϑ₈ * (EuclideanSpace.single j (1 : ℝ) idxZ)) +
        (α₁₄₀ *
            (ϑ₁₀ * (EuclideanSpace.single i (1 : ℝ) idxX) +
              ϑ₁₁ * (EuclideanSpace.single i (1 : ℝ) idxY) +
              ϑ₁₂ * (EuclideanSpace.single i (1 : ℝ) idxZ)) *
            (ϑ₁₀ * (EuclideanSpace.single j (1 : ℝ) idxX) +
              ϑ₁₁ * (EuclideanSpace.single j (1 : ℝ) idxY) +
              ϑ₁₂ * (EuclideanSpace.single j (1 : ℝ) idxZ))) *
          Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
    show (fun r ↦ lineDeriv ℝ _ r (EuclideanSpace.single i 1)) =
      HirotaBilinear.coordSliceDeriv [i] _ from rfl,
    funext (coordSliceDeriv_lumpHyperbolicXi_spatial _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi),
    lineDeriv_first_deriv_lumpHyp_of_dir _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (v := EuclideanSpace.single j 1) (by simp [coordT_def, Ne.symm hj]) p]
  simp only [coordX_def, coordY_def, coordZ_def]

private lemma coordSliceDeriv_lumpHyperbolicXi_spatial_idxT
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ : ℝ) {ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ}
    {i : Fin 4} (hi : i ≠ idxT) {p : Spacetime} {ϑ₄' ϑ₉' ϑ₁₃' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p))
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) :
    HirotaBilinear.coordSliceDeriv [i, idxT]
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
          ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀)) p =
      2 * ((ϑ₁ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₂ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₃ * (EuclideanSpace.single i (1 : ℝ) idxZ)) * ϑ₄' +
          (ϑ₆ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₇ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₈ * (EuclideanSpace.single i (1 : ℝ) idxZ)) * ϑ₉') +
        (α₁₄₀ * (ϑ₁₀ * (EuclideanSpace.single i (1 : ℝ) idxX) +
            ϑ₁₁ * (EuclideanSpace.single i (1 : ℝ) idxY) +
            ϑ₁₂ * (EuclideanSpace.single i (1 : ℝ) idxZ)) * ϑ₁₃') *
          Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
    show (fun r ↦ lineDeriv ℝ _ r (EuclideanSpace.single i 1)) =
      HirotaBilinear.coordSliceDeriv [i] _ from rfl,
    funext (coordSliceDeriv_lumpHyperbolicXi_spatial _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi),
    lineDeriv_idxT_first_deriv_lumpHyp _ _ _ _ _ _ _ _ _ _ _ _ h4 h9 h13]
  ring

/-- Algebraic polynomial reduction of `expandedBilinearBkpResidual` on the lump-hyperbolic ansatz
`lumpHyperbolicXi` (Eq. (18)) with constant `ϑ₅(t) = ϑ₅₀` and `α₁₄(t) = α₁₄₀`. -/
theorem expandedBilinearBkpResidual_lumpHyperbolicXi
    (a b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ : ℝ)
    (ϑ₄ ϑ₉ ϑ₁₃ : ℝ → ℝ) {p : Spacetime} {ϑ₄' ϑ₉' ϑ₁₃' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p))
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) :
    let ζ : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
    let ς : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
    let φ : ℝ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
    let ch : ℝ := Real.cosh φ
    let sh : ℝ := Real.sinh φ
    expandedBilinearBkpResidual a b
        (lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
          ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀)) p =
      (4 * a (coordT p) * α₁₄₀ ^ 2 * ϑ₁₀ ^ 3 * ϑ₁₁ +
          12 * a (coordT p) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) +
          α₁₄₀ ^ 2 * b (coordT p) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) +
          α₁₄₀ ^ 2 * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₁₃' +
          2 * ϑ₅₀ *
            (b (coordT p) * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) +
              (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉')) +
        α₁₄₀ *
          (6 * a (coordT p) * ϑ₁₀ *
              (ϑ₁ * ϑ₂ * ϑ₁₀ + ϑ₁ ^ 2 * ϑ₁₁ + ϑ₆ ^ 2 * ϑ₁₁ + ϑ₆ * ϑ₇ * ϑ₁₀) +
            ϑ₅₀ *
              (a (coordT p) * ϑ₁₀ ^ 3 * ϑ₁₁ + b (coordT p) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) +
                (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₁₃') +
            2 *
              (b (coordT p) * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) +
                (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉')) * ch +
        2 *
          (b (coordT p) * (-ϑ₁ ^ 2 - ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2) -
            (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉') * (ζ ^ 2 - ς ^ 2) -
        4 *
          (2 * b (coordT p) * (ϑ₁ * ϑ₆ + ϑ₃ * ϑ₈) +
            (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₉' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₄') * (ζ * ς) +
        α₁₄₀ *
          (a (coordT p) * ϑ₁₀ ^ 3 * ϑ₁₁ + b (coordT p) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) +
            (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₁₃') * (ζ ^ 2 + ς ^ 2) * ch -
        2 * α₁₄₀ *
          (3 * a (coordT p) * ϑ₁ * ϑ₁₀ ^ 2 * ϑ₁₁ + a (coordT p) * ϑ₁₀ ^ 3 * ϑ₂ +
            2 * b (coordT p) * (ϑ₁ * ϑ₁₀ + ϑ₃ * ϑ₁₂) +
            (ϑ₁ + ϑ₂ + ϑ₃) * ϑ₁₃' + (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₄') * (ζ * sh) -
        2 * α₁₄₀ *
          (3 * a (coordT p) * ϑ₆ * ϑ₁₀ ^ 2 * ϑ₁₁ + a (coordT p) * ϑ₁₀ ^ 3 * ϑ₇ +
            2 * b (coordT p) * (ϑ₆ * ϑ₁₀ + ϑ₈ * ϑ₁₂) +
            (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₁₃' + (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₉') * (ς * sh) := by
  let ξ := lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
    ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀)
  have hξs {i : Fin 4} (hi : i ≠ idxT) :=
    coordSliceDeriv_lumpHyperbolicXi_spatial ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂
      ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀) hi p
  have hξst {i : Fin 4} (hi : i ≠ idxT) :=
    coordSliceDeriv_lumpHyperbolicXi_spatial_idxT ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀
      hi h4 h9 h13
  have hξx := coordSliceDeriv_lumpHyperbolicXi_idxX
    ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ (fun _ ↦ ϑ₅₀) ϑ₉ ϑ₁₃ (fun _ ↦ α₁₄₀) p
  have hξy : HirotaBilinear.coordSliceDeriv [idxY] ξ p =
      2 * ϑ₂ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        2 * ϑ₇ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) +
        α₁₄₀ * ϑ₁₁ *
          Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hξs (i := idxY) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξz : HirotaBilinear.coordSliceDeriv [idxZ] ξ p =
      2 * ϑ₃ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        2 * ϑ₈ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) +
        α₁₄₀ * ϑ₁₂ *
          Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hξs (i := idxZ) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξt := coordSliceDeriv_lumpHyperbolicXi_idxT_const
    ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ h4 h9 h13
  have hξxx_fn : HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ =
      fun q ↦ 2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) + (α₁₄₀ * ϑ₁₀ ^ 2) *
        Real.cosh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q) := by
    ext q; rw [coordSliceDeriv_lumpHyperbolicXi_spatial_two _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by decide) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]; ring
  have hξxy : HirotaBilinear.coordSliceDeriv [idxX, idxY] ξ p =
      2 * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) + (α₁₄₀ * ϑ₁₀ * ϑ₁₁) *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [coordSliceDeriv_lumpHyperbolicXi_spatial_two
      ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ ϑ₄ ϑ₉ ϑ₁₃ (i := idxX) (j := idxY)
      (by decide) (by decide) p]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]; ring
  have hξzz : HirotaBilinear.coordSliceDeriv [idxZ, idxZ] ξ p =
      2 * (ϑ₃ ^ 2 + ϑ₈ ^ 2) + (α₁₄₀ * ϑ₁₂ ^ 2) *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [coordSliceDeriv_lumpHyperbolicXi_spatial_two
      ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₅₀ α₁₄₀ ϑ₄ ϑ₉ ϑ₁₃ (i := idxZ) (j := idxZ)
      (by decide) (by decide) p]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]; ring
  have hξxxx_fn : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] ξ =
      fun q ↦ (α₁₄₀ * ϑ₁₀ ^ 3) *
        Real.sinh (ϑ₁₃ (coordT q) + ϑ₁₀ * coordX q + ϑ₁₁ * coordY q + ϑ₁₂ * coordZ q) := by
    ext q; rw [show [idxX, idxX, idxX] = [idxX, idxX] ++ [idxX] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxx_fn, HirotaBilinear.coordSliceDeriv_singleton,
      lineDeriv_const_add_cosh_of_dir (2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2)) (α₁₄₀ * ϑ₁₀ ^ 2)
        ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ (v := EuclideanSpace.single idxX 1)
        (by simp [coordT_def, idxX_def, idxT_def]) q]
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, coordX_def, coordY_def, coordZ_def,
      EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
    ring
  have hξxxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxY] ξ p =
      (α₁₄₀ * ϑ₁₀ ^ 2 * ϑ₁₁) *
        Real.sinh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [show [idxX, idxX, idxY] = [idxX, idxX] ++ [idxY] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxx_fn, HirotaBilinear.coordSliceDeriv_singleton,
      lineDeriv_const_add_cosh_of_dir (2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2)) (α₁₄₀ * ϑ₁₀ ^ 2)
        ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ (v := EuclideanSpace.single idxY 1)
        (by simp [coordT_def, idxY_def, idxT_def]) p]
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, coordX_def, coordY_def, coordZ_def,
      EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξxxxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] ξ p =
      (α₁₄₀ * ϑ₁₀ ^ 3 * ϑ₁₁) *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [show [idxX, idxX, idxX, idxY] = [idxX, idxX, idxX] ++ [idxY] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxxx_fn, HirotaBilinear.coordSliceDeriv_singleton,
      lineDeriv_sinh_phase_of_dir (α₁₄₀ * ϑ₁₀ ^ 3) ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃
        (v := EuclideanSpace.single idxY 1) (by simp [coordT_def, idxY_def, idxT_def]) p]
    simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, coordX_def, coordY_def, coordZ_def,
      EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξxt : HirotaBilinear.coordSliceDeriv [idxX, idxT] ξ p =
      2 * (ϑ₁ * ϑ₄' + ϑ₆ * ϑ₉') + (α₁₄₀ * ϑ₁₀ * ϑ₁₃') *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hξst (i := idxX) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξyt : HirotaBilinear.coordSliceDeriv [idxY, idxT] ξ p =
      2 * (ϑ₂ * ϑ₄' + ϑ₇ * ϑ₉') + (α₁₄₀ * ϑ₁₁ * ϑ₁₃') *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hξst (i := idxY) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  have hξzt : HirotaBilinear.coordSliceDeriv [idxZ, idxT] ξ p =
      2 * (ϑ₃ * ϑ₄' + ϑ₈ * ϑ₉') + (α₁₄₀ * ϑ₁₂ * ϑ₁₃') *
        Real.cosh (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hξst (i := idxZ) (by decide)]
    simp [EuclideanSpace.single, idxX_def, idxY_def, idxZ_def]
  dsimp only
  change expandedBilinearBkpResidual a b ξ p = _
  rw [expandedBilinearBkpResidual_def, hξx, hξy, hξz, hξt, hξxx_fn, hξxy, hξzz,
    hξxxx_fn, hξxxy, hξxxxy, hξxt, hξyt, hξzt]
  dsimp only [ξ]
  rw [lumpHyperbolicXi_def, quadraticAnsatzXi_def]
  have hid := Real.cosh_sq_sub_sinh_sq
    (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
  linear_combination
    (α₁₄₀ ^ 2 * (4 * a (coordT p) * ϑ₁₀ ^ 3 * ϑ₁₁ + b (coordT p) * (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) +
      (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * ϑ₁₃')) * hid

/-! ### 2. Parameter Family (Eq. (19)), Positivity, and PDE Solution Theorems -/

/-- Variable coefficient `a(t)` determined by Eq. (19). -/
@[expose] def lumpHypACoeff (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(4 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * ϑ₅ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * b t) /
    (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ ^ 3 * ϑ₁₁ * α₁₄ ^ 2)

theorem lumpHypACoeff_def (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b t =
      -(4 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * ϑ₅ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * b t) /
        (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ ^ 3 * ϑ₁₁ * α₁₄ ^ 2) := rfl

/-- Phase integral `ϑ₄(t)` from Eq. (19). -/
@[expose] def lumpHypTheta4 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₈ + ∫ s in (1 : ℝ)..t,
    ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)

theorem lumpHypTheta4_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b t =
      η₁₈ + ∫ s in (1 : ℝ)..t,
        ((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2) := rfl

/-- Phase integral `ϑ₉(t)` from Eq. (19). -/
@[expose] def lumpHypTheta9 (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₉ + ∫ s in (1 : ℝ)..t,
    ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b s) /
      (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)

theorem lumpHypTheta9_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b t =
      η₁₉ + ∫ s in (1 : ℝ)..t,
        ((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b s) /
          (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆) := rfl

/-- Hyperbolic phase integral `ϑ₁₃(t)` from Eq. (19). -/
@[expose] def lumpHypTheta13 (ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ : ℝ) (a b : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₂₀ - ∫ s in (1 : ℝ)..t,
    (ϑ₁₁ * ϑ₁₀ ^ 3 * a s + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b s) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)

theorem lumpHypTheta13_def (ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ : ℝ) (a b : ℝ → ℝ) (t : ℝ) :
    lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b t =
      η₂₀ - ∫ s in (1 : ℝ)..t,
        (ϑ₁₁ * ϑ₁₀ ^ 3 * a s + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b s) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) := rfl

/-- Auxiliary bilinear `τ`-function `ξ(x, y, z, t)` defined by Eq. (18) and Eq. (19). -/
@[expose] def lumpHyperbolicTau (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ) (b : ℝ → ℝ) :
    Spacetime → ℝ :=
  let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
  let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
  let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
  let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
  lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
    (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b) (fun _ ↦ ϑ₅)
    (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b) (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b) (fun _ ↦ α₁₄)

theorem lumpHyperbolicTau_def (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ) (b : ℝ → ℝ)
    (p : Spacetime) :
    lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b p =
      (let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
      let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
      let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
      let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
      lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
        (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b) (fun _ ↦ ϑ₅)
        (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b)
        (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b) (fun _ ↦ α₁₄) p) := rfl

/-- Positivity of `lumpHypAlpha14` when `0 < ϑ₅`, `0 < ϑ₆`, and `0 < ϑ₁₀`. -/
theorem lumpHypAlpha14_pos {ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ : ℝ}
    (h5 : 0 < ϑ₅) (h6 : 0 < ϑ₆) (h10 : 0 < ϑ₁₀) : 0 < lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ := by
  rw [lumpHypAlpha14_def]
  have h16 : 0 < ϑ₁ ^ 2 + ϑ₆ ^ 2 := by positivity
  positivity

/-- Global strict positivity of `lumpHyperbolicTau` across all of `ℝ⁴` under the positive radicand
and `0 < ϑ₅` conditions of Eq. (19). -/
theorem lumpHyperbolicTau_pos (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ) (b : ℝ → ℝ)
    (h5 : 0 < ϑ₅)
    (hrad6 : 0 < lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (hrad10 : 0 < lumpHypRad10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂)
    (p : Spacetime) :
    0 < lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b p := by
  let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
  let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
  have h14 : 0 < lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀ :=
    lumpHypAlpha14_pos h5 (Real.sqrt_pos.mpr hrad6) (Real.sqrt_pos.mpr hrad10)
  let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ (lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀) b
  have hcosh : 1 ≤ Real.cosh
      (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b (coordT p) +
        ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := Real.one_le_cosh _
  dsimp only [lumpHyperbolicTau]; rw [lumpHyperbolicXi_def, quadraticAnsatzXi_def]
  nlinarith [sq_nonneg (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b (coordT p) +
      ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p),
    sq_nonneg (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b (coordT p) +
      ϑ₆ * coordX p + -(ϑ₁ * ϑ₂) / ϑ₆ * coordY p + -(ϑ₁ * ϑ₃) / ϑ₆ * coordZ p)]

private lemma lumpHypACoeff_eq_mul (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ : ℝ) (b : ℝ → ℝ) :
    lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b =
      fun t : ℝ ↦
        (-(4 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * ϑ₅ * (ϑ₁ ^ 2 + ϑ₆ ^ 2)) /
          (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ ^ 3 * ϑ₁₁ * α₁₄ ^ 2)) * b t := by
  ext t; dsimp only [lumpHypACoeff]; ring

private lemma contDiff_primitive_const_mul {b : ℝ → ℝ} {k : ℕ} (hb : ContDiff ℝ k b)
    (η c : ℝ) : ContDiff ℝ (k + 1 : ℕ) (fun t : ℝ ↦ η + ∫ s in (1 : ℝ)..t, (c * b s)) :=
  contDiff_primitive (contDiff_const.mul hb) η

/-- `C^(k + 1)` regularity of `lumpHyperbolicTau` on all of `ℝ⁴` when `b` is `C^k`. -/
theorem contDiff_lumpHyperbolicTau (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ)
    {b : ℝ → ℝ} {k : ℕ} (hb : ContDiff ℝ k b) :
    ContDiff ℝ (k + 1 : ℕ) (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) := by
  let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
  let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
  let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
  let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
  have ha : ContDiff ℝ k a := by
    rw [show a = lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b from rfl, lumpHypACoeff_eq_mul]
    exact contDiff_const.mul hb
  have h4 : ContDiff ℝ (k + 1 : ℕ) (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b) := by
    have h4eq : lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b = fun t : ℝ ↦
        η₁₈ + ∫ s in (1 : ℝ)..t,
          (((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2)) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)) * b s := by
      ext t; simp only [lumpHypTheta4]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h4eq]
    exact contDiff_primitive_const_mul hb η₁₈ _
  have h9 : ContDiff ℝ (k + 1 : ℕ) (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b) := by
    have h9eq : lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b = fun t : ℝ ↦
        η₁₉ + ∫ s in (1 : ℝ)..t,
          (((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃))) /
            (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) * b s := by
      ext t; simp only [lumpHypTheta9]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h9eq]
    exact contDiff_primitive_const_mul hb η₁₉ _
  have h13 : ContDiff ℝ (k + 1 : ℕ) (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b) := by
    have hg : ContDiff ℝ k (fun s : ℝ ↦
        (ϑ₁₁ * ϑ₁₀ ^ 3 / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * a s +
          ((ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * b s) :=
      (contDiff_const.mul ha).add (contDiff_const.mul hb)
    have h13eq : lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b = fun t : ℝ ↦
        η₂₀ - (0 + ∫ s in (1 : ℝ)..t,
          ((ϑ₁₁ * ϑ₁₀ ^ 3 / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * a s +
            ((ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * b s)) := by
      ext t; simp only [lumpHypTheta13, zero_add]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h13eq]
    exact contDiff_const.sub (contDiff_primitive hg 0)
  exact contDiff_lumpHyperbolicXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
    h4 contDiff_const h9 h13 contDiff_const

/-- `lumpHyperbolicTau` solves the expanded bilinear BKP equation (Eq. (3)) everywhere on `ℝ⁴`
when `b` is continuous and the non-degeneracy conditions of Eq. (19) hold. -/
theorem isExpandedBilinearBkpOn_lumpHyperbolic
    (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (h5 : 0 < ϑ₅)
    (hrad6 : 0 < lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (hrad10 : 0 < lumpHypRad10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂)
    (h11 : ϑ₁₁ ≠ 0)
    (hsum : lumpHypTheta10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂ + ϑ₁₁ + ϑ₁₂ ≠ 0) :
    let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
    let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
    let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
    IsExpandedBilinearBkpOn
      (lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b) b
      (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) Set.univ := by
  dsimp only
  intro p _
  set ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
  set ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
  set α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
  have h6_pos : 0 < ϑ₆ := Real.sqrt_pos.mpr hrad6
  have h6 : ϑ₆ ≠ 0 := h6_pos.ne'
  have h10 : ϑ₁₀ ≠ 0 := (Real.sqrt_pos.mpr hrad10).ne'
  have hden4 : (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2 ≠ 0 := by positivity
  have hden_a : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2 ≠ 0 := by
    rw [show ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2 = (ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2 by ring]
    exact hden4
  have hden10 : ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2 ≠ 0 := by
    intro h0; rw [lumpHypRad10_def, h0, div_zero] at hrad10; exact lt_irrefl 0 hrad10
  have h6sq : ϑ₆ ^ 2 = lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ := Real.sq_sqrt hrad6.le
  have h10sq : ϑ₁₀ ^ 2 = lumpHypRad10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ := Real.sq_sqrt hrad10.le
  have hden6 : (2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 + (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2 ≠ 0 := by
    intro h0; rw [lumpHypRad6_def, h0, div_zero] at hrad6; exact lt_irrefl 0 hrad6
  have h14sq : α₁₄ ^ 2 = 2 * ϑ₅ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) / ϑ₁₀ ^ 2 := by
    dsimp only [α₁₄]; rw [lumpHypAlpha14_def]
    have h16 : 0 ≤ ϑ₁ ^ 2 + ϑ₆ ^ 2 := by positivity
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h5.le,
      Real.sq_sqrt h16]
  set a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
  have ha_simp : a (coordT p) =
      -(2 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) * b (coordT p)) /
        (3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + ϑ₃ ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ * ϑ₁₁) := by
    dsimp only [a, lumpHypACoeff]; rw [h14sq]
    have h16 : ϑ₁ ^ 2 + ϑ₆ ^ 2 ≠ 0 := by positivity
    field_simp [h5.ne', h16, h10, h11, hden_a]; ring
  have ha_cont : Continuous a := by
    dsimp only [a]; rw [lumpHypACoeff_eq_mul]; exact continuous_const.mul hb
  have h4 : HasDerivAt (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b)
      (((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b (coordT p)) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2))
      (coordT p) :=
    primitive_hasDerivAt_of_continuous (continuous_const.mul hb |>.div_const _) η₁₈ (coordT p)
  have h9 : HasDerivAt (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b)
      (((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b (coordT p)) /
        (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) (coordT p) :=
    primitive_hasDerivAt_of_continuous (continuous_const.mul hb |>.div_const _) η₁₉ (coordT p)
  have h13 : HasDerivAt (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b)
      (-(ϑ₁₁ * ϑ₁₀ ^ 3 * a (coordT p) + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b (coordT p)) /
        (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) (coordT p) := by
    have hg : Continuous (fun s : ℝ ↦
        (ϑ₁₁ * ϑ₁₀ ^ 3 * a s + (ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) * b s) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) :=
      ((continuous_const.mul ha_cont).add (continuous_const.mul hb)).div_const _
    have hp13 := (primitive_hasDerivAt_of_continuous hg 0 (coordT p)).const_sub η₂₀
    convert hp13 using 1; · ext t; simp [lumpHypTheta13]
    · ring
  have hc1 := lumpHyp_coeff_ch_quad_zero (a (coordT p)) (b (coordT p)) hsum rfl
  obtain ⟨hc2, hc3⟩ := lumpHyp_coeff_lump_quad_and_cross_zero (b (coordT p)) ϑ₁
    h6 hden4 rfl rfl rfl rfl
  have hc4 := lumpHyp_coeff_ch_const_zero (a (coordT p)) (b (coordT p)) ϑ₁
    h6 h10 h11 hden4 hden_a rfl rfl ha_simp rfl rfl
  obtain ⟨hc5, hc6⟩ := lumpHyp_coeff_sh_zero (a (coordT p)) (b (coordT p)) ϑ₁
    h6 h10 h11 hsum hden4 hden_a hden10 hden6 h6sq h10sq rfl rfl ha_simp rfl rfl rfl
  have hc7 : ϑ₁ * ϑ₂ + ϑ₆ * (-(ϑ₁ * ϑ₂) / ϑ₆) = 0 := by field_simp [h6]; ring
  have hc8 : α₁₄ ^ 2 * ϑ₁₀ ^ 2 - 2 * ϑ₅ * (ϑ₁ ^ 2 + ϑ₆ ^ 2) = 0 := by
    rw [h14sq]; field_simp [h10]; ring
  dsimp only [lumpHyperbolicTau]
  rw [expandedBilinearBkpResidual_lumpHyperbolicXi a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 h9 h13]
  set ζ := lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  set ς := lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b (coordT p) +
    ϑ₆ * coordX p + -(ϑ₁ * ϑ₂) / ϑ₆ * coordY p + -(ϑ₁ * ϑ₃) / ϑ₆ * coordZ p
  set φ := lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b (coordT p) +
    ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  linear_combination
    (α₁₄ ^ 2 + α₁₄ * ϑ₅ * Real.cosh φ + α₁₄ * (ζ ^ 2 + ς ^ 2) * Real.cosh φ) * hc1 +
    (12 * a (coordT p) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) - 6 * a (coordT p) * ϑ₅ * ϑ₁₀ ^ 2) * hc7 +
    (2 * ϑ₅ + 2 * α₁₄ * Real.cosh φ) * hc4 +
    (3 * a (coordT p) * ϑ₁₀ * ϑ₁₁) * hc8 +
    (2 * (ζ ^ 2 - ς ^ 2)) * hc2 -
    (4 * (ζ * ς)) * hc3 -
    (2 * α₁₄ * (ζ * Real.sinh φ)) * hc5 -
    (2 * α₁₄ * (ς * Real.sinh φ)) * hc6

/-- Cole–Hopf lump-hyperbolic solution theorem: `u = (6 / ρ) (ln ξ)_x` solves Eq. (1) on all of
`ℝ⁴` whenever `ρ ≠ 0`, `b` is continuous, and the non-degeneracy conditions of Eq. (19) hold. -/
theorem coleHopfTransform_lumpHyperbolic_solves_bkp
    (ρ : ℝ) (hρ : ρ ≠ 0) (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ)
    (b : ℝ → ℝ) (hb : Continuous b)
    (h5 : 0 < ϑ₅)
    (hrad6 : 0 < lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (hrad10 : 0 < lumpHypRad10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂)
    (h11 : ϑ₁₁ ≠ 0)
    (hsum : lumpHypTheta10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂ + ϑ₁₁ + ϑ₁₂ ≠ 0) :
    let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
    let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
    let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
    IsBkpSolutionOn ρ
      (lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b) b
      (coleHopfTransform ρ (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b)) Set.univ := by
  intro ϑ₆ ϑ₁₀ α₁₄ p hp
  let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
  have hb0 : ContDiff ℝ 0 b := contDiff_zero.mpr hb
  have ha0 : ContDiff ℝ 0 a := by
    rw [show a = lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b from rfl, lumpHypACoeff_eq_mul]
    exact contDiff_const.mul hb0
  have h4_cd : ContDiff ℝ 1 (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b) := by
    have h4eq : lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b = fun t : ℝ ↦
        η₁₈ + ∫ s in (1 : ℝ)..t,
          (((ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2)) / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)) * b s := by
      ext t; simp only [lumpHypTheta4]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h4eq]
    simpa using contDiff_primitive_const_mul hb0 η₁₈ _
  have h9_cd : ContDiff ℝ 1 (lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b) := by
    have h9eq : lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b = fun t : ℝ ↦
        η₁₉ + ∫ s in (1 : ℝ)..t,
          (((ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃))) /
            (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) * b s := by
      ext t; simp only [lumpHypTheta9]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h9eq]
    simpa using contDiff_primitive_const_mul hb0 η₁₉ _
  have h13_cd : ContDiff ℝ 1 (lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b) := by
    have hg : ContDiff ℝ 0 (fun s : ℝ ↦
        (ϑ₁₁ * ϑ₁₀ ^ 3 / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * a s +
          ((ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * b s) :=
      (contDiff_const.mul ha0).add (contDiff_const.mul hb0)
    have h13eq : lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b = fun t : ℝ ↦
        η₂₀ - (0 + ∫ s in (1 : ℝ)..t,
          ((ϑ₁₁ * ϑ₁₀ ^ 3 / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * a s +
            ((ϑ₁₀ ^ 2 + ϑ₁₂ ^ 2) / (ϑ₁₀ + ϑ₁₁ + ϑ₁₂)) * b s)) := by
      ext t; simp only [lumpHypTheta13, zero_add]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [h13eq]
    simpa using contDiff_const.sub (contDiff_primitive hg 0)
  let F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun z ↦
    (z.2.1 + ϑ₁ * z.1.1 + ϑ₂ * z.1.2.1 + ϑ₃ * z.1.2.2) ^ 2 +
      (z.2.2.1 + ϑ₆ * z.1.1 + (-(ϑ₁ * ϑ₂) / ϑ₆) * z.1.2.1 +
        (-(ϑ₁ * ϑ₃) / ϑ₆) * z.1.2.2) ^ 2 +
      ϑ₅ +
      α₁₄ * Real.cosh (z.2.2.2 + ϑ₁₀ * z.1.1 + ϑ₁₁ * z.1.2.1 + ϑ₁₂ * z.1.2.2)
  let θ : ℝ → ℝ × ℝ × ℝ := fun t ↦
    (lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b t,
      lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b t,
      lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b t)
  have hF : ContDiff ℝ 5 F := by dsimp only [F]; fun_prop
  have hθ : ContDiff ℝ 1 θ := h4_cd.prodMk (h9_cd.prodMk h13_cd)
  have hτ_eq : lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b =
      fun q ↦ F (spatialProj q, θ (coordT q)) := by
    ext q; rfl
  have hexp := isExpandedBilinearBkpOn_lumpHyperbolic ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b hb
    h5 hrad6 hrad10 h11 hsum
  have hpos := lumpHyperbolicTau_pos ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b h5 hrad6 hrad10
  rw [hτ_eq] at hexp hpos ⊢
  exact coleHopfTransform_solves_bkp_of_expanded_spatial_time ρ hρ a b hF hθ isOpen_univ
    (fun q _ ↦ hpos q) hexp hp

/-! ### 3. Explicit Solution (Eq. (20)) and Benchmark Specialization (Eq. (21), Figs. 6–8) -/

/-- Explicit lump-hyperbolic wave solution `u(x, y, z, t)` of Eq. (20). -/
@[expose] def lumpHyperbolicSol (ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ)
    (b : ℝ → ℝ) (p : Spacetime) : ℝ :=
  let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
  let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
  let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
  let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
  let ζ := lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let ς := lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b (coordT p) +
    ϑ₆ * coordX p - (coordY p * ϑ₁ * ϑ₂) / ϑ₆ - (coordZ p * ϑ₁ * ϑ₃) / ϑ₆
  let φ := lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b (coordT p) +
    ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  (6 * (ϑ₁₀ * α₁₄ * Real.sinh φ + 2 * ϑ₁ * ζ + 2 * ϑ₆ * ς)) /
    (ρ * (α₁₄ * Real.cosh φ + ζ ^ 2 + ς ^ 2 + ϑ₅))

theorem lumpHyperbolicSol_def (ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ)
    (b : ℝ → ℝ) (p : Spacetime) :
    lumpHyperbolicSol ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b p =
      (let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
      let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
      let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
      let a := lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b
      let ζ := lumpHypTheta4 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₈ b (coordT p) +
        ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
      let ς := lumpHypTheta9 ϑ₁ ϑ₂ ϑ₃ ϑ₆ η₁₉ b (coordT p) +
        ϑ₆ * coordX p - (coordY p * ϑ₁ * ϑ₂) / ϑ₆ - (coordZ p * ϑ₁ * ϑ₃) / ϑ₆
      let φ := lumpHypTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₂₀ a b (coordT p) +
        ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
      (6 * (ϑ₁₀ * α₁₄ * Real.sinh φ + 2 * ϑ₁ * ζ + 2 * ϑ₆ * ς)) /
        (ρ * (α₁₄ * Real.cosh φ + ζ ^ 2 + ς ^ 2 + ϑ₅))) := rfl

/-- Equality `coleHopfTransform ρ (lumpHyperbolicTau ...) p = lumpHyperbolicSol ... p`
representing Eq. (20). -/
theorem coleHopfTransform_lumpHyperbolic_eq
    (ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ) (b : ℝ → ℝ) (hb : Continuous b)
    (h5 : 0 < ϑ₅)
    (hrad6 : 0 < lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (hrad10 : 0 < lumpHypRad10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂)
    (p : Spacetime) :
    coleHopfTransform ρ (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) p =
      lumpHyperbolicSol ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b p := by
  have hξ1 : ContDiff ℝ 1 (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) :=
    contDiff_lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ (contDiff_zero.mpr hb)
  rw [coleHopfTransform_eq_div ρ isOpen_univ hξ1.contDiffOn
    (fun q _ ↦ lumpHyperbolicTau_pos ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b h5 hrad6 hrad10 q)
    (Set.mem_univ p)]
  dsimp only [lumpHyperbolicTau, lumpHyperbolicSol]
  rw [coordSliceDeriv_lumpHyperbolicXi_idxX, lumpHyperbolicXi_def, quadraticAnsatzXi_def,
    div_mul_div_comm]
  congr 1 <;> ring

/-- The explicit lump-hyperbolic wave solution `lumpHyperbolicSol` (Eq. (20)) solves Eq. (1)
everywhere on `ℝ⁴` under the hypotheses of Eq. (19). -/
theorem lumpHyperbolicSol_solves_bkp
    (ρ : ℝ) (hρ : ρ ≠ 0) (ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ : ℝ)
    (b : ℝ → ℝ) (hb : Continuous b)
    (h5 : 0 < ϑ₅)
    (hrad6 : 0 < lumpHypRad6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂)
    (hrad10 : 0 < lumpHypRad10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂)
    (h11 : ϑ₁₁ ≠ 0)
    (hsum : lumpHypTheta10 ϑ₂ ϑ₃ (lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂) ϑ₁₁ ϑ₁₂ + ϑ₁₁ + ϑ₁₂ ≠ 0) :
    let ϑ₆ := lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂
    let ϑ₁₀ := lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂
    let α₁₄ := lumpHypAlpha14 ϑ₁ ϑ₅ ϑ₆ ϑ₁₀
    IsBkpSolutionOn ρ
      (lumpHypACoeff ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₆ ϑ₁₀ ϑ₁₁ α₁₄ b) b
      (lumpHyperbolicSol ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) Set.univ := by
  have hsol := coleHopfTransform_lumpHyperbolic_solves_bkp ρ hρ
    ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b hb h5 hrad6 hrad10 h11 hsum
  have heq : coleHopfTransform ρ (lumpHyperbolicTau ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b) =
      lumpHyperbolicSol ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b :=
    funext (coleHopfTransform_lumpHyperbolic_eq ρ ϑ₁ ϑ₂ ϑ₃ ϑ₅ ϑ₁₁ ϑ₁₂ η₁₈ η₁₉ η₂₀ b
      hb h5 hrad6 hrad10)
  dsimp only at hsol ⊢
  rwa [heq] at hsol

/-- Split-radical identity reconciling the printed ratio `√N₆ / √D₆` in Eq. (19) with
`lumpHypTheta6` whenever the numerator radicand is non-negative. -/
theorem lumpHypTheta6_eq_div_sqrt (ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ : ℝ)
    (hnum : 0 ≤ (ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) *
      (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)) :
    lumpHypTheta6 ϑ₂ ϑ₃ ϑ₁₁ ϑ₁₂ =
      Real.sqrt ((ϑ₃ * ϑ₁₁ - ϑ₂ * ϑ₁₂) *
          (ϑ₃ * (2 * ϑ₂ + ϑ₃) * ϑ₁₁ + ϑ₂ * (ϑ₂ + 2 * ϑ₃) * ϑ₁₂)) /
        Real.sqrt ((2 * ϑ₂ + ϑ₃) * ϑ₁₁ ^ 2 +
          (3 * ϑ₂ + 2 * ϑ₃) * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₂ * ϑ₁₂ ^ 2) := by
  rw [lumpHypTheta6_def, lumpHypRad6_def, Real.sqrt_div hnum]

/-- Split-radical identity reconciling the printed ratio `√N₁₀ / √D₁₀` in Eq. (19) with
`lumpHypTheta10` whenever the numerator radicand is non-negative. -/
theorem lumpHypTheta10_eq_div_sqrt (ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ : ℝ)
    (hnum : 0 ≤ 3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
      6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
      3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) :
    lumpHypTheta10 ϑ₂ ϑ₃ ϑ₆ ϑ₁₁ ϑ₁₂ =
      Real.sqrt (3 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₁ ^ 2 +
          6 * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * ϑ₁₂ * ϑ₁₁ -
          3 * (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₆ ^ 2) * ϑ₁₂ ^ 2) /
        Real.sqrt (ϑ₂ ^ 2 + 2 * ϑ₃ * ϑ₂ + 2 * ϑ₃ ^ 2) := by
  rw [lumpHypTheta10_def, lumpHypRad10_def, Real.sqrt_div hnum]

/-- Benchmark evaluation `ϑ₆ = √(63 / 32)` for Eq. (21). -/
theorem lumpHypTheta6_benchmark : lumpHypTheta6 1 2 2 1 = Real.sqrt (63 / 32) := by
  rw [lumpHypTheta6_def, lumpHypRad6_def]; norm_num

/-- Benchmark evaluation `ϑ₁₀ = √(27 / 16)` for Eq. (21). -/
theorem lumpHypTheta10_benchmark :
    lumpHypTheta10 1 2 (Real.sqrt (63 / 32)) 2 1 = Real.sqrt (27 / 16) := by
  rw [lumpHypTheta10_def, lumpHypRad10_def, Real.sq_sqrt (by norm_num)]; norm_num

/-- Benchmark evaluation `α₁₄ = √117 / 3` for Eq. (21). -/
theorem lumpHypAlpha14_benchmark :
    lumpHypAlpha14 3 1 (Real.sqrt (63 / 32)) (Real.sqrt (27 / 16)) = Real.sqrt 117 / 3 := by
  rw [lumpHypAlpha14_def]
  have h16 : 0 ≤ (3 : ℝ) ^ 2 + (Real.sqrt (63 / 32)) ^ 2 := by positivity
  have hlhs : 0 ≤ (Real.sqrt 2 * Real.sqrt 1 * Real.sqrt (3 ^ 2 + (Real.sqrt (63 / 32)) ^ 2)) /
      Real.sqrt (27 / 16) := by positivity
  refine (sq_eq_sq₀ hlhs (by positivity)).mp ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sq_sqrt h16, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Positivity of `α₁₄` for the benchmark specialization Eq. (21). -/
theorem lumpHypAlpha14_benchmark_pos :
    0 < lumpHypAlpha14 3 1 (Real.sqrt (63 / 32)) (Real.sqrt (27 / 16)) := by
  rw [lumpHypAlpha14_benchmark]; positivity

/-- Auxiliary bilinear `τ`-function for the benchmark parameters of Eq. (21):
`ϑ₁ = 3, ϑ₃ = 2, ϑ₁₁ = 2, ρ = 1, ϑ₂ = 1, ϑ₁₂ = 1, ϑ₅ = 1, η₁₈ = η₁₉ = η₂₀ = 0`. -/
@[expose] def lumpHyperbolicBenchmarkTau (b : ℝ → ℝ) : Spacetime → ℝ :=
  lumpHyperbolicTau 3 1 2 1 2 1 0 0 0 b

theorem lumpHyperbolicBenchmarkTau_def (b : ℝ → ℝ) :
    lumpHyperbolicBenchmarkTau b = lumpHyperbolicTau 3 1 2 1 2 1 0 0 0 b := rfl

/-- Explicit benchmark lump-hyperbolic solution `u` for the Eq. (21) parameter choice. -/
@[expose] def lumpHyperbolicBenchmarkSol (b : ℝ → ℝ) : Spacetime → ℝ :=
  lumpHyperbolicSol 1 3 1 2 1 2 1 0 0 0 b

theorem lumpHyperbolicBenchmarkSol_def (b : ℝ → ℝ) :
    lumpHyperbolicBenchmarkSol b = lumpHyperbolicSol 1 3 1 2 1 2 1 0 0 0 b := rfl

private lemma lumpHyp_benchmark_hyps :
    0 < lumpHypRad6 1 2 2 1 ∧ 0 < lumpHypRad10 1 2 (lumpHypTheta6 1 2 2 1) 2 1 := by
  have h6sq : (lumpHypTheta6 1 2 2 1) ^ 2 = 63 / 32 := by
    rw [lumpHypTheta6_benchmark, Real.sq_sqrt (by norm_num)]
  rw [lumpHypRad6_def, lumpHypRad10_def]
  refine ⟨by norm_num, ?_⟩; rw [h6sq]; norm_num

/-- Global positivity of `lumpHyperbolicBenchmarkTau` on all of `ℝ⁴`. -/
theorem lumpHyperbolicBenchmarkTau_pos (b : ℝ → ℝ) (p : Spacetime) :
    0 < lumpHyperbolicBenchmarkTau b p :=
  lumpHyperbolicTau_pos 3 1 2 1 2 1 0 0 0 b zero_lt_one
    lumpHyp_benchmark_hyps.1 lumpHyp_benchmark_hyps.2 p

/-- Both `coleHopfTransform 1 (lumpHyperbolicBenchmarkTau b)` and the explicit closed-form
solution `lumpHyperbolicBenchmarkSol b` solve Eq. (1) everywhere on `ℝ⁴` for every continuous
variable coefficient `b(t)`. -/
theorem lumpHyperbolicBenchmark_solves_bkp (b : ℝ → ℝ) (hb : Continuous b) :
    let ϑ₆ := lumpHypTheta6 1 2 2 1
    let ϑ₁₀ := lumpHypTheta10 1 2 ϑ₆ 2 1
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    IsBkpSolutionOn 1
        (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ b) b
        (coleHopfTransform 1 (lumpHyperbolicBenchmarkTau b)) Set.univ ∧
      IsBkpSolutionOn 1
        (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ b) b
        (lumpHyperbolicBenchmarkSol b) Set.univ := by
  obtain ⟨hrad6, hrad10⟩ := lumpHyp_benchmark_hyps
  have h10_pos : 0 < lumpHypTheta10 1 2 (lumpHypTheta6 1 2 2 1) 2 1 := Real.sqrt_pos.mpr hrad10
  refine ⟨coleHopfTransform_lumpHyperbolic_solves_bkp 1 one_ne_zero 3 1 2 1 2 1 0 0 0 b hb
    zero_lt_one hrad6 hrad10 (by norm_num) (by linarith),
    lumpHyperbolicSol_solves_bkp 1 one_ne_zero 3 1 2 1 2 1 0 0 0 b hb
    zero_lt_one hrad6 hrad10 (by norm_num) (by linarith)⟩

/-- Closed-form phase `ϑ₄(t) = 0` for the benchmark parameters Eq. (21) and any `b(t)`. -/
theorem lumpHypTheta4_benchmark_eq_zero (b : ℝ → ℝ) (t : ℝ) :
    lumpHypTheta4 3 1 2 (Real.sqrt (63 / 32)) 0 b t = 0 := by
  unfold lumpHypTheta4; norm_num

private lemma integral_id_one_to (t : ℝ) : (∫ s in (1 : ℝ)..t, s) = (t ^ 2 - 1) / 2 := by
  have hd : ∀ s ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
    intro s _; simpa using (hasDerivAt_pow 2 s).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 1 t)]
  ring

private lemma lumpHypTheta9_benchmark_const_coeff :
    let ϑ₆ := Real.sqrt (63 / 32)
    ((2 ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + 3 * (1 + 2))) / (ϑ₆ ^ 3 + (1 + 2) ^ 2 * ϑ₆) =
      65 / (32 * ϑ₆) := by
  intro ϑ₆
  have h6_pos : 0 < ϑ₆ := by positivity
  have h6sq : ϑ₆ ^ 2 = 63 / 32 := Real.sq_sqrt (by norm_num)
  have hden : ϑ₆ ^ 3 + ((1 : ℝ) + 2) ^ 2 * ϑ₆ ≠ 0 := by positivity
  field_simp [h6_pos.ne', hden]; nlinarith [h6sq, mul_pos h6_pos (show (0 : ℝ) < 1 by norm_num)]

private lemma lumpHypTheta13_benchmark_const_coeff :
    let ϑ₆ := Real.sqrt (63 / 32)
    let ϑ₁₀ := Real.sqrt (27 / 16)
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    (2 * ϑ₁₀ ^ 3 *
        (-(4 * (1 ^ 2 + 2 * 2 * 1 + 2 * 2 ^ 2) * 1 * (3 ^ 2 + ϑ₆ ^ 2)) /
          (3 * (1 ^ 2 + 2 * 2 * 1 + 2 ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ ^ 3 * 2 * α₁₄ ^ 2)) +
      (ϑ₁₀ ^ 2 + 1 ^ 2)) / (ϑ₁₀ + 2 + 1) =
    65 / (48 * (ϑ₁₀ + 3)) := by
  intro ϑ₆ ϑ₁₀ α₁₄
  have h6sq : ϑ₆ ^ 2 = 63 / 32 := Real.sq_sqrt (by norm_num)
  have h10sq : ϑ₁₀ ^ 2 = 27 / 16 := Real.sq_sqrt (by norm_num)
  have h10_pos : 0 < ϑ₁₀ := by positivity
  have hsum : ϑ₁₀ + 2 + 1 ≠ 0 := by linarith
  have hsum3 : ϑ₁₀ + 3 ≠ 0 := by linarith
  have ha14sq : α₁₄ ^ 2 = 13 := by
    dsimp only [α₁₄]; rw [lumpHypAlpha14_benchmark, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  field_simp [pow_ne_zero 3 h10_pos.ne', hsum, hsum3]
  rw [h6sq, h10sq, ha14sq]; ring

/-- Closed-form phase integral `ϑ₉(t)` for Eq. (21) with constant `b(t) = 1` (Figs. 6–7). -/
theorem lumpHypTheta9_benchmark_const_one (t : ℝ) :
    lumpHypTheta9 3 1 2 (Real.sqrt (63 / 32)) 0 (fun _ ↦ 1) t =
      (65 / (32 * Real.sqrt (63 / 32))) * (t - 1) := by
  unfold lumpHypTheta9; rw [intervalIntegral.integral_const, smul_eq_mul, zero_add]
  have hc := lumpHypTheta9_benchmark_const_coeff; dsimp only at hc
  rw [show (((2 : ℝ) ^ 2 - (Real.sqrt (63 / 32)) ^ 2) *
      ((Real.sqrt (63 / 32)) ^ 2 + 3 * (1 + 2)) * 1) /
      ((Real.sqrt (63 / 32)) ^ 3 + (1 + 2) ^ 2 * Real.sqrt (63 / 32)) =
      65 / (32 * Real.sqrt (63 / 32)) by rw [← hc]; ring]
  ring

/-- Closed-form hyperbolic phase integral `ϑ₁₃(t)` for Eq. (21) with `b(t) = 1` (Figs. 6–7). -/
theorem lumpHypTheta13_benchmark_const_one (t : ℝ) :
    let ϑ₆ := Real.sqrt (63 / 32)
    let ϑ₁₀ := Real.sqrt (27 / 16)
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    lumpHypTheta13 ϑ₁₀ 2 1 0 (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ (fun _ ↦ 1)) (fun _ ↦ 1) t =
      -(65 / (48 * (ϑ₁₀ + 3))) * (t - 1) := by
  intro ϑ₆ ϑ₁₀ α₁₄; unfold lumpHypTheta13
  simp only [lumpHypACoeff, mul_one]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hc := lumpHypTheta13_benchmark_const_coeff; dsimp only at hc
  rw [show (2 * ϑ₁₀ ^ 3 *
      (-(4 * (1 ^ 2 + 2 * 2 + 2 * 2 ^ 2) * (3 ^ 2 + ϑ₆ ^ 2)) /
        (3 * (1 ^ 2 + 2 * 2 + 2 ^ 2 + ϑ₆ ^ 2) * ϑ₁₀ ^ 3 * 2 * α₁₄ ^ 2)) +
      (ϑ₁₀ ^ 2 + 1 ^ 2)) / (ϑ₁₀ + 2 + 1) = 65 / (48 * (ϑ₁₀ + 3)) by rw [← hc]; ring]
  ring

/-- Constant-background (`b(t) = 1`, Figs. 6–7) benchmark solution of Eq. (1) on all of `ℝ⁴`,
covering both `coleHopfTransform` and the explicit closed-form `lumpHyperbolicBenchmarkSol` on
the `z = 0` slices at `x ∈ {-5, -2, 0, 2, 5}`. -/
theorem lumpHyperbolicBenchmark_const_one_solves_bkp :
    let ϑ₆ := lumpHypTheta6 1 2 2 1
    let ϑ₁₀ := lumpHypTheta10 1 2 ϑ₆ 2 1
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    IsBkpSolutionOn 1
        (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ (fun _ ↦ 1)) (fun _ ↦ 1)
        (lumpHyperbolicBenchmarkSol (fun _ ↦ 1)) Set.univ ∧
      ∀ x ∈ ({-5, -2, 0, 2, 5} : Set ℝ), ∀ y t : ℝ,
        bkpResidual 1
          (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ (fun _ ↦ 1)) (fun _ ↦ 1)
          (lumpHyperbolicBenchmarkSol (fun _ ↦ 1))
          (mkSpacetime x y 0 t) = 0 := by
  have hsol := (lumpHyperbolicBenchmark_solves_bkp (fun _ ↦ 1) continuous_const).2
  exact ⟨hsol, fun x _ y t ↦ hsol (mkSpacetime x y 0 t) (Set.mem_univ _)⟩

/-- Closed-form phase integral `ϑ₉(t)` for Eq. (21) with linear `b(t) = t` (Fig. 8). -/
theorem lumpHypTheta9_benchmark_id (t : ℝ) :
    lumpHypTheta9 3 1 2 (Real.sqrt (63 / 32)) 0 id t =
      (65 / (64 * Real.sqrt (63 / 32))) * (t ^ 2 - 1) := by
  unfold lumpHypTheta9; simp only [id_eq, zero_add]
  have hc := lumpHypTheta9_benchmark_const_coeff; dsimp only at hc
  rw [show (fun s : ℝ ↦
      ((2 ^ 2 - (Real.sqrt (63 / 32)) ^ 2) *
          ((Real.sqrt (63 / 32)) ^ 2 + 3 * (1 + 2)) * s) /
        ((Real.sqrt (63 / 32)) ^ 3 + (1 + 2) ^ 2 * Real.sqrt (63 / 32))) =
      fun s : ℝ ↦ (65 / (32 * Real.sqrt (63 / 32))) * s from by ext s; rw [← hc]; ring,
    intervalIntegral.integral_const_mul, integral_id_one_to]; ring

/-- Closed-form hyperbolic phase integral `ϑ₁₃(t)` for Eq. (21) with `b(t) = t` (Fig. 8). -/
theorem lumpHypTheta13_benchmark_id (t : ℝ) :
    let ϑ₆ := Real.sqrt (63 / 32)
    let ϑ₁₀ := Real.sqrt (27 / 16)
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    lumpHypTheta13 ϑ₁₀ 2 1 0 (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ id) id t =
      -(65 / (96 * (ϑ₁₀ + 3))) * (t ^ 2 - 1) := by
  intro ϑ₆ ϑ₁₀ α₁₄; unfold lumpHypTheta13
  rw [show (fun s : ℝ ↦
      (2 * ϑ₁₀ ^ 3 * lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ id s + (ϑ₁₀ ^ 2 + 1 ^ 2) * id s) /
        (ϑ₁₀ + 2 + 1)) =
      fun s : ℝ ↦ (65 / (48 * (ϑ₁₀ + 3))) * s from by
      ext s; rw [← lumpHypTheta13_benchmark_const_coeff]; dsimp only [lumpHypACoeff, id_eq]; ring,
    intervalIntegral.integral_const_mul, integral_id_one_to]
  field_simp [show ϑ₁₀ + 3 ≠ 0 by positivity]; ring

/-- Linear-background (`b(t) = t`, Fig. 8) benchmark solution of Eq. (1) on all of `ℝ⁴`,
covering the explicit closed-form `lumpHyperbolicBenchmarkSol id` on the `z = 0` slices at
`x ∈ {-5, 0, 5}`. -/
theorem lumpHyperbolicBenchmark_id_solves_bkp :
    let ϑ₆ := lumpHypTheta6 1 2 2 1
    let ϑ₁₀ := lumpHypTheta10 1 2 ϑ₆ 2 1
    let α₁₄ := lumpHypAlpha14 3 1 ϑ₆ ϑ₁₀
    IsBkpSolutionOn 1
        (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ id) id
        (lumpHyperbolicBenchmarkSol id) Set.univ ∧
      ∀ x ∈ ({-5, 0, 5} : Set ℝ), ∀ y t : ℝ,
        bkpResidual 1
          (lumpHypACoeff 3 1 2 1 ϑ₆ ϑ₁₀ 2 α₁₄ id) id
          (lumpHyperbolicBenchmarkSol id)
          (mkSpacetime x y 0 t) = 0 := by
  have hsol := (lumpHyperbolicBenchmark_solves_bkp id continuous_id).2
  exact ⟨hsol, fun x _ y t ↦ hsol (mkSpacetime x y 0 t) (Set.mem_univ _)⟩

/-- Non-degenerate intended-domain witness with `ϑ₂ = 0`, establishing that Eq. (19)–(20) produce
strictly positive `ξ` and global Eq. (1) solutions on `ℝ⁴` without requiring `ϑ₂ ≠ 0`. -/
theorem lumpHyperbolic_theta2_zero_witness :
    let b : ℝ → ℝ := fun _ ↦ 1
    let ϑ₆ := lumpHypTheta6 0 1 1 1
    let ϑ₁₀ := lumpHypTheta10 0 1 ϑ₆ 1 1
    let α₁₄ := lumpHypAlpha14 1 1 ϑ₆ ϑ₁₀
    0 < lumpHypRad6 0 1 1 1 ∧
      0 < lumpHypRad10 0 1 ϑ₆ 1 1 ∧
      (∀ p : Spacetime, 0 < lumpHyperbolicTau 1 0 1 1 1 1 0 0 0 b p) ∧
      IsBkpSolutionOn 1 (lumpHypACoeff 1 0 1 1 ϑ₆ ϑ₁₀ 1 α₁₄ b) b
        (lumpHyperbolicSol 1 1 0 1 1 1 1 0 0 0 b) Set.univ := by
  dsimp only
  have hrad6_eq : lumpHypRad6 0 1 1 1 = 1 / 3 := by rw [lumpHypRad6_def]; norm_num
  have hrad6 : 0 < lumpHypRad6 0 1 1 1 := by rw [hrad6_eq]; norm_num
  have h6sq : (lumpHypTheta6 0 1 1 1) ^ 2 = 1 / 3 := by
    rw [lumpHypTheta6_def, hrad6_eq, Real.sq_sqrt (by norm_num)]
  have hrad10_eq : lumpHypRad10 0 1 (lumpHypTheta6 0 1 1 1) 1 1 = 2 := by
    rw [lumpHypRad10_def, h6sq]; norm_num
  have hrad10 : 0 < lumpHypRad10 0 1 (lumpHypTheta6 0 1 1 1) 1 1 := by rw [hrad10_eq]; norm_num
  have h10_pos : 0 < lumpHypTheta10 0 1 (lumpHypTheta6 0 1 1 1) 1 1 := Real.sqrt_pos.mpr hrad10
  have hsum : lumpHypTheta10 0 1 (lumpHypTheta6 0 1 1 1) 1 1 + 1 + 1 ≠ 0 := by linarith
  exact ⟨hrad6, hrad10,
    lumpHyperbolicTau_pos 1 0 1 1 1 1 0 0 0 (fun _ ↦ 1) zero_lt_one hrad6 hrad10,
    lumpHyperbolicSol_solves_bkp 1 one_ne_zero 1 0 1 1 1 1 0 0 0 (fun _ ↦ 1) continuous_const
      zero_lt_one hrad6 hrad10 one_ne_zero hsum⟩

end Papers.arxiv_1911_07230
