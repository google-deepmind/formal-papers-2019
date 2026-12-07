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

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_1911_07230.BilinearForm
public import Papers.arxiv_1911_07230.LumpStripeAlgebra

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lump–Stripe Interaction Solutions for the Variable-Coefficient (3 + 1)-D BKP Equation

Formalizes Section 3 (Eqs. (14)–(17) and Figs. 3–5) of Zhu–Liu on the generalized
`(3 + 1)`-dimensional variable-coefficient B-type Kadomtsev–Petviashvili equation (Eq. (1)):
the mixed quadratic–exponential ansatz (Eq. (14)) and its derivative reduction, the algebraic
and integral parameter relations (Eq. (15)) in both cancelled real radical form and literal
real/complex two-radical forms, global positivity and PDE verification on `ℝ⁴`, the explicit
Cole–Hopf lump–stripe solution (Eq. (16)), and the benchmark parameter specialization (Eq. (17))
with closed-form antiderivatives for constant and linear `b(t)` (Figs. 3–5).

## Main declarations

* `Papers.arxiv_1911_07230.lumpStripeXi`, `Papers.arxiv_1911_07230.lumpStripeXi_def`,
  `Papers.arxiv_1911_07230.contDiff_lumpStripeXi`,
  `Papers.arxiv_1911_07230.coordSliceDeriv_lumpStripeXi_idxX`,
  `Papers.arxiv_1911_07230.expandedBilinearBkpResidual_lumpStripeXi`:
  mixed lump–stripe ansatz (Eq. (14)), `C^k` smoothness, `x`-derivative, and polynomial residual
  reduction of Eq. (3).
* `Papers.arxiv_1911_07230.lumpStripeD`, `Papers.arxiv_1911_07230.lumpStripeTheta3`,
  `Papers.arxiv_1911_07230.lumpStripeQ1`,
  `Papers.arxiv_1911_07230.lumpStripeQ2`, `Papers.arxiv_1911_07230.lumpStripeTheta6Sq`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6NumRadicand`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6DenRadicand`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6RawReal`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6RawComplex`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6RawReal_eq_lumpStripeTheta6`,
  `Papers.arxiv_1911_07230.lumpStripeTheta6RawComplex_eq_lumpStripeTheta6`:
  algebraic parameter formulas of Eq. (15) and reconciliation of the cancelled real square root
  with both positive-radicand real and negative-radicand principal-branch complex radicals.
* `Papers.arxiv_1911_07230.lumpStripeACoeff`, `Papers.arxiv_1911_07230.lumpStripeTheta4`,
  `Papers.arxiv_1911_07230.lumpStripeTheta9`, `Papers.arxiv_1911_07230.lumpStripeTheta13`,
  `Papers.arxiv_1911_07230.lumpStripeTau`,
  `Papers.arxiv_1911_07230.isExpandedBilinearBkpOn_lumpStripe`,
  `Papers.arxiv_1911_07230.lumpStripeTau_pos`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpStripe_solves_bkp`:
  full Eq. (15) parameter family, global positivity on `ℝ⁴`, and verification of Eqs. (3) and (1).
* `Papers.arxiv_1911_07230.lumpStripeSol`,
  `Papers.arxiv_1911_07230.coleHopfTransform_lumpStripe_eq`,
  `Papers.arxiv_1911_07230.lumpStripeSol_solves_bkp`:
  explicit lump–stripe solution (Eq. (16)) and direct BKP solution theorem.
* `Papers.arxiv_1911_07230.lumpStripeBenchmarkTau`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmarkSol`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmarkTau_pos_and_solves_bkp`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmark_const_antiderivs`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmarkSol_const_fig3_fig4`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmark_linear_antiderivs`,
  `Papers.arxiv_1911_07230.lumpStripeBenchmarkSol_linear_fig5`:
  benchmark parameter specialization (Eq. (17)) and closed-form slices for Figs. 3–5.

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30),
  Section 3.
* Eq. (14): `lumpStripeXi`, `expandedBilinearBkpResidual_lumpStripeXi`.
* Eq. (15): `lumpStripeD`, `lumpStripeTheta3`, `lumpStripeQ1`, `lumpStripeQ2`,
  `lumpStripeTheta6Sq`, `lumpStripeTheta6`, `lumpStripeTheta6RawReal`,
  `lumpStripeTheta6RawComplex`, `lumpStripeACoeff`, `lumpStripeTheta4`, `lumpStripeTheta9`,
  `lumpStripeTheta13`, `lumpStripeTau`, `isExpandedBilinearBkpOn_lumpStripe`,
  `coleHopfTransform_lumpStripe_solves_bkp`.
* Eq. (16): `lumpStripeSol`, `coleHopfTransform_lumpStripe_eq`, `lumpStripeSol_solves_bkp`.
* Eq. (17) and Figs. 3–5: `lumpStripeBenchmarkTau`, `lumpStripeBenchmarkSol`,
  `lumpStripeBenchmarkTau_pos_and_solves_bkp`, `lumpStripeBenchmark_const_antiderivs`,
  `lumpStripeBenchmarkSol_const_fig3_fig4`, `lumpStripeBenchmark_linear_antiderivs`,
  `lumpStripeBenchmarkSol_linear_fig5`.

## Formalization notes

* In Eq. (15), the uncancelled real two-radical formula `lumpStripeTheta6RawReal` divides two
  square roots whose inner radicands equal `-88` and `-9` on the benchmark Eq. (17), collapsing to
  `0 / 0 = 0` in real arithmetic (`lumpStripeTheta6RawReal_benchmark`). Using either the cancelled
  real square root `lumpStripeTheta6` or the principal complex branch `lumpStripeTheta6RawComplex`
  recovers the true value `√(88 / 27)` (`lumpStripeTheta6RawComplex_eq_lumpStripeTheta6`).
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

open Filter Set Topology
open scoped ContDiff Interval ComplexOrder

/-! ### 1. Mixed Lump–Stripe Ansatz (Eq. (14)) and Derivative Reduction -/

/-- Mixed lump–stripe ansatz `ξ = ζ^2 + ς^2 + ϑ₅(t) + α₁₄(t) exp(ϑ₁₃(t) + ϑ₁₀ x + ϑ₁₁ y + ϑ₁₂ z)`
combining the quadratic lump polynomial with an exponential stripe wave. -/
@[expose] def lumpStripeXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) : ℝ :=
  quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p +
    α₁₄ (coordT p) *
      Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)

theorem lumpStripeXi_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) :
    lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ p =
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p +
        α₁₄ (coordT p) *
          Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := rfl

private def stripeWave (ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) : ℝ :=
  α₁₄ (coordT p) *
    Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)

private lemma coord_single_idxX :
    coordX (EuclideanSpace.single idxX 1) = 1 ∧
      coordY (EuclideanSpace.single idxX 1) = 0 ∧
      coordZ (EuclideanSpace.single idxX 1) = 0 ∧
      coordT (EuclideanSpace.single idxX 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma coord_single_idxY :
    coordX (EuclideanSpace.single idxY 1) = 0 ∧
      coordY (EuclideanSpace.single idxY 1) = 1 ∧
      coordZ (EuclideanSpace.single idxY 1) = 0 ∧
      coordT (EuclideanSpace.single idxY 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma coord_single_idxZ :
    coordX (EuclideanSpace.single idxZ 1) = 0 ∧
      coordY (EuclideanSpace.single idxZ 1) = 0 ∧
      coordZ (EuclideanSpace.single idxZ 1) = 1 ∧
      coordT (EuclideanSpace.single idxZ 1) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma coord_single_idxT :
    coordX (EuclideanSpace.single idxT 1) = 0 ∧
      coordY (EuclideanSpace.single idxT 1) = 0 ∧
      coordZ (EuclideanSpace.single idxT 1) = 0 ∧
      coordT (EuclideanSpace.single idxT 1) = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma coord_add_smul (p v : Spacetime) (h : ℝ) :
    coordX (p + h • v) = coordX p + h * coordX v ∧
      coordY (p + h • v) = coordY p + h * coordY v ∧
      coordZ (p + h • v) = coordZ p + h * coordZ v ∧
      coordT (p + h • v) = coordT p + h * coordT v :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma hasDerivAt_comp_const_add {f : ℝ → ℝ} {f' : ℝ} (t : ℝ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun h : ℝ ↦ f (t + h)) f' 0 := by
  have hshift : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hcomp : HasDerivAt (fun h : ℝ ↦ f (t + h)) (f' * 1) 0 :=
    (by simpa using hf : HasDerivAt f f' (t + 0)).comp 0 hshift
  rwa [mul_one] at hcomp

private lemma contDiff_stripeWave (ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) {ϑ₁₃ α₁₄ : ℝ → ℝ} {k : ℕ∞ω}
    (h13 : ContDiff ℝ k ϑ₁₃) (h14 : ContDiff ℝ k α₁₄) :
    ContDiff ℝ k (stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄) := by
  have hexp : ContDiff ℝ k
      (fun p : Spacetime ↦ ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) :=
    (((contDiff_comp_coordT h13).add ((contDiff_const.mul contDiff_coordX).of_le le_top)).add
      ((contDiff_const.mul contDiff_coordY).of_le le_top)).add
      ((contDiff_const.mul contDiff_coordZ).of_le le_top)
  exact (contDiff_comp_coordT h14).mul hexp.exp

/-- Smoothness (`C^k`) of `lumpStripeXi` when `ϑ₄, ϑ₅, ϑ₉, ϑ₁₃, α₁₄` are `C^k`. -/
theorem contDiff_lumpStripeXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    {ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ} {k : ℕ∞ω}
    (h4 : ContDiff ℝ k ϑ₄) (h5 : ContDiff ℝ k ϑ₅) (h9 : ContDiff ℝ k ϑ₉)
    (h13 : ContDiff ℝ k ϑ₁₃) (h14 : ContDiff ℝ k α₁₄) :
    ContDiff ℝ k (lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) :=
  (contDiff_quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h5 h9).add
    (contDiff_stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ h13 h14)

private lemma lineDeriv_const_mul_stripeWave_of_dir (c ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₁₃ α₁₄ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    LineDifferentiableAt ℝ (fun q ↦ c * stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ q) p v ∧
      lineDeriv ℝ (fun q ↦ c * stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ q) p v =
        (c * (ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v)) *
          stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ p := by
  let a : ℝ := ϑ₁₀ * coordX v + ϑ₁₁ * coordY v + ϑ₁₂ * coordZ v
  let s₀ : ℝ := ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  have hfn : (fun h : ℝ ↦ c * stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ (p + h • v)) =
      fun h : ℝ ↦ (c * α₁₄ (coordT p)) * Real.exp (s₀ + a * h) := by
    ext h; rcases coord_add_smul p v h with ⟨hx, hy, hz, ht⟩
    dsimp only [stripeWave]; rw [hx, hy, hz, ht, hv, mul_zero, add_zero]
    have hexp : ϑ₁₃ (coordT p) + ϑ₁₀ * (coordX p + h * coordX v) +
        ϑ₁₁ * (coordY p + h * coordY v) + ϑ₁₂ * (coordZ p + h * coordZ v) = s₀ + a * h := by
      dsimp only [s₀, a]; ring
    rw [hexp, mul_assoc]
  have hd : HasDerivAt (fun h : ℝ ↦ (c * α₁₄ (coordT p)) * Real.exp (s₀ + a * h))
      ((c * a) * stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ p) 0 := by
    have hlin : HasDerivAt (fun h : ℝ ↦ s₀ + a * h) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add s₀
    have hcomp : HasDerivAt (fun h : ℝ ↦ (c * α₁₄ (coordT p)) * Real.exp (s₀ + a * h))
        ((c * α₁₄ (coordT p)) * (Real.exp (s₀ + a * 0) * a)) 0 :=
      ((Real.hasDerivAt_exp (s₀ + a * 0)).comp (0 : ℝ) hlin).const_mul (c * α₁₄ (coordT p))
    convert hcomp using 1
    rw [mul_zero, add_zero]; dsimp only [stripeWave, s₀]; ring
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn]; exact hd.deriv

private lemma lineDeriv_stripeWave_idxT (ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) {ϑ₁₃ α₁₄ : ℝ → ℝ}
    {p : Spacetime} {ϑ₁₃' α₁₄' : ℝ}
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) (h14 : HasDerivAt α₁₄ α₁₄' (coordT p)) :
    LineDifferentiableAt ℝ (stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄) p
        (EuclideanSpace.single idxT 1) ∧
      lineDeriv ℝ (stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄) p (EuclideanSpace.single idxT 1) =
        (α₁₄' + α₁₄ (coordT p) * ϑ₁₃') *
          Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
  let sx : ℝ := ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p
  have hfn : (fun h : ℝ ↦ stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ (p + h • EuclideanSpace.single idxT 1)) =
      fun h : ℝ ↦ α₁₄ (coordT p + h) * Real.exp (ϑ₁₃ (coordT p + h) + sx) := by
    ext h; rcases coord_add_smul p (EuclideanSpace.single idxT 1) h with ⟨hx, hy, hz, ht⟩
    rcases coord_single_idxT with ⟨hx0, hy0, hz0, ht1⟩
    dsimp only [stripeWave, sx]; rw [hx, hy, hz, ht, hx0, hy0, hz0, ht1]; ring_nf
  have hd : HasDerivAt (fun h : ℝ ↦ α₁₄ (coordT p + h) * Real.exp (ϑ₁₃ (coordT p + h) + sx))
      ((α₁₄' + α₁₄ (coordT p) * ϑ₁₃') * Real.exp (ϑ₁₃ (coordT p) + sx)) 0 := by
    convert (hasDerivAt_comp_const_add (coordT p) h14).mul
      ((hasDerivAt_comp_const_add (coordT p) h13).add_const sx).exp using 1
    simp only [add_zero]; ring
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn]; simpa [sx, add_assoc] using hd.deriv

private lemma coordSliceDeriv_stripeWave_spatial_step
    (c ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₁₃ α₁₄ : ℝ → ℝ) {i : Fin 4}
    (hi : coordT (EuclideanSpace.single i 1) = 0) :
    HirotaBilinear.coordSliceDeriv [i] (fun q ↦ c * stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ q) =
      fun q ↦ (c * (ϑ₁₀ * coordX (EuclideanSpace.single i 1) +
        ϑ₁₁ * coordY (EuclideanSpace.single i 1) +
        ϑ₁₂ * coordZ (EuclideanSpace.single i 1))) *
        stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ q := by
  ext q; rw [HirotaBilinear.coordSliceDeriv_singleton]
  exact (lineDeriv_const_mul_stripeWave_of_dir c ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ hi q).2

private lemma lineDeriv_quadZero_spatial_of_dir
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₉ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0)
    (p : Spacetime) :
    LineDifferentiableAt ℝ
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉) p v ∧
      lineDeriv ℝ (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉) p v =
        2 * ((ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v) *
            (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
          (ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v) *
            (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  let c₁ : ℝ := ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v
  let c₂ : ℝ := ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v
  let Z : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let S : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉ (p + h • v)) =
      fun h : ℝ ↦ (Z + c₁ * h) ^ 2 + (S + c₂ * h) ^ 2 := by
    ext h; rcases coord_add_smul p v h with ⟨hx, hy, hz, ht⟩
    rw [quadraticAnsatzXi_def, hx, hy, hz, ht, hv, mul_zero, add_zero]
    dsimp only [c₁, c₂, Z, S]; ring_nf
  have hd : HasDerivAt (fun h : ℝ ↦ (Z + c₁ * h) ^ 2 + (S + c₂ * h) ^ 2)
      (2 * (c₁ * Z + c₂ * S)) 0 := by
    have hl1 : HasDerivAt (fun h : ℝ ↦ Z + c₁ * h) c₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add Z
    have hl2 : HasDerivAt (fun h : ℝ ↦ S + c₂ * h) c₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₂).const_add S
    convert (hl1.pow 2).add (hl2.pow 2) using 1
    simp only [mul_zero, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn]; exact hd.deriv

private lemma lineDeriv_linearCombo_spatial_of_dir (c₁ c₂ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ)
    (ϑ₄ ϑ₉ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0) (p : Spacetime) :
    LineDifferentiableAt ℝ (fun r : Spacetime ↦
        c₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
          c₂ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r)) p v ∧
      lineDeriv ℝ (fun r : Spacetime ↦
        c₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
          c₂ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r)) p v =
        c₁ * (ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v) +
          c₂ * (ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v) := by
  let a₁ : ℝ := ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v
  let a₂ : ℝ := ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v
  let Z : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let S : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      c₁ * (ϑ₄ (coordT (p + h • v)) + ϑ₁ * coordX (p + h • v) +
        ϑ₂ * coordY (p + h • v) + ϑ₃ * coordZ (p + h • v)) +
      c₂ * (ϑ₉ (coordT (p + h • v)) + ϑ₆ * coordX (p + h • v) +
        ϑ₇ * coordY (p + h • v) + ϑ₈ * coordZ (p + h • v))) =
      fun h : ℝ ↦ (c₁ * Z + c₂ * S) + (c₁ * a₁ + c₂ * a₂) * h := by
    ext h; rcases coord_add_smul p v h with ⟨hx, hy, hz, ht⟩
    rw [hx, hy, hz, ht, hv, mul_zero, add_zero]; dsimp only [a₁, a₂, Z, S]; ring
  have hd : HasDerivAt (fun h : ℝ ↦ (c₁ * Z + c₂ * S) + (c₁ * a₁ + c₂ * a₂) * h)
      (c₁ * a₁ + c₂ * a₂) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c₁ * a₁ + c₂ * a₂)).const_add (c₁ * Z + c₂ * S)
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn]; exact hd.deriv

private lemma lineDeriv_linearCombo_idxT (c₁ c₂ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ)
    {ϑ₄ ϑ₉ : ℝ → ℝ} {p : Spacetime} {ϑ₄' ϑ₉' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p)) :
    LineDifferentiableAt ℝ (fun r : Spacetime ↦
        c₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
          c₂ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))
        p (EuclideanSpace.single idxT 1) ∧
      lineDeriv ℝ (fun r : Spacetime ↦
        c₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
          c₂ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))
        p (EuclideanSpace.single idxT 1) = c₁ * ϑ₄' + c₂ * ϑ₉' := by
  let sx : ℝ := ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let sy : ℝ := ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      c₁ * (ϑ₄ (coordT (p + h • EuclideanSpace.single idxT 1)) +
        ϑ₁ * coordX (p + h • EuclideanSpace.single idxT 1) +
        ϑ₂ * coordY (p + h • EuclideanSpace.single idxT 1) +
        ϑ₃ * coordZ (p + h • EuclideanSpace.single idxT 1)) +
      c₂ * (ϑ₉ (coordT (p + h • EuclideanSpace.single idxT 1)) +
        ϑ₆ * coordX (p + h • EuclideanSpace.single idxT 1) +
        ϑ₇ * coordY (p + h • EuclideanSpace.single idxT 1) +
        ϑ₈ * coordZ (p + h • EuclideanSpace.single idxT 1))) =
      fun h : ℝ ↦ c₁ * (ϑ₄ (coordT p + h) + sx) + c₂ * (ϑ₉ (coordT p + h) + sy) := by
    ext h; rcases coord_add_smul p (EuclideanSpace.single idxT 1) h with ⟨hx, hy, hz, ht⟩
    rcases coord_single_idxT with ⟨hx0, hy0, hz0, ht1⟩
    rw [hx, hy, hz, ht, hx0, hy0, hz0, ht1]; dsimp only [sx, sy]; ring_nf
  have hd := (((hasDerivAt_comp_const_add (coordT p) h4).add_const sx).const_mul c₁).add
    (((hasDerivAt_comp_const_add (coordT p) h9).add_const sy).const_mul c₂)
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn]; exact hd.deriv

private lemma lineDeriv_quadZero_idxT (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ)
    {ϑ₄ ϑ₉ : ℝ → ℝ} {p : Spacetime} {ϑ₄' ϑ₉' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p)) :
    LineDifferentiableAt ℝ (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉) p
        (EuclideanSpace.single idxT 1) ∧
      lineDeriv ℝ (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉) p
          (EuclideanSpace.single idxT 1) =
        2 * (ϑ₄' * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
          ϑ₉' * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  let sx : ℝ := ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let sy : ℝ := ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉
        (p + h • EuclideanSpace.single idxT 1)) =
      fun h : ℝ ↦ (ϑ₄ (coordT p + h) + sx) ^ 2 + (ϑ₉ (coordT p + h) + sy) ^ 2 := by
    ext h; rcases coord_add_smul p (EuclideanSpace.single idxT 1) h with ⟨hx, hy, hz, ht⟩
    rcases coord_single_idxT with ⟨hx0, hy0, hz0, ht1⟩
    rw [quadraticAnsatzXi_def, hx, hy, hz, ht, hx0, hy0, hz0, ht1]
    dsimp only [sx, sy]; ring_nf
  have hd : HasDerivAt (fun h : ℝ ↦ (ϑ₄ (coordT p + h) + sx) ^ 2 + (ϑ₉ (coordT p + h) + sy) ^ 2)
      (2 * ϑ₄' * (ϑ₄ (coordT p) + sx) + 2 * ϑ₉' * (ϑ₉ (coordT p) + sy)) 0 := by
    convert (((hasDerivAt_comp_const_add (coordT p) h4).add_const sx).pow 2).add
      (((hasDerivAt_comp_const_add (coordT p) h9).add_const sy).pow 2) using 1
    simp only [add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]; ring
  refine ⟨?_, ?_⟩
  · change DifferentiableAt ℝ _ 0; rw [hfn]; exact hd.differentiableAt
  · rw [lineDeriv, hfn, hd.deriv]; dsimp only [sx, sy]; ring

/-- First `x`-derivative of `lumpStripeXi` at any spacetime point. -/
theorem coordSliceDeriv_lumpStripeXi_idxX
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxX]
        (lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄) p =
      2 * (ϑ₁ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₆ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) +
        ϑ₁₀ * (α₁₄ (coordT p) *
          Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)) := by
  let ξ₀ := quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉
  let W := stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄
  have ht1 : coordT (EuclideanSpace.single idxX 1) = 0 := coord_single_idxX.2.2.2
  have hξ₀_ld : LineDifferentiableAt ℝ ξ₀ p (EuclideanSpace.single idxX 1) := by
    have hfn : (fun h : ℝ ↦ ξ₀ (p + h • EuclideanSpace.single idxX 1)) =
        fun h : ℝ ↦ quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉
          (p + h • EuclideanSpace.single idxX 1) + ϑ₅ (coordT p) := by
      ext h
      have ht : coordT (p + h • EuclideanSpace.single idxX 1) = coordT p := by
        change coordT p + h * coordT (EuclideanSpace.single idxX 1) = coordT p
        rw [ht1, mul_zero, add_zero]
      dsimp only [ξ₀]; rw [quadraticAnsatzXi_def, quadraticAnsatzXi_def, ht]; ring
    change DifferentiableAt ℝ _ 0
    rw [hfn]; exact (lineDeriv_quadZero_spatial_of_dir ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉ ht1 p).1.add_const _
  have hW_ld : LineDifferentiableAt ℝ W p (EuclideanSpace.single idxX 1) := by
    simpa [W] using (lineDeriv_const_mul_stripeWave_of_dir 1 ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ ht1 p).1
  have hWx : HirotaBilinear.coordSliceDeriv [idxX] W p = ϑ₁₀ * W p := by
    have h := congrFun (coordSliceDeriv_stripeWave_spatial_step 1 ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ ht1) p
    rcases coord_single_idxX with ⟨hx1, hy0, hz0, _⟩
    rw [hx1, hy0, hz0] at h
    simpa [W] using h
  have hsum : lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ ϑ₅ ϑ₉ ϑ₁₃ α₁₄ =
      fun q ↦ ξ₀ q + W q := rfl
  rw [hsum, HirotaBilinear.coordSliceDeriv_singleton,
    HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt hξ₀_ld hW_ld,
    ← HirotaBilinear.coordSliceDeriv_singleton, ← HirotaBilinear.coordSliceDeriv_singleton,
    coordSliceDeriv_quadraticAnsatzXi_idxX, hWx]
  rfl

/-- Algebraic polynomial reduction of `expandedBilinearBkpResidual` on the mixed lump–stripe
ansatz `lumpStripeXi` (Eq. (14)) when `ϑ₅ = 0`. -/
theorem expandedBilinearBkpResidual_lumpStripeXi
    (a b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (ϑ₄ ϑ₉ ϑ₁₃ α₁₄ : ℝ → ℝ) {p : Spacetime} {ϑ₄' ϑ₉' ϑ₁₃' α₁₄' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p))
    (h13 : HasDerivAt ϑ₁₃ ϑ₁₃' (coordT p)) (h14 : HasDerivAt α₁₄ α₁₄' (coordT p)) :
    let ζ : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
    let ς : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
    let E : ℝ := α₁₄ (coordT p) *
      Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
    let E' : ℝ := (α₁₄' + α₁₄ (coordT p) * ϑ₁₃') *
      Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
    expandedBilinearBkpResidual a b
        (lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ (fun _ ↦ 0) ϑ₉ ϑ₁₃ α₁₄) p =
      3 * a (coordT p) * (2 * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) + ϑ₁₀ * ϑ₁₁ * E) *
          (2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) + ϑ₁₀ ^ 2 * E) -
        3 * a (coordT p) * (2 * (ϑ₁ * ζ + ϑ₆ * ς) + ϑ₁₀ * E) * (ϑ₁₀ ^ 2 * ϑ₁₁ * E) +
        b (coordT p) *
          (-(2 * (ϑ₃ * ζ + ϑ₈ * ς) + ϑ₁₂ * E) ^ 2 -
            (2 * (ϑ₁ * ζ + ϑ₆ * ς) + ϑ₁₀ * E) ^ 2 +
            (ζ ^ 2 + ς ^ 2 + E) * (2 * (ϑ₃ ^ 2 + ϑ₈ ^ 2) + ϑ₁₂ ^ 2 * E) +
            (ζ ^ 2 + ς ^ 2 + E) * (2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) + ϑ₁₀ ^ 2 * E)) +
        (ζ ^ 2 + ς ^ 2 + E) * (2 * (ϑ₃ * ϑ₄' + ϑ₈ * ϑ₉') + ϑ₁₂ * E') -
        (2 * (ϑ₄' * ζ + ϑ₉' * ς) + E') * (2 * (ϑ₃ * ζ + ϑ₈ * ς) + ϑ₁₂ * E) -
        (2 * (ϑ₄' * ζ + ϑ₉' * ς) + E') * (2 * (ϑ₂ * ζ + ϑ₇ * ς) + ϑ₁₁ * E) +
        (ζ ^ 2 + ς ^ 2 + E) * (2 * (ϑ₂ * ϑ₄' + ϑ₇ * ϑ₉') + ϑ₁₁ * E') -
        (2 * (ϑ₄' * ζ + ϑ₉' * ς) + E') * (2 * (ϑ₁ * ζ + ϑ₆ * ς) + ϑ₁₀ * E) +
        (ζ ^ 2 + ς ^ 2 + E) * (2 * (ϑ₁ * ϑ₄' + ϑ₆ * ϑ₉') + ϑ₁₀ * E') -
        a (coordT p) * (2 * (ϑ₂ * ζ + ϑ₇ * ς) + ϑ₁₁ * E) * (ϑ₁₀ ^ 3 * E) +
        a (coordT p) * (ζ ^ 2 + ς ^ 2 + E) * (ϑ₁₀ ^ 3 * ϑ₁₁ * E) := by
  let ξ₀ := quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ (fun _ ↦ 0) ϑ₉
  let W := stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄
  let ξ := lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₄ (fun _ ↦ 0) ϑ₉ ϑ₁₃ α₁₄
  have hsum : ξ = fun q ↦ ξ₀ q + W q := rfl
  have ht1 : coordT (EuclideanSpace.single idxX 1) = 0 := coord_single_idxX.2.2.2
  have ht2 : coordT (EuclideanSpace.single idxY 1) = 0 := coord_single_idxY.2.2.2
  have ht3 : coordT (EuclideanSpace.single idxZ 1) = 0 := coord_single_idxZ.2.2.2
  have hWt := lineDeriv_stripeWave_idxT ϑ₁₀ ϑ₁₁ ϑ₁₂ h13 h14
  have hξ₀t := lineDeriv_quadZero_idxT ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h9
  have hξ_sp : ∀ {i : Fin 4}, coordT (EuclideanSpace.single i 1) = 0 →
      HirotaBilinear.coordSliceDeriv [i] ξ = fun q ↦
        2 * ((ϑ₁ * coordX (EuclideanSpace.single i 1) + ϑ₂ * coordY (EuclideanSpace.single i 1) +
            ϑ₃ * coordZ (EuclideanSpace.single i 1)) *
          (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          (ϑ₆ * coordX (EuclideanSpace.single i 1) + ϑ₇ * coordY (EuclideanSpace.single i 1) +
            ϑ₈ * coordZ (EuclideanSpace.single i 1)) *
          (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q)) +
        (ϑ₁₀ * coordX (EuclideanSpace.single i 1) + ϑ₁₁ * coordY (EuclideanSpace.single i 1) +
          ϑ₁₂ * coordZ (EuclideanSpace.single i 1)) * W q := by
    intro i hi; ext q
    have h0 := lineDeriv_quadZero_spatial_of_dir ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉ hi q
    have h1 := lineDeriv_const_mul_stripeWave_of_dir 1 ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ hi q
    have h1_ld : LineDifferentiableAt ℝ W q (EuclideanSpace.single i 1) := by simpa [W] using h1.1
    have h1_d : lineDeriv ℝ W q (EuclideanSpace.single i 1) =
        (ϑ₁₀ * coordX (EuclideanSpace.single i 1) + ϑ₁₁ * coordY (EuclideanSpace.single i 1) +
          ϑ₁₂ * coordZ (EuclideanSpace.single i 1)) * W q := by simpa [W] using h1.2
    rw [hsum, HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h0.1 h1_ld, h0.2, h1_d]
  have hξ_x : HirotaBilinear.coordSliceDeriv [idxX] ξ = fun q ↦
      2 * ϑ₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
        2 * ϑ₆ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) + ϑ₁₀ * W q := by
    ext q; have h := congrFun (hξ_sp ht1) q
    rcases coord_single_idxX with ⟨hx1, hy0, hz0, _⟩
    rw [hx1, hy0, hz0] at h; rw [h]; ring
  have hξ_y : HirotaBilinear.coordSliceDeriv [idxY] ξ = fun q ↦
      2 * ϑ₂ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
        2 * ϑ₇ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) + ϑ₁₁ * W q := by
    ext q; have h := congrFun (hξ_sp ht2) q
    rcases coord_single_idxY with ⟨hx0, hy1, hz0, _⟩
    rw [hx0, hy1, hz0] at h; rw [h]; ring
  have hξ_z : HirotaBilinear.coordSliceDeriv [idxZ] ξ = fun q ↦
      2 * ϑ₃ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
        2 * ϑ₈ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) + ϑ₁₂ * W q := by
    ext q; have h := congrFun (hξ_sp ht3) q
    rcases coord_single_idxZ with ⟨hx0, hy0, hz1, _⟩
    rw [hx0, hy0, hz1] at h; rw [h]; ring
  have hξ_t : HirotaBilinear.coordSliceDeriv [idxT] ξ p =
      2 * (ϑ₄' * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₉' * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) +
        (α₁₄' + α₁₄ (coordT p) * ϑ₁₃') *
          Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) := by
    rw [hsum, HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt hξ₀t.1 hWt.1, hξ₀t.2, hWt.2]
  have h_sp2 : ∀ (i j : Fin 4) (c₁ c₂ c₃ : ℝ),
      coordT (EuclideanSpace.single j 1) = 0 →
      HirotaBilinear.coordSliceDeriv [i] ξ = (fun q ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) + c₃ * W q) →
      HirotaBilinear.coordSliceDeriv [i, j] ξ = fun q ↦
        (c₁ * (ϑ₁ * coordX (EuclideanSpace.single j 1) + ϑ₂ * coordY (EuclideanSpace.single j 1) +
            ϑ₃ * coordZ (EuclideanSpace.single j 1)) +
          c₂ * (ϑ₆ * coordX (EuclideanSpace.single j 1) + ϑ₇ * coordY (EuclideanSpace.single j 1) +
            ϑ₈ * coordZ (EuclideanSpace.single j 1))) +
        (c₃ * (ϑ₁₀ * coordX (EuclideanSpace.single j 1) + ϑ₁₁ * coordY (EuclideanSpace.single j 1) +
            ϑ₁₂ * coordZ (EuclideanSpace.single j 1))) * W q := by
    intro i j c₁ c₂ c₃ hj hi_eq; ext q
    have h0 := lineDeriv_linearCombo_spatial_of_dir c₁ c₂ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉ hj q
    have h1 := lineDeriv_const_mul_stripeWave_of_dir c₃ ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ hj q
    rw [show [i, j] = [i] ++ [j] from rfl, HirotaBilinear.coordSliceDeriv_append, hi_eq,
      HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h0.1 h1.1, h0.2, h1.2]
  have hξ_xx : HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ =
      fun q ↦ 2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) + ϑ₁₀ ^ 2 * W q := by
    ext q; have h := congrFun (h_sp2 idxX idxX (2 * ϑ₁) (2 * ϑ₆) ϑ₁₀ ht1 hξ_x) q
    rcases coord_single_idxX with ⟨hx1, hy0, hz0, _⟩
    rw [hx1, hy0, hz0] at h; rw [h]; ring
  have hξ_xy : HirotaBilinear.coordSliceDeriv [idxX, idxY] ξ p =
      2 * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) + ϑ₁₀ * ϑ₁₁ * W p := by
    have h := congrFun (h_sp2 idxX idxY (2 * ϑ₁) (2 * ϑ₆) ϑ₁₀ ht2 hξ_x) p
    rcases coord_single_idxY with ⟨hx0, hy1, hz0, _⟩
    rw [hx0, hy1, hz0] at h; rw [h]; ring
  have hξ_zz : HirotaBilinear.coordSliceDeriv [idxZ, idxZ] ξ p =
      2 * (ϑ₃ ^ 2 + ϑ₈ ^ 2) + ϑ₁₂ ^ 2 * W p := by
    have h := congrFun (h_sp2 idxZ idxZ (2 * ϑ₃) (2 * ϑ₈) ϑ₁₂ ht3 hξ_z) p
    rcases coord_single_idxZ with ⟨hx0, hy0, hz1, _⟩
    rw [hx0, hy0, hz1] at h; rw [h]; ring
  have h_sp3 : ∀ {j : Fin 4}, coordT (EuclideanSpace.single j 1) = 0 →
      HirotaBilinear.coordSliceDeriv [idxX, idxX, j] ξ = fun q ↦
        (ϑ₁₀ ^ 2 * (ϑ₁₀ * coordX (EuclideanSpace.single j 1) +
          ϑ₁₁ * coordY (EuclideanSpace.single j 1) +
          ϑ₁₂ * coordZ (EuclideanSpace.single j 1))) * W q := by
    intro j hj; ext q
    rw [show [idxX, idxX, j] = [idxX, idxX] ++ [j] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξ_xx, HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt
        (differentiableAt_const _).lineDifferentiableAt
        (lineDeriv_const_mul_stripeWave_of_dir (ϑ₁₀ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ hj q).1,
      ← HirotaBilinear.coordSliceDeriv_singleton, ← HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.coordSliceDeriv_const,
      coordSliceDeriv_stripeWave_spatial_step (ϑ₁₀ ^ 2) ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ hj]
    simp only [List.cons_ne_self, ↓reduceIte, zero_add]; rfl
  have hξ_xxx : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] ξ = fun q ↦ ϑ₁₀ ^ 3 * W q := by
    ext q; have h := congrFun (h_sp3 ht1) q
    rcases coord_single_idxX with ⟨hx1, hy0, hz0, _⟩
    rw [hx1, hy0, hz0] at h; rw [h]; ring
  have hξ_xxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxY] ξ p = ϑ₁₀ ^ 2 * ϑ₁₁ * W p := by
    have h := congrFun (h_sp3 ht2) p
    rcases coord_single_idxY with ⟨hx0, hy1, hz0, _⟩
    rw [hx0, hy1, hz0] at h; rw [h]; ring
  have hξ_xxxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] ξ p =
      ϑ₁₀ ^ 3 * ϑ₁₁ * W p := by
    rw [show [idxX, idxX, idxX, idxY] = [idxX, idxX, idxX] ++ [idxY] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξ_xxx]
    have h := congrFun (coordSliceDeriv_stripeWave_spatial_step (ϑ₁₀ ^ 3) ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄ ht2) p
    rcases coord_single_idxY with ⟨hx0, hy1, hz0, _⟩
    rw [hx0, hy1, hz0] at h; dsimp only [W]; rw [h]; ring
  have h_spt : ∀ (i : Fin 4) (c₁ c₂ c₃ : ℝ),
      HirotaBilinear.coordSliceDeriv [i] ξ = (fun q ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q) + c₃ * W q) →
      HirotaBilinear.coordSliceDeriv [i, idxT] ξ p =
        (c₁ * ϑ₄' + c₂ * ϑ₉') + c₃ * ((α₁₄' + α₁₄ (coordT p) * ϑ₁₃') *
          Real.exp (ϑ₁₃ (coordT p) + ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)) := by
    intro i c₁ c₂ c₃ hi_eq
    have h0 := lineDeriv_linearCombo_idxT c₁ c₂ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h9
    have hWt3 : LineDifferentiableAt ℝ (fun q ↦ c₃ * W q) p (EuclideanSpace.single idxT 1) :=
      hWt.1.const_mul c₃
    have hWt3_d : lineDeriv ℝ (fun q ↦ c₃ * W q) p (EuclideanSpace.single idxT 1) =
        c₃ * lineDeriv ℝ (stripeWave ϑ₁₀ ϑ₁₁ ϑ₁₂ ϑ₁₃ α₁₄) p (EuclideanSpace.single idxT 1) := by
      simpa [W, smul_eq_mul] using
        HirotaBilinear.lineDeriv_const_smul_of_lineDifferentiableAt c₃ hWt.1
    rw [show [i, idxT] = [i] ++ [idxT] from rfl, HirotaBilinear.coordSliceDeriv_append, hi_eq,
      HirotaBilinear.coordSliceDeriv_singleton,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h0.1 hWt3, h0.2,
      hWt3_d, hWt.2]
  have hξ_xt := h_spt idxX (2 * ϑ₁) (2 * ϑ₆) ϑ₁₀ hξ_x
  have hξ_yt := h_spt idxY (2 * ϑ₂) (2 * ϑ₇) ϑ₁₁ hξ_y
  have hξ_zt := h_spt idxZ (2 * ϑ₃) (2 * ϑ₈) ϑ₁₂ hξ_z
  dsimp only
  change expandedBilinearBkpResidual a b ξ p = _
  rw [expandedBilinearBkpResidual_def, hξ_x, hξ_y, hξ_z, hξ_t, hξ_xx, hξ_xy, hξ_zz,
    hξ_xxx, hξ_xxy, hξ_xxxy, hξ_xt, hξ_yt, hξ_zt]
  dsimp only [ξ, W, stripeWave]
  rw [lumpStripeXi_def, quadraticAnsatzXi_def]
  ring

/-! ### 2. Parameter Solution (Eq. (15)) and Bilinear / BKP Verification -/

/-- Cancelled real branch `ϑ₆ = ε₁ √(ϑ₆^2)` of Eq. (15). -/
@[expose] def lumpStripeTheta6 (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  ε₁ * Real.sqrt (lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)

theorem lumpStripeTheta6_def (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      ε₁ * Real.sqrt (lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂) := rfl

/-- Inner radicand of the numerator square root in the uncancelled Eq. (15) formula for `ϑ₆`. -/
@[expose] def lumpStripeTheta6NumRadicand (ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  -(ϑ₂ ^ 3 * ϑ₁₀ ^ 2 * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) *
    (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) *
    lumpStripeQ1 ϑ₁₀ ϑ₁₁ ϑ₁₂ * lumpStripeQ2 ϑ₁₀ ϑ₁₁ ϑ₁₂) /
    (ϑ₁₁ ^ 2 * (lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂) ^ 3)

theorem lumpStripeTheta6NumRadicand_def (ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      -(ϑ₂ ^ 3 * ϑ₁₀ ^ 2 * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) *
        (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) *
        lumpStripeQ1 ϑ₁₀ ϑ₁₁ ϑ₁₂ * lumpStripeQ2 ϑ₁₀ ϑ₁₁ ϑ₁₂) /
        (ϑ₁₁ ^ 2 * (lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂) ^ 3) := rfl

/-- Inner radicand of the denominator square root in the uncancelled Eq. (15) formula for `ϑ₆`. -/
@[expose] def lumpStripeTheta6DenRadicand (ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  ϑ₂ * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) *
    lumpStripeQ1 ϑ₁₀ ϑ₁₁ ϑ₁₂ / lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂

theorem lumpStripeTheta6DenRadicand_def (ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      ϑ₂ * (ϑ₁₀ + ϑ₁₁ + ϑ₁₂) * (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) *
        lumpStripeQ1 ϑ₁₀ ϑ₁₁ ϑ₁₂ / lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂ := rfl

/-- Literal real two-radical formula for `ϑ₆` printed in Eq. (15). -/
@[expose] def lumpStripeTheta6RawReal (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℝ :=
  (ε₁ * Real.sqrt (lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)) /
    (Real.sqrt 3 * Real.sqrt (lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂))

theorem lumpStripeTheta6RawReal_def (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpStripeTheta6RawReal ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      (ε₁ * Real.sqrt (lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)) /
        (Real.sqrt 3 * Real.sqrt (lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)) := rfl

/-- Literal principal-branch complex two-radical formula for `ϑ₆` in Eq. (15). -/
@[expose] def lumpStripeTheta6RawComplex (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) : ℂ :=
  ((ε₁ : ℂ) * Complex.sqrt (lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℂ)) /
    ((Real.sqrt 3 : ℂ) * Complex.sqrt (lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℂ))

theorem lumpStripeTheta6RawComplex_def (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) :
    lumpStripeTheta6RawComplex ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      ((ε₁ : ℂ) * Complex.sqrt (lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℂ)) /
        ((Real.sqrt 3 : ℂ) * Complex.sqrt (lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℂ)) := rfl

private lemma lumpStripeTheta6NumRadicand_div_three_mul_denRadicand
    {ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ}
    (hnum : lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0)
    (hden : lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0) :
    lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ /
        (3 * lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂) =
      lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
  rw [div_eq_iff (mul_ne_zero (by norm_num) hden), lumpStripeTheta6Sq_def]
  dsimp only [lumpStripeTheta6NumRadicand, lumpStripeTheta6DenRadicand] at *
  have h11 : ϑ₁₁ ≠ 0 := by intro h; apply hnum; simp [h]
  have hD : lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0 := by intro h; apply hden; simp [h]
  field_simp [h11, hD]

/-- When both inner radicands of Eq. (15) are strictly positive, `lumpStripeTheta6RawReal` agrees
with `lumpStripeTheta6`. -/
theorem lumpStripeTheta6RawReal_eq_lumpStripeTheta6
    (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (hnum : 0 < lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)
    (hden : 0 < lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂) :
    lumpStripeTheta6RawReal ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
  dsimp only [lumpStripeTheta6RawReal, lumpStripeTheta6]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc,
    ← Real.sqrt_div hnum.le,
    lumpStripeTheta6NumRadicand_div_three_mul_denRadicand hnum.ne' hden.ne']

/-- When both inner radicands of Eq. (15) are strictly negative, the principal complex branch
`lumpStripeTheta6RawComplex` equals `(lumpStripeTheta6 : ℂ)`. -/
theorem lumpStripeTheta6RawComplex_eq_lumpStripeTheta6
    (ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ)
    (hnum : lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ < 0)
    (hden : lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ < 0) :
    lumpStripeTheta6RawComplex ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ =
      (lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℂ) := by
  set r₁ := lumpStripeTheta6NumRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  set r₂ := lumpStripeTheta6DenRadicand ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  have hr₁_pos : 0 < -r₁ := neg_pos.mpr hnum
  have hr₂_pos : 0 < -r₂ := neg_pos.mpr hden
  have hc₁ : Complex.sqrt (r₁ : ℂ) = Complex.I * (Real.sqrt (-r₁) : ℂ) := by
    have hneg : (r₁ : ℂ) = -((-r₁ : ℝ) : ℂ) := by push_cast; ring
    have hnonneg : (0 : ℂ) ≤ ((-r₁ : ℝ) : ℂ) := by exact_mod_cast hr₁_pos.le
    rw [hneg, Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg]; simp
  have hc₂ : Complex.sqrt (r₂ : ℂ) = Complex.I * (Real.sqrt (-r₂) : ℂ) := by
    have hneg : (r₂ : ℂ) = -((-r₂ : ℝ) : ℂ) := by push_cast; ring
    have hnonneg : (0 : ℂ) ≤ ((-r₂ : ℝ) : ℂ) := by exact_mod_cast hr₂_pos.le
    rw [hneg, Complex.sqrt_neg_of_nonneg hnonneg, Complex.sqrt_of_nonneg hnonneg]; simp
  have hneg_div : -r₁ / (3 * -r₂) = r₁ / (3 * r₂) := by ring
  have hreal : ε₁ * Real.sqrt (-r₁) / (Real.sqrt 3 * Real.sqrt (-r₂)) =
      lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
    dsimp only [lumpStripeTheta6]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc,
      ← Real.sqrt_div hr₁_pos.le, hneg_div,
      lumpStripeTheta6NumRadicand_div_three_mul_denRadicand hnum.ne hden.ne]
  dsimp only [lumpStripeTheta6RawComplex]
  rw [hc₁, hc₂]
  have hcancel : ((ε₁ : ℂ) * (Complex.I * (Real.sqrt (-r₁) : ℂ))) /
      ((Real.sqrt 3 : ℂ) * (Complex.I * (Real.sqrt (-r₂) : ℂ))) =
      ((ε₁ * Real.sqrt (-r₁) / (Real.sqrt 3 * Real.sqrt (-r₂)) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.I_ne_zero]
  rw [hcancel, hreal]

/-- Variable coefficient `a(t)` determined by `b(t)` in Eq. (15). -/
@[expose] def lumpStripeACoeff (ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) * b t /
    (ϑ₁₀ * ϑ₁₁ * (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2))

theorem lumpStripeACoeff_def (ϑ₁₀ ϑ₁₁ ϑ₁₂ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b t =
      2 * (ϑ₁₁ ^ 2 + 2 * ϑ₁₂ * ϑ₁₁ + 2 * ϑ₁₂ ^ 2) * b t /
        (ϑ₁₀ * ϑ₁₁ * (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2)) := rfl

/-- Phase function `ϑ₄(t)` of the first quadratic wave in Eq. (15). -/
@[expose] def lumpStripeTheta4 (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  η₁₅ + ∫ s in (1 : ℝ)..t,
    (ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)

theorem lumpStripeTheta4_def (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b t =
      (let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      η₁₅ + ∫ s in (1 : ℝ)..t,
        (ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)) := rfl

/-- Phase function `ϑ₉(t)` of the second quadratic wave in Eq. (15). -/
@[expose] def lumpStripeTheta9 (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  η₁₆ + ∫ s in (1 : ℝ)..t,
    (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b s /
      (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)

theorem lumpStripeTheta9_def (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ : ℝ) (b : ℝ → ℝ) (t : ℝ) :
    lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b t =
      (let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      η₁₆ + ∫ s in (1 : ℝ)..t,
        (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b s /
          (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) := rfl

/-- Phase function `ϑ₁₃(t)` of the exponential stripe wave in Eq. (15). -/
@[expose] def lumpStripeTheta13 (ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ) (t : ℝ) : ℝ :=
  η₁₇ - ∫ s in (1 : ℝ)..t,
    ((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b s /
      (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ s / α₁₄ s)

theorem lumpStripeTheta13_def (ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ) (t : ℝ) :
    lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ t =
      η₁₇ - ∫ s in (1 : ℝ)..t,
        ((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b s /
          (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ s / α₁₄ s) := rfl

/-- Auxiliary bilinear potential `ξ(x, y, z, t)` defined by Eq. (14) and Eq. (15). -/
@[expose] def lumpStripeTau (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ) :
    Spacetime → ℝ :=
  let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
    (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b)
    (fun _ ↦ 0)
    (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b)
    (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄)
    α₁₄

theorem lumpStripeTau_def (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (p : Spacetime) :
    lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ p =
      (let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
        (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b)
        (fun _ ↦ 0)
        (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b)
        (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄)
        α₁₄ p) := rfl

private lemma contDiff_deriv_of_contDiff_succ {f : ℝ → ℝ} {k : ℕ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) : ContDiff ℝ k (deriv f) := by
  rw [Nat.cast_add_one, contDiff_succ_iff_deriv] at hf
  exact hf.2.2

private lemma lumpStripeTheta13_eq_add_integral
    (ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ) :
    lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ = fun t : ℝ ↦
      η₁₇ + ∫ s in (1 : ℝ)..t,
        -((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b s /
          (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ s / α₁₄ s) := by
  ext t; dsimp only [lumpStripeTheta13]; rw [intervalIntegral.integral_neg, sub_eq_add_neg]

/-- The parameter family of Eq. (15) solves the expanded bilinear BKP equation (Eq. (3))
everywhere on `ℝ⁴`. -/
theorem isExpandedBilinearBkpOn_lumpStripe
    (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (hε : ε₁ ^ 2 = 1) (hsq_pos : 0 < lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)
    (hϑ₁₀ : ϑ₁₀ ≠ 0) (hϑ₁₁ : ϑ₁₁ ≠ 0) (hD : lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0)
    (hdenom : ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2 ≠ 0)
    (hb : Continuous b) (h14 : ContDiff ℝ 1 α₁₄) (h14_ne : ∀ t, α₁₄ t ≠ 0) :
    IsExpandedBilinearBkpOn (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b
      (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) Set.univ := by
  set ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  set ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  have hsq : ϑ₆ ^ 2 = lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
    dsimp only [ϑ₆, lumpStripeTheta6]
    calc (ε₁ * Real.sqrt (lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)) ^ 2
        = ε₁ ^ 2 * (Real.sqrt (lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)) ^ 2 := by ring
      _ = 1 * lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by rw [hε, Real.sq_sqrt hsq_pos.le]
      _ = lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := one_mul _
  have hϑ₆ : ϑ₆ ≠ 0 := by intro h0; rw [h0, zero_pow two_ne_zero] at hsq; linarith
  have hd14_cont : Continuous (deriv α₁₄) :=
    (contDiff_deriv_of_contDiff_succ (k := 0) (by simpa using h14)).continuous
  have hg4_cont : Continuous (fun s : ℝ ↦
      (ϑ₁ - ϑ₂ - ϑ₃) * (ϑ₃ ^ 2 - ϑ₆ ^ 2) * b s / ((ϑ₂ + ϑ₃) ^ 2 + ϑ₆ ^ 2)) :=
    (continuous_const.mul hb).div_const _
  have hg9_cont : Continuous (fun s : ℝ ↦
      (ϑ₃ ^ 2 - ϑ₆ ^ 2) * (ϑ₆ ^ 2 + ϑ₁ * (ϑ₂ + ϑ₃)) * b s /
        (ϑ₆ ^ 3 + (ϑ₂ + ϑ₃) ^ 2 * ϑ₆)) :=
    (continuous_const.mul hb).div_const _
  have hg13_cont : Continuous (fun s : ℝ ↦
      -((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b s /
        (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ s / α₁₄ s)) :=
    (((continuous_const.mul hb).div_const _).add (hd14_cont.div h14.continuous h14_ne)).neg
  intro p _
  have h4 := primitive_hasDerivAt_of_continuous hg4_cont η₁₅ (coordT p)
  have h9 := primitive_hasDerivAt_of_continuous hg9_cont η₁₆ (coordT p)
  have h13 : HasDerivAt (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄)
      (-((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b (coordT p) /
        (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ (coordT p) / α₁₄ (coordT p)))
      (coordT p) := by
    rw [lumpStripeTheta13_eq_add_integral]
    exact primitive_hasDerivAt_of_continuous hg13_cont η₁₇ (coordT p)
  have h14_at : HasDerivAt α₁₄ (deriv α₁₄ (coordT p)) (coordT p) :=
    (h14.differentiable one_ne_zero (coordT p)).hasDerivAt
  have hred := expandedBilinearBkpResidual_lumpStripeXi (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b
    ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
    (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b)
    (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b)
    (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄) α₁₄ h4 h9 h13 h14_at
  change expandedBilinearBkpResidual (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b
    (lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
      (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b) (fun _ ↦ 0)
      (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b)
      (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄) α₁₄) p = 0
  rw [hred]
  dsimp only [lumpStripeACoeff]
  set ζ := lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  set ς := lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b (coordT p) +
    ϑ₆ * coordX p + -(ϑ₁ * ϑ₂) / ϑ₆ * coordY p + -(ϑ₁ * ϑ₃) / ϑ₆ * coordZ p
  set E := α₁₄ (coordT p) *
    Real.exp (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ (coordT p) +
      ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
  have hEp : (deriv α₁₄ (coordT p) + α₁₄ (coordT p) *
      -((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b (coordT p) /
        (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2) + deriv α₁₄ (coordT p) / α₁₄ (coordT p))) *
      Real.exp (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ (coordT p) +
        ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) =
      -((ϑ₁₀ - ϑ₁₁ - ϑ₁₂) * (ϑ₁₀ ^ 2 + 3 * ϑ₁₂ ^ 2) * b (coordT p) /
        (ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2)) * E := by
    have ha0 := h14_ne (coordT p); dsimp only [E]; field_simp [ha0]; ring
  rw [hEp]
  exact lumpStripe_algebraic_residual_zero ϑ₁ ϑ₂ ϑ₆ ϑ₁₀ ϑ₁₁ ϑ₁₂
    (b (coordT p)) ζ ς E hϑ₆ hϑ₁₀ hϑ₁₁ hD hdenom hsq

/-- Global strict positivity of `lumpStripeTau` on `ℝ⁴` whenever `α₁₄ > 0` on `ℝ`. -/
theorem lumpStripeTau_pos
    (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (h14_pos : ∀ t, 0 < α₁₄ t) (p : Spacetime) :
    0 < lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ p := by
  dsimp only [lumpStripeTau]
  rw [lumpStripeXi_def, quadraticAnsatzXi_def]
  have h1 : 0 ≤ (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b (coordT p) +
      ϑ₁ * coordX p + ϑ₂ * coordY p + lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ * coordZ p) ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b (coordT p) +
      lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ * coordX p +
      -(ϑ₁ * ϑ₂) / lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ * coordY p +
      -(ϑ₁ * lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂) /
        lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ * coordZ p) ^ 2 :=
    sq_nonneg _
  have h3 : 0 < α₁₄ (coordT p) *
      Real.exp (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ (coordT p) +
        ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p) :=
    mul_pos (h14_pos (coordT p)) (Real.exp_pos _)
  linarith

private lemma contDiff_lumpStripeTau_of_contDiff
    (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) {b α₁₄ : ℝ → ℝ} {k : ℕ}
    (hb : ContDiff ℝ k b) (h14 : ContDiff ℝ (k + 1 : ℕ) α₁₄) (h14_ne : ∀ t, α₁₄ t ≠ 0) :
    ContDiff ℝ (k + 1 : ℕ) (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) := by
  set ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  set ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  have h4_cd : ContDiff ℝ (k + 1 : ℕ) (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b) :=
    contDiff_primitive ((contDiff_const.mul hb).div_const _) η₁₅
  have h9_cd : ContDiff ℝ (k + 1 : ℕ) (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b) :=
    contDiff_primitive ((contDiff_const.mul hb).div_const _) η₁₆
  have hd14_cd : ContDiff ℝ k (deriv α₁₄) := contDiff_deriv_of_contDiff_succ h14
  have h13_cd : ContDiff ℝ (k + 1 : ℕ) (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄) := by
    rw [lumpStripeTheta13_eq_add_integral]
    exact contDiff_primitive
      ((((contDiff_const.mul hb).div_const _).add
        (hd14_cd.div (h14.of_le (by norm_cast; omega)) h14_ne)).neg) η₁₇
  exact contDiff_lumpStripeXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ (-(ϑ₁ * ϑ₂) / ϑ₆) (-(ϑ₁ * ϑ₃) / ϑ₆) ϑ₁₀ ϑ₁₁ ϑ₁₂
    h4_cd contDiff_const h9_cd h13_cd h14

/-- Under continuity of `b`, `C^1` regularity of `α₁₄`, and `α₁₄ > 0`, the potential
`lumpStripeTau` is globally strictly positive on `ℝ⁴` and its Cole–Hopf transform solves the
variable-coefficient `(3 + 1)`-D BKP equation (Eq. (1)) everywhere on `ℝ⁴`. -/
theorem coleHopfTransform_lumpStripe_solves_bkp
    (ρ : ℝ) (hρ : ρ ≠ 0)
    (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (hε : ε₁ ^ 2 = 1) (hsq_pos : 0 < lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)
    (hϑ₁₀ : ϑ₁₀ ≠ 0) (hϑ₁₁ : ϑ₁₁ ≠ 0) (hD : lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0)
    (hdenom : ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2 ≠ 0)
    (hb : Continuous b) (h14 : ContDiff ℝ 1 α₁₄) (h14_pos : ∀ t, 0 < α₁₄ t) :
    (∀ p : Spacetime, 0 < lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ p) ∧
      IsBkpSolutionOn ρ (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b
        (coleHopfTransform ρ (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄))
        Set.univ := by
  have h14_ne : ∀ t, α₁₄ t ≠ 0 := fun t ↦ (h14_pos t).ne'
  have hpos := lumpStripeTau_pos ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ h14_pos
  have hexp := isExpandedBilinearBkpOn_lumpStripe ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄
    hε hsq_pos hϑ₁₀ hϑ₁₁ hD hdenom hb h14 h14_ne
  set ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  set ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  have hb0 : ContDiff ℝ 0 b := contDiff_zero.mpr hb
  have h4_cd : ContDiff ℝ 1 (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b) := by
    rw [show (1 : ℕ∞ω) = ((0 + 1 : ℕ) : ℕ∞ω) by norm_num]
    exact contDiff_primitive ((contDiff_const.mul hb0).div_const _) η₁₅
  have h9_cd : ContDiff ℝ 1 (lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b) := by
    rw [show (1 : ℕ∞ω) = ((0 + 1 : ℕ) : ℕ∞ω) by norm_num]
    exact contDiff_primitive ((contDiff_const.mul hb0).div_const _) η₁₆
  have hd14_cd : ContDiff ℝ 0 (deriv α₁₄) :=
    contDiff_deriv_of_contDiff_succ (k := 0) (by simpa using h14)
  have h13_cd : ContDiff ℝ 1 (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄) := by
    rw [lumpStripeTheta13_eq_add_integral]
    simpa using contDiff_primitive
      ((((contDiff_const.mul hb0).div_const _).add
        (hd14_cd.div (h14.of_le (by norm_num)) h14_ne)).neg) η₁₇
  let F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) → ℝ := fun z ↦
    (z.2.1 + ϑ₁ * z.1.1 + ϑ₂ * z.1.2.1 + ϑ₃ * z.1.2.2) ^ 2 +
      (z.2.2.1 + ϑ₆ * z.1.1 + (-(ϑ₁ * ϑ₂) / ϑ₆) * z.1.2.1 +
        (-(ϑ₁ * ϑ₃) / ϑ₆) * z.1.2.2) ^ 2 +
      0 +
      z.2.2.2.2 * Real.exp (z.2.2.2.1 + ϑ₁₀ * z.1.1 + ϑ₁₁ * z.1.2.1 + ϑ₁₂ * z.1.2.2)
  let θ : ℝ → ℝ × ℝ × ℝ × ℝ := fun t ↦
    (lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b t,
      lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b t,
      lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ t, α₁₄ t)
  have hF : ContDiff ℝ 5 F := by dsimp only [F]; fun_prop
  have hθ : ContDiff ℝ 1 θ := h4_cd.prodMk (h9_cd.prodMk (h13_cd.prodMk h14))
  have hτ_eq : lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ =
      fun q ↦ F (spatialProj q, θ (coordT q)) := by
    ext q; rfl
  refine ⟨hpos, fun p _ ↦ ?_⟩
  rw [hτ_eq] at hpos hexp ⊢
  exact coleHopfTransform_solves_bkp_of_expanded_spatial_time ρ hρ
    (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b hF hθ isOpen_univ
    (fun q _ ↦ hpos q) hexp (Set.mem_univ p)

/-! ### 3. Explicit Solution (Eq. (16)) and Benchmark Parameters (Eq. (17), Figs. 3–5) -/

/-- Explicit lump–stripe interaction solution `u(x, y, z, t)` of Eq. (16). -/
@[expose] def lumpStripeSol (ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ)
    (b α₁₄ : ℝ → ℝ) (p : Spacetime) : ℝ :=
  let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
  let ζ := lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b (coordT p) +
    ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let ς := lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b (coordT p) +
    ϑ₆ * coordX p - ϑ₁ * ϑ₂ * coordY p / ϑ₆ - ϑ₁ * ϑ₃ * coordZ p / ϑ₆
  let E := α₁₄ (coordT p) *
    Real.exp (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ (coordT p) +
      ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
  (6 * (ϑ₁₀ * E + 2 * ϑ₁ * ζ + 2 * ϑ₆ * ς)) / (ρ * (E + ζ ^ 2 + ς ^ 2))

theorem lumpStripeSol_def (ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ)
    (b α₁₄ : ℝ → ℝ) (p : Spacetime) :
    lumpStripeSol ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ p =
      let ϑ₃ := lumpStripeTheta3 ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      let ϑ₆ := lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂
      let ζ := lumpStripeTheta4 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ b (coordT p) +
        ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
      let ς := lumpStripeTheta9 ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₆ b (coordT p) +
        ϑ₆ * coordX p - ϑ₁ * ϑ₂ * coordY p / ϑ₆ - ϑ₁ * ϑ₃ * coordZ p / ϑ₆
      let E := α₁₄ (coordT p) *
        Real.exp (lumpStripeTheta13 ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₇ b α₁₄ (coordT p) +
          ϑ₁₀ * coordX p + ϑ₁₁ * coordY p + ϑ₁₂ * coordZ p)
      (6 * (ϑ₁₀ * E + 2 * ϑ₁ * ζ + 2 * ϑ₆ * ς)) / (ρ * (E + ζ ^ 2 + ς ^ 2)) := rfl

/-- The Cole–Hopf transform `(6 / ρ) (ln ξ)_x` of `lumpStripeTau` equals the explicit closed-form
solution `lumpStripeSol` (Eq. (16)) everywhere on `ℝ⁴`. -/
theorem coleHopfTransform_lumpStripe_eq
    (ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (hε : ε₁ ^ 2 = 1) (hsq_pos : 0 < lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)
    (hb : Continuous b) (h14 : ContDiff ℝ 1 α₁₄) (h14_pos : ∀ t, 0 < α₁₄ t)
    (p : Spacetime) :
    coleHopfTransform ρ (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) p =
      lumpStripeSol ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ p := by
  have h14_ne : ∀ t, α₁₄ t ≠ 0 := fun t ↦ (h14_pos t).ne'
  have hpos := lumpStripeTau_pos ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ h14_pos
  have hτ_cd : ContDiff ℝ 1 (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) := by
    simpa using contDiff_lumpStripeTau_of_contDiff
      ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ (k := 0) (contDiff_zero.mpr hb) h14 h14_ne
  have hϑ₆ : lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0 := by
    intro h0
    have hsq : lumpStripeTheta6 ε₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ ^ 2 = lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ := by
      dsimp only [lumpStripeTheta6]; rw [mul_pow, hε, one_mul, Real.sq_sqrt hsq_pos.le]
    rw [h0, zero_pow two_ne_zero] at hsq; linarith
  rw [coleHopfTransform_eq_div ρ isOpen_univ hτ_cd.contDiffOn (fun q _ ↦ hpos q) (Set.mem_univ p)]
  dsimp only [lumpStripeTau, lumpStripeSol]
  rw [coordSliceDeriv_lumpStripeXi_idxX, lumpStripeXi_def, quadraticAnsatzXi_def]
  field_simp [hϑ₆]
  ring

/-- The explicit lump–stripe solution `lumpStripeSol` (Eq. (16)) solves Eq. (1) globally on
`ℝ⁴`. -/
theorem lumpStripeSol_solves_bkp
    (ρ : ℝ) (hρ : ρ ≠ 0)
    (ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ : ℝ) (b α₁₄ : ℝ → ℝ)
    (hε : ε₁ ^ 2 = 1) (hsq_pos : 0 < lumpStripeTheta6Sq ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂)
    (hϑ₁₀ : ϑ₁₀ ≠ 0) (hϑ₁₁ : ϑ₁₁ ≠ 0) (hD : lumpStripeD ϑ₁₀ ϑ₁₁ ϑ₁₂ ≠ 0)
    (hdenom : ϑ₁₀ ^ 2 - 3 * (ϑ₁₁ + ϑ₁₂) ^ 2 ≠ 0)
    (hb : Continuous b) (h14 : ContDiff ℝ 1 α₁₄) (h14_pos : ∀ t, 0 < α₁₄ t) :
    IsBkpSolutionOn ρ (lumpStripeACoeff ϑ₁₀ ϑ₁₁ ϑ₁₂ b) b
      (lumpStripeSol ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) Set.univ := by
  have hsol := (coleHopfTransform_lumpStripe_solves_bkp ρ hρ
    ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ hε hsq_pos hϑ₁₀ hϑ₁₁ hD hdenom hb h14 h14_pos).2
  have heq : coleHopfTransform ρ (lumpStripeTau ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄) =
      lumpStripeSol ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄ :=
    funext (coleHopfTransform_lumpStripe_eq ρ ε₁ ϑ₁ ϑ₂ ϑ₁₀ ϑ₁₁ ϑ₁₂ η₁₅ η₁₆ η₁₇ b α₁₄
      hε hsq_pos hb h14 h14_pos)
  rwa [heq] at hsol

/-- Value of `lumpStripeD` at the Eq. (17) parameters `ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0`. -/
theorem lumpStripeD_benchmark : lumpStripeD 2 (-3) 0 = 12 := by
  rw [lumpStripeD_def]; norm_num

/-- Value of `ϑ₃` at the Eq. (17) parameters `ϑ₂ = -1, ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0`. -/
theorem lumpStripeTheta3_benchmark : lumpStripeTheta3 (-1) 2 (-3) 0 = 2 := by
  rw [lumpStripeTheta3_def, lumpStripeD_def]; norm_num

/-- Value of `ϑ₆^2` at the Eq. (17) parameters `ϑ₂ = -1, ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0`. -/
theorem lumpStripeTheta6Sq_benchmark : lumpStripeTheta6Sq (-1) 2 (-3) 0 = 88 / 27 := by
  rw [lumpStripeTheta6Sq_def, lumpStripeQ2_def, lumpStripeD_def]; norm_num

/-- Value of `ϑ₆` at the Eq. (17) parameters `ε₁ = 1, ϑ₂ = -1, ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0`. -/
theorem lumpStripeTheta6_benchmark :
    lumpStripeTheta6 1 (-1) 2 (-3) 0 = Real.sqrt (88 / 27) := by
  dsimp only [lumpStripeTheta6]; rw [lumpStripeTheta6Sq_benchmark, one_mul]

/-- Numerator inner radicand of Eq. (15) equals `-88` on Eq. (17). -/
theorem lumpStripeTheta6NumRadicand_benchmark :
    lumpStripeTheta6NumRadicand (-1) 2 (-3) 0 = -88 := by
  dsimp only [lumpStripeTheta6NumRadicand]
  rw [lumpStripeQ1_def, lumpStripeQ2_def, lumpStripeD_def]; norm_num

/-- Denominator inner radicand of Eq. (15) equals `-9` on Eq. (17). -/
theorem lumpStripeTheta6DenRadicand_benchmark :
    lumpStripeTheta6DenRadicand (-1) 2 (-3) 0 = -9 := by
  dsimp only [lumpStripeTheta6DenRadicand]
  rw [lumpStripeQ1_def, lumpStripeD_def]; norm_num

/-- Literal real two-radical formula `lumpStripeTheta6RawReal` collapses to `0` on Eq. (17). -/
theorem lumpStripeTheta6RawReal_benchmark :
    lumpStripeTheta6RawReal 1 (-1) 2 (-3) 0 = 0 := by
  dsimp only [lumpStripeTheta6RawReal]
  rw [lumpStripeTheta6NumRadicand_benchmark, lumpStripeTheta6DenRadicand_benchmark,
    Real.sqrt_eq_zero_of_nonpos (by norm_num), mul_zero, zero_div]

/-- Principal complex branch `lumpStripeTheta6RawComplex` evaluates to `√(88 / 27)` on Eq. (17). -/
theorem lumpStripeTheta6RawComplex_benchmark :
    lumpStripeTheta6RawComplex 1 (-1) 2 (-3) 0 = (Real.sqrt (88 / 27) : ℂ) := by
  rw [lumpStripeTheta6RawComplex_eq_lumpStripeTheta6, lumpStripeTheta6_benchmark]
  · rw [lumpStripeTheta6NumRadicand_benchmark]; norm_num
  · rw [lumpStripeTheta6DenRadicand_benchmark]; norm_num

/-- Variable coefficient `a(t) = (3 / 23) b(t)` at `ϑ₁₀ = 2, ϑ₁₁ = -3, ϑ₁₂ = 0`. -/
theorem lumpStripeACoeff_benchmark (b : ℝ → ℝ) (t : ℝ) :
    lumpStripeACoeff 2 (-3) 0 b t = (3 / 23) * b t := by
  dsimp only [lumpStripeACoeff]; ring

/-- Benchmark bilinear potential `ξ` for the Eq. (17) parameter choice. -/
@[expose] def lumpStripeBenchmarkTau (b : ℝ → ℝ) : Spacetime → ℝ :=
  lumpStripeTau 1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1)

theorem lumpStripeBenchmarkTau_def (b : ℝ → ℝ) :
    lumpStripeBenchmarkTau b = lumpStripeTau 1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1) := rfl

/-- Benchmark explicit lump–stripe solution `u` for the Eq. (17) parameter choice. -/
@[expose] def lumpStripeBenchmarkSol (b : ℝ → ℝ) : Spacetime → ℝ :=
  lumpStripeSol 1 1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1)

theorem lumpStripeBenchmarkSol_def (b : ℝ → ℝ) :
    lumpStripeBenchmarkSol b = lumpStripeSol 1 1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1) := rfl

/-- For any continuous profile `b`, `lumpStripeBenchmarkTau b` is globally strictly positive on `ℝ⁴`
and `lumpStripeBenchmarkSol b` solves Eq. (1) with `a(t) = (3 / 23) b(t)` everywhere on `ℝ⁴`. -/
theorem lumpStripeBenchmarkTau_pos_and_solves_bkp {b : ℝ → ℝ} (hb : Continuous b) :
    (∀ p : Spacetime, 0 < lumpStripeBenchmarkTau b p) ∧
      IsBkpSolutionOn 1 (fun t ↦ (3 / 23) * b t) b
        (coleHopfTransform 1 (lumpStripeBenchmarkTau b)) Set.univ ∧
      IsBkpSolutionOn 1 (fun t ↦ (3 / 23) * b t) b (lumpStripeBenchmarkSol b) Set.univ := by
  have ha : lumpStripeACoeff 2 (-3) 0 b = fun t ↦ (3 / 23) * b t :=
    funext (lumpStripeACoeff_benchmark b)
  have h1 := coleHopfTransform_lumpStripe_solves_bkp 1 one_ne_zero
    1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1) (by norm_num)
    (by rw [lumpStripeTheta6Sq_benchmark]; norm_num) (by norm_num) (by norm_num)
    (by rw [lumpStripeD_benchmark]; norm_num) (by norm_num) hb contDiff_const (fun _ ↦ zero_lt_one)
  have h2 := lumpStripeSol_solves_bkp 1 one_ne_zero
    1 3 (-1) 2 (-3) 0 0 0 0 b (fun _ ↦ 1) (by norm_num)
    (by rw [lumpStripeTheta6Sq_benchmark]; norm_num) (by norm_num) (by norm_num)
    (by rw [lumpStripeD_benchmark]; norm_num) (by norm_num) hb contDiff_const (fun _ ↦ zero_lt_one)
  rw [ha] at h1 h2
  exact ⟨h1.1, h1.2, h2⟩

private lemma lumpStripeBenchmark_antiderivs_general (b : ℝ → ℝ) (t : ℝ) :
    lumpStripeTheta4 1 3 (-1) 2 (-3) 0 0 b t = (8 / 23) * ∫ s in (1 : ℝ)..t, b s ∧
      lumpStripeTheta9 1 3 (-1) 2 (-3) 0 0 b t =
        (676 / (621 * Real.sqrt (88 / 27))) * ∫ s in (1 : ℝ)..t, b s ∧
      lumpStripeTheta13 2 (-3) 0 0 b (fun _ ↦ 1) t = (20 / 23) * ∫ s in (1 : ℝ)..t, b s := by
  have hϑ₃ : lumpStripeTheta3 (-1) 2 (-3) 0 = 2 := lumpStripeTheta3_benchmark
  have hϑ₆ : lumpStripeTheta6 1 (-1) 2 (-3) 0 = Real.sqrt (88 / 27) := lumpStripeTheta6_benchmark
  have hsq : Real.sqrt (88 / 27) ^ 2 = 88 / 27 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt (88 / 27) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lumpStripeTheta4]; rw [hϑ₃, hϑ₆, zero_add]
    have h4f : (fun s : ℝ ↦ (3 - -1 - 2) * (2 ^ 2 - Real.sqrt (88 / 27) ^ 2) * b s /
        ((-1 + 2) ^ 2 + Real.sqrt (88 / 27) ^ 2)) = fun s : ℝ ↦ (8 / 23) * b s := by
      ext s; rw [hsq]; ring
    rw [h4f, intervalIntegral.integral_const_mul]
  · dsimp only [lumpStripeTheta9]; rw [hϑ₃, hϑ₆, zero_add]
    have hcub : Real.sqrt (88 / 27) ^ 3 = (88 / 27) * Real.sqrt (88 / 27) := by
      calc Real.sqrt (88 / 27) ^ 3 = Real.sqrt (88 / 27) ^ 2 * Real.sqrt (88 / 27) := by ring
        _ = (88 / 27) * Real.sqrt (88 / 27) := by rw [hsq]
    have h9f : (fun s : ℝ ↦ (2 ^ 2 - Real.sqrt (88 / 27) ^ 2) *
        (Real.sqrt (88 / 27) ^ 2 + 3 * (-1 + 2)) * b s /
        (Real.sqrt (88 / 27) ^ 3 + (-1 + 2) ^ 2 * Real.sqrt (88 / 27))) =
        fun s : ℝ ↦ (676 / (621 * Real.sqrt (88 / 27))) * b s := by
      ext s; rw [hcub, hsq]; field_simp [hne]; ring
    rw [h9f, intervalIntegral.integral_const_mul]
  · dsimp only [lumpStripeTheta13]
    have hd0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
    have h13f : (fun s : ℝ ↦ (2 - -3 - 0) * (2 ^ 2 + 3 * 0 ^ 2) * b s /
        (2 ^ 2 - 3 * (-3 + 0) ^ 2) + deriv (fun _ : ℝ ↦ (1 : ℝ)) s / 1) =
        fun s : ℝ ↦ -(20 / 23) * b s := by
      ext s; rw [hd0]; ring
    rw [h13f, intervalIntegral.integral_const_mul]; ring

/-- Closed-form phase antiderivatives for `b(t) = 1` (Figs. 3–4). -/
theorem lumpStripeBenchmark_const_antiderivs (t : ℝ) :
    lumpStripeTheta4 1 3 (-1) 2 (-3) 0 0 (fun _ ↦ 1) t = (8 / 23) * (t - 1) ∧
      lumpStripeTheta9 1 3 (-1) 2 (-3) 0 0 (fun _ ↦ 1) t =
        (676 / (621 * Real.sqrt (88 / 27))) * (t - 1) ∧
      lumpStripeTheta13 2 (-3) 0 0 (fun _ ↦ 1) (fun _ ↦ 1) t = (20 / 23) * (t - 1) := by
  rcases lumpStripeBenchmark_antiderivs_general (fun _ ↦ 1) t with ⟨h4, h9, h13⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h4 h9 h13
  exact ⟨h4, h9, h13⟩

/-- Closed-form evaluation and PDE verification of `lumpStripeBenchmarkSol (fun _ ↦ 1)` along the
Fig. 3–4 cross-sections `z = 0`, `x ∈ {-5, -2, 0, 2, 5}`. -/
theorem lumpStripeBenchmarkSol_const_fig3_fig4
    {x : ℝ} (hx : x ∈ ({-5, -2, 0, 2, 5} : Set ℝ)) (y t : ℝ) :
    let ϑ₆ := Real.sqrt (88 / 27)
    let ζ := (8 / 23) * (t - 1) + 3 * x - y
    let ς := (676 / (621 * ϑ₆)) * (t - 1) + ϑ₆ * x + 3 * y / ϑ₆
    let E := Real.exp ((20 / 23) * (t - 1) + 2 * x - 3 * y)
    lumpStripeBenchmarkSol (fun _ ↦ 1) (mkSpacetime x y 0 t) =
      6 * (2 * E + 6 * ζ + 2 * ϑ₆ * ς) / (E + ζ ^ 2 + ς ^ 2) ∧
      bkpResidual 1 (fun _ ↦ 3 / 23) (fun _ ↦ 1)
        (lumpStripeBenchmarkSol (fun _ ↦ 1)) (mkSpacetime x y 0 t) = 0 := by
  rcases lumpStripeBenchmark_const_antiderivs t with ⟨h4, h9, h13⟩
  have ha1 : (fun s : ℝ ↦ (3 / 23 : ℝ) * 1) = fun _ : ℝ ↦ (3 / 23 : ℝ) := funext fun _ ↦ mul_one _
  have hsol := (lumpStripeBenchmarkTau_pos_and_solves_bkp
    (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))).2.2
    (mkSpacetime x y 0 t) (Set.mem_univ _)
  rw [ha1] at hsol
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, hsol⟩
    dsimp only [lumpStripeBenchmarkSol, lumpStripeSol]
    simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
      lumpStripeTheta3_benchmark, lumpStripeTheta6_benchmark]
    rw [h4, h9, h13]; ring_nf

/-- Closed-form phase antiderivatives for `b(t) = t` (Fig. 5). -/
theorem lumpStripeBenchmark_linear_antiderivs (t : ℝ) :
    lumpStripeTheta4 1 3 (-1) 2 (-3) 0 0 id t = (4 / 23) * (t ^ 2 - 1) ∧
      lumpStripeTheta9 1 3 (-1) 2 (-3) 0 0 id t =
        (338 / (621 * Real.sqrt (88 / 27))) * (t ^ 2 - 1) ∧
      lumpStripeTheta13 2 (-3) 0 0 id (fun _ ↦ 1) t = (10 / 23) * (t ^ 2 - 1) := by
  rcases lumpStripeBenchmark_antiderivs_general id t with ⟨h4, h9, h13⟩
  have hd : ∀ s ∈ Set.uIcc (1 : ℝ) t, HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (id s) s := by
    intro s _
    have hp := (hasDerivAt_pow 2 s).div_const 2
    convert hp using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, id_eq]; ring
  have hint : ∫ s in (1 : ℝ)..t, id s = (t ^ 2 - 1) / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    ring
  rw [hint] at h4 h9 h13
  refine ⟨?_, ?_, ?_⟩
  · rw [h4]; ring
  · rw [h9]; ring
  · rw [h13]; ring

/-- Closed-form evaluation and PDE verification of `lumpStripeBenchmarkSol id` along the Fig. 5
cross-sections `z = 0`, `x ∈ {-3, 0, 3}`. -/
theorem lumpStripeBenchmarkSol_linear_fig5
    {x : ℝ} (hx : x ∈ ({-3, 0, 3} : Set ℝ)) (y t : ℝ) :
    let ϑ₆ := Real.sqrt (88 / 27)
    let ζ := (4 / 23) * (t ^ 2 - 1) + 3 * x - y
    let ς := (338 / (621 * ϑ₆)) * (t ^ 2 - 1) + ϑ₆ * x + 3 * y / ϑ₆
    let E := Real.exp ((10 / 23) * (t ^ 2 - 1) + 2 * x - 3 * y)
    lumpStripeBenchmarkSol id (mkSpacetime x y 0 t) =
      6 * (2 * E + 6 * ζ + 2 * ϑ₆ * ς) / (E + ζ ^ 2 + ς ^ 2) ∧
      bkpResidual 1 (fun s ↦ (3 / 23) * s) id
        (lumpStripeBenchmarkSol id) (mkSpacetime x y 0 t) = 0 := by
  rcases lumpStripeBenchmark_linear_antiderivs t with ⟨h4, h9, h13⟩
  have hsol := (lumpStripeBenchmarkTau_pos_and_solves_bkp
    (continuous_id : Continuous id)).2.2 (mkSpacetime x y 0 t) (Set.mem_univ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;>
  · refine ⟨?_, hsol⟩
    dsimp only [lumpStripeBenchmarkSol, lumpStripeSol]
    simp only [coordX_mkSpacetime, coordY_mkSpacetime, coordZ_mkSpacetime, coordT_mkSpacetime,
      lumpStripeTheta3_benchmark, lumpStripeTheta6_benchmark]
    rw [h4, h9, h13]; ring_nf

end Papers.arxiv_1911_07230
