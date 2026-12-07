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

public import PaperLib.Analysis.PDE.HirotaBilinear.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.HirotaBilinear.Logarithmic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bilinear Form and Logarithmic Reduction for the Variable-Coefficient (3 + 1)-D BKP Equation

Formalizes the generalized `(3 + 1)`-dimensional variable-coefficient B-type
Kadomtsev–Petviashvili (BKP) equation (Eq. (1)), the Cole–Hopf logarithmic transformation
`u = (6 / ρ) (ln ξ)_x`, the Hirota bilinear BKP equation (Eq. (2)), the expanded bilinear form
(Eq. (3)), their exact equivalence `Eq. (2) ↔ Eq. (3)`, the logarithmic solution theorem
`Eq. (3) → Eq. (1)`, mixed space-time calculus helpers on `Spacetime := EuclideanSpace ℝ (Fin 4)`,
and the algebraic polynomial reduction of Eq. (3) under the quadratic two-wave ansatz (Eq. (4)).

## Main declarations

* `Papers.arxiv_1911_07230.Spacetime`, `Papers.arxiv_1911_07230.idxX`,
  `Papers.arxiv_1911_07230.idxY`, `Papers.arxiv_1911_07230.idxZ`,
  `Papers.arxiv_1911_07230.idxT`, `Papers.arxiv_1911_07230.coordX`,
  `Papers.arxiv_1911_07230.coordY`, `Papers.arxiv_1911_07230.coordZ`,
  `Papers.arxiv_1911_07230.coordT`, `Papers.arxiv_1911_07230.mkSpacetime`:
  canonical `(3 + 1)`-dimensional Euclidean spacetime carrier, coordinate projections, constructor,
  and smoothness API.
* `Papers.arxiv_1911_07230.bkpResidual`, `Papers.arxiv_1911_07230.IsBkpSolutionOn`:
  residual and solution predicate for the variable-coefficient `(3 + 1)`-D BKP equation (Eq. (1)).
* `Papers.arxiv_1911_07230.coleHopfTransform`,
  `Papers.arxiv_1911_07230.coleHopfTransform_eq_div`:
  Cole–Hopf logarithmic transformation `u = (6 / ρ) (ln ξ)_x` and quotient formula on positivity
  domains.
* `Papers.arxiv_1911_07230.hirotaBkpResidual`, `Papers.arxiv_1911_07230.IsHirotaBkpSolutionOn`,
  `Papers.arxiv_1911_07230.expandedBilinearBkpResidual`,
  `Papers.arxiv_1911_07230.IsExpandedBilinearBkpOn`:
  Hirota bilinear BKP equation (Eq. (2)) and expanded bilinear BKP equation (Eq. (3)).
* `Papers.arxiv_1911_07230.hirotaBkpResidual_eq_two_mul_expanded`,
  `Papers.arxiv_1911_07230.isHirotaBkpSolutionOn_iff_expanded`:
  equivalence between the Hirota bilinear form (Eq. (2)) and expanded bilinear form (Eq. (3)) on
  open `C^4` domains.
* `Papers.arxiv_1911_07230.coleHopfTransform_solves_bkp_of_expanded`,
  `Papers.arxiv_1911_07230.coleHopfTransform_solves_bkp_of_hirota`,
  `Papers.arxiv_1911_07230.coleHopfTransform_solves_bkp_of_expanded_spatial_time`:
  logarithmic reduction showing `u = (6 / ρ) (ln ξ)_x` solves Eq. (1) on open positivity
  domains of Eq. (3) or Eq. (2) (either isotropically `C^5` or `C^5` in space and `C^1` in time).
* `Papers.arxiv_1911_07230.quadraticAnsatzXi`,
  `Papers.arxiv_1911_07230.expandedBilinearBkpResidual_quadraticAnsatz`,
  `Papers.arxiv_1911_07230.contDiff_quadraticAnsatzXi`,
  `Papers.arxiv_1911_07230.coleHopfTransform_quadraticAnsatz_solves_bkp`:
  quadratic two-wave ansatz (Eq. (4)), smoothness, polynomial residual reduction, and Eq. (1)
  solution theorem.

## Source correspondence

* Source file: `JMAA-18-3844R1-revised.tex` (`arXiv:1911.07230`, revised 2021-03-30).
* Eq. (1): `bkpResidual`, `IsBkpSolutionOn`.
* Logarithmic transformation `u = (6 / ρ) [ln ξ(x, y, z, t)]_x`: `coleHopfTransform`,
  `coleHopfTransform_eq_div`.
* Eq. (2): `hirotaBkpResidual`, `IsHirotaBkpSolutionOn`.
* Eq. (3) and equivalence `Eq. (2) ↔ Eq. (3)`: `expandedBilinearBkpResidual`,
  `IsExpandedBilinearBkpOn`, `hirotaBkpResidual_eq_two_mul_expanded`,
  `isHirotaBkpSolutionOn_iff_expanded`.
* Logarithmic reduction `Eq. (3) → Eq. (1)`: `coleHopfTransform_solves_bkp_of_expanded`,
  `coleHopfTransform_solves_bkp_of_hirota`,
  `coleHopfTransform_solves_bkp_of_expanded_spatial_time`.
* Eq. (4) (quadratic two-wave ansatz): `quadraticAnsatzXi`,
  `expandedBilinearBkpResidual_quadraticAnsatz`, `contDiff_quadraticAnsatzXi`,
  `coleHopfTransform_quadraticAnsatz_solves_bkp`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_07230

open Filter Set Topology
open scoped ContDiff Interval Topology

/-! ### 1. Canonical `(3 + 1)`-Dimensional Euclidean Spacetime Carrier -/

/-- Canonical `(3 + 1)`-dimensional Euclidean spacetime carrier `ℝ⁴`. -/
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

/-- Spatial `x`-coordinate index (`0`) in `(3 + 1)`-dimensional spacetime. -/
@[expose] def idxX : Fin 4 := 0

/-- Spatial `y`-coordinate index (`1`) in `(3 + 1)`-dimensional spacetime. -/
@[expose] def idxY : Fin 4 := 1

/-- Spatial `z`-coordinate index (`2`) in `(3 + 1)`-dimensional spacetime. -/
@[expose] def idxZ : Fin 4 := 2

/-- Temporal `t`-coordinate index (`3`) in `(3 + 1)`-dimensional spacetime. -/
@[expose] def idxT : Fin 4 := 3

/-- Spatial `x`-coordinate projection on `Spacetime`. -/
@[expose] def coordX (p : Spacetime) : ℝ := p idxX

/-- Spatial `y`-coordinate projection on `Spacetime`. -/
@[expose] def coordY (p : Spacetime) : ℝ := p idxY

/-- Spatial `z`-coordinate projection on `Spacetime`. -/
@[expose] def coordZ (p : Spacetime) : ℝ := p idxZ

/-- Temporal `t`-coordinate projection on `Spacetime`. -/
@[expose] def coordT (p : Spacetime) : ℝ := p idxT

theorem coordX_def (p : Spacetime) : coordX p = p idxX := rfl
theorem coordY_def (p : Spacetime) : coordY p = p idxY := rfl
theorem coordZ_def (p : Spacetime) : coordZ p = p idxZ := rfl
theorem coordT_def (p : Spacetime) : coordT p = p idxT := rfl

theorem idxX_def : idxX = 0 := rfl
theorem idxY_def : idxY = 1 := rfl
theorem idxZ_def : idxZ = 2 := rfl
theorem idxT_def : idxT = 3 := rfl

/-- Constructor for a spacetime point `(x, y, z, t)` in `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] def mkSpacetime (x y z t : ℝ) : Spacetime :=
  WithLp.toLp 2 ![x, y, z, t]

@[simp]
theorem coordX_mkSpacetime (x y z t : ℝ) : coordX (mkSpacetime x y z t) = x := rfl

@[simp]
theorem coordY_mkSpacetime (x y z t : ℝ) : coordY (mkSpacetime x y z t) = y := rfl

@[simp]
theorem coordZ_mkSpacetime (x y z t : ℝ) : coordZ (mkSpacetime x y z t) = z := rfl

@[simp]
theorem coordT_mkSpacetime (x y z t : ℝ) : coordT (mkSpacetime x y z t) = t := rfl

@[simp]
theorem mkSpacetime_coord (p : Spacetime) :
    mkSpacetime (coordX p) (coordY p) (coordZ p) (coordT p) = p := by
  ext i
  fin_cases i <;> rfl

/-- `coordX` is smooth (`C^∞`) on `Spacetime`. -/
theorem contDiff_coordX : ContDiff ℝ ⊤ coordX :=
  (EuclideanSpace.proj (𝕜 := ℝ) idxX).contDiff

/-- `coordY` is smooth (`C^∞`) on `Spacetime`. -/
theorem contDiff_coordY : ContDiff ℝ ⊤ coordY :=
  (EuclideanSpace.proj (𝕜 := ℝ) idxY).contDiff

/-- `coordZ` is smooth (`C^∞`) on `Spacetime`. -/
theorem contDiff_coordZ : ContDiff ℝ ⊤ coordZ :=
  (EuclideanSpace.proj (𝕜 := ℝ) idxZ).contDiff

/-- `coordT` is smooth (`C^∞`) on `Spacetime`. -/
theorem contDiff_coordT : ContDiff ℝ ⊤ coordT :=
  (EuclideanSpace.proj (𝕜 := ℝ) idxT).contDiff

/-! ### 2. Eq. (1), Cole–Hopf Transformation, Eq. (2), and Eq. (3) -/

/-- Left-hand side residual of the generalized `(3 + 1)`-dimensional variable-coefficient BKP
equation (Eq. (1)). -/
@[expose] def bkpResidual (ρ : ℝ) (a b : ℝ → ℝ) (u : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  ρ * a (coordT p) *
      (HirotaBilinear.coordSliceDeriv [idxX] u p * HirotaBilinear.coordSliceDeriv [idxX, idxY] u p +
        HirotaBilinear.coordSliceDeriv [idxY] u p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX] u p) +
    a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] u p +
    b (coordT p) *
      (HirotaBilinear.coordSliceDeriv [idxZ, idxZ] u p +
        HirotaBilinear.coordSliceDeriv [idxX, idxX] u p) +
    HirotaBilinear.coordSliceDeriv [idxZ, idxT] u p +
    HirotaBilinear.coordSliceDeriv [idxY, idxT] u p +
    HirotaBilinear.coordSliceDeriv [idxX, idxT] u p

theorem bkpResidual_def (ρ : ℝ) (a b : ℝ → ℝ) (u : Spacetime → ℝ) (p : Spacetime) :
    bkpResidual ρ a b u p =
      ρ * a (coordT p) *
          (HirotaBilinear.coordSliceDeriv [idxX] u p *
              HirotaBilinear.coordSliceDeriv [idxX, idxY] u p +
            HirotaBilinear.coordSliceDeriv [idxY] u p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX] u p) +
        a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] u p +
        b (coordT p) *
          (HirotaBilinear.coordSliceDeriv [idxZ, idxZ] u p +
            HirotaBilinear.coordSliceDeriv [idxX, idxX] u p) +
        HirotaBilinear.coordSliceDeriv [idxZ, idxT] u p +
        HirotaBilinear.coordSliceDeriv [idxY, idxT] u p +
        HirotaBilinear.coordSliceDeriv [idxX, idxT] u p := rfl

/-- Predicate asserting that `u` solves the generalized `(3 + 1)`-dimensional variable-coefficient
BKP equation (Eq. (1)) on `s`. -/
@[expose]
def IsBkpSolutionOn (ρ : ℝ) (a b : ℝ → ℝ) (u : Spacetime → ℝ) (s : Set Spacetime) : Prop :=
  ∀ p ∈ s, bkpResidual ρ a b u p = 0

theorem isBkpSolutionOn_iff (ρ : ℝ) (a b : ℝ → ℝ) (u : Spacetime → ℝ) (s : Set Spacetime) :
    IsBkpSolutionOn ρ a b u s ↔ ∀ p ∈ s, bkpResidual ρ a b u p = 0 := Iff.rfl

/-- Cole–Hopf logarithmic transformation `u = (6 / ρ) (ln ξ)_x`. -/
@[expose] def coleHopfTransform (ρ : ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] (fun q ↦ Real.log (ξ q)) p

theorem coleHopfTransform_def (ρ : ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) :
    coleHopfTransform ρ ξ p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] (fun q ↦ Real.log (ξ q)) p := rfl

/-- Quotient expression `u(p) = (6 / ρ) (ξ_x(p) / ξ(p))` on an open `C^1` positivity domain. -/
theorem coleHopfTransform_eq_div (ρ : ℝ) {ξ : Spacetime → ℝ} {s : Set Spacetime}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 1 ξ s) (hpos : ∀ q ∈ s, 0 < ξ q)
    {p : Spacetime} (hp : p ∈ s) :
    coleHopfTransform ρ ξ p =
      (6 / ρ) * (HirotaBilinear.coordSliceDeriv [idxX] ξ p / ξ p) := by
  have hdiff : DifferentiableAt ℝ ξ p :=
    (hξ.differentiableOn one_ne_zero p hp).differentiableAt (hs.mem_nhds hp)
  have hlog :=
    HirotaBilinear.lineDeriv_log_comp_of_lineDifferentiableAt
      (hdiff.lineDifferentiableAt (v := EuclideanSpace.single idxX 1)) (hpos p hp)
  rw [coleHopfTransform_def, HirotaBilinear.coordSliceDeriv_singleton,
    HirotaBilinear.coordSliceDeriv_singleton, hlog.2]

/-- Left-hand side residual of the Hirota bilinear BKP equation (Eq. (2)). -/
@[expose] def hirotaBkpResidual (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ p +
    a (coordT p) * HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ p +
    HirotaBilinear.hirotaCoord [idxT, idxY] ξ ξ p +
    HirotaBilinear.hirotaCoord [idxT, idxZ] ξ ξ p +
    b (coordT p) *
      (HirotaBilinear.hirotaCoord [idxX, idxX] ξ ξ p +
        HirotaBilinear.hirotaCoord [idxZ, idxZ] ξ ξ p)

theorem hirotaBkpResidual_def (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) :
    hirotaBkpResidual a b ξ p =
      HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ p +
        a (coordT p) * HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ p +
        HirotaBilinear.hirotaCoord [idxT, idxY] ξ ξ p +
        HirotaBilinear.hirotaCoord [idxT, idxZ] ξ ξ p +
        b (coordT p) *
          (HirotaBilinear.hirotaCoord [idxX, idxX] ξ ξ p +
            HirotaBilinear.hirotaCoord [idxZ, idxZ] ξ ξ p) := rfl

/-- Predicate asserting that `ξ` solves the Hirota bilinear BKP equation (Eq. (2)) on `s`. -/
@[expose]
def IsHirotaBkpSolutionOn (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (s : Set Spacetime) : Prop :=
  ∀ p ∈ s, hirotaBkpResidual a b ξ p = 0

theorem isHirotaBkpSolutionOn_iff (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (s : Set Spacetime) :
    IsHirotaBkpSolutionOn a b ξ s ↔ ∀ p ∈ s, hirotaBkpResidual a b ξ p = 0 := Iff.rfl

/-- Left-hand side residual of the expanded bilinear BKP equation (Eq. (3)). -/
@[expose] def expandedBilinearBkpResidual (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) : ℝ :=
  3 * a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX, idxY] ξ p *
      HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ p -
    3 * a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX] ξ p *
      HirotaBilinear.coordSliceDeriv [idxX, idxX, idxY] ξ p +
    b (coordT p) *
      (-(HirotaBilinear.coordSliceDeriv [idxZ] ξ p) ^ 2 -
        (HirotaBilinear.coordSliceDeriv [idxX] ξ p) ^ 2 +
        ξ p * HirotaBilinear.coordSliceDeriv [idxZ, idxZ] ξ p +
        ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ p) +
    ξ p * HirotaBilinear.coordSliceDeriv [idxZ, idxT] ξ p -
    HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxZ] ξ p -
    HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxY] ξ p +
    ξ p * HirotaBilinear.coordSliceDeriv [idxY, idxT] ξ p -
    HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxX] ξ p +
    ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxT] ξ p -
    a (coordT p) * HirotaBilinear.coordSliceDeriv [idxY] ξ p *
      HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] ξ p +
    a (coordT p) * ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] ξ p

theorem expandedBilinearBkpResidual_def (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (p : Spacetime) :
    expandedBilinearBkpResidual a b ξ p =
      3 * a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX, idxY] ξ p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ p -
        3 * a (coordT p) * HirotaBilinear.coordSliceDeriv [idxX] ξ p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX, idxY] ξ p +
        b (coordT p) *
          (-(HirotaBilinear.coordSliceDeriv [idxZ] ξ p) ^ 2 -
            (HirotaBilinear.coordSliceDeriv [idxX] ξ p) ^ 2 +
            ξ p * HirotaBilinear.coordSliceDeriv [idxZ, idxZ] ξ p +
            ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ p) +
        ξ p * HirotaBilinear.coordSliceDeriv [idxZ, idxT] ξ p -
        HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxZ] ξ p -
        HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxY] ξ p +
        ξ p * HirotaBilinear.coordSliceDeriv [idxY, idxT] ξ p -
        HirotaBilinear.coordSliceDeriv [idxT] ξ p * HirotaBilinear.coordSliceDeriv [idxX] ξ p +
        ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxT] ξ p -
        a (coordT p) * HirotaBilinear.coordSliceDeriv [idxY] ξ p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] ξ p +
        a (coordT p) * ξ p * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] ξ p := rfl

/-- Predicate asserting that `ξ` solves the expanded bilinear BKP equation (Eq. (3)) on `s`. -/
@[expose]
def IsExpandedBilinearBkpOn (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (s : Set Spacetime) : Prop :=
  ∀ p ∈ s, expandedBilinearBkpResidual a b ξ p = 0

theorem isExpandedBilinearBkpOn_iff (a b : ℝ → ℝ) (ξ : Spacetime → ℝ) (s : Set Spacetime) :
    IsExpandedBilinearBkpOn a b ξ s ↔ ∀ p ∈ s, expandedBilinearBkpResidual a b ξ p = 0 := Iff.rfl

/-! ### 3. Equivalence `Eq. (2) ↔ Eq. (3)` and Logarithmic Reduction `Eq. (3) → Eq. (1)` -/

private lemma coordSliceDeriv_swap_of_contDiffOn {ξ : Spacetime → ℝ} {s : Set Spacetime}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 2 ξ s) {p : Spacetime} (hp : p ∈ s) (i j : Fin 4) :
    HirotaBilinear.coordSliceDeriv [i, j] ξ p = HirotaBilinear.coordSliceDeriv [j, i] ξ p := by
  have hdiff : DifferentiableOn ℝ ξ s := hξ.differentiableOn (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ ξ) s := hξ.fderiv_of_isOpen hs (m := 1) (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ ξ) p :=
    (hfd_cd.differentiableOn one_ne_zero p hp).differentiableAt (hs.mem_nhds hp)
  have hstep : ∀ a b : Fin 4,
      HirotaBilinear.coordSliceDeriv [a, b] ξ p =
        fderiv ℝ (fderiv ℝ ξ) p (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
    intro a b
    have hev : HirotaBilinear.coordSliceDeriv [a] ξ =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ ξ q (EuclideanSpace.single a 1) := by
      filter_upwards [hs.mem_nhds hp] with q hq
      rw [HirotaBilinear.coordSliceDeriv_singleton]
      exact ((hdiff q hq).differentiableAt (hs.mem_nhds hq)).lineDeriv_eq_fderiv
    have hda : DifferentiableAt ℝ (fun q ↦ fderiv ℝ ξ q (EuclideanSpace.single a 1)) p :=
      hfd.clm_apply (differentiableAt_const _)
    rw [show [a, b] = [a] ++ [b] from rfl, HirotaBilinear.coordSliceDeriv_append,
      HirotaBilinear.coordSliceDeriv_singleton, hev.lineDeriv_eq, hda.lineDeriv_eq_fderiv,
      fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [hstep i j, hstep j i]
  exact ((hξ.contDiffAt (hs.mem_nhds hp)).isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma coordSliceDeriv_swap_eventuallyEq {ξ : Spacetime → ℝ} {s : Set Spacetime}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 2 ξ s) {p : Spacetime} (hp : p ∈ s) (i j : Fin 4) :
    HirotaBilinear.coordSliceDeriv [i, j] ξ =ᶠ[𝓝 p]
      HirotaBilinear.coordSliceDeriv [j, i] ξ := by
  filter_upwards [hs.mem_nhds hp] with q hq
  exact coordSliceDeriv_swap_of_contDiffOn hs hξ hq i j

/-- Identity `hirotaBkpResidual a b ξ p = 2 * expandedBilinearBkpResidual a b ξ p` on an open `C^4`
domain. -/
theorem hirotaBkpResidual_eq_two_mul_expanded (a b : ℝ → ℝ) {ξ : Spacetime → ℝ}
    {s : Set Spacetime} (hs : IsOpen s) (hξ : ContDiffOn ℝ 4 ξ s)
    {p : Spacetime} (hp : p ∈ s) :
    hirotaBkpResidual a b ξ p = 2 * expandedBilinearBkpResidual a b ξ p := by
  have hξ2 : ContDiffOn ℝ 2 ξ s := hξ.of_le (by norm_num)
  have htx : HirotaBilinear.coordSliceDeriv [idxT, idxX] ξ p =
      HirotaBilinear.coordSliceDeriv [idxX, idxT] ξ p :=
    coordSliceDeriv_swap_of_contDiffOn hs hξ2 hp idxT idxX
  have hty : HirotaBilinear.coordSliceDeriv [idxT, idxY] ξ p =
      HirotaBilinear.coordSliceDeriv [idxY, idxT] ξ p :=
    coordSliceDeriv_swap_of_contDiffOn hs hξ2 hp idxT idxY
  have htz : HirotaBilinear.coordSliceDeriv [idxT, idxZ] ξ p =
      HirotaBilinear.coordSliceDeriv [idxZ, idxT] ξ p :=
    coordSliceDeriv_swap_of_contDiffOn hs hξ2 hp idxT idxZ
  rw [hirotaBkpResidual_def, expandedBilinearBkpResidual_def,
    HirotaBilinear.hirotaCoord_def, HirotaBilinear.hirotaCoord_def, HirotaBilinear.hirotaCoord_def,
    HirotaBilinear.hirotaCoord_def, HirotaBilinear.hirotaCoord_def, HirotaBilinear.hirotaCoord_def]
  simp only [List.map_cons, List.map_nil]
  rw [HirotaBilinear.hirota_pair_self, HirotaBilinear.hirota_pair_self,
    HirotaBilinear.hirota_pair_self, HirotaBilinear.hirota_sq_self,
    HirotaBilinear.hirota_sq_self, HirotaBilinear.hirota_four_uuuv_self]
  simp only [HirotaBilinear.coordSliceDeriv_def, List.map_cons, List.map_nil,
    HirotaBilinear.iterSliceDeriv_singleton] at htx hty htz ⊢
  rw [htx, hty, htz]
  ring

/-- Equivalence between the Hirota bilinear BKP equation (Eq. (2)) and the expanded bilinear BKP
equation (Eq. (3)) on an open `C^4` domain. -/
theorem isHirotaBkpSolutionOn_iff_expanded (a b : ℝ → ℝ) {ξ : Spacetime → ℝ}
    {s : Set Spacetime} (hs : IsOpen s) (hξ : ContDiffOn ℝ 4 ξ s) :
    IsHirotaBkpSolutionOn a b ξ s ↔ IsExpandedBilinearBkpOn a b ξ s := by
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have h2 := hirotaBkpResidual_eq_two_mul_expanded a b hs hξ hp
    linarith [h p hp]
  · rw [hirotaBkpResidual_eq_two_mul_expanded a b hs hξ hp, h p hp, mul_zero]

private lemma contDiffOn_coordSliceDeriv_spacetime {f : Spacetime → ℝ} {s : Set Spacetime}
    (hs : IsOpen s) (α : List (Fin 4)) {k m : ℕ}
    (hk : (m : ℕ∞ω) + α.length ≤ k) (hf : ContDiffOn ℝ k f s) :
    ContDiffOn ℝ m (HirotaBilinear.coordSliceDeriv α f) s := by
  induction α generalizing f k with
  | nil => exact hf.of_le (le_trans le_self_add hk)
  | cons i α ih =>
    simp only [List.length_cons] at hk
    norm_cast at hk
    have hk1 : ((m + α.length : ℕ) : ℕ∞ω) + 1 ≤ k := by norm_cast
    have h1 : (1 : ℕ∞ω) ≤ k := le_trans (by simp) hk1
    have hdiff : DifferentiableOn ℝ f s :=
      hf.differentiableOn (ne_of_gt (lt_of_lt_of_le (by norm_num) h1))
    have hfd : ContDiffOn ℝ (m + α.length : ℕ)
        (fun q ↦ fderiv ℝ f q (EuclideanSpace.single i 1)) s :=
      (hf.fderiv_of_isOpen hs (m := m + α.length) hk1).clm_apply contDiffOn_const
    have hld : ContDiffOn ℝ (m + α.length : ℕ)
        (fun q ↦ lineDeriv ℝ f q (EuclideanSpace.single i 1)) s :=
      hfd.congr fun q hq ↦
        ((hdiff q hq).differentiableAt (hs.mem_nhds hq)).lineDeriv_eq_fderiv
    have hres := ih (k := m + α.length) (by norm_cast) hld
    rw [show HirotaBilinear.coordSliceDeriv (i :: α) f =
      HirotaBilinear.coordSliceDeriv α (fun q ↦ lineDeriv ℝ f q (EuclideanSpace.single i 1)) from
        funext fun _ ↦ rfl]
    exact hres

private lemma lineDeriv_idxX_comp_coordT_mul {c : ℝ → ℝ} {F : Spacetime → ℝ}
    {s : Set Spacetime} (hs : IsOpen s) (hF : ContDiffOn ℝ 1 F s)
    {p : Spacetime} (hp : p ∈ s) :
    LineDifferentiableAt ℝ (fun q ↦ c (coordT q) * F q) p (EuclideanSpace.single idxX 1) ∧
      lineDeriv ℝ (fun q ↦ c (coordT q) * F q) p (EuclideanSpace.single idxX 1) =
        c (coordT p) * lineDeriv ℝ F p (EuclideanSpace.single idxX 1) := by
  have hF_st : DifferentiableAt ℝ F p :=
    (hF.differentiableOn one_ne_zero p hp).differentiableAt (hs.mem_nhds hp)
  have hF_ld := hF_st.lineDifferentiableAt (v := EuclideanSpace.single idxX 1)
  have hfn : (fun h : ℝ ↦ c (coordT (p + h • EuclideanSpace.single idxX 1)) *
      F (p + h • EuclideanSpace.single idxX 1)) =
      fun h : ℝ ↦ c (coordT p) * F (p + h • EuclideanSpace.single idxX 1) := by
    ext h
    have ht : coordT (p + h • EuclideanSpace.single idxX 1) = coordT p := by
      simp [coordT, idxX, idxT]
    rw [ht]
  have hd : HasLineDerivAt ℝ (fun q ↦ c (coordT q) * F q)
      (c (coordT p) * lineDeriv ℝ F p (EuclideanSpace.single idxX 1)) p
      (EuclideanSpace.single idxX 1) := by
    change HasDerivAt
      (fun h : ℝ ↦ c (coordT (p + h • EuclideanSpace.single idxX 1)) *
        F (p + h • EuclideanSpace.single idxX 1))
      (c (coordT p) * lineDeriv ℝ F p (EuclideanSpace.single idxX 1)) 0
    rw [hfn]
    exact hF_ld.hasLineDerivAt.const_mul (c (coordT p))
  exact ⟨hd.differentiableAt, hd.deriv⟩

private lemma lineDeriv_idxX_hirota_pair_div {ξ : Spacetime → ℝ} {s : Set Spacetime}
    (hs : IsOpen s) (hξ : ContDiffOn ℝ 5 ξ s) (hpos : ∀ q ∈ s, 0 < ξ q)
    {p : Spacetime} (hp : p ∈ s) (i j : Fin 4) :
    LineDifferentiableAt ℝ (fun q ↦ HirotaBilinear.hirotaCoord [i, j] ξ ξ q / (2 * (ξ q) ^ 2)) p
        (EuclideanSpace.single idxX 1) ∧
      lineDeriv ℝ (fun q ↦ HirotaBilinear.hirotaCoord [i, j] ξ ξ q / (2 * (ξ q) ^ 2)) p
          (EuclideanSpace.single idxX 1) =
        HirotaBilinear.coordSliceDeriv [i, j, idxX] (fun q ↦ Real.log (ξ q)) p := by
  let Ψ : Spacetime → ℝ := fun q ↦ Real.log (ξ q)
  have hΨ : ContDiffOn ℝ 5 Ψ s := hξ.log fun q hq ↦ (hpos q hq).ne'
  have hΨ2 : ContDiffOn ℝ 1 (HirotaBilinear.coordSliceDeriv [i, j] Ψ) s :=
    contDiffOn_coordSliceDeriv_spacetime hs [i, j] (by norm_num) hΨ
  have hev : (fun q ↦ HirotaBilinear.hirotaCoord [i, j] ξ ξ q / (2 * (ξ q) ^ 2)) =ᶠ[𝓝 p]
      HirotaBilinear.coordSliceDeriv [i, j] Ψ := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact HirotaBilinear.hirotaCoord_pair_div_eq_log_of_contDiffOn hs
      (hξ.of_le (by norm_num)) hpos hq i j
  have hld : LineDifferentiableAt ℝ (HirotaBilinear.coordSliceDeriv [i, j] Ψ) p
      (EuclideanSpace.single idxX 1) :=
    ((hΨ2.differentiableOn one_ne_zero p hp).differentiableAt (hs.mem_nhds hp)).lineDifferentiableAt
  refine ⟨hld.congr_of_eventuallyEq hev, ?_⟩
  rw [hev.lineDeriv_eq, ← HirotaBilinear.coordSliceDeriv_singleton,
    ← HirotaBilinear.coordSliceDeriv_append]
  rfl

private lemma coleHopfTransform_solves_bkp_of_hirota_along_x (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    {ξ : Spacetime → ℝ} {s : Set Spacetime} (hs : IsOpen s) (hξ : ContDiffOn ℝ 5 ξ s)
    (hpos : ∀ q ∈ s, 0 < ξ q) {p : Spacetime} (hp : p ∈ s)
    (hsol : ∀ᶠ h : ℝ in 𝓝 0,
      hirotaBkpResidual a b ξ (p + h • EuclideanSpace.single idxX 1) = 0) :
    bkpResidual ρ a b (coleHopfTransform ρ ξ) p = 0 := by
  let Ψ : Spacetime → ℝ := fun q ↦ Real.log (ξ q)
  have hΨ : ContDiffOn ℝ 5 Ψ s := hξ.log fun q hq ↦ (hpos q hq).ne'
  have hΨ3 : ContDiffOn ℝ 3 Ψ s := hΨ.of_le (by norm_num)
  have hpot := HirotaBilinear.hirotaCoord_potential_fourth_of_contDiffOn hs hξ hpos hp idxX idxY hρ
  have hQ4_cd : ContDiffOn ℝ 1
      (fun q ↦ HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2)) s := by
    have h4 : ContDiffOn ℝ 1
        (fun q ↦ HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] Ψ q +
          6 * HirotaBilinear.coordSliceDeriv [idxX, idxX] Ψ q *
            HirotaBilinear.coordSliceDeriv [idxX, idxY] Ψ q) s :=
      (contDiffOn_coordSliceDeriv_spacetime hs [idxX, idxX, idxX, idxY] (by norm_num) hΨ).add
        (((contDiffOn_coordSliceDeriv_spacetime hs [idxX, idxX] (by norm_num) hΨ).const_smul
          (6 : ℝ)).mul (contDiffOn_coordSliceDeriv_spacetime hs [idxX, idxY] (by norm_num) hΨ))
    exact h4.congr fun q hq ↦
      HirotaBilinear.hirotaCoord_four_uuuv_div_eq_log_of_contDiffOn hs
        (hξ.of_le (by norm_num)) hpos hq
        idxX idxY
  have haQ4 := lineDeriv_idxX_comp_coordT_mul (c := a) hs hQ4_cd hp
  have hQxx := lineDeriv_idxX_hirota_pair_div hs hξ hpos hp idxX idxX
  have hQzz := lineDeriv_idxX_hirota_pair_div hs hξ hpos hp idxZ idxZ
  have hQtx := lineDeriv_idxX_hirota_pair_div hs hξ hpos hp idxT idxX
  have hQty := lineDeriv_idxX_hirota_pair_div hs hξ hpos hp idxT idxY
  have hQtz := lineDeriv_idxX_hirota_pair_div hs hξ hpos hp idxT idxZ
  let Qxz : Spacetime → ℝ := fun q ↦
    HirotaBilinear.hirotaCoord [idxX, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
      HirotaBilinear.hirotaCoord [idxZ, idxZ] ξ ξ q / (2 * (ξ q) ^ 2)
  have hQxz_cd : ContDiffOn ℝ 1 Qxz s := by
    have hsum : ContDiffOn ℝ 1
        (fun q ↦ HirotaBilinear.coordSliceDeriv [idxX, idxX] Ψ q +
          HirotaBilinear.coordSliceDeriv [idxZ, idxZ] Ψ q) s :=
      (contDiffOn_coordSliceDeriv_spacetime hs [idxX, idxX] (by norm_num) hΨ).add
        (contDiffOn_coordSliceDeriv_spacetime hs [idxZ, idxZ] (by norm_num) hΨ)
    exact hsum.congr fun q hq ↦ by
      dsimp only [Qxz]
      rw [HirotaBilinear.hirotaCoord_pair_div_eq_log_of_contDiffOn hs (hξ.of_le (by norm_num))
        hpos hq idxX idxX,
        HirotaBilinear.hirotaCoord_pair_div_eq_log_of_contDiffOn hs (hξ.of_le (by norm_num))
        hpos hq idxZ idxZ]
  have hbQ := lineDeriv_idxX_comp_coordT_mul (c := b) hs hQxz_cd hp
  let R : Spacetime → ℝ := fun q ↦
    HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
      a (coordT q) *
        (HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2)) +
      HirotaBilinear.hirotaCoord [idxT, idxY] ξ ξ q / (2 * (ξ q) ^ 2) +
      HirotaBilinear.hirotaCoord [idxT, idxZ] ξ ξ q / (2 * (ξ q) ^ 2) +
      b (coordT q) *
        (HirotaBilinear.hirotaCoord [idxX, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
          HirotaBilinear.hirotaCoord [idxZ, idxZ] ξ ξ q / (2 * (ξ q) ^ 2))
  have hR_zero : (fun h : ℝ ↦ R (p + h • EuclideanSpace.single idxX 1)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hs_x : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), p + h • EuclideanSpace.single idxX 1 ∈ s :=
      (hs.preimage (continuous_const.add
        (continuous_id.smul continuous_const))).mem_nhds (by simpa using hp)
    filter_upwards [hs_x, hsol] with h hq heq
    have hq0 : (2 * (ξ (p + h • EuclideanSpace.single idxX 1)) ^ 2) ≠ 0 := by
      positivity [hpos _ hq]
    rw [hirotaBkpResidual_def] at heq
    dsimp only [R, Pi.zero_apply]
    field_simp [hq0]
    rw [heq]
    ring
  have hR_deriv : lineDeriv ℝ R p (EuclideanSpace.single idxX 1) = 0 := by
    rw [lineDeriv, hR_zero.deriv_eq]
    simp
  have h1 : LineDifferentiableAt ℝ
      (fun q ↦ HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
        a (coordT q) *
          (HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2)))
      p (EuclideanSpace.single idxX 1) :=
    (hQtx.1.hasLineDerivAt.add haQ4.1.hasLineDerivAt).differentiableAt
  have h2 : LineDifferentiableAt ℝ
      (fun q ↦ HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
        a (coordT q) *
          (HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2)) +
        HirotaBilinear.hirotaCoord [idxT, idxY] ξ ξ q / (2 * (ξ q) ^ 2))
      p (EuclideanSpace.single idxX 1) :=
    (h1.hasLineDerivAt.add hQty.1.hasLineDerivAt).differentiableAt
  have h3 : LineDifferentiableAt ℝ
      (fun q ↦ HirotaBilinear.hirotaCoord [idxT, idxX] ξ ξ q / (2 * (ξ q) ^ 2) +
        a (coordT q) *
          (HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2)) +
        HirotaBilinear.hirotaCoord [idxT, idxY] ξ ξ q / (2 * (ξ q) ^ 2) +
        HirotaBilinear.hirotaCoord [idxT, idxZ] ξ ξ q / (2 * (ξ q) ^ 2))
      p (EuclideanSpace.single idxX 1) :=
    (h2.hasLineDerivAt.add hQtz.1.hasLineDerivAt).differentiableAt
  have hR_expand : lineDeriv ℝ R p (EuclideanSpace.single idxX 1) =
      HirotaBilinear.coordSliceDeriv [idxT, idxX, idxX] Ψ p +
        a (coordT p) *
          lineDeriv ℝ
            (fun q ↦ HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2))
            p (EuclideanSpace.single idxX 1) +
        HirotaBilinear.coordSliceDeriv [idxT, idxY, idxX] Ψ p +
        HirotaBilinear.coordSliceDeriv [idxT, idxZ, idxX] Ψ p +
        b (coordT p) *
          (HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] Ψ p +
            HirotaBilinear.coordSliceDeriv [idxZ, idxZ, idxX] Ψ p) := by
    dsimp only [R]
    rw [HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h3 hbQ.1,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h2 hQtz.1,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt h1 hQty.1,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt hQtx.1 haQ4.1,
      hQtx.2, haQ4.2, hQty.2, hQtz.2, hbQ.2,
      HirotaBilinear.lineDeriv_add_of_lineDifferentiableAt hQxx.1 hQzz.1,
      hQxx.2, hQzz.2]
  have hΨ2 : ContDiffOn ℝ 2 Ψ s := hΨ3.of_le (by norm_num)
  have hswap12 : ∀ a b c : Fin 4,
      HirotaBilinear.coordSliceDeriv [a, b, c] Ψ p =
        HirotaBilinear.coordSliceDeriv [b, a, c] Ψ p := fun a b c ↦ by
    rw [show [a, b, c] = [a, b] ++ [c] from rfl, show [b, a, c] = [b, a] ++ [c] from rfl,
      HirotaBilinear.coordSliceDeriv_append, HirotaBilinear.coordSliceDeriv_append,
      HirotaBilinear.coordSliceDeriv_singleton, HirotaBilinear.coordSliceDeriv_singleton,
      (coordSliceDeriv_swap_eventuallyEq hs hΨ2 hp a b).lineDeriv_eq]
  have hswap23 : ∀ a b c : Fin 4,
      HirotaBilinear.coordSliceDeriv [a, b, c] Ψ p =
        HirotaBilinear.coordSliceDeriv [a, c, b] Ψ p := fun a b c ↦ by
    rw [show [a, b, c] = [a] ++ [b, c] from rfl, show [a, c, b] = [a] ++ [c, b] from rfl,
      HirotaBilinear.coordSliceDeriv_append, HirotaBilinear.coordSliceDeriv_append]
    exact coordSliceDeriv_swap_of_contDiffOn hs
      (contDiffOn_coordSliceDeriv_spacetime hs [a] (by norm_num) hΨ3) hp b c
  have hperm_zz : HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxZ] Ψ p =
      HirotaBilinear.coordSliceDeriv [idxZ, idxZ, idxX] Ψ p :=
    (hswap12 idxX idxZ idxZ).trans (hswap23 idxZ idxX idxZ)
  have hperm_tx : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxT] Ψ p =
      HirotaBilinear.coordSliceDeriv [idxT, idxX, idxX] Ψ p :=
    (hswap23 idxX idxX idxT).trans (hswap12 idxX idxT idxX)
  have hperm_ty : HirotaBilinear.coordSliceDeriv [idxX, idxY, idxT] Ψ p =
      HirotaBilinear.coordSliceDeriv [idxT, idxY, idxX] Ψ p :=
    ((hswap23 idxX idxY idxT).trans (hswap12 idxX idxT idxY)).trans (hswap23 idxT idxX idxY)
  have hperm_tz : HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxT] Ψ p =
      HirotaBilinear.coordSliceDeriv [idxT, idxZ, idxX] Ψ p :=
    ((hswap23 idxX idxZ idxT).trans (hswap12 idxX idxT idxZ)).trans (hswap23 idxT idxX idxZ)
  have hu_eq : coleHopfTransform ρ ξ =
      fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q :=
    rfl
  rw [bkpResidual_def, hu_eq]
  have hpot' : ρ * (HirotaBilinear.coordSliceDeriv [idxX]
        (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
        HirotaBilinear.coordSliceDeriv [idxX, idxY]
          (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
        HirotaBilinear.coordSliceDeriv [idxY]
          (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
        HirotaBilinear.coordSliceDeriv [idxX, idxX]
          (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p) +
      HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY]
        (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * lineDeriv ℝ
        (fun q ↦ HirotaBilinear.hirotaCoord [idxX, idxX, idxX, idxY] ξ ξ q / (2 * (ξ q) ^ 2))
        p (EuclideanSpace.single idxX 1) := by
    simpa only [HirotaBilinear.coordSliceDeriv_singleton] using hpot
  have huzz : HirotaBilinear.coordSliceDeriv [idxZ, idxZ]
      (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxZ] Ψ p := by
    rw [HirotaBilinear.coordSliceDeriv_def, HirotaBilinear.iterSliceDeriv_const_mul]
    rfl
  have huxx : HirotaBilinear.coordSliceDeriv [idxX, idxX]
      (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] Ψ p := by
    rw [HirotaBilinear.coordSliceDeriv_def, HirotaBilinear.iterSliceDeriv_const_mul]
    rfl
  have huzt : HirotaBilinear.coordSliceDeriv [idxZ, idxT]
      (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxT] Ψ p := by
    rw [HirotaBilinear.coordSliceDeriv_def, HirotaBilinear.iterSliceDeriv_const_mul]
    rfl
  have huyt : HirotaBilinear.coordSliceDeriv [idxY, idxT]
      (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxY, idxT] Ψ p := by
    rw [HirotaBilinear.coordSliceDeriv_def, HirotaBilinear.iterSliceDeriv_const_mul]
    rfl
  have huxt : HirotaBilinear.coordSliceDeriv [idxX, idxT]
      (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p =
      (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxT] Ψ p := by
    rw [HirotaBilinear.coordSliceDeriv_def, HirotaBilinear.iterSliceDeriv_const_mul]
    rfl
  calc
    ρ * a (coordT p) *
        (HirotaBilinear.coordSliceDeriv [idxX]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
          HirotaBilinear.coordSliceDeriv [idxX, idxY]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
          HirotaBilinear.coordSliceDeriv [idxY]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
          HirotaBilinear.coordSliceDeriv [idxX, idxX]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p) +
      a (coordT p) *
        HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY]
          (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
      b (coordT p) *
        (HirotaBilinear.coordSliceDeriv [idxZ, idxZ]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
          HirotaBilinear.coordSliceDeriv [idxX, idxX]
            (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p) +
      HirotaBilinear.coordSliceDeriv [idxZ, idxT]
        (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
      HirotaBilinear.coordSliceDeriv [idxY, idxT]
        (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
      HirotaBilinear.coordSliceDeriv [idxX, idxT]
        (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p
      = a (coordT p) *
          (ρ * (HirotaBilinear.coordSliceDeriv [idxX]
                (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
              HirotaBilinear.coordSliceDeriv [idxX, idxY]
                (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p +
              HirotaBilinear.coordSliceDeriv [idxY]
                (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p *
              HirotaBilinear.coordSliceDeriv [idxX, idxX]
                (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p) +
            HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY]
              (fun q ↦ (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX] Ψ q) p) +
          b (coordT p) *
            ((6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxZ] Ψ p +
              (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] Ψ p) +
          (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxZ, idxT] Ψ p +
          (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxY, idxT] Ψ p +
          (6 / ρ) * HirotaBilinear.coordSliceDeriv [idxX, idxX, idxT] Ψ p := by
        rw [huzz, huxx, huzt, huyt, huxt]
        ring
    _ = (6 / ρ) * lineDeriv ℝ R p (EuclideanSpace.single idxX 1) := by
          rw [hpot', hperm_zz, hperm_tx, hperm_ty, hperm_tz, hR_expand]
          ring
    _ = 0 := by rw [hR_deriv, mul_zero]

/-- Logarithmic reduction (`Eq. (2) → Eq. (1)`): if `ξ` is positive and `C^5` on an open set `s`,
solves the Hirota bilinear BKP equation (Eq. (2)) on `s`, and `ρ ≠ 0`, then
`u = (6 / ρ) (ln ξ)_x` solves Eq. (1) at every `p ∈ s`. -/
theorem coleHopfTransform_solves_bkp_of_hirota (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    {ξ : Spacetime → ℝ} {s : Set Spacetime} (hs : IsOpen s) (hξ : ContDiffOn ℝ 5 ξ s)
    (hpos : ∀ q ∈ s, 0 < ξ q) (hsol : IsHirotaBkpSolutionOn a b ξ s)
    {p : Spacetime} (hp : p ∈ s) :
    bkpResidual ρ a b (coleHopfTransform ρ ξ) p = 0 := by
  refine coleHopfTransform_solves_bkp_of_hirota_along_x ρ hρ a b hs hξ hpos hp ?_
  have hs_x : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), p + h • EuclideanSpace.single idxX 1 ∈ s :=
    (hs.preimage (continuous_const.add
      (continuous_id.smul continuous_const))).mem_nhds (by simpa using hp)
  filter_upwards [hs_x] with h hq
  exact hsol _ hq

/-- Logarithmic reduction (`Eq. (3) → Eq. (1)`): if `ξ` is positive and `C^5` on an open set `s`,
solves the expanded bilinear BKP equation (Eq. (3)) on `s`, and `ρ ≠ 0`, then
`u = (6 / ρ) (ln ξ)_x` solves Eq. (1) at every `p ∈ s`. -/
theorem coleHopfTransform_solves_bkp_of_expanded (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    {ξ : Spacetime → ℝ} {s : Set Spacetime} (hs : IsOpen s) (hξ : ContDiffOn ℝ 5 ξ s)
    (hpos : ∀ q ∈ s, 0 < ξ q) (hsol : IsExpandedBilinearBkpOn a b ξ s)
    {p : Spacetime} (hp : p ∈ s) :
    bkpResidual ρ a b (coleHopfTransform ρ ξ) p = 0 :=
  coleHopfTransform_solves_bkp_of_hirota ρ hρ a b hs hξ hpos
    ((isHirotaBkpSolutionOn_iff_expanded a b hs (hξ.of_le (by norm_num))).mpr hsol) hp

/-- Spatial coordinate projection `(x, y, z)` on `Spacetime`. -/
@[expose] def spatialProj : Spacetime →L[ℝ] (ℝ × ℝ × ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) idxX).prod
    ((EuclideanSpace.proj (𝕜 := ℝ) idxY).prod (EuclideanSpace.proj (𝕜 := ℝ) idxZ))

private def spatialDir (i : Fin 4) : ℝ × ℝ × ℝ :=
  spatialProj (EuclideanSpace.single i 1)

private lemma spatialProj_single_idxT : spatialProj (EuclideanSpace.single idxT 1) = 0 := by
  ext <;> simp [spatialProj, idxX, idxY, idxZ, idxT]

private lemma coordT_add_smul_single_of_ne {q : Spacetime} {i : Fin 4} (hi : i ≠ idxT) (h : ℝ) :
    coordT (q + h • EuclideanSpace.single i 1) = coordT q := by
  simp [coordT, Ne.symm hi]

private lemma coordT_add_smul_single_idxT (q : Spacetime) (h : ℝ) :
    coordT (q + h • EuclideanSpace.single idxT 1) = coordT q + h := by
  simp [coordT, idxT]

private lemma coordSliceDeriv_eq_of_eqOn_open_slice {f₁ f₂ : Spacetime → ℝ} {U : Set Spacetime}
    (hU : IsOpen U) {t₀ : ℝ}
    (heq : ∀ q ∈ U, coordT q = t₀ → f₁ q = f₂ q) :
    ∀ α : List (Fin 4), (∀ i ∈ α, i ≠ idxT) →
      ∀ q ∈ U, coordT q = t₀ →
        HirotaBilinear.coordSliceDeriv α f₁ q = HirotaBilinear.coordSliceDeriv α f₂ q
  | [], _, q, hqU, hqt => heq q hqU hqt
  | i :: α, hα, q, hqU, hqt => by
    have hi : i ≠ idxT := hα i (by simp)
    have hα' : ∀ j ∈ α, j ≠ idxT := fun j hj ↦ hα j (by simp [hj])
    have hstep : ∀ r ∈ U, coordT r = t₀ →
        HirotaBilinear.coordSliceDeriv [i] f₁ r = HirotaBilinear.coordSliceDeriv [i] f₂ r := by
      intro r hrU hrt
      have hev : (fun h : ℝ ↦ f₁ (r + h • EuclideanSpace.single i 1)) =ᶠ[𝓝 0]
          fun h : ℝ ↦ f₂ (r + h • EuclideanSpace.single i 1) := by
        have hr_nhds : ∀ᶠ h : ℝ in 𝓝 0, r + h • EuclideanSpace.single i 1 ∈ U :=
          (hU.preimage (continuous_const.add
            (continuous_id.smul continuous_const))).mem_nhds (by simpa using hrU)
        filter_upwards [hr_nhds] with h hh
        exact heq _ hh (by rw [coordT_add_smul_single_of_ne hi, hrt])
      rw [HirotaBilinear.coordSliceDeriv_singleton, HirotaBilinear.coordSliceDeriv_singleton,
        lineDeriv, lineDeriv, hev.deriv_eq]
    rw [show i :: α = [i] ++ α from rfl, HirotaBilinear.coordSliceDeriv_append,
      HirotaBilinear.coordSliceDeriv_append]
    exact coordSliceDeriv_eq_of_eqOn_open_slice hU hstep α hα' q hqU hqt

private lemma coordSliceDeriv_spatial_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {G : (ℝ × ℝ × ℝ) × E' → ℝ} {θ : ℝ → E'} {q : Spacetime}
    (hG : DifferentiableAt ℝ G (spatialProj q, θ (coordT q))) {i : Fin 4} (hi : i ≠ idxT) :
    HirotaBilinear.coordSliceDeriv [i] (fun r ↦ G (spatialProj r, θ (coordT r))) q =
      fderiv ℝ G (spatialProj q, θ (coordT q)) (spatialDir i, 0) := by
  have hfn : (fun h : ℝ ↦
      G (spatialProj (q + h • EuclideanSpace.single i 1),
        θ (coordT (q + h • EuclideanSpace.single i 1)))) =
      fun h : ℝ ↦ G (spatialProj q + h • spatialDir i, θ (coordT q)) := by
    ext h
    rw [map_add, map_smul, coordT_add_smul_single_of_ne hi]
    rfl
  have hpath : HasDerivAt (fun h : ℝ ↦ (spatialProj q + h • spatialDir i, θ (coordT q)))
      (spatialDir i, (0 : E')) 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ spatialProj q + h • spatialDir i) (spatialDir i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (spatialDir i)).const_add (spatialProj q)
    exact h1.prodMk (hasDerivAt_const 0 (θ (coordT q)))
  have hG0 : HasFDerivAt G (fderiv ℝ G (spatialProj q, θ (coordT q)))
      (spatialProj q + (0 : ℝ) • spatialDir i, θ (coordT q)) := by
    simpa using hG.hasFDerivAt
  have hc := hG0.comp_hasDerivAt 0 hpath
  rw [HirotaBilinear.coordSliceDeriv_singleton, lineDeriv, hfn]
  exact hc.deriv

private lemma coordSliceDeriv_idxT_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {G : (ℝ × ℝ × ℝ) × E' → ℝ} {θ : ℝ → E'} {q : Spacetime}
    (hG : DifferentiableAt ℝ G (spatialProj q, θ (coordT q)))
    {θ' : E'} (hθ : HasDerivAt θ θ' (coordT q)) :
    HirotaBilinear.coordSliceDeriv [idxT] (fun r ↦ G (spatialProj r, θ (coordT r))) q =
      fderiv ℝ G (spatialProj q, θ (coordT q)) (0, θ') := by
  have hfn : (fun h : ℝ ↦
      G (spatialProj (q + h • EuclideanSpace.single idxT 1),
        θ (coordT (q + h • EuclideanSpace.single idxT 1)))) =
      fun h : ℝ ↦ G (spatialProj q, θ (coordT q + h)) := by
    ext h
    rw [map_add, map_smul, spatialProj_single_idxT, smul_zero, add_zero,
      coordT_add_smul_single_idxT]
  have hshift : HasDerivAt (fun h : ℝ ↦ θ (coordT q + h)) θ' 0 := by
    have h1 : HasDerivAt (fun h : ℝ ↦ coordT q + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (coordT q)
    have hθ0 : HasDerivAt θ θ' (coordT q + 0) := by simpa using hθ
    simpa [Function.comp_def] using hθ0.scomp 0 h1
  have hpath : HasDerivAt (fun h : ℝ ↦ (spatialProj q, θ (coordT q + h))) ((0 : ℝ × ℝ × ℝ), θ') 0 :=
    (hasDerivAt_const (0 : ℝ) (spatialProj q)).prodMk hshift
  have hG0 : HasFDerivAt G (fderiv ℝ G (spatialProj q, θ (coordT q)))
      (spatialProj q, θ (coordT q + 0)) := by
    simpa using hG.hasFDerivAt
  have hc := hG0.comp_hasDerivAt 0 hpath
  rw [HirotaBilinear.coordSliceDeriv_singleton, lineDeriv, hfn]
  exact hc.deriv

/-- Anisotropic logarithmic reduction (`Eq. (3) → Eq. (1)`): if `ξ(x, y, z, t) = F((x, y, z), θ(t))`
is `C^5` in its arguments (`F`) and `C^1` in time (`θ`), positive on an open set `s`, and solves
the expanded bilinear BKP equation (Eq. (3)) on `s`, then `u = (6 / ρ) (ln ξ)_x` solves Eq. (1)
at every `p ∈ s`, with no differentiability assumptions on `a` or `b`. -/
theorem coleHopfTransform_solves_bkp_of_expanded_spatial_time (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {F : (ℝ × ℝ × ℝ) × E' → ℝ} (hF : ContDiff ℝ 5 F)
    {θ : ℝ → E'} (hθ : ContDiff ℝ 1 θ)
    {s : Set Spacetime} (hs : IsOpen s)
    (hpos : ∀ q ∈ s, 0 < F (spatialProj q, θ (coordT q)))
    (hsol : IsExpandedBilinearBkpOn a b (fun q ↦ F (spatialProj q, θ (coordT q))) s)
    {p : Spacetime} (hp : p ∈ s) :
    bkpResidual ρ a b (coleHopfTransform ρ (fun q ↦ F (spatialProj q, θ (coordT q)))) p = 0 := by
  let t₀ : ℝ := coordT p
  let θ' : E' := deriv θ t₀
  let θ_lin : ℝ → E' := fun t ↦ θ t₀ + (t - t₀) • θ'
  let ξ : Spacetime → ℝ := fun q ↦ F (spatialProj q, θ (coordT q))
  let ξ_lin : Spacetime → ℝ := fun q ↦ F (spatialProj q, θ_lin (coordT q))
  have hθ_at : HasDerivAt θ θ' t₀ :=
    (hθ.differentiable one_ne_zero t₀).hasDerivAt
  have hθ_lin_cd : ContDiff ℝ ⊤ θ_lin :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hθ_lin_at : HasDerivAt θ_lin θ' t₀ := by
    have hs1 : HasDerivAt (fun t : ℝ ↦ (t - t₀) • θ') θ' t₀ := by
      simpa using ((hasDerivAt_id t₀).sub_const t₀).smul_const θ'
    exact ((hasDerivAt_const t₀ (θ t₀)).add hs1).congr_deriv (zero_add θ')
  have hξ_lin_cd : ContDiff ℝ 5 ξ_lin :=
    hF.comp (spatialProj.contDiff.prodMk ((hθ_lin_cd.comp contDiff_coordT).of_le le_top))
  let s_lin : Set Spacetime := {q : Spacetime | 0 < ξ_lin q}
  have hs_lin : IsOpen s_lin := isOpen_lt continuous_const hξ_lin_cd.continuous
  have hp_lin : p ∈ s_lin := by
    simpa [s_lin, ξ_lin, θ_lin, t₀] using hpos p hp
  let U : Set Spacetime := s ∩ s_lin
  have hU : IsOpen U := hs.inter hs_lin
  have hpU : p ∈ U := ⟨hp, hp_lin⟩
  have hF_diff : ∀ z : (ℝ × ℝ × ℝ) × E', DifferentiableAt ℝ F z :=
    fun z ↦ hF.differentiable (by norm_num) z
  have hF1_cd : ContDiff ℝ 4 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hF1_diff : ∀ z : (ℝ × ℝ × ℝ) × E', DifferentiableAt ℝ (fderiv ℝ F) z :=
    fun z ↦ hF1_cd.differentiable (by norm_num) z
  have hξ_eq_slice : ∀ q : Spacetime, coordT q = t₀ → ξ_lin q = ξ q := by
    intro q hqt
    simp [ξ_lin, ξ, θ_lin, hqt, t₀]
  have hres_slice : ∀ q ∈ U, coordT q = t₀ →
      hirotaBkpResidual a b ξ_lin q = 0 := by
    intro q hqU hqt
    rw [hirotaBkpResidual_eq_two_mul_expanded a b hs_lin (hξ_lin_cd.contDiffOn.of_le (by norm_num))
      hqU.2]
    have hsp : ∀ α : List (Fin 4), (∀ i ∈ α, i ≠ idxT) →
        HirotaBilinear.coordSliceDeriv α ξ_lin q = HirotaBilinear.coordSliceDeriv α ξ q :=
      fun α hα ↦ coordSliceDeriv_eq_of_eqOn_open_slice isOpen_univ
        (fun r _ hr ↦ hξ_eq_slice r hr) α hα q trivial hqt
    have hT : HirotaBilinear.coordSliceDeriv [idxT] ξ_lin q =
        HirotaBilinear.coordSliceDeriv [idxT] ξ q := by
      have hqt_lin : HasDerivAt θ_lin θ' (coordT q) := by rwa [hqt]
      have hqt_orig : HasDerivAt θ θ' (coordT q) := by rwa [hqt]
      rw [coordSliceDeriv_idxT_comp (hF_diff _) hqt_lin,
        coordSliceDeriv_idxT_comp (hF_diff _) hqt_orig]
      simp [θ_lin, hqt, t₀]
    have h_jT : ∀ j : Fin 4, j ≠ idxT →
        HirotaBilinear.coordSliceDeriv [j, idxT] ξ_lin q =
          HirotaBilinear.coordSliceDeriv [j, idxT] ξ q := by
      intro j hj
      let Fj : (ℝ × ℝ × ℝ) × E' → ℝ := fun z ↦ fderiv ℝ F z (spatialDir j, 0)
      have hFj_diff : DifferentiableAt ℝ Fj (spatialProj q, θ t₀) :=
        (hF1_diff _).clm_apply (differentiableAt_const _)
      have h1 : HirotaBilinear.coordSliceDeriv [j] ξ_lin =
          fun r ↦ Fj (spatialProj r, θ_lin (coordT r)) :=
        funext fun r ↦ coordSliceDeriv_spatial_comp (hF_diff _) hj
      have h2 : HirotaBilinear.coordSliceDeriv [j] ξ =
          fun r ↦ Fj (spatialProj r, θ (coordT r)) :=
        funext fun r ↦ coordSliceDeriv_spatial_comp (hF_diff _) hj
      rw [show [j, idxT] = [j] ++ [idxT] from rfl,
        HirotaBilinear.coordSliceDeriv_append, HirotaBilinear.coordSliceDeriv_append, h1, h2]
      have hqt_lin : HasDerivAt θ_lin θ' (coordT q) := by rwa [hqt]
      have hqt_orig : HasDerivAt θ θ' (coordT q) := by rwa [hqt]
      have hFj_lin : DifferentiableAt ℝ Fj (spatialProj q, θ_lin (coordT q)) := by
        simpa [θ_lin, hqt, t₀] using hFj_diff
      have hFj_orig : DifferentiableAt ℝ Fj (spatialProj q, θ (coordT q)) := by
        simpa [hqt, t₀] using hFj_diff
      rw [coordSliceDeriv_idxT_comp hFj_lin hqt_lin,
        coordSliceDeriv_idxT_comp hFj_orig hqt_orig]
      simp [θ_lin, hqt, t₀]
    have hexp_eq : expandedBilinearBkpResidual a b ξ_lin q =
        expandedBilinearBkpResidual a b ξ q := by
      rw [expandedBilinearBkpResidual_def, expandedBilinearBkpResidual_def,
        hξ_eq_slice q hqt,
        hsp [idxX] (by decide), hsp [idxY] (by decide), hsp [idxZ] (by decide),
        hsp [idxX, idxY] (by decide), hsp [idxX, idxX] (by decide), hsp [idxZ, idxZ] (by decide),
        hsp [idxX, idxX, idxY] (by decide), hsp [idxX, idxX, idxX] (by decide),
        hsp [idxX, idxX, idxX, idxY] (by decide),
        hT, h_jT idxX (by decide), h_jT idxY (by decide), h_jT idxZ (by decide)]
    rw [hexp_eq, hsol q hqU.1, mul_zero]
  have hsol_x : ∀ᶠ h : ℝ in 𝓝 0,
      hirotaBkpResidual a b ξ_lin (p + h • EuclideanSpace.single idxX 1) = 0 := by
    have hU_x : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), p + h • EuclideanSpace.single idxX 1 ∈ U :=
      (hU.preimage (continuous_const.add
        (continuous_id.smul continuous_const))).mem_nhds (by simpa using hpU)
    filter_upwards [hU_x] with h hh
    exact hres_slice _ hh (coordT_add_smul_single_of_ne (by decide) h)
  have hlin_bkp : bkpResidual ρ a b (coleHopfTransform ρ ξ_lin) p = 0 :=
    coleHopfTransform_solves_bkp_of_hirota_along_x ρ hρ a b hs_lin hξ_lin_cd.contDiffOn
      (fun _ hq ↦ hq) hp_lin hsol_x
  let Ω : Set ((ℝ × ℝ × ℝ) × E') := {z | 0 < F z}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hF.continuous
  let G : (ℝ × ℝ × ℝ) × E' → ℝ := fun z ↦ Real.log (F z)
  have hG_cd : ContDiffOn ℝ 5 G Ω := hF.contDiffOn.log fun z hz ↦ hz.ne'
  have hG1_cd : ContDiffOn ℝ 4 (fderiv ℝ G) Ω := hG_cd.fderiv_of_isOpen hΩ (by norm_num)
  let G₁ : (ℝ × ℝ × ℝ) × E' → ℝ := fun z ↦ (6 / ρ) * fderiv ℝ G z (spatialDir idxX, 0)
  have hG₁_cd : ContDiffOn ℝ 4 G₁ Ω :=
    contDiffOn_const.mul (hG1_cd.clm_apply contDiffOn_const)
  have hG₁_1_cd : ContDiffOn ℝ 3 (fderiv ℝ G₁) Ω := hG₁_cd.fderiv_of_isOpen hΩ (by norm_num)
  have hu_eq_on : ∀ r ∈ s, coleHopfTransform ρ ξ r = G₁ (spatialProj r, θ (coordT r)) := by
    intro r hr
    have hGr : DifferentiableAt ℝ G (spatialProj r, θ (coordT r)) :=
      (hG_cd.differentiableOn (by norm_num) _ (hpos r hr)).differentiableAt
        (hΩ.mem_nhds (hpos r hr))
    rw [coleHopfTransform_def, coordSliceDeriv_spatial_comp hGr (by decide)]
  have hu_lin_eq_on : ∀ r ∈ s_lin,
      coleHopfTransform ρ ξ_lin r = G₁ (spatialProj r, θ_lin (coordT r)) := by
    intro r hr
    have hGr : DifferentiableAt ℝ G (spatialProj r, θ_lin (coordT r)) :=
      (hG_cd.differentiableOn (by norm_num) _ hr).differentiableAt (hΩ.mem_nhds hr)
    rw [coleHopfTransform_def, coordSliceDeriv_spatial_comp hGr (by decide)]
  have hu_slice_eq : ∀ r ∈ U, coordT r = t₀ →
      coleHopfTransform ρ ξ r = coleHopfTransform ρ ξ_lin r := by
    intro r hrU hrt
    rw [hu_eq_on r hrU.1, hu_lin_eq_on r hrU.2]
    simp [θ_lin, hrt, t₀]
  have hu_sp : ∀ α : List (Fin 4), (∀ i ∈ α, i ≠ idxT) →
      HirotaBilinear.coordSliceDeriv α (coleHopfTransform ρ ξ) p =
        HirotaBilinear.coordSliceDeriv α (coleHopfTransform ρ ξ_lin) p :=
    fun α hα ↦ coordSliceDeriv_eq_of_eqOn_open_slice hU hu_slice_eq α hα p hpU rfl
  have hu_jT : ∀ j : Fin 4, j ≠ idxT →
      HirotaBilinear.coordSliceDeriv [j, idxT] (coleHopfTransform ρ ξ) p =
        HirotaBilinear.coordSliceDeriv [j, idxT] (coleHopfTransform ρ ξ_lin) p := by
    intro j hj
    let G₂ : (ℝ × ℝ × ℝ) × E' → ℝ := fun z ↦ fderiv ℝ G₁ z (spatialDir j, 0)
    have hG₂_cd : ContDiffOn ℝ 3 G₂ Ω := hG₁_1_cd.clm_apply contDiffOn_const
    have hG₂_diff : DifferentiableAt ℝ G₂ (spatialProj p, θ t₀) :=
      (hG₂_cd.differentiableOn (by norm_num) _ (hpos p hp)).differentiableAt
        (hΩ.mem_nhds (hpos p hp))
    have hev_u : HirotaBilinear.coordSliceDeriv [j] (coleHopfTransform ρ ξ) =ᶠ[𝓝 p]
        fun r ↦ G₂ (spatialProj r, θ (coordT r)) := by
      filter_upwards [hs.mem_nhds hp] with r hr
      have hG₁r : DifferentiableAt ℝ G₁ (spatialProj r, θ (coordT r)) :=
        (hG₁_cd.differentiableOn (by norm_num) _ (hpos r hr)).differentiableAt
          (hΩ.mem_nhds (hpos r hr))
      have hcd_eq : coleHopfTransform ρ ξ =ᶠ[𝓝 r] fun y ↦ G₁ (spatialProj y, θ (coordT y)) := by
        filter_upwards [hs.mem_nhds hr] with y hy
        exact hu_eq_on y hy
      rw [HirotaBilinear.coordSliceDeriv_singleton, hcd_eq.lineDeriv_eq,
        ← HirotaBilinear.coordSliceDeriv_singleton, coordSliceDeriv_spatial_comp hG₁r hj]
    have hev_ulin : HirotaBilinear.coordSliceDeriv [j] (coleHopfTransform ρ ξ_lin) =ᶠ[𝓝 p]
        fun r ↦ G₂ (spatialProj r, θ_lin (coordT r)) := by
      filter_upwards [hs_lin.mem_nhds hp_lin] with r hr
      have hG₁r : DifferentiableAt ℝ G₁ (spatialProj r, θ_lin (coordT r)) :=
        (hG₁_cd.differentiableOn (by norm_num) _ hr).differentiableAt (hΩ.mem_nhds hr)
      have hcd_eq : coleHopfTransform ρ ξ_lin =ᶠ[𝓝 r]
          fun y ↦ G₁ (spatialProj y, θ_lin (coordT y)) := by
        filter_upwards [hs_lin.mem_nhds hr] with y hy
        exact hu_lin_eq_on y hy
      rw [HirotaBilinear.coordSliceDeriv_singleton, hcd_eq.lineDeriv_eq,
        ← HirotaBilinear.coordSliceDeriv_singleton, coordSliceDeriv_spatial_comp hG₁r hj]
    rw [show [j, idxT] = [j] ++ [idxT] from rfl,
      HirotaBilinear.coordSliceDeriv_append, HirotaBilinear.coordSliceDeriv_append,
      HirotaBilinear.coordSliceDeriv_singleton, HirotaBilinear.coordSliceDeriv_singleton,
      hev_u.lineDeriv_eq, hev_ulin.lineDeriv_eq,
      ← HirotaBilinear.coordSliceDeriv_singleton, ← HirotaBilinear.coordSliceDeriv_singleton,
      coordSliceDeriv_idxT_comp hG₂_diff hθ_at,
      coordSliceDeriv_idxT_comp (by simpa [θ_lin, t₀] using hG₂_diff)
        (by simpa [t₀] using hθ_lin_at)]
    simp [θ_lin, t₀]
  have hbkp_eq : bkpResidual ρ a b (coleHopfTransform ρ ξ) p =
      bkpResidual ρ a b (coleHopfTransform ρ ξ_lin) p := by
    rw [bkpResidual_def, bkpResidual_def,
      hu_sp [idxX] (by decide), hu_sp [idxX, idxY] (by decide), hu_sp [idxY] (by decide),
      hu_sp [idxX, idxX] (by decide), hu_sp [idxX, idxX, idxX, idxY] (by decide),
      hu_sp [idxZ, idxZ] (by decide),
      hu_jT idxZ (by decide), hu_jT idxY (by decide), hu_jT idxX (by decide)]
  rw [hbkp_eq, hlin_bkp]

/-! ### 4. Reusable Space-Time Calculus Helpers -/

private lemma hasDerivAt_comp_const_add {f : ℝ → ℝ} {f' : ℝ} (t : ℝ)
    (hf : HasDerivAt f f' t) : HasDerivAt (fun h : ℝ ↦ f (t + h)) f' 0 := by
  have hshift : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have hf0 : HasDerivAt f f' (t + 0) := by simpa using hf
  convert hf0.comp (0 : ℝ) hshift using 1
  · rfl
  · exact (mul_one f').symm

private lemma hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun h : ℝ ↦ a + b * h) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a

/-- Any purely temporal function `q ↦ f (coordT q)` has zero derivative along any spatial index
`i ≠ idxT`. -/
theorem coordSliceDeriv_comp_coordT_of_ne (f : ℝ → ℝ) {i : Fin 4} (hi : i ≠ idxT)
    (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [i] (fun q ↦ f (coordT q)) p = 0 := by
  rw [HirotaBilinear.coordSliceDeriv_singleton]
  refine HirotaBilinear.lineDeriv_eq_zero_of_const_along fun h ↦ ?_
  have ht : coordT (p + h • EuclideanSpace.single i 1) = coordT p := by
    simp [coordT, Ne.symm hi]
  rw [ht]

/-- `x`-slice derivative of a purely temporal function `q ↦ f (coordT q)` is `0`. -/
theorem coordSliceDeriv_comp_coordT_idxX (f : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxX] (fun q ↦ f (coordT q)) p = 0 :=
  coordSliceDeriv_comp_coordT_of_ne f (by decide) p

/-- `y`-slice derivative of a purely temporal function `q ↦ f (coordT q)` is `0`. -/
theorem coordSliceDeriv_comp_coordT_idxY (f : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxY] (fun q ↦ f (coordT q)) p = 0 :=
  coordSliceDeriv_comp_coordT_of_ne f (by decide) p

/-- `z`-slice derivative of a purely temporal function `q ↦ f (coordT q)` is `0`. -/
theorem coordSliceDeriv_comp_coordT_idxZ (f : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxZ] (fun q ↦ f (coordT q)) p = 0 :=
  coordSliceDeriv_comp_coordT_of_ne f (by decide) p

/-- Derivative of `q ↦ f (coordT q)` along the temporal index `idxT`. -/
theorem coordSliceDeriv_comp_coordT_idxT {f : ℝ → ℝ} {f' : ℝ} {p : Spacetime}
    (hf : HasDerivAt f f' (coordT p)) :
    HirotaBilinear.coordSliceDeriv [idxT] (fun q ↦ f (coordT q)) p = f' := by
  have hfn : (fun h : ℝ ↦ f (coordT (p + h • EuclideanSpace.single idxT 1))) =
      fun h : ℝ ↦ f (coordT p + h) := by
    ext h
    have ht : coordT (p + h • EuclideanSpace.single idxT 1) = coordT p + h := by
      simp [coordT, idxT]
    rw [ht]
  rw [HirotaBilinear.coordSliceDeriv_singleton, lineDeriv, hfn]
  exact (hasDerivAt_comp_const_add (coordT p) hf).deriv

/-- Pulling back a `C^k` function of time along `coordT` gives a `C^k` function on `Spacetime`. -/
theorem contDiff_comp_coordT {f : ℝ → ℝ} {k : ℕ∞ω} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun q : Spacetime ↦ f (coordT q)) :=
  hf.comp (contDiff_coordT.of_le le_top)

/-- Every spatial affine function `q ↦ c₀ + c₁ x + c₂ y + c₃ z` is smooth (`C^∞`) on
`Spacetime`. -/
theorem contDiff_affine_spacetime (c₀ c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ⊤ (fun q : Spacetime ↦ c₀ + c₁ * coordX q + c₂ * coordY q + c₃ * coordZ q) :=
  ((contDiff_const.add (contDiff_const.mul contDiff_coordX)).add
    (contDiff_const.mul contDiff_coordY)).add (contDiff_const.mul contDiff_coordZ)

/-- Fundamental theorem of calculus for primitives `t ↦ η + ∫ s in 1..t, g s` of continuous
functions. -/
theorem primitive_hasDerivAt_of_continuous {g : ℝ → ℝ} (hg : Continuous g) (η t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ η + ∫ s in (1 : ℝ)..r, g s) (g t) t := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 1 t) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simpa using hint.const_add η

/-- A primitive `t ↦ η + ∫ s in 1..t, g s` of a `C^k` function `g` is `C^(k + 1)`. -/
theorem contDiff_primitive {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g) (η : ℝ) :
    ContDiff ℝ (k + 1 : ℕ) (fun t : ℝ ↦ η + ∫ s in (1 : ℝ)..t, g s) := by
  let F : ℝ → ℝ := fun t ↦ η + ∫ s in (1 : ℝ)..t, g s
  have hF : ∀ t : ℝ, HasDerivAt F (g t) t := primitive_hasDerivAt_of_continuous hg.continuous η
  have hdiff : Differentiable ℝ F := fun t ↦ (hF t).differentiableAt
  have hderiv : deriv F = g := funext fun t ↦ (hF t).deriv
  rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun hω ↦ absurd hω (by simp), ?_⟩
  rwa [hderiv]

/-! ### 5. Master Quadratic Two-Wave Ansatz Reduction (Eq. (4)) -/

/-- Quadratic two-wave ansatz `ξ = ζ^2 + ς^2 + ϑ₅(t)` of Eq. (4) with
`ζ = ϑ₄(t) + ϑ₁ x + ϑ₂ y + ϑ₃ z` and `ς = ϑ₉(t) + ϑ₆ x + ϑ₇ y + ϑ₈ z`. -/
@[expose] def quadraticAnsatzXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) (p : Spacetime) : ℝ :=
  (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) ^ 2 +
    (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) ^ 2 +
    ϑ₅ (coordT p)

theorem quadraticAnsatzXi_def (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) (p : Spacetime) :
    quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p =
      (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) ^ 2 +
        (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) ^ 2 +
        ϑ₅ (coordT p) := rfl

/-- Smoothness (`C^k`) of `quadraticAnsatzXi` when `ϑ₄, ϑ₅, ϑ₉` are `C^k`. -/
theorem contDiff_quadraticAnsatzXi (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) {ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ}
    {k : ℕ∞ω} (h4 : ContDiff ℝ k ϑ₄) (h5 : ContDiff ℝ k ϑ₅) (h9 : ContDiff ℝ k ϑ₉) :
    ContDiff ℝ k (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) := by
  have hζ : ContDiff ℝ k
      (fun p : Spacetime ↦ ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) :=
    (((contDiff_comp_coordT h4).add (contDiff_const.mul (contDiff_coordX.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordY.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordZ.of_le le_top))
  have hς : ContDiff ℝ k
      (fun p : Spacetime ↦ ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) :=
    (((contDiff_comp_coordT h9).add (contDiff_const.mul (contDiff_coordX.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordY.of_le le_top))).add
      (contDiff_const.mul (contDiff_coordZ.of_le le_top))
  exact ((hζ.pow 2).add (hς.pow 2)).add (contDiff_comp_coordT h5)

private lemma lineDeriv_quadraticAnsatzXi_of_dir
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0)
    (p : Spacetime) :
    lineDeriv ℝ (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p v =
      2 * ((ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v) *
          (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        (ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v) *
          (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  let c₁ : ℝ := ϑ₁ * coordX v + ϑ₂ * coordY v + ϑ₃ * coordZ v
  let c₂ : ℝ := ϑ₆ * coordX v + ϑ₇ * coordY v + ϑ₈ * coordZ v
  let Z : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let S : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ (p + h • v)) =
      fun h : ℝ ↦ (Z + c₁ * h) ^ 2 + (S + c₂ * h) ^ 2 + ϑ₅ (coordT p) := by
    ext h
    have hx : coordX (p + h • v) = coordX p + h * coordX v := rfl
    have hy : coordY (p + h • v) = coordY p + h * coordY v := rfl
    have hz : coordZ (p + h • v) = coordZ p + h * coordZ v := rfl
    have ht : coordT (p + h • v) = coordT p := by
      change coordT p + h * coordT v = coordT p
      rw [hv, mul_zero, add_zero]
    rw [quadraticAnsatzXi_def, hx, hy, hz, ht]
    dsimp only [c₁, c₂, Z, S]
    ring
  have hd : HasDerivAt (fun h : ℝ ↦ (Z + c₁ * h) ^ 2 + (S + c₂ * h) ^ 2 + ϑ₅ (coordT p))
      (2 * (c₁ * Z + c₂ * S)) 0 := by
    convert (((hasDerivAt_affine_zero Z c₁).pow 2).add
      ((hasDerivAt_affine_zero S c₂).pow 2)).add_const (ϑ₅ (coordT p)) using 1
    ring
  rw [lineDeriv, hfn]
  exact hd.deriv

/-- First `x`-derivative of `quadraticAnsatzXi` at any spacetime point. -/
theorem coordSliceDeriv_quadraticAnsatzXi_idxX
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxX]
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p =
      2 * (ϑ₁ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₆ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  rw [HirotaBilinear.coordSliceDeriv_singleton,
    lineDeriv_quadraticAnsatzXi_of_dir _ _ _ _ _ _ _ _ _
      (by simp [coordT, idxX, idxT])]
  simp [coordX, coordY, coordZ, idxX, idxY, idxZ]

private lemma coordSliceDeriv_quadraticAnsatzXi_idxY
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxY]
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p =
      2 * (ϑ₂ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₇ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  rw [HirotaBilinear.coordSliceDeriv_singleton,
    lineDeriv_quadraticAnsatzXi_of_dir _ _ _ _ _ _ _ _ _
      (by simp [coordT, idxY, idxT])]
  simp [coordX, coordY, coordZ, idxX, idxY, idxZ]

private lemma coordSliceDeriv_quadraticAnsatzXi_idxZ
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ) (p : Spacetime) :
    HirotaBilinear.coordSliceDeriv [idxZ]
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p =
      2 * (ϑ₃ * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        ϑ₈ * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p)) := by
  rw [HirotaBilinear.coordSliceDeriv_singleton,
    lineDeriv_quadraticAnsatzXi_of_dir _ _ _ _ _ _ _ _ _
      (by simp [coordT, idxZ, idxT])]
  simp [coordX, coordY, coordZ, idxX, idxY, idxZ]

private lemma coordSliceDeriv_quadraticAnsatzXi_idxT
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) {ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ}
    {p : Spacetime} {ϑ₄' ϑ₅' ϑ₉' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h5 : HasDerivAt ϑ₅ ϑ₅' (coordT p))
    (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p)) :
    HirotaBilinear.coordSliceDeriv [idxT]
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p =
      2 * ϑ₄' * (ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p) +
        2 * ϑ₉' * (ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p) + ϑ₅' := by
  let sx : ℝ := ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
  let sy : ℝ := ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
  have hfn : (fun h : ℝ ↦
      quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ (p + h • EuclideanSpace.single idxT 1)) =
      fun h : ℝ ↦ (ϑ₄ (coordT p + h) + sx) ^ 2 + (ϑ₉ (coordT p + h) + sy) ^ 2 +
        ϑ₅ (coordT p + h) := by
    ext h
    have hx : coordX (p + h • EuclideanSpace.single idxT 1) = coordX p := by
      simp [coordX, idxX, idxT]
    have hy : coordY (p + h • EuclideanSpace.single idxT 1) = coordY p := by
      simp [coordY, idxY, idxT]
    have hz : coordZ (p + h • EuclideanSpace.single idxT 1) = coordZ p := by
      simp [coordZ, idxZ, idxT]
    have ht : coordT (p + h • EuclideanSpace.single idxT 1) = coordT p + h := by
      simp [coordT, idxT]
    rw [quadraticAnsatzXi_def, hx, hy, hz, ht]
    dsimp only [sx, sy]
    ring
  have h4s := (hasDerivAt_comp_const_add (coordT p) h4).add_const sx
  have h9s := (hasDerivAt_comp_const_add (coordT p) h9).add_const sy
  have h5s := hasDerivAt_comp_const_add (coordT p) h5
  have hd : HasDerivAt
      (fun h : ℝ ↦ (ϑ₄ (coordT p + h) + sx) ^ 2 + (ϑ₉ (coordT p + h) + sy) ^ 2 +
        ϑ₅ (coordT p + h))
      (2 * ϑ₄' * (ϑ₄ (coordT p) + sx) + 2 * ϑ₉' * (ϑ₉ (coordT p) + sy) + ϑ₅') 0 := by
    convert ((h4s.pow 2).add (h9s.pow 2)).add h5s using 1
    simp only [add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  rw [HirotaBilinear.coordSliceDeriv_singleton, lineDeriv, hfn]
  simpa [sx, sy, add_assoc] using hd.deriv

private lemma lineDeriv_linear_spacetime_of_dir (c₁ c₂ : ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₉ : ℝ → ℝ) {v : Spacetime} (hv : coordT v = 0)
    (p : Spacetime) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q))
        p v =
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
    ext h
    have hx : coordX (p + h • v) = coordX p + h * coordX v := rfl
    have hy : coordY (p + h • v) = coordY p + h * coordY v := rfl
    have hz : coordZ (p + h • v) = coordZ p + h * coordZ v := rfl
    have ht : coordT (p + h • v) = coordT p := by
      change coordT p + h * coordT v = coordT p
      rw [hv, mul_zero, add_zero]
    rw [hx, hy, hz, ht]
    dsimp only [a₁, a₂, Z, S]
    ring
  rw [lineDeriv, hfn]
  exact (hasDerivAt_affine_zero (c₁ * Z + c₂ * S) (c₁ * a₁ + c₂ * a₂)).deriv

private lemma lineDeriv_idxT_linear_spacetime (c₁ c₂ : ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) {ϑ₄ ϑ₉ : ℝ → ℝ}
    {p : Spacetime} {ϑ₄' ϑ₉' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p)) :
    lineDeriv ℝ (fun q : Spacetime ↦
        c₁ * (ϑ₄ (coordT q) + ϑ₁ * coordX q + ϑ₂ * coordY q + ϑ₃ * coordZ q) +
          c₂ * (ϑ₉ (coordT q) + ϑ₆ * coordX q + ϑ₇ * coordY q + ϑ₈ * coordZ q))
        p (EuclideanSpace.single idxT 1) =
      c₁ * ϑ₄' + c₂ * ϑ₉' := by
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
    ext h
    have hx : coordX (p + h • EuclideanSpace.single idxT 1) = coordX p := by
      simp [coordX, idxX, idxT]
    have hy : coordY (p + h • EuclideanSpace.single idxT 1) = coordY p := by
      simp [coordY, idxY, idxT]
    have hz : coordZ (p + h • EuclideanSpace.single idxT 1) = coordZ p := by
      simp [coordZ, idxZ, idxT]
    have ht : coordT (p + h • EuclideanSpace.single idxT 1) = coordT p + h := by
      simp [coordT, idxT]
    rw [hx, hy, hz, ht]
    dsimp only [sx, sy]
    ring
  have hd : HasDerivAt
      (fun h : ℝ ↦ c₁ * (ϑ₄ (coordT p + h) + sx) + c₂ * (ϑ₉ (coordT p + h) + sy))
      (c₁ * ϑ₄' + c₂ * ϑ₉') 0 := by
    convert (((hasDerivAt_comp_const_add (coordT p) h4).add_const sx).const_mul c₁).add
      (((hasDerivAt_comp_const_add (coordT p) h9).add_const sy).const_mul c₂) using 1
  rw [lineDeriv, hfn]
  exact hd.deriv

/-- Algebraic polynomial reduction of `expandedBilinearBkpResidual` on the quadratic two-wave
ansatz `quadraticAnsatzXi` (Eq. (4)). -/
theorem expandedBilinearBkpResidual_quadraticAnsatz
    (a b : ℝ → ℝ) (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) (ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ)
    {p : Spacetime} {ϑ₄' ϑ₅' ϑ₉' : ℝ}
    (h4 : HasDerivAt ϑ₄ ϑ₄' (coordT p)) (h5 : HasDerivAt ϑ₅ ϑ₅' (coordT p))
    (h9 : HasDerivAt ϑ₉ ϑ₉' (coordT p)) :
    let ζ : ℝ := ϑ₄ (coordT p) + ϑ₁ * coordX p + ϑ₂ * coordY p + ϑ₃ * coordZ p
    let ς : ℝ := ϑ₉ (coordT p) + ϑ₆ * coordX p + ϑ₇ * coordY p + ϑ₈ * coordZ p
    expandedBilinearBkpResidual a b
        (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) p =
      12 * a (coordT p) * (ϑ₁ ^ 2 + ϑ₆ ^ 2) * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) +
        b (coordT p) *
          (-4 * (ϑ₃ * ζ + ϑ₈ * ς) ^ 2 - 4 * (ϑ₁ * ζ + ϑ₆ * ς) ^ 2 +
            2 * (ζ ^ 2 + ς ^ 2 + ϑ₅ (coordT p)) * (ϑ₁ ^ 2 + ϑ₃ ^ 2 + ϑ₆ ^ 2 + ϑ₈ ^ 2)) +
        2 * (ζ ^ 2 + ς ^ 2 + ϑ₅ (coordT p)) *
          ((ϑ₁ + ϑ₂ + ϑ₃) * ϑ₄' + (ϑ₆ + ϑ₇ + ϑ₈) * ϑ₉') -
        2 * (2 * ϑ₄' * ζ + 2 * ϑ₉' * ς + ϑ₅') *
          ((ϑ₁ + ϑ₂ + ϑ₃) * ζ + (ϑ₆ + ϑ₇ + ϑ₈) * ς) := by
  let ξ := quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉
  have hξx := coordSliceDeriv_quadraticAnsatzXi_idxX ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉
  have hξy := coordSliceDeriv_quadraticAnsatzXi_idxY ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉
  have hξz := coordSliceDeriv_quadraticAnsatzXi_idxZ ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉
  have hξt := coordSliceDeriv_quadraticAnsatzXi_idxT ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h5 h9
  have hξxx_fn : HirotaBilinear.coordSliceDeriv [idxX, idxX] ξ =
      fun _ ↦ 2 * (ϑ₁ ^ 2 + ϑ₆ ^ 2) := by
    ext q
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxX 1)) =
        HirotaBilinear.coordSliceDeriv [idxX] ξ from rfl, funext hξx,
      show (fun r : Spacetime ↦
          2 * (ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_linear_spacetime_of_dir (2 * ϑ₁) (2 * ϑ₆) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉
        (v := EuclideanSpace.single idxX 1) (by simp [coordT, idxX, idxT]) q]
    simp [coordX, coordY, coordZ, idxX, idxY, idxZ]
    ring
  have hξxy_fn : HirotaBilinear.coordSliceDeriv [idxX, idxY] ξ =
      fun _ ↦ 2 * (ϑ₁ * ϑ₂ + ϑ₆ * ϑ₇) := by
    ext q
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxX 1)) =
        HirotaBilinear.coordSliceDeriv [idxX] ξ from rfl, funext hξx,
      show (fun r : Spacetime ↦
          2 * (ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_linear_spacetime_of_dir (2 * ϑ₁) (2 * ϑ₆) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉
        (v := EuclideanSpace.single idxY 1) (by simp [coordT, idxY, idxT]) q]
    simp [coordX, coordY, coordZ, idxX, idxY, idxZ]
    ring
  have hξzz : HirotaBilinear.coordSliceDeriv [idxZ, idxZ] ξ p = 2 * (ϑ₃ ^ 2 + ϑ₈ ^ 2) := by
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxZ 1)) =
        HirotaBilinear.coordSliceDeriv [idxZ] ξ from rfl, funext hξz,
      show (fun r : Spacetime ↦
          2 * (ϑ₃ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₈ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₃ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₈ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_linear_spacetime_of_dir (2 * ϑ₃) (2 * ϑ₈) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₉
        (v := EuclideanSpace.single idxZ 1) (by simp [coordT, idxZ, idxT]) p]
    simp [coordX, coordY, coordZ, idxX, idxY, idxZ]
    ring
  have hξxxx_fn : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX] ξ = fun _ ↦ 0 := by
    ext q
    rw [show [idxX, idxX, idxX] = [idxX, idxX] ++ [idxX] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxx_fn]
    simp
  have hξxxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxY] ξ p = 0 := by
    rw [show [idxX, idxX, idxY] = [idxX, idxX] ++ [idxY] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxx_fn]
    simp
  have hξxxxy : HirotaBilinear.coordSliceDeriv [idxX, idxX, idxX, idxY] ξ p = 0 := by
    rw [show [idxX, idxX, idxX, idxY] = [idxX, idxX, idxX] ++ [idxY] from rfl,
      HirotaBilinear.coordSliceDeriv_append, hξxxx_fn]
    simp
  have hξxt : HirotaBilinear.coordSliceDeriv [idxX, idxT] ξ p = 2 * (ϑ₁ * ϑ₄' + ϑ₆ * ϑ₉') := by
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxX 1)) =
        HirotaBilinear.coordSliceDeriv [idxX] ξ from rfl, funext hξx,
      show (fun r : Spacetime ↦
          2 * (ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₁ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₆ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_idxT_linear_spacetime (2 * ϑ₁) (2 * ϑ₆) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h9]
    ring
  have hξyt : HirotaBilinear.coordSliceDeriv [idxY, idxT] ξ p = 2 * (ϑ₂ * ϑ₄' + ϑ₇ * ϑ₉') := by
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxY 1)) =
        HirotaBilinear.coordSliceDeriv [idxY] ξ from rfl, funext hξy,
      show (fun r : Spacetime ↦
          2 * (ϑ₂ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₇ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₂ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₇ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_idxT_linear_spacetime (2 * ϑ₂) (2 * ϑ₇) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h9]
    ring
  have hξzt : HirotaBilinear.coordSliceDeriv [idxZ, idxT] ξ p = 2 * (ϑ₃ * ϑ₄' + ϑ₈ * ϑ₉') := by
    rw [HirotaBilinear.coordSliceDeriv_cons, HirotaBilinear.coordSliceDeriv_singleton,
      show (fun r ↦ lineDeriv ℝ ξ r (EuclideanSpace.single idxZ 1)) =
        HirotaBilinear.coordSliceDeriv [idxZ] ξ from rfl, funext hξz,
      show (fun r : Spacetime ↦
          2 * (ϑ₃ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            ϑ₈ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r))) =
        fun r : Spacetime ↦
          2 * ϑ₃ * (ϑ₄ (coordT r) + ϑ₁ * coordX r + ϑ₂ * coordY r + ϑ₃ * coordZ r) +
            2 * ϑ₈ * (ϑ₉ (coordT r) + ϑ₆ * coordX r + ϑ₇ * coordY r + ϑ₈ * coordZ r) by
        ext r; ring,
      lineDeriv_idxT_linear_spacetime (2 * ϑ₃) (2 * ϑ₈) ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ h4 h9]
    ring
  dsimp only
  change expandedBilinearBkpResidual a b ξ p = _
  rw [expandedBilinearBkpResidual_def, hξx p, hξy p, hξz p, hξt, hξxx_fn, hξxy_fn, hξzz,
    hξxxx_fn, hξxxy, hξxxxy, hξxt, hξyt, hξzt]
  dsimp only [ξ]
  rw [quadraticAnsatzXi_def]
  ring

/-- Cole–Hopf reduction for `quadraticAnsatzXi`: if `ϑ₄, ϑ₅, ϑ₉` are `C^1` and the quadratic
ansatz solves Eq. (3) on `Set.univ`, then `u = (6 / ρ) (ln ξ)_x` solves Eq. (1) at every
positivity point `p`, with no differentiability assumptions on `a` or `b`. -/
theorem coleHopfTransform_quadraticAnsatz_solves_bkp (ρ : ℝ) (hρ : ρ ≠ 0) (a b : ℝ → ℝ)
    (ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ : ℝ) {ϑ₄ ϑ₅ ϑ₉ : ℝ → ℝ}
    (h4 : ContDiff ℝ 1 ϑ₄) (h5 : ContDiff ℝ 1 ϑ₅) (h9 : ContDiff ℝ 1 ϑ₉)
    (hsol : IsExpandedBilinearBkpOn a b
      (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉) Set.univ)
    {p : Spacetime}
    (hpos : 0 < quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ p) :
    bkpResidual ρ a b
      (coleHopfTransform ρ (quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉)) p = 0 := by
  let F : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ := fun z ↦
    (z.2.1 + ϑ₁ * z.1.1 + ϑ₂ * z.1.2.1 + ϑ₃ * z.1.2.2) ^ 2 +
      (z.2.2.2 + ϑ₆ * z.1.1 + ϑ₇ * z.1.2.1 + ϑ₈ * z.1.2.2) ^ 2 + z.2.2.1
  let θ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (ϑ₄ t, ϑ₅ t, ϑ₉ t)
  have hF : ContDiff ℝ 5 F := by dsimp only [F]; fun_prop
  have hθ : ContDiff ℝ 1 θ := h4.prodMk (h5.prodMk h9)
  have hξ_eq : quadraticAnsatzXi ϑ₁ ϑ₂ ϑ₃ ϑ₆ ϑ₇ ϑ₈ ϑ₄ ϑ₅ ϑ₉ =
      fun q ↦ F (spatialProj q, θ (coordT q)) := by
    ext q; rfl
  let s : Set Spacetime := {q : Spacetime | 0 < F (spatialProj q, θ (coordT q))}
  have hs : IsOpen s := isOpen_lt continuous_const
    (hF.continuous.comp
      (spatialProj.continuous.prodMk (hθ.continuous.comp contDiff_coordT.continuous)))
  rw [hξ_eq] at hsol hpos ⊢
  exact coleHopfTransform_solves_bkp_of_expanded_spatial_time ρ hρ a b hF hθ hs
    (fun _ hq ↦ hq) (fun q _ ↦ hsol q (Set.mem_univ q)) hpos

end Papers.arxiv_1911_07230
