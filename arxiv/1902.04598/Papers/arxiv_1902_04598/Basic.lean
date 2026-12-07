module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "On the information content
   of the difference from hamiltonian evolution", arXiv:1902.04598 (v1),
   https://arxiv.org/abs/1902.04598. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Basic
import TauCeti.Data.EReal.Operations

/-!
# Dual Pairings, Symplectic Phase Space, Gradients, and Convex Analysis Foundations

This module formalizes the mathematical notations and foundational definitions from Section 3
(lines 451–530) of Marius Buliga, *On the information content of the difference from hamiltonian
evolution* (`arXiv:1902.04598v1`), together with the Fréchet normal cone and positive Bouligand
tangent cone foundations used for unilateral contact in Section 2:

1. **Dual pairings and phase-space self-duality**: bilinear pairings
   `B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ` between real topological vector spaces `X` and `Y`, continuity and
   dual-representation predicates (`ContinuousPairing`, `RepresentsDualLeft`,
   `RepresentsDualRight`), and the symmetric self-duality pairing `phasePairing B` on
   `X × Y` defined by `⟪(q₁, p₁), (q₂, p₂)⟫ = B q₁ p₂ + B q₂ p₁`.
2. **Symplectic form and linear conjugation**: the linear conjugation `phaseConj (q, p) = (q, -p)`
   and symplectic form `symplecticForm B (q₁, p₁) (q₂, p₂) = B q₁ p₂ - B q₂ p₁`, together with
   `ω(z₁, z₂) = ⟪phaseConj z₁, z₂⟫` and the `J(q, p) = (-p, q)` identity.
3. **Gradients and symplectic gradients**: directional-derivative definitions `IsGradientAt`
   (`DH(z)`) and `IsSymplecticGradientAt` (`XH(z)`), their partial-derivative component forms
   `(∂_p H, ∂_q H)` and `(∂_p H, -∂_q H)`, and the identity `XH(z) = phaseConj (DH(z))`.
4. **Extended-real convex analysis**: effective domain, `IsGammaZero` (`Γ₀(X)`), indicator
   functions `indicatorEReal` (`χ_A`), `n`-monotonicity and cyclic monotonicity on dual pairs,
   and the Fenchel inequality and reciprocity equivalence (`fenchelGap`).
5. **Fréchet normal and positive tangent cones**: the evaluation pairing `evalPairing`,
   `frechetNormalCone`, contingent polarity against `posTangentConeAt`, and convex-set
   characterizations.

## Main declarations

* `Papers.arxiv_1902_04598.ContinuousPairing`,
  `Papers.arxiv_1902_04598.RepresentsDualLeft`,
  `Papers.arxiv_1902_04598.RepresentsDualRight`,
  `Papers.arxiv_1902_04598.SeparatesPointsLeft`,
  `Papers.arxiv_1902_04598.SeparatesPointsRight`.
* `Papers.arxiv_1902_04598.phasePairing`, `Papers.arxiv_1902_04598.phaseConj`,
  `Papers.arxiv_1902_04598.symplecticForm`,
  `Papers.arxiv_1902_04598.symplecticForm_eq_phasePairing_phaseConj`.
* `Papers.arxiv_1902_04598.IsGradientAt`, `Papers.arxiv_1902_04598.IsSymplecticGradientAt`,
  `Papers.arxiv_1902_04598.isSymplecticGradientAt_iff_isGradientAt_phaseConj`,
  `Papers.arxiv_1902_04598.isGradientAt_of_hasFDerivAt`,
  `Papers.arxiv_1902_04598.isSymplecticGradientAt_of_hasFDerivAt`.
* `Papers.arxiv_1902_04598.effectiveDomain`, `Papers.arxiv_1902_04598.IsGammaZero`,
  `Papers.arxiv_1902_04598.indicatorEReal`, `Papers.arxiv_1902_04598.IsNMonotonePairing`,
  `Papers.arxiv_1902_04598.IsCyclicallyMonotonePairing`,
  `Papers.arxiv_1902_04598.isCyclicallyMonotonePairing_subdifferential_graph`,
  `Papers.arxiv_1902_04598.fenchelGap`, `Papers.arxiv_1902_04598.fenchelGap_nonneg`,
  `Papers.arxiv_1902_04598.fenchelGap_eq_zero_iff`.
* `Papers.arxiv_1902_04598.evalPairing`, `Papers.arxiv_1902_04598.frechetNormalCone`,
  `Papers.arxiv_1902_04598.apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt`,
  `Papers.arxiv_1902_04598.mem_frechetNormalCone_iff_of_convex`,
  `Papers.arxiv_1902_04598.posTangentConeAt_eq_closure_cone_of_convex`.

## Source correspondence

Read against `main.tex`, Section 3 (lines 451–530).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_1902_04598

/-! ### Dual Pairings and Phase-Space Self-Duality -/

section DualPairing

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Separate continuity of a real bilinear pairing `B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ` on topological vector
spaces `X` and `Y`. -/
structure ContinuousPairing [TopologicalSpace X] [TopologicalSpace Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop where
  /-- For each `q : X`, the linear functional `p ↦ B q p` is continuous. -/
  continuous_right : ∀ q : X, Continuous (B q)
  /-- For each `p : Y`, the linear functional `q ↦ B q p` is continuous. -/
  continuous_left : ∀ p : Y, Continuous (B.flip p)

/-- Every continuous linear functional on `X` is represented via `B · p` for some `p : Y`. -/
@[expose]
def RepresentsDualLeft [TopologicalSpace X] (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ L : X →L[ℝ] ℝ, ∃ p : Y, ∀ q : X, L q = B q p

/-- Every continuous linear functional on `Y` is represented via `B q ·` for some `q : X`. -/
@[expose]
def RepresentsDualRight [TopologicalSpace Y] (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ G : Y →L[ℝ] ℝ, ∃ q : X, ∀ p : Y, G p = B q p

/-- `B` separates nonzero points of `X`: if `q ≠ 0`, there exists `p : Y` with `B q p ≠ 0`. -/
@[expose]
def SeparatesPointsLeft (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ q : X, q ≠ 0 → ∃ p : Y, B q p ≠ 0

/-- `B` separates nonzero points of `Y`: if `p ≠ 0`, there exists `q : X` with `B q p ≠ 0`. -/
@[expose]
def SeparatesPointsRight (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : Prop :=
  ∀ p : Y, p ≠ 0 → ∃ q : X, B q p ≠ 0

/-- The canonical self-duality pairing `⟪(q₁, p₁), (q₂, p₂)⟫ = B q₁ p₂ + B q₂ p₁` on the phase
space `X × Y` (`main.tex`, line 461). -/
def phasePairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : (X × Y) →ₗ[ℝ] (X × Y) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun z₁ z₂ ↦ B z₁.1 z₂.2 + B z₂.1 z₁.2)
    (fun z₁ z₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c z₁ w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun z w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c z w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `phasePairing`. -/
theorem phasePairing_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) :
    phasePairing B = LinearMap.mk₂ ℝ
      (fun z₁ z₂ ↦ B z₁.1 z₂.2 + B z₂.1 z₁.2)
      (fun z₁ z₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
      (fun c z₁ w ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun z w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
      (fun c z w ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring) := by
  rfl

/-- Evaluation formula for `phasePairing`. -/
@[simp, grind =]
theorem phasePairing_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    phasePairing B z₁ z₂ = B z₁.1 z₂.2 + B z₂.1 z₁.2 := by
  rfl

/-- `phasePairing B` is symmetric. -/
theorem phasePairing_symm (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    phasePairing B z₁ z₂ = phasePairing B z₂ z₁ := by
  simp only [phasePairing_apply]; ring

/-- The transpose of `phasePairing B` equals itself. -/
theorem phasePairing_flip (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) :
    (phasePairing B).flip = phasePairing B :=
  LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ phasePairing_symm B z₂ z₁

/-- Separate continuity of `phasePairing B` on `X × Y` when `B` is separately continuous. -/
theorem continuousPairing_phasePairing [TopologicalSpace X] [TopologicalSpace Y]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} (hB : ContinuousPairing B) :
    ContinuousPairing (phasePairing B) where
  continuous_right z₁ :=
    ((hB.continuous_right z₁.1).comp continuous_snd).add
      ((hB.continuous_left z₁.2).comp continuous_fst)
  continuous_left z₂ :=
    ((hB.continuous_left z₂.2).comp continuous_fst).add
      ((hB.continuous_right z₂.1).comp continuous_snd)

/-- If `B` represents continuous linear functionals on both `X` and `Y`, then `phasePairing B`
represents every continuous linear functional on `X × Y`. -/
theorem representsDualLeft_phasePairing [TopologicalSpace X] [TopologicalSpace Y]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} (hL : RepresentsDualLeft B) (hR : RepresentsDualRight B) :
    RepresentsDualLeft (phasePairing B) := by
  intro L
  obtain ⟨p, hp⟩ := hL (L.comp (ContinuousLinearMap.inl ℝ X Y))
  obtain ⟨q, hq⟩ := hR (L.comp (ContinuousLinearMap.inr ℝ X Y))
  refine ⟨(q, p), fun ⟨x, y⟩ ↦ ?_⟩
  have hxy : ((x, y) : X × Y) = (x, 0) + (0, y) :=
    Prod.ext (add_zero x).symm (zero_add y).symm
  rw [hxy, map_add]
  have h1 : L (x, 0) = B x p := by simpa using hp x
  have h2 : L (0, y) = B q y := by simpa using hq y
  rw [h1, h2, ← hxy, phasePairing_apply]

/-! ### Symplectic Form and Linear Conjugation -/

/-- Linear conjugation `(q, p) ↦ (q, -p)` on `X × Y` (`main.tex`, line 483). -/
def phaseConj : (X × Y) →ₗ[ℝ] (X × Y) where
  toFun z := (z.1, -z.2)
  map_add' z₁ z₂ := by
    ext
    · simp
    · simp only [Prod.snd_add]; abel
  map_smul' c z := by
    ext
    · simp
    · simp [smul_neg]

/-- Evaluation of `phaseConj`. -/
@[simp, grind =]
theorem phaseConj_apply (z : X × Y) : phaseConj z = (z.1, -z.2) := by
  rfl

/-- `phaseConj` is an involution. -/
theorem phaseConj_phaseConj (z : X × Y) : phaseConj (phaseConj z) = z := by
  ext <;> simp

/-- The canonical symplectic bilinear form `ω((q₁, p₁), (q₂, p₂)) = B q₁ p₂ - B q₂ p₁` on
`X × Y` (`main.tex`, line 468). -/
def symplecticForm (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) : (X × Y) →ₗ[ℝ] (X × Y) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun z₁ z₂ ↦ B z₁.1 z₂.2 - B z₂.1 z₁.2)
    (fun z₁ z₂ w ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c z₁ w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun z w₁ w₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c z w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

/-- Evaluation formula for `symplecticForm`. -/
@[simp, grind =]
theorem symplecticForm_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    symplecticForm B z₁ z₂ = B z₁.1 z₂.2 - B z₂.1 z₁.2 := by
  rfl

/-- `symplecticForm B` is skew-symmetric. -/
theorem symplecticForm_skew (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    symplecticForm B z₁ z₂ = -symplecticForm B z₂ z₁ := by
  simp only [symplecticForm_apply]; ring

/-- `symplecticForm B z z = 0` for every `z`. -/
theorem symplecticForm_self (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z : X × Y) :
    symplecticForm B z z = 0 := by
  simp only [symplecticForm_apply, sub_self]

/-- Identity `ω(z₁, z₂) = ⟪phaseConj z₁, z₂⟫` relating the symplectic form and self-duality
pairing (`main.tex`, lines 468–485). -/
theorem symplecticForm_eq_phasePairing_phaseConj (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    symplecticForm B z₁ z₂ = phasePairing B (phaseConj z₁) z₂ := by
  simp only [symplecticForm_apply, phasePairing_apply, phaseConj_apply, map_neg]
  ring

/-- With `J(q, p) = (-p, q) ∈ Y × X`, the symplectic form satisfies
`ω((q₁, p₁), (q₂, p₂)) = ⟪(-p₁, q₁), (p₂, q₂)⟫_{Y × X}` (`main.tex`, lines 464–468). -/
theorem symplecticForm_eq_phasePairing_rot (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (z₁ z₂ : X × Y) :
    symplecticForm B z₁ z₂ = phasePairing B.flip (-z₁.2, z₁.1) (z₂.2, z₂.1) := by
  simp only [symplecticForm_apply, phasePairing_apply, LinearMap.flip_apply, map_neg,
    LinearMap.neg_apply]
  ring

end DualPairing

/-! ### Gradients and Symplectic Gradients -/

section Gradients

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `g = (g_p, g_q) ∈ X × Y` is a gradient `DH(z)` of `H : X × Y → ℝ` at `z` with respect to
`phasePairing B` when `d/dε|_{ε=0} H(z + ε z') = ⟪g, z'⟫` for all `z' ∈ X × Y` (`main.tex`,
line 471). -/
def IsGradientAt (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ) (z g : X × Y) : Prop :=
  ∀ z' : X × Y, HasDerivAt (fun ε : ℝ ↦ H (z + ε • z')) (phasePairing B g z') 0

/-- Definitional unfolding of `IsGradientAt`. -/
theorem isGradientAt_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ) (z g : X × Y) :
    IsGradientAt B H z g ↔
      ∀ z' : X × Y, HasDerivAt (fun ε : ℝ ↦ H (z + ε • z')) (phasePairing B g z') 0 := by
  exact Iff.rfl

/-- `xh ∈ X × Y` is a symplectic gradient `XH(z)` of `H : X × Y → ℝ` at `z` with respect to
`symplecticForm B` when `d/dε|_{ε=0} H(z + ε z') = ω(xh, z')` for all `z' ∈ X × Y` (`main.tex`,
line 474). -/
def IsSymplecticGradientAt (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ) (z xh : X × Y) : Prop :=
  ∀ z' : X × Y, HasDerivAt (fun ε : ℝ ↦ H (z + ε • z')) (symplecticForm B xh z') 0

/-- Definitional unfolding of `IsSymplecticGradientAt`. -/
theorem isSymplecticGradientAt_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ) (z xh : X × Y) :
    IsSymplecticGradientAt B H z xh ↔
      ∀ z' : X × Y, HasDerivAt (fun ε : ℝ ↦ H (z + ε • z')) (symplecticForm B xh z') 0 := by
  exact Iff.rfl

/-- Relation `XH(z) = phaseConj (DH(z))`: `xh` is a symplectic gradient of `H` at `z` if and
only if `phaseConj xh` is a gradient of `H` at `z` (`main.tex`, line 485). -/
theorem isSymplecticGradientAt_iff_isGradientAt_phaseConj (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (H : X × Y → ℝ) (z xh : X × Y) :
    IsSymplecticGradientAt B H z xh ↔ IsGradientAt B H z (phaseConj xh) := by
  refine forall_congr' fun z' ↦ ?_
  rw [symplecticForm_eq_phasePairing_phaseConj]

/-- Equivalent form `DH(z) = phaseConj (XH(z))`. -/
theorem isGradientAt_iff_isSymplecticGradientAt_phaseConj (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (H : X × Y → ℝ) (z g : X × Y) :
    IsGradientAt B H z g ↔ IsSymplecticGradientAt B H z (phaseConj g) := by
  rw [isSymplecticGradientAt_iff_isGradientAt_phaseConj, phaseConj_phaseConj]

/-- Component characterization of `IsGradientAt`: if `H` is Fréchet differentiable at `(q, p)`
with partial derivatives represented by `∂_p H ∈ X` (`B ∂_p H p' = D_p H(q,p)(p')`) and
`∂_q H ∈ Y` (`B q' ∂_q H = D_q H(q,p)(q')`), then `DH(q, p) = (∂_p H, ∂_q H)` (`main.tex`,
line 477). -/
theorem isGradientAt_of_hasFDerivAt (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {H : X × Y → ℝ}
    {f' : (X × Y) →L[ℝ] ℝ} {z : X × Y} (hH : HasFDerivAt H f' z)
    {dpH : X} {dqH : Y}
    (hdp : ∀ p' : Y, f' (0, p') = B dpH p')
    (hdq : ∀ q' : X, f' (q', 0) = B q' dqH) :
    IsGradientAt B H z (dpH, dqH) := by
  intro z'
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε • z') ((1 : ℝ) • z') 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const z'
  rw [one_smul] at h1
  have hline : HasDerivAt (fun ε : ℝ ↦ z + ε • z') z' 0 := h1.const_add z
  have hH0 : HasFDerivAt H f' (z + (0 : ℝ) • z') := by simpa using hH
  have hcomp : HasDerivAt (fun ε : ℝ ↦ H (z + ε • z')) (f' z') 0 :=
    hH0.comp_hasDerivAt (0 : ℝ) hline
  have hz' : z' = (z'.1, 0) + (0, z'.2) := Prod.ext (add_zero z'.1).symm (zero_add z'.2).symm
  have hval : f' z' = phasePairing B (dpH, dqH) z' := by
    conv_lhs => rw [hz']
    rw [map_add, hdq z'.1, hdp z'.2, phasePairing_apply, add_comm]
  rwa [hval] at hcomp

/-- Component characterization of `IsSymplecticGradientAt`: under the same hypotheses,
`XH(q, p) = (∂_p H, -∂_q H)` (`main.tex`, line 480). -/
theorem isSymplecticGradientAt_of_hasFDerivAt (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {H : X × Y → ℝ}
    {f' : (X × Y) →L[ℝ] ℝ} {z : X × Y} (hH : HasFDerivAt H f' z)
    {dpH : X} {dqH : Y}
    (hdp : ∀ p' : Y, f' (0, p') = B dpH p')
    (hdq : ∀ q' : X, f' (q', 0) = B q' dqH) :
    IsSymplecticGradientAt B H z (dpH, -dqH) := by
  rw [isSymplecticGradientAt_iff_isGradientAt_phaseConj, phaseConj_apply, neg_neg]
  exact isGradientAt_of_hasFDerivAt B hH hdp hdq

/-- Uniqueness of the symplectic gradient when `B` separates points on both sides. -/
theorem isSymplecticGradientAt_unique {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsepL : SeparatesPointsLeft B) (hsepR : SeparatesPointsRight B)
    {H : X × Y → ℝ} {z xh₁ xh₂ : X × Y}
    (h₁ : IsSymplecticGradientAt B H z xh₁) (h₂ : IsSymplecticGradientAt B H z xh₂) :
    xh₁ = xh₂ := by
  have hsymp : ∀ z' : X × Y, symplecticForm B xh₁ z' = symplecticForm B xh₂ z' :=
    fun z' ↦ (h₁ z').unique (h₂ z')
  apply Prod.ext
  · by_contra hne
    obtain ⟨p', hp'⟩ := hsepL (xh₁.1 - xh₂.1) (sub_ne_zero.mpr hne)
    have h0 := hsymp (0, p')
    simp only [symplecticForm_apply, map_zero, LinearMap.zero_apply, sub_zero] at h0
    rw [map_sub, LinearMap.sub_apply, h0, sub_self] at hp'
    exact hp' rfl
  · by_contra hne
    obtain ⟨q', hq'⟩ := hsepR (xh₁.2 - xh₂.2) (sub_ne_zero.mpr hne)
    have h0 := hsymp (q', 0)
    simp only [symplecticForm_apply, map_zero, zero_sub, neg_inj] at h0
    rw [map_sub, h0, sub_self] at hq'
    exact hq' rfl

/-- Extracting the partial derivatives `∂_p H` and `-∂_q H` from `IsSymplecticGradientAt`
and `HasFDerivAt` when `B` separates points on both sides. -/
theorem eq_of_isSymplecticGradientAt_of_hasFDerivAt {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsepL : SeparatesPointsLeft B) (hsepR : SeparatesPointsRight B)
    {H : X × Y → ℝ} {f' : (X × Y) →L[ℝ] ℝ} {z xh : X × Y}
    (hxh : IsSymplecticGradientAt B H z xh) (hH : HasFDerivAt H f' z)
    {dpH : X} {dqH : Y}
    (hdp : ∀ p' : Y, f' (0, p') = B dpH p')
    (hdq : ∀ q' : X, f' (q', 0) = B q' dqH) :
    xh = (dpH, -dqH) :=
  isSymplecticGradientAt_unique hsepL hsepR hxh
    (isSymplecticGradientAt_of_hasFDerivAt B hH hdp hdq)

end Gradients

/-! ### Extended-Real Convex Analysis Foundations -/

section ConvexNotations

variable {α : Type*}

/-- Effective domain `{x | φ x ≠ ⊥ ∧ φ x ≠ ⊤}` of an extended-real function (`main.tex`,
line 492). -/
def effectiveDomain (φ : α → EReal) : Set α :=
  {x | φ x ≠ ⊥ ∧ φ x ≠ ⊤}

/-- Membership in `effectiveDomain`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {φ : α → EReal} {x : α} :
    x ∈ effectiveDomain φ ↔ φ x ≠ ⊥ ∧ φ x ≠ ⊤ :=
  Iff.rfl

/-- Extended-real indicator function `χ_A` taking value `0` on `A` and `⊤` off `A`
(`main.tex`, line 496). -/
def indicatorEReal (A : Set α) (x : α) : EReal := by
  classical exact if x ∈ A then 0 else ⊤

/-- Indicator value on `A`. -/
@[simp]
theorem indicatorEReal_of_mem {A : Set α} {x : α} (hx : x ∈ A) :
    indicatorEReal A x = 0 := by
  classical simp [indicatorEReal, hx]

/-- Indicator value off `A`. -/
@[simp]
theorem indicatorEReal_of_notMem {A : Set α} {x : α} (hx : x ∉ A) :
    indicatorEReal A x = ⊤ := by
  classical simp [indicatorEReal, hx]

/-- `indicatorEReal A x` is never `⊥`. -/
@[simp]
theorem indicatorEReal_ne_bot (A : Set α) (x : α) : indicatorEReal A x ≠ ⊥ := by
  classical
  unfold indicatorEReal
  split_ifs <;> simp

/-- `indicatorEReal A x ≤ 0 ↔ x ∈ A`. -/
@[simp]
theorem indicatorEReal_le_zero_iff {A : Set α} {x : α} :
    indicatorEReal A x ≤ 0 ↔ x ∈ A := by
  classical
  by_cases hx : x ∈ A <;> simp [indicatorEReal, hx]

/-- `indicatorEReal A x = 0 ↔ x ∈ A`. -/
@[simp]
theorem indicatorEReal_eq_zero_iff {A : Set α} {x : α} :
    indicatorEReal A x = 0 ↔ x ∈ A := by
  classical
  by_cases hx : x ∈ A <;> simp [indicatorEReal, hx]

/-- `indicatorEReal A` is always nonnegative. -/
theorem zero_le_indicatorEReal (A : Set α) (x : α) : (0 : EReal) ≤ indicatorEReal A x := by
  classical
  by_cases hx : x ∈ A <;> simp [indicatorEReal, hx]

/-- If `A` is convex, `indicatorEReal A` has a convex real epigraph. -/
theorem convex_epigraph_indicatorEReal [AddCommMonoid α] [Module ℝ α] {A : Set α}
    (hA : Convex ℝ A) :
    Convex ℝ {p : α × ℝ | indicatorEReal A p.1 ≤ p.2} := by
  classical
  have : DecidablePred (· ∈ A) := Classical.decPred _
  have heq : {p : α × ℝ | indicatorEReal A p.1 ≤ p.2} =
      {p : α × ℝ | (if p.1 ∈ A then (((fun _ : α ↦ (0 : ℝ)) p.1 : ℝ) : EReal) else ⊤) ≤ p.2} := by
    ext p
    by_cases hp : p.1 ∈ A <;> simp [indicatorEReal, hp]
  rw [heq]
  exact (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := A) (u := fun _ ↦ (0 : ℝ))).mp
    (convexOn_const 0 hA)

/-- If `A` is closed, `indicatorEReal A` is lower semicontinuous. -/
theorem lowerSemicontinuous_indicatorEReal [TopologicalSpace α] {A : Set α} (hA : IsClosed A) :
    LowerSemicontinuous (indicatorEReal A) := by
  classical
  intro x y hy
  by_cases hx : x ∈ A
  · simp only [indicatorEReal_of_mem hx] at hy
    filter_upwards with z
    exact lt_of_lt_of_le hy (zero_le_indicatorEReal A z)
  · filter_upwards [hA.isOpen_compl.mem_nhds hx] with z hz
    simp only [indicatorEReal_of_notMem hz]
    induction y with
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) le_top
    | coe r => exact EReal.coe_lt_top r
    | top => simp at hy

/-- The class `Γ₀(X)` of proper, convex, lower semicontinuous extended-real functions on `X`
(`main.tex`, line 495). -/
structure IsGammaZero [AddCommMonoid α] [Module ℝ α] [TopologicalSpace α]
    (φ : α → EReal) : Prop where
  /-- `φ` never takes the value `-∞`. -/
  ne_bot : ∀ x : α, φ x ≠ ⊥
  /-- `φ` has non-empty effective domain. -/
  nonempty_dom : (effectiveDomain φ).Nonempty
  /-- `φ` has convex real epigraph. -/
  convex_epigraph : Convex ℝ {p : α × ℝ | φ p.1 ≤ p.2}
  /-- `φ` is lower semicontinuous. -/
  lowerSemicontinuous : LowerSemicontinuous φ

/-- The conjugate of `χ_{0}` with respect to any bilinear pairing is identically `0`. -/
@[simp]
theorem fenchelConjugate_indicatorEReal_singleton_zero
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (y : F) :
    TauCeti.fenchelConjugate B (indicatorEReal ({0} : Set E)) y = 0 := by
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le B fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · have hx' : x ∉ ({0} : Set E) := hx
      simp [indicatorEReal_of_notMem hx']
  · have h0 := TauCeti.sub_le_fenchelConjugate B (indicatorEReal ({0} : Set E)) 0 y
    simpa using h0

end ConvexNotations

/-! ### Cyclic Monotonicity and Fenchel Reciprocity -/

section MonotonicityAndFenchel

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- A nonempty subset `A ⊆ X × Y` is `n`-monotone (`n ≥ 1`) with respect to `B` when for every
`(x₀, y₀), ..., (xₙ, yₙ) ∈ A`,
`B (xₙ - x₀) yₙ + ∑_{k=1}^n B (x_{k-1} - x_k) y_{k-1} ≥ 0` (`main.tex`, line 503–505). -/
def IsNMonotonePairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ) (A : Set (X × Y)) : Prop :=
  A.Nonempty ∧ (1 ≤ n → ∀ (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y),
    (∀ k : Fin (n + 1), (x k, y k) ∈ A) →
    0 ≤ B (x (Fin.last n) - x 0) (y (Fin.last n)) +
      ∑ k : Fin n, B (x k.castSucc - x k.succ) (y k.castSucc))

/-- Definitional unfolding of `IsNMonotonePairing`. -/
theorem isNMonotonePairing_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ) (A : Set (X × Y)) :
    IsNMonotonePairing B n A ↔
      A.Nonempty ∧ (1 ≤ n → ∀ (x : Fin (n + 1) → X) (y : Fin (n + 1) → Y),
        (∀ k : Fin (n + 1), (x k, y k) ∈ A) →
        0 ≤ B (x (Fin.last n) - x 0) (y (Fin.last n)) +
          ∑ k : Fin n, B (x k.castSucc - x k.succ) (y k.castSucc)) := by
  exact Iff.rfl

/-- Maximal `n`-monotonicity with respect to set inclusion (`main.tex`, line 507). -/
def IsMaximallyNMonotonePairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ) (A : Set (X × Y)) : Prop :=
  IsNMonotonePairing B n A ∧ ∀ A' : Set (X × Y), IsNMonotonePairing B n A' → A ⊆ A' → A' = A

/-- Definitional unfolding of `IsMaximallyNMonotonePairing`. -/
theorem isMaximallyNMonotonePairing_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (n : ℕ) (A : Set (X × Y)) :
    IsMaximallyNMonotonePairing B n A ↔
      IsNMonotonePairing B n A ∧
        ∀ A' : Set (X × Y), IsNMonotonePairing B n A' → A ⊆ A' → A' = A := by
  exact Iff.rfl

/-- Cyclic monotonicity on `X × Y` (`main.tex`, line 509): `n`-monotone for every `n ≥ 1`. -/
def IsCyclicallyMonotonePairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : Set (X × Y)) : Prop :=
  ∀ n : ℕ, IsNMonotonePairing B n A

/-- Definitional unfolding of `IsCyclicallyMonotonePairing`. -/
theorem isCyclicallyMonotonePairing_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : Set (X × Y)) :
    IsCyclicallyMonotonePairing B A ↔ ∀ n : ℕ, IsNMonotonePairing B n A := by
  exact Iff.rfl

/-- Maximal cyclic monotonicity with respect to set inclusion (`main.tex`, line 510). -/
def IsMaximallyCyclicallyMonotonePairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (A : Set (X × Y)) : Prop :=
  IsCyclicallyMonotonePairing B A ∧
    ∀ A' : Set (X × Y), IsCyclicallyMonotonePairing B A' → A ⊆ A' → A' = A

/-- Definitional unfolding of `IsMaximallyCyclicallyMonotonePairing`. -/
theorem isMaximallyCyclicallyMonotonePairing_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (A : Set (X × Y)) :
    IsMaximallyCyclicallyMonotonePairing B A ↔
      IsCyclicallyMonotonePairing B A ∧
        ∀ A' : Set (X × Y), IsCyclicallyMonotonePairing B A' → A ⊆ A' → A' = A := by
  exact Iff.rfl

private lemma sum_fin_sub_succ (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i : Fin (n + 1) ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at h1 ⊢
    rw [h1]
    simp only [Fin.succ_last]
    ring

/-- The subdifferential graph `{(x, y) | y ∈ ∂φ(x)}` of any function `φ : X → EReal` with
nonempty subdifferential graph is cyclically monotone with respect to `B` (Rockafellar's theorem,
`main.tex`, line 509). -/
theorem isCyclicallyMonotonePairing_subdifferential_graph
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (φ : X → EReal)
    (hne : {p : X × Y | p.2 ∈ TauCeti.subdifferential B φ p.1}.Nonempty) :
    IsCyclicallyMonotonePairing B {p : X × Y | p.2 ∈ TauCeti.subdifferential B φ p.1} := by
  intro n
  refine ⟨hne, fun _ x y hxy ↦ ?_⟩
  have hbot : ∀ z : X, φ z ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential B (hxy 0)
  have htop : ∀ k : Fin (n + 1), φ (x k) ≠ ⊤ := fun k ↦
    TauCeti.ne_top_of_mem_subdifferential B (hxy k)
  have hlast : (φ (x (Fin.last n))).toReal + B (x 0 - x (Fin.last n)) (y (Fin.last n)) ≤
      (φ (x 0)).toReal :=
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential B (hxy (Fin.last n)) (htop 0)
  have hstep : ∀ k : Fin n,
      (φ (x k.castSucc)).toReal + B (x k.succ - x k.castSucc) (y k.castSucc) ≤
        (φ (x k.succ)).toReal := fun k ↦
    TauCeti.toReal_add_le_toReal_of_mem_subdifferential B (hxy k.castSucc) (htop k.succ)
  have hsum : ∑ k : Fin n,
      ((φ (x k.castSucc)).toReal + B (x k.succ - x k.castSucc) (y k.castSucc)) ≤
      ∑ k : Fin n, (φ (x k.succ)).toReal :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  rw [Finset.sum_add_distrib] at hsum
  have htel : ∑ k : Fin n, ((φ (x k.succ)).toReal - (φ (x k.castSucc)).toReal) =
      (φ (x (Fin.last n))).toReal - (φ (x 0)).toReal :=
    sum_fin_sub_succ n (fun i : Fin (n + 1) ↦ (φ (x i)).toReal)
  have htel' : ∑ k : Fin n, (φ (x k.succ)).toReal - ∑ k : Fin n, (φ (x k.castSucc)).toReal =
      (φ (x (Fin.last n))).toReal - (φ (x 0)).toReal := by
    rw [← Finset.sum_sub_distrib, htel]
  have hneg_last : B (x 0 - x (Fin.last n)) (y (Fin.last n)) =
      -B (x (Fin.last n) - x 0) (y (Fin.last n)) := by
    rw [← neg_sub (x (Fin.last n)) (x 0), map_neg, LinearMap.neg_apply]
  have hneg_step : ∀ k : Fin n, B (x k.succ - x k.castSucc) (y k.castSucc) =
      -B (x k.castSucc - x k.succ) (y k.castSucc) := fun k ↦ by
    rw [← neg_sub (x k.castSucc) (x k.succ), map_neg, LinearMap.neg_apply]
  simp_rw [hneg_step, Finset.sum_neg_distrib] at hsum
  rw [hneg_last] at hlast
  linarith

/-- The Fenchel duality gap `c(x, y) = φ(x) + φ*(y) - B x y` (`main.tex`, line 522). -/
def fenchelGap (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (φ : X → EReal) (x : X) (y : Y) : EReal :=
  φ x + TauCeti.fenchelConjugate B φ y - (B x y : EReal)

/-- Definitional unfolding of `fenchelGap`. -/
theorem fenchelGap_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (φ : X → EReal) (x : X) (y : Y) :
    fenchelGap B φ x y = φ x + TauCeti.fenchelConjugate B φ y - (B x y : EReal) := by
  rfl

/-- Part (a) of the Fenchel inequality: `0 ≤ c(x, y)` whenever `φ` is never `⊥` and has nonempty
effective domain (`main.tex`, line 526). -/
theorem fenchelGap_nonneg (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {φ : X → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty) (x : X) (y : Y) :
    0 ≤ fenchelGap B φ x y := by
  obtain ⟨x₀, _, hx₀⟩ := hdom
  have hy : TauCeti.fenchelConjugate B φ y ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot B hx₀ y
  have hle : (B x y : EReal) ≤ φ x + TauCeti.fenchelConjugate B φ y :=
    TauCeti.le_add_fenchelConjugate B (hbot x) hy
  rw [fenchelGap]
  generalize ha : φ x + TauCeti.fenchelConjugate B φ y = a at hle ⊢
  induction a with
  | bot => exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_nonneg]
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  | top =>
    rw [EReal.top_sub_coe]
    exact le_top

/-- First equivalence of Fenchel inequality part (b): `c(x, y) = 0 ↔ y ∈ ∂φ(x)` whenever `φ`
has nonempty effective domain (`main.tex`, line 527). -/
theorem fenchelGap_eq_zero_iff_mem_subdifferential (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {φ : X → EReal}
    (hdom : (effectiveDomain φ).Nonempty) (x : X) (y : Y) :
    fenchelGap B φ x y = 0 ↔ y ∈ TauCeti.subdifferential B φ x := by
  obtain ⟨x₀, _, hx₀⟩ := hdom
  have hy : TauCeti.fenchelConjugate B φ y ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot B hx₀ y
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelGap]
  constructor
  · intro h
    have := EReal.sub_coe_eq_iff_eq_add_coe.mp h
    simpa using this
  · intro h
    rw [h, ← EReal.coe_sub, sub_self, EReal.coe_zero]

/-- Full Fenchel reciprocity equivalence (`main.tex`, line 527): for `φ ∈ Γ₀(X)` and a pairing `B`
representing every continuous linear functional on `X`,
`c(x, y) = 0 ↔ y ∈ ∂φ(x) ↔ x ∈ ∂φ*(y)`. -/
theorem fenchelGap_eq_zero_iff [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} (hB : RepresentsDualLeft B)
    {φ : X → EReal} (hφ : IsGammaZero φ) (x : X) (y : Y) :
    (fenchelGap B φ x y = 0 ↔ y ∈ TauCeti.subdifferential B φ x) ∧
      (y ∈ TauCeti.subdifferential B φ x ↔
        x ∈ TauCeti.subdifferential B.flip (TauCeti.fenchelConjugate B φ) y) := by
  refine ⟨fenchelGap_eq_zero_iff_mem_subdifferential B hφ.nonempty_dom x y, ?_⟩
  have hbiconj : TauCeti.fenchelConjugate B.flip (TauCeti.fenchelConjugate B φ) x = φ x := by
    have heq := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B)
      (fun L ↦ let ⟨p, hp⟩ := hB L; ⟨p, fun q ↦ (hp q).symm⟩) hφ.convex_epigraph
      hφ.lowerSemicontinuous hφ.ne_bot
    exact congrFun heq x
  exact (TauCeti.mem_subdifferential_fenchelConjugate_iff B hbiconj).symm

end MonotonicityAndFenchel

/-! ### Fréchet Normal Cones and Positive Bouligand Tangent Cones -/

section VariationalCones

/-- The canonical bilinear evaluation pairing between a real seminormed space `E` and its
continuous linear dual `E →L[ℝ] ℝ`, sending `x : E` and `ξ : E →L[ℝ] ℝ` to `ξ x`. -/
def evalPairing (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    E →ₗ[ℝ] (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun x := ⟨⟨fun ξ ↦ ξ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  map_add' x y := by ext ξ; exact ξ.map_add x y
  map_smul' c x := by ext ξ; exact ξ.map_smul c x

/-- Evaluating `evalPairing` at `x` and `ξ` yields `ξ x`. -/
@[simp, grind =]
theorem evalPairing_apply (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (ξ : E →L[ℝ] ℝ) : evalPairing E x ξ = ξ x := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fréchet (regular) normal cone to `S : Set E` at `x : E`, empty when `x ∉ S`, and otherwise
consisting of all `ξ : E →L[ℝ] ℝ` with `ξ (y - x) ≤ ε * ‖y - x‖` eventually in `𝓝[S] x` for all
`ε > 0`. -/
def frechetNormalCone (S : Set E) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ ε * ‖y - x‖}

/-- Definitional unfolding of `frechetNormalCone`. -/
theorem frechetNormalCone_def (S : Set E) (x : E) :
    frechetNormalCone S x =
      {ξ | x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ ε * ‖y - x‖} := by
  rfl

/-- Metric `ε`-`δ` characterization of `frechetNormalCone`. -/
theorem mem_frechetNormalCone_iff_exists_pos {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone S x ↔
      x ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ S, ‖y - x‖ < δ → ξ (y - x) ≤ ε * ‖y - x‖ := by
  rw [frechetNormalCone_def, mem_ofPred_eq]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ ?_)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right' ?_
  exact ⟨fun h y hyS hd ↦ h ⟨by simpa [dist_eq_norm] using hd, hyS⟩,
    fun h _ ⟨hd, hyS⟩ ↦ h _ hyS (by simpa [dist_eq_norm] using hd)⟩

/-- The zero functional belongs to `frechetNormalCone S x` if and only if `x ∈ S`. -/
theorem zero_mem_frechetNormalCone_iff {S : Set E} {x : E} :
    (0 : E →L[ℝ] ℝ) ∈ frechetNormalCone S x ↔ x ∈ S := by
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩⟩
  change 0 ≤ ε * ‖y - x‖
  positivity

/-- The Fréchet normal cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_frechetNormalCone {S : Set E} {x : E} {c : ℝ} {ξ : E →L[ℝ] ℝ}
    (hc : 0 ≤ c) (hξ : ξ ∈ frechetNormalCone S x) :
    c • ξ ∈ frechetNormalCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    exact zero_mem_frechetNormalCone_iff.2 hξ.1
  · refine ⟨hξ.1, fun ε hε ↦ ?_⟩
    filter_upwards [hξ.2 (ε / c) (div_pos hε hc_pos)] with y hy
    change c * ξ (y - x) ≤ ε * ‖y - x‖
    have hmul := mul_le_mul_of_nonneg_left hy hc_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ ε hc_pos.ne'] at hmul

/-- Contingent polarity: every `ξ ∈ frechetNormalCone S x` has nonpositive pairing with every
Bouligand contingent vector `v ∈ tangentConeAt ℝ≥0 S x`. -/
theorem apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt {S : Set E} {x v : E}
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ frechetNormalCone S x)
    (hv : v ∈ tangentConeAt ℝ≥0 S x) :
    ξ v ≤ 0 := by
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, _, c, d, hd₀, hds, hcd⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (‖v‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hxd : Tendsto (fun i ↦ x + d i) l (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  have hev : ∀ᶠ i in l, ξ (d i) ≤ ε * ‖d i‖ := by
    filter_upwards [hxd.eventually (hξ.2 ε hε)] with i hi
    simpa using hi
  have hsc : ∀ᶠ i in l, ξ ((c i : ℝ) • d i) ≤ ε * ‖(c i : ℝ) • d i‖ := by
    filter_upwards [hev] with i hi
    have hc : 0 ≤ (c i : ℝ) := (c i).coe_nonneg
    rw [ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc, ← mul_assoc,
      mul_comm ε (c i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hc
  have hcd' : Tendsto (fun i ↦ (c i : ℝ) • d i) l (𝓝 v) := hcd
  have hle : ξ v ≤ ε * ‖v‖ :=
    le_of_tendsto_of_tendsto (ξ.continuous.tendsto v |>.comp hcd')
      (tendsto_const_nhds.mul (continuous_norm.tendsto v |>.comp hcd')) hsc
  have hbound : ε * ‖v‖ ≤ δ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  linarith

/-- For a convex set `S` and `x ∈ S`, `frechetNormalCone S x` coincides with the global convex
normal cone `{ξ | ∀ y ∈ S, ξ (y - x) ≤ 0}`. -/
theorem mem_frechetNormalCone_iff_of_convex {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ}
    (hS : Convex ℝ S) (hx : x ∈ S) :
    ξ ∈ frechetNormalCone S x ↔ ∀ y ∈ S, ξ (y - x) ≤ 0 := by
  rw [mem_frechetNormalCone_iff_exists_pos]
  refine ⟨fun ⟨_, h⟩ y hy ↦ ?_, fun h ↦
    ⟨hx, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ (h y hy).trans (by positivity)⟩⟩⟩
  by_cases hyx : y = x
  · simp [hyx]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := h _ (div_pos hη hpos)
    let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hyt_mem : (1 - t) • x + t • y ∈ S :=
      hS hx hy (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
    have hyt_sub : (1 - t) • x + t • y - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hyt_norm : ‖(1 - t) • x + t • y - x‖ < δ := by
      rw [hyt_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hineq := hball _ hyt_mem hyt_norm
    rw [hyt_sub, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
    have hineq' : t * ξ (y - x) ≤ t * ((η / ‖y - x‖) * ‖y - x‖) := by linarith
    rw [div_mul_cancel₀ η hpos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq'
    linarith

/-- The positive tangent cone `posTangentConeAt S x` is always closed. -/
theorem isClosed_posTangentConeAt (S : Set E) (x : E) : IsClosed (posTangentConeAt S x) := by
  rw [posTangentConeAt, tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- The positive tangent cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_posTangentConeAt {S : Set E} {x v : E}
    (hv : v ∈ posTangentConeAt S x) {c : ℝ} (hc : 0 ≤ c) :
    c • v ∈ posTangentConeAt S x := by
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, _, r, d, hd₀, hds, hrd⟩
  let c' : ℝ≥0 := ⟨c, hc⟩
  refine mem_tangentConeAt_of_seq l (fun n ↦ c' * r n) d hd₀ hds ?_
  have hlim : Tendsto (fun n ↦ c • (r n • d n)) l (𝓝 (c • v)) :=
    (continuous_const_smul c).tendsto v |>.comp hrd
  refine hlim.congr fun n ↦ ?_
  rw [NNReal.smul_def, NNReal.smul_def, NNReal.coe_mul, mul_smul]
  rfl

/-- Every point of `S` has `0` in its positive tangent cone. -/
theorem zero_mem_posTangentConeAt_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    (0 : E) ∈ posTangentConeAt S x :=
  zero_mem_tangentConeAt (subset_closure hx)

/-- Every chord `y - x` between two points of a convex set lies in its positive tangent cone at
`x`. -/
theorem sub_mem_posTangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ posTangentConeAt S x := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ≥0))
    (fun t : ℝ≥0 ↦ t⁻¹) (fun t : ℝ≥0 ↦ (t : ℝ) • (y - x)) ?_ ?_ ?_
  · have ht0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (0 : ℝ)) :=
      (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    simpa only [zero_smul] using ht0.smul (tendsto_const_nhds (x := y - x))
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with t ⟨ht0, ht1⟩
    have ht0' : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
    have ht1' : (t : ℝ) < 1 := NNReal.coe_lt_coe.mpr ht1
    have hmem : (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ S :=
      hS hx hy (by linarith) ht0'.le (by ring)
    have heq : x + (t : ℝ) • (y - x) = (1 - (t : ℝ)) • x + (t : ℝ) • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rwa [heq]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ≥0) < t)
    have hne : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    change y - x = ((t⁻¹ : ℝ≥0) : ℝ) • ((t : ℝ) • (y - x))
    rw [NNReal.coe_inv, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- For a convex set `S` and `x ∈ S`, `posTangentConeAt S x` equals the closure of the radial cone
`{t • (y - x) | t ≥ 0, y ∈ S}`. -/
theorem posTangentConeAt_eq_closure_cone_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) :
    posTangentConeAt S x =
      closure {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, v = t • (y - x)} := by
  refine Subset.antisymm (fun v hv ↦ ?_) (closure_minimal ?_ (isClosed_posTangentConeAt S x))
  · rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, _, c, d, -, hds, hcd⟩
    refine mem_closure_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
    exact ⟨(c n : ℝ), (c n).coe_nonneg, x + d n, hn, by simp [NNReal.smul_def]⟩
  · rintro _ ⟨t, ht, y, hy, rfl⟩
    exact smul_mem_posTangentConeAt (sub_mem_posTangentConeAt_of_convex hS hx hy) ht

end VariationalCones

end Papers.arxiv_1902_04598
