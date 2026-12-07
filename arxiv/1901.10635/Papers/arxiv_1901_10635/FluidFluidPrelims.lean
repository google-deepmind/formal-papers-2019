module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Bean, Giang T. Nguyen, Malgorzata M.
   O'Reilly, Vikram Sunkara, "A discontinuous Galerkin method for approximating the stationary
   distribution of stochastic fluid-fluid processes", arXiv:1901.10635,
   https://arxiv.org/abs/1901.10635. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Stochastic Fluid-Fluid Processes

Formalizes the mathematical setup of Section 2 of Bean, Nguyen, O'Reilly, and Sunkara
(`arXiv:1901.10635`): the phase generator `T`, fluid drift rates `c_i` and `r_i(x)`, the
sign-based decomposition of the first-fluid state space `ℱ = [0, ∞)` into `ℱ_i^+`, `ℱ_i^-`,
`ℱ_i^0` and active phase sets `𝒮_+`, `𝒮_-`, `𝒮_0`, the generator operator matrix `𝔹` (with
one-sided closure boundary sets `∂_L`, `∂_R`, `∂_{L \ R}`, `∂_{R \ L}`) and rate multiplication
operator `ℝ_i^ℓ`, abstract `[Ring Op]` algebraic equation templates mirroring the Schur-complement
operator `𝔻(s)`, Riccati equation (Theorem 2.2), and stationary distribution equations (Theorem
2.3), and the finite block Schur-complement inverse identity.

## Main declarations

* `RateSign`, `IsQMatrix`, `FluidFluidModel`: phase-space Markov generator and drift rates.
* `fluidStateSpace`, `posDomain`, `negDomain`, `zeroDomain`, `posPhases`, `negPhases`,
  `zeroPhases`: state-space partition `ℱ = ℱ_i^+ ∪ ℱ_i^- ∪ ℱ_i^0` and active phase sets.
* `leftBoundary`, `rightBoundary`, `leftMinusRightBoundary`, `rightMinusLeftBoundary`:
  one-sided boundary sets of `closure 𝒢` for `𝒢 ⊆ ℝ`.
* `MeasureDensityState`, `infinitesimalOpB`, `rateInvOpR`: Section 2.1--2.2 operator definitions
  for `𝔹` and `ℝ_i^ℓ`.
* `schurGeneratorOp`, `satisfiesOperatorRiccati`, `stationaryHittingEquations`,
  `stationaryDensityEquations`: abstract `[Ring Op]` algebraic equation templates mirroring the
  operator equations of Lemma 2.1 and Theorems 2.2--2.3.
* `schurComplement_block_mul`: algebraic block Schur-complement inverse identity underlying
  both the continuous generator `𝔻(s)` and its discontinuous Galerkin matrix approximation.

## Source correspondence

* `BNOS-030718.tex` (Section 2, lines 239--540):
  - Eqs. (1)--(3) (lines 256--263): `posDomain`, `negDomain`,
    `zeroDomain`, `posDomain_union_negDomain_union_zeroDomain`.
  - Section 2.1 (Eq. (7), Cases 1--3, lines 307--422): `leftBoundary`,
    `rightBoundary`, `leftMinusRightBoundary`, `rightMinusLeftBoundary`, `MeasureDensityState`,
    `infinitesimalOpB`.
  - Section 2.2 (Lemma 2.1, lines 459--471): `rateInvOpR`, `schurGeneratorOp`.
  - Section 2.2 (Theorem 2.2, `theo:Psi`, lines 475--484): `satisfiesOperatorRiccati`.
  - Section 2.3 (Eqs. (8)--(9), lines 496--505; Theorem 2.3, `theo:density`, `eqn:mass`,
    Eqs. (10)--(13), lines 519--538): `stationaryHittingEquations`, `stationaryDensityEquations`.
-/

public section

namespace Papers.arxiv_1901_10635

/-- Sign classification `{+, -, 0}` for the second-fluid rate `r_i(x)`. -/
@[ext]
structure RateSign : Type where
  /-- Index `0`, `1`, `2` encoding `+`, `-`, `0`. -/
  val : Fin 3
  deriving Repr

namespace RateSign

instance : DecidableEq RateSign
  | ⟨a⟩, ⟨b⟩ =>
    if h : a = b then isTrue (congrArg RateSign.mk h)
    else isFalse fun hab ↦ h (congrArg RateSign.val hab)

/-- Positive second-fluid rate sign `+`. -/
@[expose] def pos : RateSign := ⟨0⟩

/-- Negative second-fluid rate sign `-`. -/
@[expose] def neg : RateSign := ⟨1⟩

/-- Zero second-fluid rate sign `0`. -/
@[expose] def zero : RateSign := ⟨2⟩

/-- Exhaustive three-way case split on `RateSign`. -/
theorem eq_pos_or_neg_or_zero (r : RateSign) : r = pos ∨ r = neg ∨ r = zero := by
  rcases r with ⟨⟨v, hv⟩⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

@[simp] theorem pos_ne_neg : pos ≠ neg := by decide
@[simp] theorem neg_ne_pos : neg ≠ pos := by decide
@[simp] theorem pos_ne_zero : pos ≠ zero := by decide
@[simp] theorem zero_ne_pos : zero ≠ pos := by decide
@[simp] theorem neg_ne_zero : neg ≠ zero := by decide
@[simp] theorem zero_ne_neg : zero ≠ neg := by decide

end RateSign

/-- A real square matrix `T` is a continuous-time Markov chain generator (Q-matrix) when its
off-diagonal entries are nonnegative and every row sums to zero. -/
def IsQMatrix {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) : Prop :=
  (∀ i j : ι, i ≠ j → 0 ≤ T i j) ∧ (∀ i : ι, ∑ j : ι, T i j = 0)

/-- Characterization of `IsQMatrix`. -/
theorem isQMatrix_iff {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    IsQMatrix T ↔ (∀ i j : ι, i ≠ j → 0 ≤ T i j) ∧ (∀ i : ι, ∑ j : ι, T i j = 0) :=
  Iff.rfl

/-- Off-diagonal entries of a Q-matrix are nonnegative. -/
theorem IsQMatrix.nonneg_offDiag {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hT : IsQMatrix T) {i j : ι} (hij : i ≠ j) : 0 ≤ T i j :=
  hT.1 i j hij

/-- Every row of a Q-matrix sums to zero. -/
theorem IsQMatrix.rowSum_eq_zero {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ}
    (hT : IsQMatrix T) (i : ι) : ∑ j : ι, T i j = 0 :=
  hT.2 i

/-- Parameters of a stochastic fluid-fluid process `{X_t, Y_t, φ_t}_{t ≥ 0}` on finite phase
space `ι`: Markov generator `generator` (`T`), first-fluid drift rates `driftX` (`c`), and
level-dependent second-fluid drift rates `driftY` (`r`). -/
@[ext]
structure FluidFluidModel (ι : Type*) [Fintype ι] where
  /-- Infinitesimal generator matrix `T` of the background phase process `φ_t`. -/
  generator : Matrix ι ι ℝ
  /-- Drift rates `c_i` of the first fluid `X_t` in each phase `i`. -/
  driftX : ι → ℝ
  /-- State-dependent drift rates `r_i(x)` of the second fluid `Y_t`. -/
  driftY : ι → ℝ → ℝ

/-- The state space `ℱ = [0, ∞)` of the regulated first fluid `X_t`. -/
def fluidStateSpace : Set ℝ := Set.Ici 0

@[simp]
theorem mem_fluidStateSpace_iff {x : ℝ} : x ∈ fluidStateSpace ↔ 0 ≤ x :=
  Iff.rfl

/-- Region `ℱ_i^+ = {u ∈ ℱ : r_i(u) > 0}` where the second fluid increases in phase `i`
(Eq. (1), `BNOS-030718.tex:258`). -/
def posDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {u ∈ fluidStateSpace | 0 < r i u}

/-- Region `ℱ_i^- = {u ∈ ℱ : r_i(u) < 0}` where the second fluid decreases in phase `i`
(Eq. (2), `BNOS-030718.tex:260`). -/
def negDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {u ∈ fluidStateSpace | r i u < 0}

/-- Region `ℱ_i^0 = {u ∈ ℱ : r_i(u) = 0}` where the second fluid stays constant in phase `i`
(Eq. (3), `BNOS-030718.tex:262`). -/
def zeroDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {u ∈ fluidStateSpace | r i u = 0}

/-- Sign-indexed subdomain `ℱ_i^ℓ` for `ℓ ∈ {+, -, 0}`. -/
@[expose] def signDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) (ℓ : RateSign) : Set ℝ :=
  match ℓ.val.1 with
  | 0 => posDomain r i
  | 1 => negDomain r i
  | _ => zeroDomain r i

@[simp]
theorem mem_posDomain_iff {ι : Type*} {r : ι → ℝ → ℝ} {i : ι} {u : ℝ} :
    u ∈ posDomain r i ↔ 0 ≤ u ∧ 0 < r i u :=
  Iff.rfl

@[simp]
theorem mem_negDomain_iff {ι : Type*} {r : ι → ℝ → ℝ} {i : ι} {u : ℝ} :
    u ∈ negDomain r i ↔ 0 ≤ u ∧ r i u < 0 :=
  Iff.rfl

@[simp]
theorem mem_zeroDomain_iff {ι : Type*} {r : ι → ℝ → ℝ} {i : ι} {u : ℝ} :
    u ∈ zeroDomain r i ↔ 0 ≤ u ∧ r i u = 0 :=
  Iff.rfl

@[simp]
theorem signDomain_pos {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    signDomain r i .pos = posDomain r i :=
  rfl

@[simp]
theorem signDomain_neg {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    signDomain r i .neg = negDomain r i :=
  rfl

@[simp]
theorem signDomain_zero {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    signDomain r i .zero = zeroDomain r i :=
  rfl

/-- Partition identity `ℱ_i^+ ∪ ℱ_i^- ∪ ℱ_i^0 = ℱ` for every phase `i`. -/
theorem posDomain_union_negDomain_union_zeroDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    posDomain r i ∪ negDomain r i ∪ zeroDomain r i = fluidStateSpace := by
  ext u
  simp only [Set.mem_union, mem_posDomain_iff, mem_negDomain_iff, mem_zeroDomain_iff,
    mem_fluidStateSpace_iff]
  constructor
  · rintro ((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
  · intro hu
    rcases lt_trichotomy (r i u) 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hu, hlt⟩)
    · exact Or.inr ⟨hu, heq⟩
    · exact Or.inl (Or.inl ⟨hu, hgt⟩)

/-- `ℱ_i^+` and `ℱ_i^-` are disjoint. -/
theorem disjoint_posDomain_negDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    Disjoint (posDomain r i) (negDomain r i) := by
  rw [Set.disjoint_left]
  intro u hpos hneg
  linarith [hpos.2, hneg.2]

/-- `ℱ_i^+` and `ℱ_i^0` are disjoint. -/
theorem disjoint_posDomain_zeroDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    Disjoint (posDomain r i) (zeroDomain r i) := by
  rw [Set.disjoint_left]
  intro u hpos hzero
  linarith [hpos.2, hzero.2]

/-- `ℱ_i^-` and `ℱ_i^0` are disjoint. -/
theorem disjoint_negDomain_zeroDomain {ι : Type*} (r : ι → ℝ → ℝ) (i : ι) :
    Disjoint (negDomain r i) (zeroDomain r i) := by
  rw [Set.disjoint_left]
  intro u hneg hzero
  linarith [hneg.2, hzero.2]

/-- Active phase set `𝒮_+ = {i ∈ 𝒮 : ℱ_i^+ ≠ ∅}`. -/
def posPhases {ι : Type*} (r : ι → ℝ → ℝ) : Set ι :=
  {i | (posDomain r i).Nonempty}

/-- Active phase set `𝒮_- = {i ∈ 𝒮 : ℱ_i^- ≠ ∅}`. -/
def negPhases {ι : Type*} (r : ι → ℝ → ℝ) : Set ι :=
  {i | (negDomain r i).Nonempty}

/-- Active phase set `𝒮_0 = {i ∈ 𝒮 : ℱ_i^0 ≠ ∅}`. -/
def zeroPhases {ι : Type*} (r : ι → ℝ → ℝ) : Set ι :=
  {i | (zeroDomain r i).Nonempty}

/-- Sign-indexed active phase set `𝒮_ℓ` for `ℓ ∈ {+, -, 0}`. -/
def signPhases {ι : Type*} (r : ι → ℝ → ℝ) (ℓ : RateSign) : Set ι :=
  match ℓ.val.1 with
  | 0 => posPhases r
  | 1 => negPhases r
  | _ => zeroPhases r

/-- Representation of a measure vector `μ = (μ_i^ℓ)` in the generator domain via its Lebesgue
density `ν_i^ℓ(x)` and boundary point mass `p_i^ℓ` at `x = 0` (Section 2.1). -/
structure MeasureDensityState (ι : Type*) where
  /-- Lebesgue density `ν_i^ℓ(x)` for phase `i` and rate sign `ℓ`. -/
  density : ι → RateSign → ℝ → ℂ
  /-- Boundary point mass `p_i^ℓ` at `x = 0` for phase `i` and rate sign `ℓ`. -/
  pointMass : ι → RateSign → ℂ

/-- Endpoint inclusion type for a test interval `𝒜` with endpoints `u ≤ v`. -/
@[ext]
structure BoundaryType : Type where
  /-- Index `0..3` encoding `{openBoth, openLeft, openRight, closed}`. -/
  val : Fin 4
  deriving DecidableEq, Repr

namespace BoundaryType

/-- Open test interval `(u, v)`. -/
def openBoth : BoundaryType := ⟨0⟩

/-- Half-open test interval `(u, v]`. -/
def openLeft : BoundaryType := ⟨1⟩

/-- Half-open test interval `[u, v)`. -/
def openRight : BoundaryType := ⟨2⟩

/-- Closed test interval `[u, v]`. -/
def closed : BoundaryType := ⟨3⟩

end BoundaryType

/-- Underlying real set of a bounded test interval with endpoints `(u, v)` and boundary type. -/
def intervalOfEndpoints (bt : BoundaryType) (u v : ℝ) : Set ℝ :=
  match bt.val.1 with
  | 0 => Set.Ioo u v
  | 1 => Set.Ioc u v
  | 2 => Set.Ico u v
  | _ => Set.Icc u v

/-- Left boundary points `∂_L[𝒢]` of the closure of `𝒢 ⊆ ℝ`: points `x ∈ closure 𝒢` with no
points of `closure 𝒢` immediately to their left (Section 2.1, Case 3). -/
def leftBoundary (G : Set ℝ) : Set ℝ :=
  {x ∈ closure G | ∃ ε > 0, Disjoint (Set.Ioo (x - ε) x) (closure G)}

/-- Right boundary points `∂_R[𝒢]` of the closure of `𝒢 ⊆ ℝ`: points `x ∈ closure 𝒢` with no
points of `closure 𝒢` immediately to their right (Section 2.1, Case 3). -/
def rightBoundary (G : Set ℝ) : Set ℝ :=
  {x ∈ closure G | ∃ ε > 0, Disjoint (Set.Ioo x (x + ε)) (closure G)}

/-- Left boundary points of `closure 𝒢` that are not also right boundary points,
`∂_{L \ R}[𝒢] = ∂_L[𝒢] \ ∂_R[𝒢]` (Section 2.1, Case 2). -/
def leftMinusRightBoundary (G : Set ℝ) : Set ℝ :=
  leftBoundary G \ rightBoundary G

/-- Right boundary points of `closure 𝒢` that are not also left boundary points,
`∂_{R \ L}[𝒢] = ∂_R[𝒢] \ ∂_L[𝒢]` (Section 2.1, Case 2). -/
def rightMinusLeftBoundary (G : Set ℝ) : Set ℝ :=
  rightBoundary G \ leftBoundary G

@[simp]
theorem mem_leftBoundary_iff {G : Set ℝ} {x : ℝ} :
    x ∈ leftBoundary G ↔ x ∈ closure G ∧ ∃ ε > 0, Disjoint (Set.Ioo (x - ε) x) (closure G) :=
  Iff.rfl

@[simp]
theorem mem_rightBoundary_iff {G : Set ℝ} {x : ℝ} :
    x ∈ rightBoundary G ↔ x ∈ closure G ∧ ∃ ε > 0, Disjoint (Set.Ioo x (x + ε)) (closure G) :=
  Iff.rfl

@[simp]
theorem mem_leftMinusRightBoundary_iff {G : Set ℝ} {x : ℝ} :
    x ∈ leftMinusRightBoundary G ↔ x ∈ leftBoundary G ∧ x ∉ rightBoundary G :=
  Iff.rfl

@[simp]
theorem mem_rightMinusLeftBoundary_iff {G : Set ℝ} {x : ℝ} :
    x ∈ rightMinusLeftBoundary G ↔ x ∈ rightBoundary G ∧ x ∉ leftBoundary G :=
  Iff.rfl

/-- For a non-degenerate closed interval `[a, b]` (`a < b`), `∂_L[[a, b]] = {a}`. -/
theorem mem_leftBoundary_Icc {a b x : ℝ} (hab : a < b) :
    x ∈ leftBoundary (Set.Icc a b) ↔ x = a := by
  rw [mem_leftBoundary_iff, isClosed_Icc.closure_eq]
  constructor
  · rintro ⟨⟨hax, hxb⟩, ε, hε, hdisj⟩
    by_contra hne
    have hlt : a < x := lt_of_le_of_ne hax (Ne.symm hne)
    set y := (max a (x - ε) + x) / 2 with hy
    have hmax_lt : max a (x - ε) < x := max_lt hlt (by linarith)
    have hy1 : y ∈ Set.Ioo (x - ε) x :=
      ⟨by linarith [hy, le_max_right a (x - ε)], by linarith [hy]⟩
    have hy2 : y ∈ Set.Icc a b :=
      ⟨by linarith [hy, le_max_left a (x - ε)], by linarith [hy]⟩
    exact Set.disjoint_left.mp hdisj hy1 hy2
  · rintro rfl
    refine ⟨⟨le_rfl, le_of_lt hab⟩, 1, zero_lt_one, ?_⟩
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2, hy2.1]

/-- For a non-degenerate closed interval `[a, b]` (`a < b`), `∂_R[[a, b]] = {b}`. -/
theorem mem_rightBoundary_Icc {a b x : ℝ} (hab : a < b) :
    x ∈ rightBoundary (Set.Icc a b) ↔ x = b := by
  rw [mem_rightBoundary_iff, isClosed_Icc.closure_eq]
  constructor
  · rintro ⟨⟨hax, hxb⟩, ε, hε, hdisj⟩
    by_contra hne
    have hlt : x < b := lt_of_le_of_ne hxb hne
    set y := (x + min b (x + ε)) / 2 with hy
    have hmin_gt : x < min b (x + ε) := lt_min hlt (by linarith)
    have hy1 : y ∈ Set.Ioo x (x + ε) :=
      ⟨by linarith [hy], by linarith [hy, min_le_right b (x + ε)]⟩
    have hy2 : y ∈ Set.Icc a b :=
      ⟨by linarith [hy], by linarith [hy, min_le_left b (x + ε)]⟩
    exact Set.disjoint_left.mp hdisj hy1 hy2
  · rintro rfl
    refine ⟨⟨le_of_lt hab, le_rfl⟩, 1, zero_lt_one, ?_⟩
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.1, hy2.2]

/-- An isolated point `{a}` belongs to both `∂_L[{a}]` and `∂_R[{a}]`, so `∂_{L \ R}[{a}] = ∅`. -/
theorem leftMinusRightBoundary_singleton (a : ℝ) :
    leftMinusRightBoundary ({a} : Set ℝ) = ∅ := by
  ext x
  simp only [mem_leftMinusRightBoundary_iff, mem_leftBoundary_iff, mem_rightBoundary_iff,
    isClosed_singleton.closure_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, _⟩, hnr⟩
  apply hnr
  refine ⟨rfl, 1, zero_lt_one, ?_⟩
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [Set.mem_singleton_iff] at hy2
  linarith [hy1.1]

/-- An isolated point `{a}` belongs to both `∂_L[{a}]` and `∂_R[{a}]`, so `∂_{R \ L}[{a}] = ∅`. -/
theorem rightMinusLeftBoundary_singleton (a : ℝ) :
    rightMinusLeftBoundary ({a} : Set ℝ) = ∅ := by
  ext x
  simp only [mem_rightMinusLeftBoundary_iff, mem_leftBoundary_iff, mem_rightBoundary_iff,
    isClosed_singleton.closure_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨rfl, _⟩, hnl⟩
  apply hnl
  refine ⟨rfl, 1, zero_lt_one, ?_⟩
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [Set.mem_singleton_iff] at hy2
  linarith [hy1.2]

/-- Infinitesimal generator operator component `(μ_i^ℓ 𝔹_{ij}^{ℓ m})(𝒜)` on a test interval
`𝒜` with endpoints `(u, v)` (Section 2.1, Cases 1--3), computing boundary membership in
`∂_L[ℱ_i^ℓ]`, `∂_R[ℱ_i^ℓ]`, `∂_{L \ R}[ℱ_i^ℓ]`, and `∂_{R \ L}[ℱ_i^ℓ]` directly from
`signDomain M.driftY i ℓ`. -/
noncomputable def infinitesimalOpB {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : FluidFluidModel ι)
    (μ : MeasureDensityState ι) (i j : ι) (ℓ m : RateSign)
    (bt : BoundaryType) (u v : ℝ) : ℂ := by
  classical
  exact
    let A := intervalOfEndpoints bt u v
    let Fi := signDomain M.driftY i ℓ
    let densInt := ∫ x in u..v, Set.indicator (A ∩ Fi) (μ.density i ℓ) x
    if i ≠ j then
      if M.driftX j ≤ 0 then
        (M.generator i j : ℂ) *
          (densInt + if (0 : ℝ) ∈ A ∩ Fi then μ.pointMass i ℓ else 0)
      else
        (M.generator i j : ℂ) *
          (densInt + if (0 : ℝ) ∈ Fi ∧ u = 0 ∧ 0 < v then μ.pointMass i ℓ else 0)
    else if ℓ ≠ m then
      if M.driftX i < 0 then
        -(M.driftX i : ℂ) * μ.density i ℓ v *
          (if u ≠ v ∧ v ∈ leftMinusRightBoundary Fi then (1 : ℂ) else 0) -
          (M.driftX i : ℂ) * μ.density i ℓ 0 *
          (if v = 0 ∧ (0 : ℝ) ∈ leftMinusRightBoundary Fi then (1 : ℂ) else 0)
      else if 0 < M.driftX i then
        (M.driftX i : ℂ) * μ.density i ℓ u *
          (if u ≠ v ∧ u ∈ rightMinusLeftBoundary Fi then (1 : ℂ) else 0)
      else
        0
    else
      let base := (M.generator i i : ℂ) * ∫ x in u..v, Set.indicator A (μ.density i ℓ) x
      if M.driftX i < 0 then
        base + (M.generator i i : ℂ) * μ.pointMass i ℓ * (if (0 : ℝ) ∈ A then 1 else 0) +
          (if u ≠ v then
            (M.driftX i : ℂ) * μ.density i ℓ u -
              (M.driftX i : ℂ) * μ.density i ℓ v *
                (if v ∉ rightBoundary Fi then (1 : ℂ) else 0)
          else 0) -
          (M.driftX i : ℂ) * μ.density i ℓ 0 *
            (if (0 : ℝ) ∈ A ∧ (0 : ℝ) ∉ rightBoundary Fi then (1 : ℂ) else 0)
      else if 0 < M.driftX i then
        base +
          (if u ≠ v then
            (M.driftX i : ℂ) * μ.density i ℓ u *
              (if u ∉ leftBoundary Fi then (1 : ℂ) else 0) -
              (M.driftX i : ℂ) * μ.density i ℓ v
          else 0)
      else
        base

/-- Rate multiplication operator `(μ_i^ℓ ℝ_i^ℓ)(𝒜) = ∫_{𝒜 ∩ ℱ_i^ℓ} (1 / r_i(x)) dμ_i^ℓ(x)`
with signed rate `r_i(x)` (Section 2.2, Lemma 2.1, `BNOS-030718.tex:459-471`; reproduced from
Bean--O'Reilly 2014, Lemma 4). -/
noncomputable def rateInvOpR {ι : Type*} [Fintype ι] (M : FluidFluidModel ι)
    (μ : MeasureDensityState ι) (i : ι) (ℓ : RateSign) (A : Set ℝ) (u v : ℝ) : ℂ := by
  classical
  exact
    let Fi := signDomain M.driftY i ℓ
    (∫ x in u..v,
        Set.indicator (A ∩ Fi) (fun x ↦ μ.density i ℓ x / ((M.driftY i x : ℝ) : ℂ)) x) +
      if (0 : ℝ) ∈ A ∩ Fi then μ.pointMass i ℓ / ((M.driftY i 0 : ℝ) : ℂ) else 0

/-- Algebraic ring template for the Schur-complement generator block
`𝔻^{ℓ m}(s) = ℝ^ℓ (𝔹^{ℓ m} - s I + 𝔹^{ℓ 0}(s I - 𝔹^{00})⁻¹ 𝔹^{0 m})` for `ℓ, m ∈ {+, -}`
(Section 2.2, Lemma 2.1, `BNOS-030718.tex:459-471`). -/
def schurGeneratorOp {Op : Type*} [Ring Op]
    (R_l B_lm I_lm B_l0 inv_sI_B00 B_0m : Op) (s : Op) : Op :=
  R_l * (B_lm - s * I_lm + B_l0 * inv_sI_B00 * B_0m)

/-- Algebraic equation template over `[Ring Op]` mirroring the operator Riccati equation satisfied
by the return-probability operator `Ψ(s)` for `Re(s) ≥ 0` (Section 2.2, Theorem 2.2, `theo:Psi`,
`BNOS-030718.tex:475-484`). -/
def satisfiesOperatorRiccati {Op : Type*} [Ring Op]
    (D_pp D_pm D_mp D_mm Psi : Op) : Prop :=
  D_pm + Psi * D_mp * Psi + D_pp * Psi + Psi * D_mm = 0

/-- Algebraic equation template over `[Ring Op]` mirroring the stationary hitting-level-0 balance
and normalization equations for the embedded process `{X_{θ_n}, φ_{θ_n}}_{n ≥ 1}` (Section 2.3,
Eqs. (8)--(9), `BNOS-030718.tex:496-505`). -/
def stationaryHittingEquations {Op : Type*} [Ring Op]
    (xi inv_negB_mm inv_negB_m0 B_mp B_0p Psi : Op) (xiTotalMass : Op) : Prop :=
  (xi * inv_negB_mm * B_mp + xi * inv_negB_m0 * B_0p) * Psi = xi ∧
  xiTotalMass = 1

/-- Algebraic equation template over `[Ring Op]` mirroring the stationary density, boundary-mass,
and total-probability normalization system of Section 2.3, Theorem 2.3 (`theo:density`, `eqn:mass`,
Eqs. (10)--(13), `BNOS-030718.tex:519-538`). -/
def stationaryDensityEquations {Op : Type*} [Ring Op]
    (pi_p pi_m pi_0 p_m p_0 xi B_p0 B_m0 inv_negB00 B_mp B_0p expKy Psi R_p R_m
      inv_negB_mm inv_negB_m0 alpha totalIntegralMass totalBoundaryMass : Op) : Prop :=
  pi_0 = (pi_p * B_p0 + pi_m * B_m0) * inv_negB00 ∧
  pi_p = (p_m * B_mp + p_0 * B_0p) * expKy * R_p ∧
  pi_m = (p_m * B_mp + p_0 * B_0p) * expKy * Psi * R_m ∧
  p_m = alpha * xi * inv_negB_mm ∧
  p_0 = alpha * xi * inv_negB_m0 ∧
  totalIntegralMass + totalBoundaryMass = 1

/-- Algebraic block Schur-complement right-inverse identity: if `D * D_inv = 1` and the Schur
complement `S = A - B * D_inv * C` satisfies `S * S_inv = 1`, then the block matrix
`Matrix.fromBlocks A B C D` has an explicit block right inverse. -/
theorem schurComplement_block_mul {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    (D_inv : Matrix n n R) (S_inv : Matrix m m R)
    (hD : D * D_inv = 1)
    (hS : (A - B * D_inv * C) * S_inv = 1) :
    Matrix.fromBlocks A B C D *
      Matrix.fromBlocks S_inv (-S_inv * B * D_inv)
        (-D_inv * C * S_inv) (D_inv + D_inv * C * S_inv * B * D_inv) = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      A * S_inv + B * (-D_inv * C * S_inv)
          = (A - B * D_inv * C) * S_inv := by
            simp only [Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
      _ = 1 := hS
  · calc
      A * (-S_inv * B * D_inv) + B * (D_inv + D_inv * C * S_inv * B * D_inv)
          = -((A - B * D_inv * C) * S_inv) * B * D_inv + B * D_inv := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
              Matrix.mul_assoc]
            abel
      _ = -(1 : Matrix m m R) * B * D_inv + B * D_inv := by rw [hS]
      _ = 0 := by simp
  · calc
      C * S_inv + D * (-D_inv * C * S_inv)
          = C * S_inv - (D * D_inv) * C * S_inv := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
      _ = C * S_inv - (1 : Matrix n n R) * C * S_inv := by rw [hD]
      _ = 0 := by simp
  · calc
      C * (-S_inv * B * D_inv) + D * (D_inv + D_inv * C * S_inv * B * D_inv)
          = -(C * S_inv * B * D_inv) + D * D_inv + (D * D_inv) * C * S_inv * B * D_inv := by
            simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
            abel
      _ = -(C * S_inv * B * D_inv) + 1 + (1 : Matrix n n R) * C * S_inv * B * D_inv := by rw [hD]
      _ = 1 := by simp

/-- Nonzero evaluation witness for `rateInvOpR` on a concrete two-phase model with constant
positive drift `r = 2` on `[0, ∞)` and unit Lebesgue density over `(0, 1]`. -/
theorem rateInvOpR_nonzero :
    let M : FluidFluidModel (Fin 2) :=
      { generator := Matrix.of fun i j ↦ if i = j then -1 else 1
        driftX := fun _ ↦ 1
        driftY := fun _ _ ↦ 2 }
    let μ : MeasureDensityState (Fin 2) := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩
    rateInvOpR M μ 0 .pos (Set.Ioc 0 1) 0 1 = 1 / 2 := by
  intro M μ
  unfold rateInvOpR
  have h0 : (0 : ℝ) ∉ Set.Ioc (0 : ℝ) 1 ∩ signDomain M.driftY 0 .pos := by simp
  simp only [h0, ↓reduceIte, add_zero]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hset : (∫ x in Set.Ioc (0 : ℝ) 1,
        Set.indicator (Set.Ioc (0 : ℝ) 1 ∩ signDomain M.driftY 0 .pos)
          (fun x ↦ μ.density 0 .pos x / ((M.driftY 0 x : ℝ) : ℂ)) x) =
      ∫ _ in Set.Ioc (0 : ℝ) 1, ((1 / 2 : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Set.Ioc (0 : ℝ) 1 ∩ signDomain M.driftY 0 .pos := by
      refine ⟨hx, ?_⟩
      simp only [signDomain_pos, mem_posDomain_iff, M]
      exact ⟨le_of_lt hx.1, by norm_num⟩
    rw [Set.indicator_of_mem hmem]
    simp [M, μ]
  rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one,
    Complex.real_smul]
  norm_num

/-- Nonzero evaluation witness for `infinitesimalOpB` (Case 1) on a concrete two-phase model. -/
theorem infinitesimalOpB_nonzero :
    let M : FluidFluidModel (Fin 2) :=
      { generator := Matrix.of fun i j ↦ if i = j then -3 else 3
        driftX := fun _ ↦ 1
        driftY := fun _ _ ↦ 2 }
    let μ : MeasureDensityState (Fin 2) := ⟨fun _ _ _ ↦ 1, fun _ _ ↦ 0⟩
    infinitesimalOpB M μ 0 1 .pos .neg .openLeft 0 1 = 3 := by
  intro M μ
  unfold infinitesimalOpB
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hc : ¬ M.driftX 1 ≤ 0 := by simp [M]
  have hinter : intervalOfEndpoints .openLeft 0 1 = Set.Ioc 0 1 := rfl
  simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, hc, hinter, μ, ite_self, add_zero]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hset : (∫ x in Set.Ioc (0 : ℝ) 1,
        Set.indicator (Set.Ioc (0 : ℝ) 1 ∩ signDomain M.driftY 0 .pos)
          (fun _ ↦ (1 : ℂ)) x) =
      ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Set.Ioc (0 : ℝ) 1 ∩ signDomain M.driftY 0 .pos := by
      refine ⟨hx, ?_⟩
      simp only [signDomain_pos, mem_posDomain_iff, M]
      exact ⟨le_of_lt hx.1, by norm_num⟩
    rw [Set.indicator_of_mem hmem]
  rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one,
    Complex.real_smul]
  simp [M]

/-- Non-degenerate witness over `Matrix (Fin 2) (Fin 2) ℝ` and `ℝ` showing the Section 2
operator equation templates `satisfiesOperatorRiccati`, `stationaryHittingEquations`, and
`stationaryDensityEquations` are jointly satisfiable with nonzero entries. -/
theorem operatorEquations_witness :
    satisfiesOperatorRiccati ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∧
    stationaryHittingEquations (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 1 1 ∧
    stationaryDensityEquations (1 / 4 : ℝ) (1 / 4) (1 / 4) (1 / 8) (1 / 8) 1
      (1 / 2) (1 / 2) 1 1 1 1 1 1 1 (1 / 2) (1 / 2) (1 / 4) (3 / 4) (1 / 4) := by
  refine ⟨?_, ⟨?_, rfl⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · unfold stationaryDensityEquations
    norm_num

end Papers.arxiv_1901_10635
end
