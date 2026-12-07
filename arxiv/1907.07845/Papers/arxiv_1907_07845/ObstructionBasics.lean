module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asahi Takaoka, "Linear-semiorders and their
   incomparability graphs", arXiv:1907.07845 (v2), https://arxiv.org/abs/1907.07845v2. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_07845.RecognitionSetup

import Mathlib.Tactic.FinCases

/-!
# Linear-Semiorders: Obstructions and Alternating Cycles (Section 4, Part 2a)

Formalization of the obstruction and alternating-cycle foundations for Lemma 13
(`lemma:recognition:3`) in Section 4 of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Regular and skewed obstructions (`figs/obstructions`)**: `IsRegularObstruction`,
   `IsSkewedObstruction`, `HasRegularObstruction`, `HasSkewedObstruction`, `HasObstruction`.
2. **Propositions 14 and 15 (`prop:for regular obstruction`, `prop:for skewed obstruction`)**:
   pairwise distinctness (`nodup`) and forced arcs (`extra_edges`, `adj_v0_v2`) of regular and
   skewed obstructions under no forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, or $\mathbf{2+1}$.
3. **Alternating cycles and Proposition 16 (`prop:alternating 4-cycle`)**: `IsAlternatingCycle`
   and nonexistence of alternating cycles of length 4 (`not_isAlternatingCycle_two`).
4. **Claims 3-1 and 3-2 (`claim:3-1`, `claim:3-2`)**: reduction of alternating cycles of
   length $\ge 6$ to length $6$ and to regular obstructions
   (`not_isAlternatingCycle_of_not_hasRegularObstruction`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

/-! ### 1. Regular and Skewed Obstructions -/

section ObstructionDefs
variable {V : Type*} {P F F₁ F₂ : Digraph V}

/-- Six vertices `(v₀, v₁, v₂, v₃, v₄, v₅)` form a regular obstruction of `P + F` if
`(v₀, v₁), (v₂, v₃), (v₄, v₅) ∈ P` and `(v₂, v₁), (v₄, v₃), (v₀, v₅) ∈ F`. -/
def IsRegularObstruction (P F : Digraph V) (v₀ v₁ v₂ v₃ v₄ v₅ : V) : Prop :=
  P.Adj v₀ v₁ ∧ P.Adj v₂ v₃ ∧ P.Adj v₄ v₅ ∧ F.Adj v₂ v₁ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅
lemma isRegularObstruction_def (P F : Digraph V) (v₀ v₁ v₂ v₃ v₄ v₅ : V) :
    IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ =
      (P.Adj v₀ v₁ ∧ P.Adj v₂ v₃ ∧ P.Adj v₄ v₅ ∧ F.Adj v₂ v₁ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅) := rfl
@[simp, grind =] theorem isRegularObstruction_iff {v₀ v₁ v₂ v₃ v₄ v₅ : V} :
    IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ ↔
      P.Adj v₀ v₁ ∧ P.Adj v₂ v₃ ∧ P.Adj v₄ v₅ ∧ F.Adj v₂ v₁ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅ := .rfl

namespace IsRegularObstruction
variable {v₀ v₁ v₂ v₃ v₄ v₅ : V}

/-- Cyclic rotation `(v₀, v₁, v₂, v₃, v₄, v₅) ↦ (v₂, v₃, v₄, v₅, v₀, v₁)`. -/
theorem rotate2 (h : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    IsRegularObstruction P F v₂ v₃ v₄ v₅ v₀ v₁ :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩
/-- Monotonicity of `IsRegularObstruction` under spanning subdigraph inclusion `F₁ ≤ F₂`. -/
theorem mono (hle : F₁ ≤ F₂) (h : IsRegularObstruction P F₁ v₀ v₁ v₂ v₃ v₄ v₅) :
    IsRegularObstruction P F₂ v₀ v₁ v₂ v₃ v₄ v₅ :=
  ⟨h.1, h.2.1, h.2.2.1, hle h.2.2.2.1, hle h.2.2.2.2.1, hle h.2.2.2.2.2⟩

end IsRegularObstruction

/-- Six vertices `(v₀, v₁, v₂, v₃, v₄, v₅)` form a skewed obstruction of `P + F` if
`(v₀, v₁), (v₁, v₂), (v₄, v₅) ∈ P` and `(v₃, v₂), (v₄, v₃), (v₀, v₅), (v₅, v₃) ∈ F`. -/
def IsSkewedObstruction (P F : Digraph V) (v₀ v₁ v₂ v₃ v₄ v₅ : V) : Prop :=
  P.Adj v₀ v₁ ∧ P.Adj v₁ v₂ ∧ P.Adj v₄ v₅ ∧
    F.Adj v₃ v₂ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅ ∧ F.Adj v₅ v₃
lemma isSkewedObstruction_def (P F : Digraph V) (v₀ v₁ v₂ v₃ v₄ v₅ : V) :
    IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ =
      (P.Adj v₀ v₁ ∧ P.Adj v₁ v₂ ∧ P.Adj v₄ v₅ ∧
        F.Adj v₃ v₂ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅ ∧ F.Adj v₅ v₃) := rfl
@[simp, grind =] theorem isSkewedObstruction_iff {v₀ v₁ v₂ v₃ v₄ v₅ : V} :
    IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ ↔
      P.Adj v₀ v₁ ∧ P.Adj v₁ v₂ ∧ P.Adj v₄ v₅ ∧
        F.Adj v₃ v₂ ∧ F.Adj v₄ v₃ ∧ F.Adj v₀ v₅ ∧ F.Adj v₅ v₃ := .rfl
/-- Monotonicity of `IsSkewedObstruction` under spanning subdigraph inclusion `F₁ ≤ F₂`. -/
theorem IsSkewedObstruction.mono (hle : F₁ ≤ F₂) {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h : IsSkewedObstruction P F₁ v₀ v₁ v₂ v₃ v₄ v₅) :
    IsSkewedObstruction P F₂ v₀ v₁ v₂ v₃ v₄ v₅ :=
  ⟨h.1, h.2.1, h.2.2.1, hle h.2.2.2.1, hle h.2.2.2.2.1, hle h.2.2.2.2.2.1, hle h.2.2.2.2.2.2⟩

/-- `P + F` contains a regular obstruction. -/
def HasRegularObstruction (P F : Digraph V) : Prop :=
  ∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅
lemma hasRegularObstruction_def (P F : Digraph V) :
    HasRegularObstruction P F =
      (∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) := rfl
@[grind =] theorem hasRegularObstruction_iff :
    HasRegularObstruction P F ↔
      ∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ := .rfl

/-- `P + F` contains a skewed obstruction. -/
def HasSkewedObstruction (P F : Digraph V) : Prop :=
  ∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅
lemma hasSkewedObstruction_def (P F : Digraph V) :
    HasSkewedObstruction P F =
      (∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) := rfl
@[grind =] theorem hasSkewedObstruction_iff :
    HasSkewedObstruction P F ↔
      ∃ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ := .rfl

/-- `P + F` contains a regular or skewed obstruction. -/
def HasObstruction (P F : Digraph V) : Prop :=
  HasRegularObstruction P F ∨ HasSkewedObstruction P F
lemma hasObstruction_def (P F : Digraph V) :
    HasObstruction P F = (HasRegularObstruction P F ∨ HasSkewedObstruction P F) := rfl
@[simp, grind =] theorem hasObstruction_iff :
    HasObstruction P F ↔ HasRegularObstruction P F ∨ HasSkewedObstruction P F := .rfl

end ObstructionDefs

/-! ### 2. Propositions 14 and 15 -/

section ObstructionProperties
variable {V : Type*} {P F : Digraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}

private lemma incomp_of_fadj (hF : IsEdgeSetOrientation F (edgeSetEo P)) {u v : V}
    (huv : F.Adj u v) : (incomparabilityGraph P).Adj u v :=
  (incomparabilityGraph_adj_iff_areIncomparable P u v).mpr
    (hF.disjoint_of_subset_incomparabilityGraph (edgeSetEo_subset_incomparabilityGraph P) huv)

private lemma regular_ne_local (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (h : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ := by
  have hf21 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) h.2.2.2.1
  exact ⟨hP.ne_of_adj h.1, fun h02 ↦ hf21.2.1 (h02 ▸ h.1),
    fun h03 ↦ hf21.2.1 (hP.trans h.2.1 (h03 ▸ h.1)),
    hf21.1.symm, fun h13 ↦ hf21.2.1 (h13 ▸ h.2.1)⟩

/-- **Proposition 14 (`prop:for regular obstruction`), Part 1**: all six vertices of a regular
obstruction of `P + F` are pairwise distinct. -/
theorem IsRegularObstruction.nodup (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hobs : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    [v₀, v₁, v₂, v₃, v₄, v₅].Nodup := by
  have r0 := regular_ne_local hP hF hobs
  have r2 := regular_ne_local hP hF hobs.rotate2
  have r4 := regular_ne_local hP hF hobs.rotate2.rotate2
  simp [r0.1, r0.2.1, r0.2.2.1, r4.2.1.symm, r4.2.2.2.1.symm,
    r0.2.2.2.1, r0.2.2.2.2, r4.2.2.1.symm, r4.2.2.2.2.symm,
    r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2, r4.1]

private lemma regular_three_edges (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    F.Adj v₅ v₂ ∧ F.Adj v₅ v₃ ∧ F.Adj v₄ v₂ := by
  have hf43 := incomp_of_fadj hF hobs.2.2.2.2.1
  have h25_ne : v₂ ≠ v₅ := fun h ↦
    ((incomparabilityGraph_adj P v₄ v₃).mp hf43).2.1 (hP.trans hobs.2.2.1 (h ▸ hobs.2.1))
  have h25 : (incomparabilityGraph P).Adj v₂ v₅ := by
    rw [incomparabilityGraph_adj]
    refine ⟨h25_ne, fun h25p ↦ hno22 v₂ v₅ v₀ v₁ ⟨h25p, hobs.1, hobs.2.2.2.2.2, hobs.2.2.2.1⟩,
      fun h52p ↦ ((incomparabilityGraph_adj P v₄ v₃).mp hf43).2.1
        (hP.trans (hP.trans hobs.2.2.1 h52p) hobs.2.1)⟩
  have hc4 := isInducedC4_incomparabilityGraph_of_adj hP hobs.2.1 hobs.2.2.1 h25 hf43.symm
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _ hc4 with
    ⟨_, h34, _, _⟩ | ⟨h42, _, h53, h52⟩
  · exact (hF.isOriented.not_adj_symm hobs.2.2.2.2.1 h34).elim
  · exact ⟨h52, h53, h42⟩

/-- **Proposition 14 (`prop:for regular obstruction`), Part 2**: when `P + F` avoids forbidden
$\mathbf{2+2}$ and $\mathbf{2+1}$, a regular obstruction forces all nine diagonal and cross arcs
in `F` (including `(v₂, v₀) ∈ F` proved in the text and shown in `figs/obstructions/regular.tex`,
whereas the original proposition statement repeats `(v₂, v₁) ∈ F`). -/
theorem IsRegularObstruction.extra_edges (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    F.Adj v₅ v₂ ∧ F.Adj v₅ v₃ ∧ F.Adj v₄ v₂ ∧
    F.Adj v₁ v₄ ∧ F.Adj v₁ v₅ ∧ F.Adj v₀ v₄ ∧
    F.Adj v₃ v₀ ∧ F.Adj v₃ v₁ ∧ F.Adj v₂ v₀ := by
  have a := regular_three_edges hP hF hno22 hno21 hobs
  have b := regular_three_edges hP hF hno22 hno21 hobs.rotate2
  have c := regular_three_edges hP hF hno22 hno21 hobs.rotate2.rotate2
  exact ⟨a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, c.1, c.2.1, c.2.2⟩

/-- **Proposition 15 (`prop:for skewed obstruction`), `P`-chord**: in a skewed obstruction of
`P + F`, `(v₀, v₂) ∈ P` by transitivity. -/
theorem IsSkewedObstruction.adj_v0_v2 (hP : IsStrictPartialOrder P)
    (hobs : IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) : P.Adj v₀ v₂ :=
  hP.trans hobs.1 hobs.2.1

/-- **Proposition 15 (`prop:for skewed obstruction`), Part 1**: all six vertices of a skewed
obstruction of `P + F` are pairwise distinct. -/
theorem IsSkewedObstruction.nodup (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hobs : IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    [v₀, v₁, v₂, v₃, v₄, v₅].Nodup := by
  have h02 := hobs.adj_v0_v2 hP
  have h32 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) hobs.2.2.2.1
  have h43 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) hobs.2.2.2.2.1
  have h05 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) hobs.2.2.2.2.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hP.ne_of_adj hobs.1, hP.ne_of_adj h02, fun h ↦ h32.2.1 (h ▸ h02),
    fun h ↦ h05.2.1 (h ▸ hobs.2.2.1), h05.1⟩,
    ⟨hP.ne_of_adj hobs.2.1, fun h ↦ h32.2.1 (h ▸ hobs.2.1),
      fun h ↦ h05.2.1 (hP.trans hobs.1 (h ▸ hobs.2.2.1)), fun h ↦ h05.2.1 (h ▸ hobs.1)⟩,
    ⟨h32.1.symm, fun h ↦ hF.isOriented.not_adj_symm hobs.2.2.2.1 (h ▸ hobs.2.2.2.2.1),
      fun h ↦ h05.2.1 (h ▸ h02)⟩,
    ⟨h43.1.symm, fun h ↦ h43.2.1 (h ▸ hobs.2.2.1)⟩, hP.ne_of_adj hobs.2.2.1⟩

/-- **Proposition 15 (`prop:for skewed obstruction`), Part 2**: when `P + F` avoids forbidden
$\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$, a skewed obstruction forces the six additional
arcs in `F`. -/
theorem IsSkewedObstruction.extra_edges (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) :
    F.Adj v₂ v₅ ∧ F.Adj v₁ v₄ ∧ F.Adj v₁ v₅ ∧ F.Adj v₀ v₄ ∧ F.Adj v₃ v₀ ∧ F.Adj v₃ v₁ := by
  have h02 := hobs.adj_v0_v2 hP
  have h32 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) hobs.2.2.2.1
  have h05 := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) hobs.2.2.2.2.2.1
  have h25 : (incomparabilityGraph P).Adj v₂ v₅ := (incomparabilityGraph_adj P _ _).mpr
    ⟨fun h ↦ h05.2.1 (h ▸ h02), fun h25p ↦ h05.2.1 (hP.trans h02 h25p),
      fun h52p ↦ hno31 v₄ v₅ v₂ v₃ ⟨hobs.2.2.1, h52p, hobs.2.2.2.1, hobs.2.2.2.2.1⟩⟩
  have hc1 := isClawWithCenter_incomparabilityGraph_of_adj hP hobs.1 hobs.2.1
    (incomp_of_fadj hF hobs.2.2.2.2.2.1) h25
  obtain ⟨hf15, hf25⟩ : F.Adj v₁ v₅ ∧ F.Adj v₂ v₅ := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
        _ _ _ _ hc1 with ⟨_, hf15, hf25⟩ | ⟨hf50, _, _⟩
    exacts [⟨hf15, hf25⟩, (hF.isOriented.not_adj_symm hobs.2.2.2.2.2.1 hf50).elim]
  have h14 : (incomparabilityGraph P).Adj v₁ v₄ := (incomparabilityGraph_adj P _ _).mpr
    ⟨fun h ↦ h05.2.1 (hP.trans hobs.1 (h ▸ hobs.2.2.1)),
      fun h14p ↦ h05.2.1 (hP.trans hobs.1 (hP.trans h14p hobs.2.2.1)),
      fun h41p ↦ hno31 v₄ v₁ v₂ v₃ ⟨h41p, hobs.2.1, hobs.2.2.2.1, hobs.2.2.2.2.1⟩⟩
  have hc2 := isInducedC4_incomparabilityGraph_of_adj hP hobs.1 hobs.2.2.1
    (incomp_of_fadj hF hobs.2.2.2.2.2.1) h14
  obtain ⟨hf04, hf14⟩ : F.Adj v₀ v₄ ∧ F.Adj v₁ v₄ := by
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _ hc2 with
      ⟨hf04, hf14, _, _⟩ | ⟨_, _, _, hf50⟩
    exacts [⟨hf04, hf14⟩, (hF.isOriented.not_adj_symm hobs.2.2.2.2.2.1 hf50).elim]
  have h03 : (incomparabilityGraph P).Adj v₀ v₃ := (incomparabilityGraph_adj P _ _).mpr
    ⟨fun h ↦ h32.2.1 (h ▸ h02),
      fun h03p ↦ hno22 v₀ v₃ v₄ v₅ ⟨h03p, hobs.2.2.1, hobs.2.2.2.2.1, hobs.2.2.2.2.2.1⟩,
      fun h30p ↦ h32.2.1 (hP.trans h30p h02)⟩
  have hc3 := isClawWithCenter_incomparabilityGraph_of_adj hP hobs.1 hobs.2.1
    h03 (incomp_of_fadj hF hobs.2.2.2.1).symm
  obtain ⟨hf30, hf31⟩ : F.Adj v₃ v₀ ∧ F.Adj v₃ v₁ := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
        _ _ _ _ hc3 with ⟨_, _, hf23⟩ | ⟨hf30, hf31, _⟩
    exacts [(hF.isOriented.not_adj_symm hobs.2.2.2.1 hf23).elim, ⟨hf30, hf31⟩]
  exact ⟨hf25, hf14, hf15, hf04, hf30, hf31⟩

end ObstructionProperties

/-! ### 3. Alternating Cycles and Proposition 16 (`prop:alternating 4-cycle`) -/

section AlternatingCycles
variable {V : Type*} {P F F₁ F₂ : Digraph V}

/-- A sequence of `2 * k` vertices `(a₀, b₀, …, a_{k-1}, b_{k-1})` (`k ≥ 2`) is an alternating
cycle of length `2 * k` in `P + F` if `(a i, b i) ∈ P` and `(b i, a ((i + 1) mod k)) ∈ F` for
every `i : Fin k`. -/
def IsAlternatingCycle (P F : Digraph V) (k : ℕ) (a b : Fin k → V) : Prop :=
  2 ≤ k ∧ ∀ i : Fin k, P.Adj (a i) (b i) ∧ F.Adj (b i) (a ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩)
lemma isAlternatingCycle_def (P F : Digraph V) (k : ℕ) (a b : Fin k → V) :
    IsAlternatingCycle P F k a b =
      (2 ≤ k ∧ ∀ i : Fin k,
        P.Adj (a i) (b i) ∧ F.Adj (b i) (a ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩)) := rfl
@[grind =] theorem isAlternatingCycle_iff {k : ℕ} {a b : Fin k → V} :
    IsAlternatingCycle P F k a b ↔
      2 ≤ k ∧ ∀ i : Fin k,
        P.Adj (a i) (b i) ∧ F.Adj (b i) (a ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩) := .rfl

namespace IsAlternatingCycle
variable {k : ℕ} {a b : Fin k → V}

/-- Lower bound `2 ≤ k` on an alternating cycle of length `2 * k`. -/
theorem two_le (h : IsAlternatingCycle P F k a b) : 2 ≤ k := h.1
/-- The `P`-arc `(a i, b i)` of an alternating cycle at index `i`. -/
theorem padj (h : IsAlternatingCycle P F k a b) (i : Fin k) : P.Adj (a i) (b i) := (h.2 i).1
/-- The `F`-arc `(b i, a ((i + 1) mod k))` of an alternating cycle at index `i`. -/
theorem fadj (h : IsAlternatingCycle P F k a b) (i : Fin k) :
    F.Adj (b i) (a ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩) := (h.2 i).2
/-- The `F`-arc `(b i, a j)` when `j.1 = (i.1 + 1) % k`. -/
theorem fadj_of (h : IsAlternatingCycle P F k a b) {i j : Fin k} (hj : j.1 = (i.1 + 1) % k) :
    F.Adj (b i) (a j) := by
  have hEq : j = ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩ := Fin.ext hj; subst hEq; exact h.fadj i
/-- Cyclic rotation of an alternating cycle by one `(a, b)` step. -/
theorem rotate (h : IsAlternatingCycle P F k a b) :
    IsAlternatingCycle P F k
      (fun i ↦ a ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩)
      (fun i ↦ b ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩) :=
  ⟨h.1, fun i ↦ h.2 ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩⟩
/-- Monotonicity of `IsAlternatingCycle` under spanning subdigraph inclusion `F₁ ≤ F₂`. -/
theorem mono (hle : F₁ ≤ F₂) (h : IsAlternatingCycle P F₁ k a b) :
    IsAlternatingCycle P F₂ k a b :=
  ⟨h.1, fun i ↦ ⟨(h.2 i).1, hle (h.2 i).2⟩⟩

end IsAlternatingCycle

private lemma not_alternatingFourCycle (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {a₀ b₀ a₁ b₁ : V} (ha0b0 : P.Adj a₀ b₀) (hb0a1 : F.Adj b₀ a₁)
    (ha1b1 : P.Adj a₁ b₁) (hb1a0 : F.Adj b₁ a₀) : False := by
  have hc4 := isInducedC4_incomparabilityGraph_of_adj hP ha0b0 ha1b1
    (incomp_of_fadj hF hb1a0).symm (incomp_of_fadj hF hb0a1)
  obtain ⟨ha0a1, -, -, -⟩ := mem_edgeSetEo_of_isInducedC4 hc4
  rcases hF.adj_or_adj_of_mem ha0a1 with fa0a1 | fa1a0
  exacts [hno21 a₁ b₁ a₀ ⟨ha1b1, hb1a0, fa0a1⟩, hno21 a₀ b₀ a₁ ⟨ha0b0, hb0a1, fa1a0⟩]

/-- **Proposition 16 (`prop:alternating 4-cycle`)**: when `F` is an orientation of `edgeSetEo P`
and `P + F` avoids forbidden $\mathbf{2+1}$, `P + F` contains no alternating cycle of length 4. -/
theorem not_isAlternatingCycle_two (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {a b : Fin 2 → V} : ¬ IsAlternatingCycle P F 2 a b :=
  fun h ↦ not_alternatingFourCycle hP hF hno21 (h.padj 0) (h.fadj_of (by decide))
    (h.padj 1) (h.fadj_of (by decide))

/-- Existential form of Proposition 16 (`prop:alternating 4-cycle`). -/
theorem not_exists_isAlternatingCycle_two (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    ¬ ∃ a b : Fin 2 → V, IsAlternatingCycle P F 2 a b :=
  fun ⟨_, _, h⟩ ↦ not_isAlternatingCycle_two hP hF hno21 h

end AlternatingCycles

/-! ### 4. Claims 3-1 and 3-2 (`claim:3-1`, `claim:3-2`) -/

section AlternatingCycleReduction
variable {V : Type*} {P F : Digraph V}

private lemma alt3_ne_local (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P)) {a b : Fin 3 → V}
    (h : IsAlternatingCycle P F 3 a b) :
    a 0 ≠ b 0 ∧ b 0 ≠ a 1 ∧ a 0 ≠ a 1 ∧ b 0 ≠ b 1 ∧ a 0 ≠ b 1 := by
  have hf := hF.disjoint_of_subset_incomparabilityGraph
    (edgeSetEo_subset_incomparabilityGraph P) (h.fadj_of (i := 0) (j := 1) (by decide))
  refine ⟨hP.ne_of_adj (h.padj 0), hf.1, fun h01 ↦ hf.2.2 (h01 ▸ h.padj 0),
    fun hb01 ↦ hf.2.2 (hb01 ▸ h.padj 1),
    fun h0b1 ↦ hf.2.2 (hP.trans (h.padj 1) (h0b1 ▸ h.padj 0))⟩

/-- All six vertices `(a 0, b 0, a 1, b 1, a 2, b 2)` of an alternating 6-cycle are pairwise
distinct. -/
theorem IsAlternatingCycle.nodup_three (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P)) {a b : Fin 3 → V}
    (h : IsAlternatingCycle P F 3 a b) :
    [a 0, b 0, a 1, b 1, a 2, b 2].Nodup := by
  have c0 : a 0 ≠ b 0 ∧ b 0 ≠ a 1 ∧ a 0 ≠ a 1 ∧ b 0 ≠ b 1 ∧ a 0 ≠ b 1 := alt3_ne_local hP hF h
  have c1 : a 1 ≠ b 1 ∧ b 1 ≠ a 2 ∧ a 1 ≠ a 2 ∧ b 1 ≠ b 2 ∧ a 1 ≠ b 2 :=
    alt3_ne_local hP hF h.rotate
  have c2 : a 2 ≠ b 2 ∧ b 2 ≠ a 0 ∧ a 2 ≠ a 0 ∧ b 2 ≠ b 0 ∧ a 2 ≠ b 0 :=
    alt3_ne_local hP hF h.rotate.rotate
  simp [c0.1, c0.2.2.1, c0.2.2.2.2, c2.2.2.1.symm, c2.2.1.symm,
    c0.2.1, c0.2.2.2.1, c2.2.2.2.2.symm, c2.2.2.2.1.symm,
    c1.1, c1.2.2.1, c1.2.2.2.2, c1.2.1, c1.2.2.2.1, c2.1]

private lemma alt3_chord_fadj (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {a b : Fin 3 → V} (h : IsAlternatingCycle P F 3 a b) : F.Adj (a 1) (b 2) := by
  have h12_ne : a 1 ≠ b 2 := (alt3_ne_local hP hF h.rotate).2.2.2.2
  have hb1a2 := h.fadj_of (i := 1) (j := 2) (by decide)
  have hf12 := incomp_of_fadj hF hb1a2
  have ha1b2 : (incomparabilityGraph P).Adj (a 1) (b 2) := by
    rw [incomparabilityGraph_adj]
    refine ⟨h12_ne,
      fun hp12 ↦ not_alternatingFourCycle hP hF hno21 hp12
        (h.fadj_of (i := 2) (j := 0) (by decide)) (h.padj 0)
        (h.fadj_of (i := 0) (j := 1) (by decide)),
      fun hp21 ↦ ((incomparabilityGraph_adj P (b 1) (a 2)).mp hf12).2.2
        (hP.trans (h.padj 2) (hP.trans hp21 (h.padj 1)))⟩
  have hc4 := isInducedC4_incomparabilityGraph_of_adj hP (h.padj 1) (h.padj 2) ha1b2 hf12
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _ hc4 with
    ⟨_, _, _, fa1b2⟩ | ⟨_, fa2b1, _, _⟩
  exacts [fa1b2, (hF.isOriented.not_adj_symm hb1a2 fa2b1).elim]

/-- **Claim 3-1 (`claim:3-1`)**, explicit tuple: any alternating cycle of length 6 yields a
regular obstruction `(a 0, b 0, a 2, b 2, a 1, b 1)`. -/
theorem isRegularObstruction_of_isAlternatingCycle_three (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {a b : Fin 3 → V} (h : IsAlternatingCycle P F 3 a b) :
    IsRegularObstruction P F (a 0) (b 0) (a 2) (b 2) (a 1) (b 1) :=
  ⟨h.padj 0, h.padj 2, h.padj 1,
    alt3_chord_fadj hP hF hno22 hno21 h.rotate,
    alt3_chord_fadj hP hF hno22 hno21 h,
    alt3_chord_fadj hP hF hno22 hno21 h.rotate.rotate⟩

/-- **Claim 3-1 (`claim:3-1`)**: if `P + F` contains an alternating cycle of length 6, then
`P + F` contains a regular obstruction. -/
theorem hasRegularObstruction_of_isAlternatingCycle_three (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {a b : Fin 3 → V} (h : IsAlternatingCycle P F 3 a b) : HasRegularObstruction P F :=
  ⟨_, _, _, _, _, _, isRegularObstruction_of_isAlternatingCycle_three hP hF hno22 hno21 h⟩

private lemma alt_contract_two {k : ℕ} (hk : 4 ≤ k) {a b : Fin k → V}
    (h : IsAlternatingCycle P F k a b) (ha0b2 : P.Adj (a ⟨0, by omega⟩) (b ⟨2, by omega⟩)) :
    ∃ a' b' : Fin (k - 2) → V, IsAlternatingCycle P F (k - 2) a' b' := by
  let a' : Fin (k - 2) → V := fun i ↦ if i.1 = 0 then a ⟨0, by omega⟩ else a ⟨i.1 + 2, by omega⟩
  let b' : Fin (k - 2) → V := fun i ↦ b ⟨i.1 + 2, by omega⟩
  refine ⟨a', b', by omega, fun i ↦ ⟨?_, ?_⟩⟩
  · by_cases hi : i.1 = 0 <;> simp [a', b', hi, ha0b2, h.padj]
  · by_cases hi : i.1 + 1 = k - 2
    · have ha' : a' ⟨(i.1 + 1) % (k - 2), Nat.mod_lt _ i.pos⟩ = a ⟨0, by omega⟩ := by
        simp [a', hi, Nat.mod_self]
      rw [ha']; exact h.fadj_of (i := ⟨i.1 + 2, by omega⟩) (j := ⟨0, by omega⟩)
        (by simp [show i.1 + 2 + 1 = k by omega])
    · have ha' : a' ⟨(i.1 + 1) % (k - 2), Nat.mod_lt _ i.pos⟩ = a ⟨i.1 + 3, by omega⟩ := by
        simp [a', Nat.mod_eq_of_lt (by omega : i.1 + 1 < k - 2)]
      rw [ha']; exact h.fadj_of (i := ⟨i.1 + 2, by omega⟩) (j := ⟨i.1 + 3, by omega⟩)
        (Nat.mod_eq_of_lt (by omega)).symm

private lemma alt_contract_one {k : ℕ} (hk : 4 ≤ k) {a b : Fin k → V}
    (h : IsAlternatingCycle P F k a b) (hb0a2 : F.Adj (b ⟨0, by omega⟩) (a ⟨2, by omega⟩)) :
    ∃ a' b' : Fin (k - 1) → V, IsAlternatingCycle P F (k - 1) a' b' := by
  let a' : Fin (k - 1) → V := fun i ↦ if i.1 = 0 then a ⟨0, by omega⟩ else a ⟨i.1 + 1, by omega⟩
  let b' : Fin (k - 1) → V := fun i ↦ if i.1 = 0 then b ⟨0, by omega⟩ else b ⟨i.1 + 1, by omega⟩
  refine ⟨a', b', by omega, fun i ↦ ⟨by by_cases hi : i.1 = 0 <;> simp [a', b', hi, h.padj], ?_⟩⟩
  by_cases hi0 : i.1 = 0
  · have ha' : a' ⟨(i.1 + 1) % (k - 1), Nat.mod_lt _ i.pos⟩ = a ⟨2, by omega⟩ := by
      simp [a', hi0, Nat.mod_eq_of_lt (by omega : 1 < k - 1)]
    have hb' : b' i = b ⟨0, by omega⟩ := by simp [b', hi0]
    rw [hb', ha']; exact hb0a2
  · have hb' : b' i = b ⟨i.1 + 1, by omega⟩ := by simp [b', hi0]
    by_cases hi : i.1 + 1 = k - 1
    · have ha' : a' ⟨(i.1 + 1) % (k - 1), Nat.mod_lt _ i.pos⟩ = a ⟨0, by omega⟩ := by
        simp [a', hi, Nat.mod_self]
      rw [hb', ha']; exact h.fadj_of (i := ⟨i.1 + 1, by omega⟩) (j := ⟨0, by omega⟩)
        (by simp [show i.1 + 1 + 1 = k by omega])
    · have ha' : a' ⟨(i.1 + 1) % (k - 1), Nat.mod_lt _ i.pos⟩ = a ⟨i.1 + 2, by omega⟩ := by
        simp [a', Nat.mod_eq_of_lt (by omega : i.1 + 1 < k - 1)]
      rw [hb', ha']; exact h.fadj_of (i := ⟨i.1 + 1, by omega⟩) (j := ⟨i.1 + 2, by omega⟩)
        (Nat.mod_eq_of_lt (by omega)).symm

private lemma not_alt_of_eq_two (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {k : ℕ} (hk : k = 2) {a b : Fin k → V} (h : IsAlternatingCycle P F k a b) : False := by
  subst hk; exact not_isAlternatingCycle_two hP hF hno21 h

private lemma exists_alt3_of_eq_three {k : ℕ} (hk : k = 3) {a b : Fin k → V}
    (h : IsAlternatingCycle P F k a b) :
    ∃ a' b' : Fin 3 → V, IsAlternatingCycle P F 3 a' b' := by
  subst hk; exact ⟨a, b, h⟩

private lemma alt_three_of_ge_four_step (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    ∀ k : ℕ, 4 ≤ k → ∀ a b : Fin k → V, IsAlternatingCycle P F k a b →
      ∃ a' b' : Fin 3 → V, IsAlternatingCycle P F 3 a' b' := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro hk a b h
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have hb0a1 : F.Adj (b i0) (a i1) :=
    h.fadj_of (i := i0) (j := i1) (Nat.mod_eq_of_lt (by omega)).symm
  have hb1a2 : F.Adj (b i1) (a i2) :=
    h.fadj_of (i := i1) (j := i2) (Nat.mod_eq_of_lt (by omega)).symm
  have ha2b0_not : ¬ P.Adj (a i2) (b i0) := fun hp ↦
    not_alternatingFourCycle hP hF hno21 hp hb0a1 (h.padj i1) hb1a2
  by_cases ha0b2p : P.Adj (a i0) (b i2)
  · obtain ⟨a', b', h'⟩ := alt_contract_two hk h ha0b2p
    rcases lt_trichotomy (k - 2) 3 with hk2 | hk3 | hk4
    exacts [(not_alt_of_eq_two hP hF hno21 (by omega) h').elim,
      exists_alt3_of_eq_three hk3 h', ih (k - 2) (by omega) hk4 a' b' h']
  · have ha0b2 : (incomparabilityGraph P).Adj (a i0) (b i2) :=
      (incomparabilityGraph_adj P _ _).mpr ⟨fun hEq ↦ ha2b0_not (hP.trans (h.padj i2)
        (hEq ▸ h.padj i0)), ha0b2p, fun hb2a0 ↦
        ha2b0_not (hP.trans (h.padj i2) (hP.trans hb2a0 (h.padj i0)))⟩
    have hb0a2 : (incomparabilityGraph P).Adj (b i0) (a i2) :=
      (incomparabilityGraph_adj P _ _).mpr ⟨fun hEq ↦ ha0b2p (hP.trans (h.padj i0)
        (hEq ▸ h.padj i2)), fun hb0a2p ↦
        ha0b2p (hP.trans (h.padj i0) (hP.trans hb0a2p (h.padj i2))), ha2b0_not⟩
    have hc4 := isInducedC4_incomparabilityGraph_of_adj hP (h.padj i0) (h.padj i2) ha0b2 hb0a2
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _ hc4 with
      ⟨_, fb0a2, _, _⟩ | ⟨_, _, _, fb2a0⟩
    · obtain ⟨a', b', h'⟩ := alt_contract_one hk h fb0a2
      rcases eq_or_lt_of_le (show 3 ≤ k - 1 by omega) with hk3 | hk4
      exacts [exists_alt3_of_eq_three hk3.symm h', ih (k - 1) (by omega) hk4 a' b' h']
    · refine ⟨fun i ↦ a ⟨i.1, by omega⟩, fun i ↦ b ⟨i.1, by omega⟩, by decide,
        fun i ↦ ⟨h.padj ⟨i.1, by omega⟩, ?_⟩⟩
      fin_cases i; exacts [hb0a1, hb1a2, fb2a0]

/-- **Claim 3-2 (`claim:3-2`)**: if `P + F` contains an alternating cycle of length `2 * k` with
`k ≥ 4`, then `P + F` contains an alternating cycle of length 6 (`k = 3`). -/
theorem exists_isAlternatingCycle_three_of_ge_four (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hex : ∃ k : ℕ, 4 ≤ k ∧ ∃ a b : Fin k → V, IsAlternatingCycle P F k a b) :
    ∃ a' b' : Fin 3 → V, IsAlternatingCycle P F 3 a' b' :=
  let ⟨k, hk, a, b, h⟩ := hex; alt_three_of_ge_four_step hP hF hno22 hno21 k hk a b h

/-- Any alternating cycle in `P + F` yields a regular obstruction when `P + F` avoids forbidden
$\mathbf{2+2}$ and $\mathbf{2+1}$. -/
theorem IsAlternatingCycle.hasRegularObstruction (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {k : ℕ} {a b : Fin k → V} (h : IsAlternatingCycle P F k a b) :
    HasRegularObstruction P F := by
  have hk := h.two_le
  rcases lt_trichotomy k 3 with hk2 | rfl | hk4
  exacts [(not_alt_of_eq_two hP hF hno21 (by omega) h).elim,
    hasRegularObstruction_of_isAlternatingCycle_three hP hF hno22 hno21 h,
    let ⟨_, _, h'⟩ := alt_three_of_ge_four_step hP hF hno22 hno21 k hk4 a b h
    hasRegularObstruction_of_isAlternatingCycle_three hP hF hno22 hno21 h']

/-- If `P + F` avoids forbidden $\mathbf{2+2}$ and $\mathbf{2+1}$ and contains no regular
obstruction, then `P + F` contains no alternating cycle of length `2 * k` (`k ≥ 2`). -/
theorem not_isAlternatingCycle_of_not_hasRegularObstruction (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoObs : ¬ HasRegularObstruction P F) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ a b : Fin k → V, IsAlternatingCycle P F k a b := by
  rintro ⟨a, b, h⟩
  rcases lt_trichotomy k 3 with hk2 | rfl | hk4
  exacts [not_alt_of_eq_two hP hF hno21 (by omega) h,
    hnoObs (hasRegularObstruction_of_isAlternatingCycle_three hP hF hno22 hno21 h),
    hnoObs (h.hasRegularObstruction hP hF hno22 hno21)]

end AlternatingCycleReduction

end Papers.arxiv_1907_07845
