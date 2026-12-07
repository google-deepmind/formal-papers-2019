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

public import Papers.arxiv_1907_07845.ObstructionBasics

import Mathlib.Data.List.Rotate

/-!
# Linear-Semiorders: Critical Edges and Acyclicity Characterization (Section 4, Part 2a)

Formalization of critical edges, critical-path expansion, Claims 3-3 to 3-5, and Lemma 13
(`lemma:recognition:3`) in Section 4 of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Critical edges (`figs/lemma3/type{1,2,3}`)**: `IsType1Critical`, `IsType2Critical`,
   `IsType3Critical`, and `IsCriticalEdge`.
2. **Critical-path expansion**: `exists_critical_path_of_F_adj`, `IsCriticalWalkStep`,
   `IsClosedCriticalWalk`, and `exists_isClosedCriticalWalk_of_not_isAcyclic`.
3. **Claims 3-3, 3-4, and 3-5 (`claim:3-3`, `claim:3-4`, `claim:3-5`)**: consecutive critical-edge
   obstructions (`hasRegularObstruction_of_consecutive_critical_cases_3_4`,
   `hasSkewedObstruction_of_consecutive_critical_cases_3_4`,
   `hasObstruction_of_consecutive_critical_cases_3_4`) and split reductions
   (`exists_split_of_type1_type2`, `exists_split_of_type1_type3`, `exists_split_of_type2_type3`).
4. **Lemma 13 (`lemma:recognition:3`)**: `isAcyclic_sup_iff_not_hasObstruction` via lexicographic
   descent on `(numCrit, numConsecCritPairs, length)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

/-! ### 1. Critical Edges (`figs/lemma3/type{1,2,3}`) -/

section CriticalEdges
variable {V : Type*} {P F F₁ F₂ : Digraph V} {E : Set (Sym2 V)}

private lemma not_areComparable_of_fadj (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y : V} (hxy : F.Adj x y) : ¬ AreComparable P x y :=
  (areIncomparable_iff_ne_and_not_areComparable.mp
    (hF.disjoint_of_subset_incomparabilityGraph hE hxy)).2

/-- An edge `(x, y) ∈ F` is type-1 critical if there exist `z, w : V` forming a $\mathbf{3+1}$
with `(y, z), (z, w) ∈ P` and `(x, y), (x, z), (x, w) ∈ F`. -/
def IsType1Critical (P F : Digraph V) (x y : V) : Prop :=
  ∃ z w : V, P.Adj y z ∧ P.Adj z w ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj x w
/-- Definitional unfolding of `IsType1Critical`. -/
lemma isType1Critical_def (P F : Digraph V) (x y : V) : IsType1Critical P F x y =
    (∃ z w : V, P.Adj y z ∧ P.Adj z w ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj x w) := rfl
/-- Equivalence unfolding `IsType1Critical`. -/
@[grind =] theorem isType1Critical_iff {x y : V} : IsType1Critical P F x y ↔
    ∃ z w : V, P.Adj y z ∧ P.Adj z w ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj x w := .rfl
/-- Every type-1 critical edge `(x, y)` lies in `F`. -/
theorem IsType1Critical.f_adj {x y : V} (h : IsType1Critical P F x y) : F.Adj x y :=
  let ⟨_, _, _, _, hxy, _, _⟩ := h; hxy
/-- A type-1 critical edge `(x, y)` induces a $\mathbf{3+1}$ `(y, z, w, x)` in `P`. -/
theorem IsType1Critical.isThreePlusOne (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y : V} (h : IsType1Critical P F x y) :
    ∃ z w : V, IsThreePlusOne P y z w x :=
  let ⟨z, w, hyz, hzw, hxy, _, hxw⟩ := h
  ⟨z, w, hyz, hzw, fun hc ↦ not_areComparable_of_fadj hE hF hxy hc.symm,
    not_areComparable_of_fadj hE hF hxw⟩

/-- An edge `(x, y) ∈ F` is type-2 critical if there exist `z, w : V` forming a $\mathbf{2+2}$
with `(w, x), (y, z) ∈ P` and `(x, y), (x, z), (w, y), (w, z) ∈ F`. -/
def IsType2Critical (P F : Digraph V) (x y : V) : Prop :=
  ∃ z w : V, P.Adj w x ∧ P.Adj y z ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj w y ∧ F.Adj w z
/-- Definitional unfolding of `IsType2Critical`. -/
lemma isType2Critical_def (P F : Digraph V) (x y : V) : IsType2Critical P F x y =
    (∃ z w : V, P.Adj w x ∧ P.Adj y z ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj w y ∧ F.Adj w z) := rfl
/-- Equivalence unfolding `IsType2Critical`. -/
@[grind =] theorem isType2Critical_iff {x y : V} : IsType2Critical P F x y ↔
    ∃ z w : V, P.Adj w x ∧ P.Adj y z ∧ F.Adj x y ∧ F.Adj x z ∧ F.Adj w y ∧ F.Adj w z := .rfl
/-- Every type-2 critical edge `(x, y)` lies in `F`. -/
theorem IsType2Critical.f_adj {x y : V} (h : IsType2Critical P F x y) : F.Adj x y :=
  let ⟨_, _, _, _, hxy, _, _, _⟩ := h; hxy
/-- A type-2 critical edge `(x, y)` induces a $\mathbf{2+2}$ `(w, x, y, z)` in `P`. -/
theorem IsType2Critical.isTwoPlusTwo (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y : V} (h : IsType2Critical P F x y) :
    ∃ z w : V, IsTwoPlusTwo P w x y z :=
  let ⟨z, w, hwx, hyz, hxy, _, _, hwz⟩ := h
  ⟨z, w, hwx, hyz, not_areComparable_of_fadj hE hF hwz,
    fun hc ↦ not_areComparable_of_fadj hE hF hxy hc.symm⟩

/-- An edge `(x, y) ∈ F` is type-3 critical if there exist `z, w : V` forming a $\mathbf{3+1}$
with `(z, w), (w, x) ∈ P` and `(x, y), (w, y), (z, y) ∈ F`. -/
def IsType3Critical (P F : Digraph V) (x y : V) : Prop :=
  ∃ z w : V, P.Adj z w ∧ P.Adj w x ∧ F.Adj x y ∧ F.Adj w y ∧ F.Adj z y
/-- Definitional unfolding of `IsType3Critical`. -/
lemma isType3Critical_def (P F : Digraph V) (x y : V) : IsType3Critical P F x y =
    (∃ z w : V, P.Adj z w ∧ P.Adj w x ∧ F.Adj x y ∧ F.Adj w y ∧ F.Adj z y) := rfl
/-- Equivalence unfolding `IsType3Critical`. -/
@[grind =] theorem isType3Critical_iff {x y : V} : IsType3Critical P F x y ↔
    ∃ z w : V, P.Adj z w ∧ P.Adj w x ∧ F.Adj x y ∧ F.Adj w y ∧ F.Adj z y := .rfl
/-- Every type-3 critical edge `(x, y)` lies in `F`. -/
theorem IsType3Critical.f_adj {x y : V} (h : IsType3Critical P F x y) : F.Adj x y :=
  let ⟨_, _, _, _, hxy, _, _⟩ := h; hxy
/-- A type-3 critical edge `(x, y)` induces a $\mathbf{3+1}$ `(z, w, x, y)` in `P`. -/
theorem IsType3Critical.isThreePlusOne (hE : E ⊆ (incomparabilityGraph P).edgeSet)
    (hF : IsEdgeSetOrientation F E) {x y : V} (h : IsType3Critical P F x y) :
    ∃ z w : V, IsThreePlusOne P z w x y :=
  let ⟨z, w, hzw, hwx, hxy, _, hzy⟩ := h
  ⟨z, w, hzw, hwx, not_areComparable_of_fadj hE hF hzy,
    fun hc ↦ not_areComparable_of_fadj hE hF hxy hc.symm⟩

/-- An edge `(x, y)` is critical if it is type-1, type-2, or type-3 critical. -/
def IsCriticalEdge (P F : Digraph V) (x y : V) : Prop :=
  IsType1Critical P F x y ∨ IsType2Critical P F x y ∨ IsType3Critical P F x y
/-- Definitional unfolding of `IsCriticalEdge`. -/
lemma isCriticalEdge_def (P F : Digraph V) (x y : V) : IsCriticalEdge P F x y =
    (IsType1Critical P F x y ∨ IsType2Critical P F x y ∨ IsType3Critical P F x y) := rfl
/-- Equivalence unfolding `IsCriticalEdge`. -/
@[simp, grind =] theorem isCriticalEdge_iff {x y : V} : IsCriticalEdge P F x y ↔
    IsType1Critical P F x y ∨ IsType2Critical P F x y ∨ IsType3Critical P F x y := .rfl
/-- Type-1 critical edges are critical edges. -/
theorem IsType1Critical.isCriticalEdge {x y : V} (h : IsType1Critical P F x y) :
    IsCriticalEdge P F x y := .inl h
/-- Type-2 critical edges are critical edges. -/
theorem IsType2Critical.isCriticalEdge {x y : V} (h : IsType2Critical P F x y) :
    IsCriticalEdge P F x y := .inr (.inl h)
/-- Type-3 critical edges are critical edges. -/
theorem IsType3Critical.isCriticalEdge {x y : V} (h : IsType3Critical P F x y) :
    IsCriticalEdge P F x y := .inr (.inr h)
/-- Every critical edge `(x, y)` lies in `F`. -/
theorem IsCriticalEdge.f_adj {x y : V} (h : IsCriticalEdge P F x y) : F.Adj x y := by
  rcases h with h1 | h2 | h3; exacts [h1.f_adj, h2.f_adj, h3.f_adj]
/-- Monotonicity of `IsCriticalEdge` under spanning subdigraph inclusion `F₁ ≤ F₂`. -/
theorem IsCriticalEdge.mono (hle : F₁ ≤ F₂) {x y : V} (h : IsCriticalEdge P F₁ x y) :
    IsCriticalEdge P F₂ x y := by
  rcases h with ⟨z, w, h1, h2, h3, h4, h5⟩ | ⟨z, w, h1, h2, h3, h4, h5, h6⟩ |
    ⟨z, w, h1, h2, h3, h4, h5⟩
  · exact (show IsType1Critical P F₂ x y from ⟨z, w, h1, h2, hle h3, hle h4, hle h5⟩).isCriticalEdge
  · exact (show IsType2Critical P F₂ x y from
      ⟨z, w, h1, h2, hle h3, hle h4, hle h5, hle h6⟩).isCriticalEdge
  · exact (show IsType3Critical P F₂ x y from ⟨z, w, h1, h2, hle h3, hle h4, hle h5⟩).isCriticalEdge

end CriticalEdges

/-! ### 2. Critical-Path Expansion and Mixed Closed Walks -/

section CriticalPathExpansion
variable {V : Type*} {P F : Digraph V}

private lemma incomp_of_fadj (hF : IsEdgeSetOrientation F (edgeSetEo P)) {u v : V}
    (huv : F.Adj u v) : (incomparabilityGraph P).Adj u v :=
  (incomparabilityGraph_adj_iff_areIncomparable P u v).mpr
    (hF.disjoint_of_subset_incomparabilityGraph (edgeSetEo_subset_incomparabilityGraph P) huv)

private lemma exists_three_chain_of_isClaw_local (hP : IsStrictPartialOrder P) {w x y z : V}
    (hc : IsClawWithCenter (incomparabilityGraph P) w x y z) :
    (P.Adj x y ∧ P.Adj y z) ∨ (P.Adj x z ∧ P.Adj z y) ∨ (P.Adj y x ∧ P.Adj x z) ∨
      (P.Adj y z ∧ P.Adj z x) ∨ (P.Adj z x ∧ P.Adj x y) ∨ (P.Adj z y ∧ P.Adj y x) := by
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc.1).mp
      hc.2.2.2.2.2.2.1 with h1 | h1 <;>
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc.2.1).mp
      hc.2.2.2.2.2.2.2.1 with h2 | h2 <;>
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc.2.2.1).mp
      hc.2.2.2.2.2.2.2.2 with h3 | h3
  exacts [(hP.not_adj_self x (hP.trans (hP.trans h1 h2) h3)).elim, .inl ⟨h1, h2⟩,
    .inr (.inr (.inr (.inr (.inl ⟨h3, h1⟩)))), .inr (.inl ⟨h3, h2⟩),
    .inr (.inr (.inr (.inl ⟨h2, h3⟩))), .inr (.inr (.inl ⟨h1, h3⟩)),
    .inr (.inr (.inr (.inr (.inr ⟨h2, h1⟩)))),
    (hP.not_adj_self x (hP.trans (hP.trans h3 h2) h1)).elim]

/-- Every edge `(u, v) ∈ F` expands to a directed path from `u` to `v` consisting of at most one
arc of `P`, one critical edge `(x, y)`, and at most one arc of `P`. -/
theorem exists_critical_path_of_F_adj (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v : V} (huv : F.Adj u v) :
    ∃ x y : V, (u = x ∨ P.Adj u x) ∧ IsCriticalEdge P F x y ∧ (y = v ∨ P.Adj y v) := by
  have of_c4 : ∀ {a b c d : V}, IsInducedC4 (incomparabilityGraph P) a b c d → F.Adj a b →
      ∃ x y : V, (a = x ∨ P.Adj a x) ∧ IsCriticalEdge P F x y ∧ (y = b ∨ P.Adj y b) := by
    intro a b c d hc4 fab
    have hor := (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 a b c d hc4
    obtain ⟨_, fcb, fcd, fad⟩ := hor.resolve_right fun h ↦ hF.isOriented.not_adj_symm fab h.1
    rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.1).mp
        hc4.2.2.2.2.2.2.1 with hac | hca <;>
    rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.2.1).mp
        hc4.2.2.2.2.2.2.2 with hbd | hdb
    · exact ⟨c, b, .inr hac, (show IsType2Critical P F c b from
        ⟨d, a, hac, hbd, fcb, fcd, fab, fad⟩).isCriticalEdge, .inl rfl⟩
    · exact ⟨c, d, .inr hac, (show IsType2Critical P F c d from
        ⟨b, a, hac, hdb, fcd, fcb, fad, fab⟩).isCriticalEdge, .inr hdb⟩
    · exact ⟨a, b, .inl rfl, (show IsType2Critical P F a b from
        ⟨d, c, hca, hbd, fab, fad, fcb, fcd⟩).isCriticalEdge, .inl rfl⟩
    · exact ⟨a, d, .inl rfl, (show IsType2Critical P F a d from
        ⟨b, c, hca, hdb, fad, fab, fcd, fcb⟩).isCriticalEdge, .inr hdb⟩
  have of_in : ∀ {p q r w : V}, P.Adj p q → P.Adj q r →
      F.Adj p w → F.Adj q w → F.Adj r w → (u = p ∨ u = q ∨ u = r) → v = w →
      ∃ x y : V, (u = x ∨ P.Adj u x) ∧ IsCriticalEdge P F x y ∧ (y = v ∨ P.Adj y v) := by
    rintro p q r w hpq hqr fpw fqw frw (rfl | rfl | rfl) rfl
    · exact ⟨r, v, .inr (hP.trans hpq hqr),
        (show IsType3Critical P F r v from ⟨u, q, hpq, hqr, frw, fqw, fpw⟩).isCriticalEdge,
        .inl rfl⟩
    · exact ⟨r, v, .inr hqr,
        (show IsType3Critical P F r v from ⟨p, u, hpq, hqr, frw, fqw, fpw⟩).isCriticalEdge,
        .inl rfl⟩
    · exact ⟨u, v, .inl rfl,
        (show IsType3Critical P F u v from ⟨p, q, hpq, hqr, frw, fqw, fpw⟩).isCriticalEdge,
        .inl rfl⟩
  have of_out : ∀ {p q r w : V}, P.Adj p q → P.Adj q r →
      F.Adj w p → F.Adj w q → F.Adj w r → u = w → (v = p ∨ v = q ∨ v = r) →
      ∃ x y : V, (u = x ∨ P.Adj u x) ∧ IsCriticalEdge P F x y ∧ (y = v ∨ P.Adj y v) := by
    rintro p q r w hpq hqr fwp fwq fwr rfl (rfl | rfl | rfl)
    · exact ⟨u, v, .inl rfl,
        (show IsType1Critical P F u v from ⟨q, r, hpq, hqr, fwp, fwq, fwr⟩).isCriticalEdge,
        .inl rfl⟩
    · exact ⟨u, p, .inl rfl,
        (show IsType1Critical P F u p from ⟨v, r, hpq, hqr, fwp, fwq, fwr⟩).isCriticalEdge,
        .inr hpq⟩
    · exact ⟨u, p, .inl rfl,
        (show IsType1Critical P F u p from ⟨q, v, hpq, hqr, fwp, fwq, fwr⟩).isCriticalEdge,
        .inr (hP.trans hpq hqr)⟩
  rcases mem_edgeSetEo_iff.mp (hF.mem_of_adj huv) with
    ⟨a, b, c, d, hc4, he⟩ | ⟨w, x, y, z, hclaw, he⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [of_c4 hc4 huv, of_c4 hc4.rotate.symm huv]
  · rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
        w x y z hclaw with ⟨fxw, fyw, fzw⟩ | ⟨fwx, fwy, fwz⟩ <;>
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases exists_three_chain_of_isClaw_local hP hclaw with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [of_in h1 h2 fxw fyw fzw (.inl rfl) rfl, of_in h1 h2 fxw fzw fyw (.inl rfl) rfl,
        of_in h1 h2 fyw fxw fzw (.inr (.inl rfl)) rfl,
        of_in h1 h2 fyw fzw fxw (.inr (.inr rfl)) rfl,
        of_in h1 h2 fzw fxw fyw (.inr (.inl rfl)) rfl,
        of_in h1 h2 fzw fyw fxw (.inr (.inr rfl)) rfl]
    · exact (hF.isOriented.not_adj_symm fxw huv).elim
    · exact (hF.isOriented.not_adj_symm fwx huv).elim
    · rcases exists_three_chain_of_isClaw_local hP hclaw with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [of_out h1 h2 fwx fwy fwz rfl (.inl rfl), of_out h1 h2 fwx fwz fwy rfl (.inl rfl),
        of_out h1 h2 fwy fwx fwz rfl (.inr (.inl rfl)),
        of_out h1 h2 fwy fwz fwx rfl (.inr (.inr rfl)),
        of_out h1 h2 fwz fwx fwy rfl (.inr (.inl rfl)),
        of_out h1 h2 fwz fwy fwx rfl (.inr (.inr rfl))]

/-- A single step `(a, b)` of a mixed `(Crit ⊔ P)`-walk: `IsCriticalEdge P F a b` when `isCrit`
is `true`, and `P.Adj a b` when `isCrit` is `false`. -/
def IsCriticalWalkStep (P F : Digraph V) (a b : V) (isCrit : Bool) : Prop :=
  if isCrit then IsCriticalEdge P F a b else P.Adj a b
/-- Definitional unfolding of `IsCriticalWalkStep`. -/
lemma isCriticalWalkStep_def (P F : Digraph V) (a b : V) (isCrit : Bool) :
    IsCriticalWalkStep P F a b isCrit =
      (if isCrit then IsCriticalEdge P F a b else P.Adj a b) := rfl
/-- Characterization of `IsCriticalWalkStep`. -/
@[simp, grind =] theorem isCriticalWalkStep_iff {a b : V} {isCrit : Bool} :
    IsCriticalWalkStep P F a b isCrit ↔
      if isCrit then IsCriticalEdge P F a b else P.Adj a b := .rfl

/-- A nonempty cyclic list `C : List (V × Bool)` is a closed walk in `Crit ⊔ P` if each step
from `C[i].1` to `C[(i + 1) % C.length].1` satisfies `IsCriticalWalkStep` with label `C[i].2`. -/
def IsClosedCriticalWalk (P F : Digraph V) (C : List (V × Bool)) : Prop :=
  C ≠ [] ∧ ∀ i : Fin C.length,
    IsCriticalWalkStep P F (C[i]).1 (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).1 (C[i]).2
/-- Definitional unfolding of `IsClosedCriticalWalk`. -/
lemma isClosedCriticalWalk_def (P F : Digraph V) (C : List (V × Bool)) :
    IsClosedCriticalWalk P F C = (C ≠ [] ∧ ∀ i : Fin C.length,
      IsCriticalWalkStep P F (C[i]).1 (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).1 (C[i]).2) :=
  rfl
/-- Characterization of `IsClosedCriticalWalk`. -/
@[grind =] theorem isClosedCriticalWalk_iff {C : List (V × Bool)} :
    IsClosedCriticalWalk P F C ↔ C ≠ [] ∧ ∀ i : Fin C.length,
      IsCriticalWalkStep P F (C[i]).1 (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).1 (C[i]).2 :=
  .rfl

private def IsOpenWalk (P F : Digraph V) (u v : V) : List (V × Bool) → Prop
  | [] => False
  | [(a, b)] => a = u ∧ IsCriticalWalkStep P F a v b
  | (a, b) :: (c, d) :: xs =>
    a = u ∧ IsCriticalWalkStep P F a c b ∧ IsOpenWalk P F c v ((c, d) :: xs)

private lemma isOpenWalk_append {u b v : V} {C₁ C₂ : List (V × Bool)}
    (h₁ : IsOpenWalk P F u b C₁) (h₂ : IsOpenWalk P F b v C₂) :
    IsOpenWalk P F u v (C₁ ++ C₂) := by
  induction C₁ generalizing u with
  | nil => exact h₁.elim
  | cons p xs ih =>
    rcases p with ⟨a, isc⟩
    cases xs with
    | nil =>
      cases C₂ with
      | nil => exact h₂.elim
      | cons q ys =>
        rcases q with ⟨c, d⟩
        have hhd : c = b := by cases ys <;> exact h₂.1
        exact ⟨h₁.1, hhd ▸ h₁.2, hhd ▸ h₂⟩
    | cons q ys => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

private lemma isOpenWalk_props {u v : V} {C : List (V × Bool)} (h : IsOpenWalk P F u v C) :
    ∃ hne : C ≠ [], (C[0]'(List.length_pos_of_ne_nil hne)).1 = u ∧
      (∀ i : ℕ, (hi : i + 1 < C.length) →
        IsCriticalWalkStep P F (C[i]).1 (C[i + 1]).1 (C[i]).2) ∧
      IsCriticalWalkStep P F (C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
        Nat.zero_lt_one)).1 v
        (C[C.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one)).2 := by
  induction C generalizing u with
  | nil => exact h.elim
  | cons p xs ih =>
    rcases p with ⟨a, isc⟩
    cases xs with
    | nil => exact ⟨List.cons_ne_nil _ _, h.1, fun i hi ↦ by simp at hi, h.2⟩
    | cons q ys =>
      rcases q with ⟨c, d⟩
      obtain ⟨_, _, hstep, hlast⟩ := ih h.2.2
      refine ⟨List.cons_ne_nil _ _, h.1, fun i hi ↦ ?_, hlast⟩
      cases i with
      | zero => exact h.2.1
      | succ k => exact hstep k (by simp only [List.length_cons] at hi ⊢; omega)

private lemma isClosedCriticalWalk_of_isOpenWalk_self {v : V} {C : List (V × Bool)}
    (h : IsOpenWalk P F v v C) : IsClosedCriticalWalk P F C := by
  obtain ⟨hne, hhd, hstep, hlast⟩ := isOpenWalk_props h
  refine ⟨hne, fun ⟨k, hk⟩ ↦ ?_⟩
  by_cases hi : k + 1 < C.length
  · simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hi]; exact hstep k hi
  · have hmod : (k + 1) % C.length = 0 := by
      rw [show k + 1 = C.length by omega, Nat.mod_self]
    have heq : k = C.length - 1 := by omega
    subst heq; simp only [Fin.getElem_fin, hmod, hhd]; exact hlast

/-- If `(P ⊔ F)` is not acyclic, then there exists a nonempty closed directed walk in `Crit ⊔ P`. -/
theorem exists_isClosedCriticalWalk_of_not_isAcyclic (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hcyc : ¬ (P ⊔ F).IsAcyclic) :
    ∃ C : List (V × Bool), IsClosedCriticalWalk P F C := by
  rw [Digraph.isAcyclic_iff] at hcyc; push Not at hcyc
  obtain ⟨v₀, hv₀⟩ := hcyc
  have hsingle : ∀ {a b : V}, (P ⊔ F).Adj a b → ∃ C, IsOpenWalk P F a b C := by
    rintro a b (hpab | hfab)
    · exact ⟨[(a, false)], rfl, hpab⟩
    · obtain ⟨x, y, hux, hcrit, hyv⟩ :=
        exists_critical_path_of_F_adj hP hF hno22 hno31 hno21 hfab
      rcases hux with rfl | hpx <;> rcases hyv with rfl | hpy
      · exact ⟨[(a, true)], rfl, hcrit⟩
      · exact ⟨[(a, true), (y, false)], rfl, hcrit, rfl, hpy⟩
      · exact ⟨[(a, false), (x, true)], rfl, hpx, rfl, hcrit⟩
      · exact ⟨[(a, false), (x, true), (y, false)], rfl, hpx, rfl, hcrit, rfl, hpy⟩
  have hopen : ∀ {a b : V}, Relation.TransGen (P ⊔ F).Adj a b →
      ∃ C, IsOpenWalk P F a b C := by
    intro a b ht; induction ht with
    | single hadj => exact hsingle hadj
    | tail _ hadj ih =>
      obtain ⟨C₁, hC₁⟩ := ih; obtain ⟨C₂, hC₂⟩ := hsingle hadj
      exact ⟨C₁ ++ C₂, isOpenWalk_append hC₁ hC₂⟩
  obtain ⟨C, hC⟩ := hopen hv₀
  exact ⟨C, isClosedCriticalWalk_of_isOpenWalk_self hC⟩

end CriticalPathExpansion

/-! ### 3. Claims 3-3, 3-4, and 3-5 (`claim:3-3`, `claim:3-4`, `claim:3-5`) -/

section ConsecutiveCriticalCases
variable {V : Type*} {P F : Digraph V}

private lemma incomp_of_consecutive_fadj_not_padj
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huv : F.Adj u v) (hvw : F.Adj v w) (hnuw : ¬ P.Adj u w) :
    (incomparabilityGraph P).Adj u w := by
  refine (incomparabilityGraph_adj P u w).mpr ⟨fun hEq ↦ ?_, hnuw, fun hwu ↦ ?_⟩
  · exact hF.isOriented.not_adj_symm huv (hEq ▸ hvw)
  · exact hno21 w u v ⟨hwu, huv, hvw⟩

private lemma fadj_of_type2_avoid (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u w x y : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (hxu : P.Adj x u) (hwy : P.Adj w y) (hxy : (incomparabilityGraph P).Adj x y) :
    F.Adj w u := by
  have hc := isInducedC4_incomparabilityGraph_of_adj hP hxu hwy hxy huw
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22
      x w u y hc with ⟨fxw, fuw, fuy, fxy⟩ | ⟨_, fwu, _, _⟩
  · exact (hncrit (show IsType2Critical P F u w from
      ⟨y, x, hxu, hwy, fuw, fuy, fxw, fxy⟩).isCriticalEdge).elim
  · exact fwu

private lemma case11_skewed (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType1Critical P F u v) (hvw : IsType1Critical P F v w) :
    HasSkewedObstruction P F := by
  obtain ⟨b, a, hvb, hba, huvF, _, huaF⟩ := huv
  obtain ⟨d, c, hwd, hdc, _, _, hvcF⟩ := hvw
  have huc : (incomparabilityGraph P).Adj u c := (incomparabilityGraph_adj P u c).mpr
    ⟨fun hEq ↦ hF.isOriented.not_adj_symm huvF (hEq ▸ hvcF),
      fun hpuc ↦ hno22 u c v a ⟨hpuc, hP.trans hvb hba, hvcF, huaF⟩,
      fun hpcu ↦ ((incomparabilityGraph_adj P u w).mp huw).2.2 (hP.trans (hP.trans hwd hdc) hpcu)⟩
  have hc := isClawWithCenter_incomparabilityGraph_of_adj hP hwd hdc huw.symm huc.symm
  rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
      u w d c hc with ⟨fwu, _, fcu⟩ | ⟨fuw, fud, fuc⟩
  · exact ⟨v, b, a, u, w, c, hvb, hba, hP.trans hwd hdc, huaF, fwu, hvcF, fcu⟩
  · exact (hncrit (show IsType1Critical P F u w from
      ⟨d, c, hwd, hdc, fuw, fud, fuc⟩).isCriticalEdge).elim

private lemma case21_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType2Critical P F u v) (hvw : IsType1Critical P F v w) :
    HasRegularObstruction P F := by
  obtain ⟨b, a, hau, hvb, _, _, _, habF⟩ := huv
  obtain ⟨d, c, hwd, hdc, _, _, hvcF⟩ := hvw
  have hwc : P.Adj w c := hP.trans hwd hdc
  have huw_np := ((incomparabilityGraph_adj P u w).mp huw).2.2
  have hac : (incomparabilityGraph P).Adj a c := (incomparabilityGraph_adj P a c).mpr
    ⟨fun hEq ↦ huw_np (hP.trans hwc (hEq ▸ hau)), fun hpac ↦ hno22 a c v b ⟨hpac, hvb, hvcF, habF⟩,
      fun hpca ↦ huw_np (hP.trans hwc (hP.trans hpca hau))⟩
  exact ⟨a, u, w, c, v, b, hau, hwc, hvb,
    fadj_of_type2_avoid hP hF hno22 hno21 huw hncrit hau hwc hac, hvcF, habF⟩

private lemma case22_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType2Critical P F u v) (hvw : IsType2Critical P F v w) :
    HasRegularObstruction P F := by
  obtain ⟨b, a, hau, hvb, _, _, _, habF⟩ := huv
  obtain ⟨d, c, hcv, hwd, _, _, _, hcdF⟩ := hvw
  have hcb : P.Adj c b := hP.trans hcv hvb
  have huw_np := ((incomparabilityGraph_adj P u w).mp huw).2.2
  have had : (incomparabilityGraph P).Adj a d := (incomparabilityGraph_adj P a d).mpr
    ⟨fun hEq ↦ huw_np (hP.trans hwd (hEq ▸ hau)), fun hpad ↦ hno22 a d c b ⟨hpad, hcb, hcdF, habF⟩,
      fun hpda ↦ huw_np (hP.trans hwd (hP.trans hpda hau))⟩
  exact ⟨a, u, w, d, c, b, hau, hwd, hcb,
    fadj_of_type2_avoid hP hF hno22 hno21 huw hncrit hau hwd had, hcdF, habF⟩

private lemma case31_skewed (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType3Critical P F u v) (hvw : IsType1Critical P F v w) :
    HasSkewedObstruction P F := by
  obtain ⟨b, a, hba, hau, huvF, _, hbvF⟩ := huv
  obtain ⟨d, c, hwd, hdc, _, _, hvcF⟩ := hvw
  have hbu : P.Adj b u := hP.trans hba hau
  have huw_np := ((incomparabilityGraph_adj P u w).mp huw).2.2
  have hbd : (incomparabilityGraph P).Adj b d := (incomparabilityGraph_adj P b d).mpr
    ⟨fun hEq ↦ huw_np (hP.trans hwd (hEq ▸ hbu)),
      fun hpbd ↦ hno31 b d c v ⟨hpbd, hdc, hvcF, hbvF⟩,
      fun hpdb ↦ huw_np (hP.trans hwd (hP.trans hpdb hbu))⟩
  exact ⟨w, d, c, v, b, u, hwd, hdc, hbu, hvcF, hbvF,
    fadj_of_type2_avoid hP hF hno22 hno21 huw hncrit hbu hwd hbd, huvF⟩

private lemma case32_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType3Critical P F u v) (hvw : IsType2Critical P F v w) :
    HasRegularObstruction P F := by
  obtain ⟨b, a, hba, hau, _, _, hbvF⟩ := huv
  obtain ⟨d, c, hcv, hwd, _, _, _, hcdF⟩ := hvw
  have hbu : P.Adj b u := hP.trans hba hau
  have huw_np := ((incomparabilityGraph_adj P u w).mp huw).2.2
  have hbd : (incomparabilityGraph P).Adj b d := (incomparabilityGraph_adj P b d).mpr
    ⟨fun hEq ↦ huw_np (hP.trans hwd (hEq ▸ hbu)),
      fun hpbd ↦ hno22 b d c v ⟨hpbd, hcv, hcdF, hbvF⟩,
      fun hpdb ↦ huw_np (hP.trans hwd (hP.trans hpdb hbu))⟩
  exact ⟨b, u, w, d, c, v, hbu, hwd, hcv,
    fadj_of_type2_avoid hP hF hno22 hno21 huw hncrit hbu hwd hbd, hcdF, hbvF⟩

private lemma case33_skewed (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType3Critical P F u v) (hvw : IsType3Critical P F v w) :
    HasSkewedObstruction P F := by
  obtain ⟨b, a, hba, hau, _, _, hbvF⟩ := huv
  obtain ⟨d, c, hdc, hcv, hvwF, _, hdwF⟩ := hvw
  have hdv : P.Adj d v := hP.trans hdc hcv
  have huw_np := ((incomparabilityGraph_adj P u w).mp huw).2.2
  have hbw : (incomparabilityGraph P).Adj b w := (incomparabilityGraph_adj P b w).mpr
    ⟨fun hEq ↦ huw_np (hEq ▸ hP.trans hba hau),
      fun hpbw ↦ hno22 b w d v ⟨hpbw, hdv, hdwF, hbvF⟩,
      fun hpwb ↦ huw_np (hP.trans hpwb (hP.trans hba hau))⟩
  have hc := isClawWithCenter_incomparabilityGraph_of_adj hP hba hau hbw huw
  rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
      w b a u hc with ⟨fbw, faw, fuw⟩ | ⟨_, _, fwu⟩
  · exact (hncrit (show IsType3Critical P F u w from
      ⟨b, a, hba, hau, fuw, faw, fbw⟩).isCriticalEdge).elim
  · exact ⟨b, a, u, w, d, v, hba, hau, hdv, fwu, hdwF, hbvF, hvwF⟩

/-- **Claim 3-4 (`claim:3-4`), regular cases**: in Cases 2-1, 2-2, and 3-2 for consecutive
critical edges `(u, v), (v, w)` with `uw ∈ E(incomparabilityGraph P)` and `(u, w)` non-critical,
`P + F` contains a regular obstruction. -/
theorem hasRegularObstruction_of_consecutive_critical_cases_3_4
    (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (hcase : (IsType2Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType2Critical P F u v ∧ IsType2Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType2Critical P F v w)) :
    HasRegularObstruction P F := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact case21_regular hP hF hno22 hno21 huw hncrit h1 h2
  · exact case22_regular hP hF hno22 hno21 huw hncrit h1 h2
  · exact case32_regular hP hF hno22 hno21 huw hncrit h1 h2

/-- **Claim 3-4 (`claim:3-4`), skewed cases**: in Cases 1-1, 3-1, and 3-3 for consecutive
critical edges `(u, v), (v, w)` with `uw ∈ E(incomparabilityGraph P)` and `(u, w)` non-critical,
`P + F` contains a skewed obstruction. -/
theorem hasSkewedObstruction_of_consecutive_critical_cases_3_4
    (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (hcase : (IsType1Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType3Critical P F v w)) :
    HasSkewedObstruction P F := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact case11_skewed hP hF hno22 hno31 hno21 huw hncrit h1 h2
  · exact case31_skewed hP hF hno22 hno31 hno21 huw hncrit h1 h2
  · exact case33_skewed hP hF hno22 hno31 hno21 huw hncrit h1 h2

/-- **Claim 3-4 (`claim:3-4`)**: in Cases 1-1, 2-1, 2-2, 3-1, 3-2, and 3-3 for consecutive critical
edges `(u, v), (v, w)` with `uw ∈ E(incomparabilityGraph P)` and `(u, w)` non-critical, `P + F`
contains a regular or skewed obstruction. -/
theorem hasObstruction_of_consecutive_critical_cases_3_4
    (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (hcase : (IsType1Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType2Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType2Critical P F u v ∧ IsType2Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType1Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType2Critical P F v w) ∨
      (IsType3Critical P F u v ∧ IsType3Critical P F v w)) :
    HasObstruction P F := by
  rcases hcase with h11 | h21 | h22 | h31 | h32 | h33
  · exact .inr (hasSkewedObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inl h11))
  · exact .inl (hasRegularObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno21 huw hncrit (.inl h21))
  · exact .inl (hasRegularObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno21 huw hncrit (.inr (.inl h22)))
  · exact .inr (hasSkewedObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inl h31)))
  · exact .inl (hasRegularObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno21 huw hncrit (.inr (.inr h32)))
  · exact .inr (hasSkewedObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inr h33)))

private lemma incomp_of_type3_next (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w c d : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huvF : F.Adj u v) (hdc : P.Adj d c) (hcv : P.Adj c v)
    (hdwF : F.Adj d w) : (incomparabilityGraph P).Adj u c := by
  have huv_inc := ((incomparabilityGraph_adj P u v).mp (incomp_of_fadj hF huvF)).2.1
  refine (incomparabilityGraph_adj P u c).mpr ⟨fun hEq ↦ ?_, fun hpuc ↦ ?_, fun hpcu ↦ ?_⟩
  · exact huv_inc (hEq ▸ hcv)
  · exact huv_inc (hP.trans hpuc hcv)
  · have hc := isClawWithCenter_incomparabilityGraph_of_adj hP hdc hpcu
      (incomp_of_fadj hF hdwF) huw
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
        w d c u hc with ⟨fdw, fcw, fuw⟩ | ⟨fwd, _, _⟩
    · exact hncrit (show IsType3Critical P F u w from
        ⟨d, c, hdc, hpcu, fuw, fcw, fdw⟩).isCriticalEdge
    · exact hF.isOriented.not_adj_symm hdwF fwd

private lemma type1_split_of_incomp (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v c : V} (huv : IsType1Critical P F u v) (hcv : P.Adj c v)
    (huc : (incomparabilityGraph P).Adj u c) : IsType1Critical P F u c := by
  obtain ⟨b, a, hvb, hba, _, _, huaF⟩ := huv
  have hcb : P.Adj c b := hP.trans hcv hvb
  have hc := isClawWithCenter_incomparabilityGraph_of_adj hP hcb hba huc.symm
    (incomp_of_fadj hF huaF).symm
  rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
      u c b a hc with ⟨_, _, fau⟩ | ⟨fuc, fub, fua⟩
  · exact (hF.isOriented.not_adj_symm huaF fau).elim
  · exact ⟨b, a, hcb, hba, fuc, fub, fua⟩

/-- **Claim 3-5 (`claim:3-5`), Case 1-2**: consecutive type-1 critical `(u, v)` and type-2
critical `(v, w)` yield `x` such that `(u, x)` is type-1 critical and `(x, v) ∈ P`. -/
theorem exists_split_of_type1_type2 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType1Critical P F u v) (hvw : IsType2Critical P F v w) :
    ∃ x : V, IsType1Critical P F u x ∧ P.Adj x v := by
  obtain ⟨d, c, hcv, hwd, _, _, _, hcdF⟩ := hvw
  have huv_inc := ((incomparabilityGraph_adj P u v).mp (incomp_of_fadj hF huv.f_adj)).2.1
  have huc : (incomparabilityGraph P).Adj u c := by
    refine (incomparabilityGraph_adj P u c).mpr ⟨fun hEq ↦ ?_, fun hpuc ↦ ?_, fun hpcu ↦ ?_⟩
    · exact huv_inc (hEq ▸ hcv)
    · exact huv_inc (hP.trans hpuc hcv)
    · have hc := isInducedC4_incomparabilityGraph_of_adj hP hpcu hwd (incomp_of_fadj hF hcdF) huw
      rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22
          c w u d hc with ⟨fcw, fuw, fud, fcd⟩ | ⟨_, _, _, fdc⟩
      · exact hncrit (show IsType2Critical P F u w from
          ⟨d, c, hpcu, hwd, fuw, fud, fcw, fcd⟩).isCriticalEdge
      · exact hF.isOriented.not_adj_symm hcdF fdc
  exact ⟨c, type1_split_of_incomp hP hF hno31 hno21 huv hcv huc, hcv⟩

/-- **Claim 3-5 (`claim:3-5`), Case 1-3**: consecutive type-1 critical `(u, v)` and type-3
critical `(v, w)` yield `x` such that `(u, x)` is type-1 critical and `(x, v) ∈ P`. -/
theorem exists_split_of_type1_type3 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType1Critical P F u v) (hvw : IsType3Critical P F v w) :
    ∃ x : V, IsType1Critical P F u x ∧ P.Adj x v := by
  obtain ⟨d, c, hdc, hcv, _, _, hdwF⟩ := hvw
  have huc := incomp_of_type3_next hP hF hno31 hno21 huw hncrit huv.f_adj hdc hcv hdwF
  exact ⟨c, type1_split_of_incomp hP hF hno31 hno21 huv hcv huc, hcv⟩

/-- **Claim 3-5 (`claim:3-5`), Case 2-3**: consecutive type-2 critical `(u, v)` and type-3
critical `(v, w)` yield `x` such that `(u, x)` is type-2 critical and `(x, v) ∈ P`. -/
theorem exists_split_of_type2_type3 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v w : V} (huw : (incomparabilityGraph P).Adj u w) (hncrit : ¬ IsCriticalEdge P F u w)
    (huv : IsType2Critical P F u v) (hvw : IsType3Critical P F v w) :
    ∃ x : V, IsType2Critical P F u x ∧ P.Adj x v := by
  obtain ⟨b, a, hau, hvb, huvF, _, _, habF⟩ := huv
  obtain ⟨d, c, hdc, hcv, _, _, hdwF⟩ := hvw
  have huc := incomp_of_type3_next hP hF hno31 hno21 huw hncrit huvF hdc hcv hdwF
  have hcb : P.Adj c b := hP.trans hcv hvb
  have hc := isInducedC4_incomparabilityGraph_of_adj hP hau hcb (incomp_of_fadj hF habF) huc
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22
      a c u b hc with ⟨fac, fuc, fub, fab⟩ | ⟨_, _, _, fba⟩
  · exact ⟨c, ⟨b, a, hau, hcb, fuc, fub, fac, fab⟩, hcv⟩
  · exact (hF.isOriented.not_adj_symm habF fba).elim

private lemma consec_crit_split (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoObs : ¬ HasObstruction P F) {u v w : V} (huw : (incomparabilityGraph P).Adj u w)
    (hncrit : ¬ IsCriticalEdge P F u w) (huv : IsCriticalEdge P F u v)
    (hvw : IsCriticalEdge P F v w) : ∃ c : V, IsCriticalEdge P F u c ∧ P.Adj c v := by
  rcases huv with h01 | h02 | h03 <;> rcases hvw with h11 | h12 | h13
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inl ⟨h01, h11⟩))).elim
  · obtain ⟨c, hc, hcv⟩ := exists_split_of_type1_type2 hP hF hno22 hno31 hno21 huw hncrit h01 h12
    exact ⟨c, hc.isCriticalEdge, hcv⟩
  · obtain ⟨c, hc, hcv⟩ := exists_split_of_type1_type3 hP hF hno31 hno21 huw hncrit h01 h13
    exact ⟨c, hc.isCriticalEdge, hcv⟩
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inl ⟨h02, h11⟩)))).elim
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inr (.inl ⟨h02, h12⟩))))).elim
  · obtain ⟨c, hc, hcv⟩ := exists_split_of_type2_type3 hP hF hno22 hno31 hno21 huw hncrit h02 h13
    exact ⟨c, hc.isCriticalEdge, hcv⟩
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inr (.inr (.inl ⟨h03, h11⟩)))))).elim
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inr (.inr (.inr (.inl ⟨h03, h12⟩))))))).elim
  · exact (hnoObs (hasObstruction_of_consecutive_critical_cases_3_4
      hP hF hno22 hno31 hno21 huw hncrit (.inr (.inr (.inr (.inr (.inr ⟨h03, h13⟩))))))).elim

end ConsecutiveCriticalCases

/-! ### 4. Lemma 13 (`lemma:recognition:3`): Acyclicity iff No Obstructions -/

section Lemma13
variable {V : Type*} {P F : Digraph V} {v₀ v₁ v₂ v₃ v₄ v₅ : V}

/-- If `P + F` avoids forbidden $\mathbf{2+2}$ and $\mathbf{2+1}$ and contains a regular
obstruction, then `P ⊔ F` contains a cycle. -/
theorem IsRegularObstruction.not_isAcyclic_sup (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) : ¬ (P ⊔ F).IsAcyclic := by
  obtain ⟨hf52, _, _, hf14, _, _, hf30, _, _⟩ := hobs.extra_edges hP hF hno22 hno21
  exact fun hacyc ↦ hacyc v₀ ((((((Relation.TransGen.single (.inl hobs.1)).tail (.inr hf14)).tail
    (.inl hobs.2.2.1)).tail (.inr hf52)).tail (.inl hobs.2.1)).tail (.inr hf30))

/-- If `P + F` avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$ and contains a
skewed obstruction, then `P ⊔ F` contains a cycle. -/
theorem IsSkewedObstruction.not_isAcyclic_sup (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : IsSkewedObstruction P F v₀ v₁ v₂ v₃ v₄ v₅) : ¬ (P ⊔ F).IsAcyclic := by
  obtain ⟨_, _, hf15, _, hf30, _⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  exact fun hacyc ↦ hacyc v₀ ((((Relation.TransGen.single (.inl hobs.1)).tail (.inr hf15)).tail
    (.inr hobs.2.2.2.2.2.2)).tail (.inr hf30))

/-- If `P + F` avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$ and contains an
obstruction, then `P ⊔ F` contains a cycle. -/
theorem HasObstruction.not_isAcyclic_sup (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hobs : HasObstruction P F) : ¬ (P ⊔ F).IsAcyclic := by
  rcases hobs with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
  exacts [h.not_isAcyclic_sup hP hF hno22 hno21, h.not_isAcyclic_sup hP hF hno22 hno31 hno21]

private def numCrit {V : Type*} (C : List (V × Bool)) : ℕ := C.countP (·.2)

private def numConsecCritPairs {V : Type*} (C : List (V × Bool)) : ℕ :=
  (C.zipWith (fun a b : V × Bool ↦ a.2 && b.2) (C.rotate 1)).count true

private lemma numConsecCritPairs_rotate {V : Type*} (C : List (V × Bool)) (n : ℕ) :
    numConsecCritPairs (C.rotate n) = numConsecCritPairs C := by
  have hz : (C.rotate n).zipWith (fun a b : V × Bool ↦ a.2 && b.2) ((C.rotate n).rotate 1) =
      (C.zipWith (fun a b : V × Bool ↦ a.2 && b.2) (C.rotate 1)).rotate n := by
    rw [List.rotate_rotate, Nat.add_comm n 1, ← List.rotate_rotate,
      ← List.zipWith_rotate_distrib _ _ _ n (List.length_rotate C 1).symm]
  rw [numConsecCritPairs, hz]; exact (List.rotate_perm _ n).count_eq _

private lemma numConsecCritPairs_contract_false {V : Type*} (u v w : V) (b₂ : Bool)
    (xs : List (V × Bool)) :
    numConsecCritPairs ((u, false) :: (w, b₂) :: xs) =
      numConsecCritPairs ((u, false) :: (v, false) :: (w, b₂) :: xs) := by
  simp [numConsecCritPairs]

private lemma numConsecCritPairs_insert_false {V : Type*} (u c v w : V) (b₂ : Bool)
    (xs : List (V × Bool)) :
    numConsecCritPairs ((u, true) :: (c, false) :: (v, true) :: (w, b₂) :: xs) + 1 =
      numConsecCritPairs ((u, true) :: (v, true) :: (w, b₂) :: xs) := by
  simp [numConsecCritPairs]

private lemma isClosedCriticalWalk_rotate {P F : Digraph V} {C : List (V × Bool)}
    (h : IsClosedCriticalWalk P F C) (n : ℕ) : IsClosedCriticalWalk P F (C.rotate n) := by
  refine ⟨mt List.rotate_eq_nil_iff.mp h.1, fun ⟨k, hk⟩ ↦ ?_⟩
  have hlen : (C.rotate n).length = C.length := List.length_rotate C n
  have hpos : 0 < C.length := List.length_pos_of_ne_nil h.1
  have h1 : (C.rotate n)[k] = C[(k + n) % C.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate C n k hk
  have h2 : (C.rotate n)[(k + 1) % (C.rotate n).length]'(Nat.mod_lt _ (by omega)) =
      C[((k + 1) % (C.rotate n).length + n) % C.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate C n ((k + 1) % (C.rotate n).length) (Nat.mod_lt _ (by omega))
  have hidx : ((k + 1) % (C.rotate n).length + n) % C.length =
      ((k + n) % C.length + 1) % C.length := by
    rw [hlen, Nat.mod_add_mod, Nat.add_right_comm, ← Nat.mod_add_mod]
  simp only [Fin.getElem_fin, h1, h2]
  have hs := h.2 ⟨(k + n) % C.length, Nat.mod_lt _ hpos⟩
  simp only [Fin.getElem_fin, hidx] at hs ⊢; exact hs

private lemma three_le_length_of_isClosedCriticalWalk (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P)) {C : List (V × Bool)}
    (h : IsClosedCriticalWalk P F C) : 3 ≤ C.length := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil h.1
  by_contra hlt
  rcases (by omega : C.length = 1 ∨ C.length = 2) with hlen1 | hlen2
  · have hs := h.2 ⟨0, by omega⟩
    have hm : (0 + 1) % C.length = 0 := by rw [hlen1, Nat.mod_self]
    simp only [Fin.getElem_fin, hm, isCriticalWalkStep_iff] at hs
    cases hc : (C[0]'(by omega)).2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs; exact hP.not_adj_self _ hs
    · simp only [hc, ↓reduceIte] at hs; exact hF.isLoopless.not_adj_self _ hs.f_adj
  · have hs0 := h.2 ⟨0, by omega⟩; have hs1 := h.2 ⟨1, by omega⟩
    have hm0 : (0 + 1) % C.length = 1 := by rw [hlen2]
    have hm1 : (1 + 1) % C.length = 0 := by rw [hlen2, Nat.mod_self]
    simp only [Fin.getElem_fin, hm0, hm1, isCriticalWalkStep_iff] at hs0 hs1
    cases hc0 : (C[0]'(by omega)).2 <;> cases hc1 : (C[1]'(by omega)).2 <;>
      simp only [hc0, hc1, Bool.false_eq_true, ↓reduceIte] at hs0 hs1
    · exact hP.not_adj_symm hs0 hs1
    · exact ((incomparabilityGraph_adj P _ _).mp (incomp_of_fadj hF hs1.f_adj)).2.2 hs0
    · exact ((incomparabilityGraph_adj P _ _).mp (incomp_of_fadj hF hs0.f_adj)).2.2 hs1
    · exact hF.isOriented.not_adj_symm hs0.f_adj hs1.f_adj

private lemma isClosedCriticalWalk_contract {x₀ x₀' x₁ x₂ : V × Bool} {xs : List (V × Bool)}
    (h : IsClosedCriticalWalk P F (x₀ :: x₁ :: x₂ :: xs)) (hfst : x₀'.1 = x₀.1)
    (hstep : IsCriticalWalkStep P F x₀'.1 x₂.1 x₀'.2) :
    IsClosedCriticalWalk P F (x₀' :: x₂ :: xs) := by
  refine ⟨List.cons_ne_nil _ _, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases k with _ | k
  · simpa [Nat.mod_eq_of_lt (by simp only [List.length_cons] at hk ⊢; omega)] using hstep
  · have ho := h.2 ⟨k + 2, by simp only [List.length_cons] at hk ⊢; omega⟩
    by_cases hlast : k + 2 < (x₀' :: x₂ :: xs).length
    · have hm1 : (k + 1 + 1) % (x₀' :: x₂ :: xs).length = k + 2 := Nat.mod_eq_of_lt hlast
      have hm2 : (k + 2 + 1) % (x₀ :: x₁ :: x₂ :: xs).length = k + 3 :=
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlast ⊢; omega)
      simp only [Fin.getElem_fin, hm1, hm2, List.getElem_cons_succ] at ho ⊢; exact ho
    · have heq : k + 1 + 1 = (x₀' :: x₂ :: xs).length := by
        simp only [List.length_cons] at hk hlast ⊢; omega
      have hm1 : (k + 1 + 1) % (x₀' :: x₂ :: xs).length = 0 := by rw [heq, Nat.mod_self]
      have hm2 : (k + 2 + 1) % (x₀ :: x₁ :: x₂ :: xs).length = 0 := by
        rw [show k + 2 + 1 = (x₀ :: x₁ :: x₂ :: xs).length by
          simp only [List.length_cons] at heq ⊢; omega, Nat.mod_self]
      simp only [Fin.getElem_fin, hm1, hm2, List.getElem_cons_zero, List.getElem_cons_succ,
        hfst] at ho ⊢; exact ho

private lemma isClosedCriticalWalk_insert {x₀ x₁ x₂ : V × Bool} {xs : List (V × Bool)} {c : V}
    (h : IsClosedCriticalWalk P F (x₀ :: x₁ :: x₂ :: xs))
    (hc1 : IsCriticalWalkStep P F x₀.1 c x₀.2) (hc2 : P.Adj c x₁.1) :
    IsClosedCriticalWalk P F (x₀ :: (c, false) :: x₁ :: x₂ :: xs) := by
  refine ⟨List.cons_ne_nil _ _, fun ⟨k, hk⟩ ↦ ?_⟩
  rcases k with _ | _ | k
  · simpa [Nat.mod_eq_of_lt (by simp only [List.length_cons] at hk ⊢; omega)] using hc1
  · have hm : (1 + 1) % (x₀ :: (c, false) :: x₁ :: x₂ :: xs).length = 2 :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons] at hk ⊢; omega)
    simp only [Fin.getElem_fin, hm, List.getElem_cons_succ, List.getElem_cons_zero]; exact hc2
  · have ho := h.2 ⟨k + 1, by simp only [List.length_cons] at hk ⊢; omega⟩
    by_cases hlast : k + 3 < (x₀ :: (c, false) :: x₁ :: x₂ :: xs).length
    · have hm1 : (k + 2 + 1) % (x₀ :: (c, false) :: x₁ :: x₂ :: xs).length = k + 3 :=
        Nat.mod_eq_of_lt hlast
      have hm2 : (k + 1 + 1) % (x₀ :: x₁ :: x₂ :: xs).length = k + 2 :=
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at hlast ⊢; omega)
      simp only [Fin.getElem_fin, hm1, hm2, List.getElem_cons_succ] at ho ⊢; exact ho
    · have heq : k + 2 + 1 = (x₀ :: (c, false) :: x₁ :: x₂ :: xs).length := by
        simp only [List.length_cons] at hk hlast ⊢; omega
      have hm1 : (k + 2 + 1) % (x₀ :: (c, false) :: x₁ :: x₂ :: xs).length = 0 := by
        rw [heq, Nat.mod_self]
      have hm2 : (k + 1 + 1) % (x₀ :: x₁ :: x₂ :: xs).length = 0 := by
        rw [show k + 1 + 1 = (x₀ :: x₁ :: x₂ :: xs).length by
          simp only [List.length_cons] at heq ⊢; omega, Nat.mod_self]
      simp only [Fin.getElem_fin, hm1, hm2, List.getElem_cons_zero, List.getElem_cons_succ] at ho ⊢
      exact ho

private lemma exists_altCycle_of_no_consec_eq {C : List (V × Bool)}
    (h : IsClosedCriticalWalk P F C) (h3 : 3 ≤ C.length)
    (hne : ∀ i : Fin C.length,
      (C[i]).2 ≠ (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).2) :
    ∃ (k : ℕ) (a b : Fin k → V), 2 ≤ k ∧ IsAlternatingCycle P F k a b := by
  have alt_of : ∀ {D : List (V × Bool)}, IsClosedCriticalWalk P F D → (hD3 : 3 ≤ D.length) →
      (∀ i : Fin D.length, (D[i]).2 ≠ (D[(i.1 + 1) % D.length]'(Nat.mod_lt _ i.pos)).2) →
      (D[0]'(by omega)).2 = false →
      ∃ (k : ℕ) (a b : Fin k → V), 2 ≤ k ∧ IsAlternatingCycle P F k a b := by
    intro D hD hD3 hDne hD0
    have hpat : ∀ j : ℕ, (hj : j < D.length) → (D[j]).2 = decide (j % 2 = 1) := by
      intro j; induction j with
      | zero => intro _; simpa using hD0
      | succ j ih =>
        intro hj; have hstep := hDne ⟨j, by omega⟩
        simp only [Nat.mod_eq_of_lt hj, Fin.getElem_fin, ih (by omega)] at hstep
        cases hbj : (D[j + 1]).2 <;> simp [hbj] at hstep ⊢ <;> omega
    have heven : D.length % 2 = 0 := by
      have hlast := hDne ⟨D.length - 1, by omega⟩
      have hmod : (D.length - 1 + 1) % D.length = 0 := by
        rw [show D.length - 1 + 1 = D.length by omega, Nat.mod_self]
      simp only [Fin.getElem_fin, hmod, hD0, hpat (D.length - 1) (by omega)] at hlast
      by_contra hodd; simp [show (D.length - 1) % 2 = 0 by omega] at hlast
    let k := D.length / 2
    have hk2 : 2 ≤ k := by omega
    have hlen : D.length = 2 * k := by omega
    refine ⟨k, fun i ↦ (D[2 * i.1]'(by omega)).1, fun i ↦ (D[2 * i.1 + 1]'(by omega)).1,
      hk2, hk2, fun i ↦ ⟨?_, ?_⟩⟩
    · have hs := hD.2 ⟨2 * i.1, by omega⟩
      have hm : (2 * i.1 + 1) % D.length = 2 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hb : (D[2 * i.1]'(by omega)).2 = false := by
        rw [hpat (2 * i.1) (by omega)]; simp
      simpa [hm, hb] using hs
    · have hs := hD.2 ⟨2 * i.1 + 1, by omega⟩
      have hm : (2 * i.1 + 1 + 1) % D.length = 2 * ((i.1 + 1) % k) := by
        rw [show 2 * i.1 + 1 + 1 = 2 * (i.1 + 1) by omega, hlen, Nat.mul_mod_mul_left]
      have hb : (D[2 * i.1 + 1]'(by omega)).2 = true := by
        rw [hpat (2 * i.1 + 1) (by omega)]; simp
      simpa [hm, hb] using (by simpa [hm, hb] using hs : IsCriticalEdge P F _ _).f_adj
  cases hc0 : (C[0]'(by omega)).2
  · exact alt_of h h3 hne hc0
  · refine alt_of (isClosedCriticalWalk_rotate h 1) (by simpa using h3) (fun ⟨k, hk⟩ ↦ ?_) ?_
    · have hlen : (C.rotate 1).length = C.length := List.length_rotate C 1
      have h1 : (C.rotate 1)[k] = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C 1 k hk
      have h2 : (C.rotate 1)[(k + 1) % (C.rotate 1).length]'(Nat.mod_lt _ (by omega)) =
          C[((k + 1) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
        have hg := List.getElem_rotate C 1 ((k + 1) % (C.rotate 1).length) (Nat.mod_lt _ (by omega))
        have hidx : ((k + 1) % (C.rotate 1).length + 1) % C.length =
            ((k + 1) % C.length + 1) % C.length := by rw [hlen, Nat.mod_add_mod]
        simp only [hidx] at hg; exact hg
      simp only [Fin.getElem_fin, h1, h2]
      exact hne ⟨(k + 1) % C.length, Nat.mod_lt _ (by omega)⟩
    · have h1 : (C.rotate 1)[0]'(by simpa using by omega) =
          C[1 % C.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C 1 0 (by simpa using by omega)
      have hne0 := hne ⟨0, by omega⟩
      simp only [Fin.getElem_fin, hc0, zero_add] at hne0
      rw [h1]; cases hc1 : (C[1 % C.length]'(Nat.mod_lt _ (by omega))).2 <;> simp_all

private lemma not_isClosedCriticalWalk (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoObs : ¬ HasObstruction P F) (C : List (V × Bool)) (hC : IsClosedCriticalWalk P F C) :
    False := by
  have hwf : WellFounded (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  suffices h : ∀ m : ℕ × ℕ × ℕ, ∀ C : List (V × Bool),
      (numCrit C, numConsecCritPairs C, C.length) = m → IsClosedCriticalWalk P F C → False from
    h _ C rfl hC
  intro m; induction m using hwf.induction with | h m ih =>
  intro C hm hC
  have h3 : 3 ≤ C.length := three_le_length_of_isClosedCriticalWalk hP hF hC
  by_cases hconsec : ∃ i : Fin C.length,
      (C[i]).2 = (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).2
  · obtain ⟨idx, hidx⟩ := hconsec
    let C₁ := C.rotate idx.1
    have hC₁ : IsClosedCriticalWalk P F C₁ := isClosedCriticalWalk_rotate hC idx.1
    have hnc : numCrit C₁ = numCrit C := (List.rotate_perm C idx.1).countP_eq _
    have hncc : numConsecCritPairs C₁ = numConsecCritPairs C := numConsecCritPairs_rotate C idx.1
    have hlen : C₁.length = C.length := List.length_rotate C idx.1
    have h01 : (C₁[0]'(by omega)).2 = (C₁[1]'(by omega)).2 := by
      have g0 : C₁[0]'(by omega) = C[(0 + idx.1) % C.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C idx.1 0 _
      have g1 : C₁[1]'(by omega) = C[(1 + idx.1) % C.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C idx.1 1 _
      have hidx' : C[(0 + idx.1) % C.length]'(Nat.mod_lt _ (by omega)) = C[idx] := by
        congr 1; simp [Nat.mod_eq_of_lt idx.2]
      have hidx'' : C[(1 + idx.1) % C.length]'(Nat.mod_lt _ (by omega)) =
          C[(idx.1 + 1) % C.length]'(Nat.mod_lt _ idx.pos) := by
        congr 1; rw [Nat.add_comm]
      rw [g0, g1, hidx', hidx'']; exact hidx
    match hmatch : C₁ with
    | [] | [_] | [_, _] => simp [hmatch] at hlen; omega
    | (u, b₀) :: (v, b₁) :: (w, b₂) :: xs =>
      simp only [hmatch, List.getElem_cons_zero, List.getElem_cons_succ] at h01
      subst h01; rw [hmatch] at hC₁ hnc hncc hlen
      have hs0 := hC₁.2 ⟨0, by simp⟩; have hs1 := hC₁.2 ⟨1, by simp⟩
      have hm0 : (0 + 1) % ((u, b₀) :: (v, b₀) :: (w, b₂) :: xs).length = 1 :=
        Nat.mod_eq_of_lt (by simp)
      have hm1 : (1 + 1) % ((u, b₀) :: (v, b₀) :: (w, b₂) :: xs).length = 2 :=
        Nat.mod_eq_of_lt (by simp)
      simp only [Fin.getElem_fin, hm0, hm1, List.getElem_cons_zero, List.getElem_cons_succ,
        isCriticalWalkStep_iff] at hs0 hs1
      cases b₀
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs0 hs1
        let C' : List (V × Bool) := (u, false) :: (w, b₂) :: xs
        have hm_nc : numCrit C' = numCrit C := by rw [← hnc]; simp [C', numCrit]
        have hm_ncc : numConsecCritPairs C' = numConsecCritPairs C := by
          rw [← hncc]; exact numConsecCritPairs_contract_false u v w b₂ xs
        have hm_len : C'.length < C.length := by rw [← hlen]; simp [C']
        exact ih _
          (by rw [← hm, ← hm_nc, ← hm_ncc]; exact Prod.Lex.right _ (Prod.Lex.right _ hm_len))
          C' rfl (isClosedCriticalWalk_contract hC₁ (x₀' := (u, false)) rfl (hP.trans hs0 hs1))
      · simp only [↓reduceIte] at hs0 hs1
        by_cases hpuw : P.Adj u w
        · let C' : List (V × Bool) := (u, false) :: (w, b₂) :: xs
          have hm_nc : numCrit C' < numCrit C := by
            rw [← hnc]; simp only [C', numCrit, List.countP_cons, Bool.false_eq_true, ↓reduceIte,
              add_zero]; omega
          exact ih _ (hm ▸ Prod.Lex.left _ _ hm_nc) C' rfl
            (isClosedCriticalWalk_contract hC₁ (x₀' := (u, false)) rfl hpuw)
        · by_cases hcuw : IsCriticalEdge P F u w
          · let C' : List (V × Bool) := (u, true) :: (w, b₂) :: xs
            have hm_nc : numCrit C' < numCrit C := by
              rw [← hnc]; simp only [C', numCrit, List.countP_cons, ↓reduceIte]; omega
            exact ih _ (hm ▸ Prod.Lex.left _ _ hm_nc) C' rfl
              (isClosedCriticalWalk_contract hC₁ (x₀' := (u, true)) rfl hcuw)
          · have huw := incomp_of_consecutive_fadj_not_padj hF hno21 hs0.f_adj hs1.f_adj hpuw
            obtain ⟨c, huc, hcv⟩ :=
              consec_crit_split hP hF hno22 hno31 hno21 hnoObs huw hcuw hs0 hs1
            let C' : List (V × Bool) := (u, true) :: (c, false) :: (v, true) :: (w, b₂) :: xs
            have hm_nc : numCrit C' = numCrit C := by rw [← hnc]; simp [C', numCrit]
            have hm_ncc : numConsecCritPairs C' < numConsecCritPairs C := by
              dsimp [C']; rw [← hncc, ← numConsecCritPairs_insert_false u c v w b₂ xs]; omega
            exact ih _ (by rw [← hm, ← hm_nc]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hm_ncc))
              C' rfl (isClosedCriticalWalk_insert hC₁ huc hcv)
  · push Not at hconsec
    obtain ⟨k, a, b, hk, halt⟩ := exists_altCycle_of_no_consec_eq hC h3 hconsec
    exact not_isAlternatingCycle_of_not_hasRegularObstruction
      hP hF hno22 hno21 (fun h ↦ hnoObs (.inl h)) hk ⟨a, b, halt⟩

/-- **Claim 3-3 (`claim:3-3`)**: in a shortest closed critical walk `(u, true) :: (v, true) ::
(w, b₂) :: xs`, the chord `(u, w)` cannot be a critical edge. -/
theorem not_isCriticalEdge_of_shortest_closedCriticalWalk {u v w : V} {b₂ : Bool}
    {xs : List (V × Bool)} (hC : IsClosedCriticalWalk P F ((u, true) :: (v, true) :: (w, b₂) :: xs))
    (hmin : ∀ C' : List (V × Bool), IsClosedCriticalWalk P F C' →
      ((u, true) :: (v, true) :: (w, b₂) :: xs).length ≤ C'.length) :
    ¬ IsCriticalEdge P F u w := fun hcuw ↦ by
  have hle := hmin ((u, true) :: (w, b₂) :: xs)
    (isClosedCriticalWalk_contract hC (x₀' := (u, true)) rfl hcuw)
  simp only [List.length_cons] at hle; omega

/-- **Lemma 13 (`lemma:recognition:3`)**: when `F` is an orientation of `edgeSetEo P` and `P + F`
avoids forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$, the digraph `P ⊔ F` is
acyclic if and only if `P + F` contains no regular or skewed obstructions. -/
theorem isAcyclic_sup_iff_not_hasObstruction (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    (P ⊔ F).IsAcyclic ↔ ¬ HasObstruction P F := by
  refine ⟨fun hacyc hobs ↦ hobs.not_isAcyclic_sup hP hF hno22 hno31 hno21 hacyc, fun hnoObs ↦ ?_⟩
  by_contra hcyc
  obtain ⟨C, hC⟩ :=
    exists_isClosedCriticalWalk_of_not_isAcyclic hP hF hno22 hno31 hno21 hcyc
  exact not_isClosedCriticalWalk hP hF hno22 hno31 hno21 hnoObs C hC

end Lemma13

end Papers.arxiv_1907_07845
