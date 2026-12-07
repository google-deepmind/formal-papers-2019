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

/-!
# Linear-Semiorders: Removing Regular Obstructions (Section 4, Part 2b)

Formalization of the regular-obstruction removal step for Lemma 17 (`lemma:recognition:4`) and
Phase 1 of Algorithm 3 (`algo:lemma4`) in Section 4 of Asahi Takaoka, *"Linear-semiorders and
their incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Bases, fronts, and arc reversal (`claim:for base and fronts`)**: `IsRegularFront`,
   `IsSkewedFront`, `base_and_front_edges_mem_F`, `reverseArcSet`, `reverseArcFinset`,
   `IsEdgeSetOrientation_reverseArcSet`, `regFrontDigraph`, and `regStep`.
2. **Preservation of forbidden-configuration avoidance (`claim:Lemma4:A:2+2`, `A:3+1`, `A:2+1`)**:
   `regStep_not_isForbiddenTwoPlusTwo`, `regStep_not_isForbiddenThreePlusOne`, and
   `regStep_not_isForbiddenTwoPlusOne`.
3. **Obstruction preservation and base removal (`claim:Lemma4:A:obstruction`, `A:remove`)**:
   `regStep_no_new_regular` and `regStep_removes_base`.
4. **Phase 1 of Algorithm 3 (`algo:lemma4`)**: `algo3RegEdges`, `algo3RegEdges_eq`,
   `algo3RemoveRegularOn`, `algo3RemoveRegular`, and `algo3RemoveRegular_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

open Finset

/-! ### 1. Bases, Fronts, and Arc-Set Reversal -/

section BasesFrontsAndReversal
variable {V : Type*} {P F : Digraph V} {E : Set (Sym2 V)}

/-- `(x, y)` is a front of a regular obstruction of `P + F` with base `(u, v)`. -/
def IsRegularFront (P F : Digraph V) (u v x y : V) : Prop :=
  ∃ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F u v v₂ v₃ v₄ v₅ ∧
    ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃) ∨ (x = v₄ ∧ y = v₂) ∨ (x = v₅ ∧ y = v₂))
lemma isRegularFront_def (P F : Digraph V) (u v x y : V) : IsRegularFront P F u v x y =
    (∃ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F u v v₂ v₃ v₄ v₅ ∧
      ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃) ∨ (x = v₄ ∧ y = v₂) ∨ (x = v₅ ∧ y = v₂))) := rfl
@[simp, grind =] theorem isRegularFront_iff {u v x y : V} : IsRegularFront P F u v x y ↔
    ∃ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F u v v₂ v₃ v₄ v₅ ∧
      ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃) ∨ (x = v₄ ∧ y = v₂) ∨ (x = v₅ ∧ y = v₂)) := .rfl

/-- `(x, y)` is a front of a skewed obstruction of `P + F` with base `(u, v)`. -/
def IsSkewedFront (P F : Digraph V) (u v x y : V) : Prop :=
  ∃ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F u v v₂ v₃ v₄ v₅ ∧
    ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃))
lemma isSkewedFront_def (P F : Digraph V) (u v x y : V) : IsSkewedFront P F u v x y =
    (∃ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F u v v₂ v₃ v₄ v₅ ∧
      ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃))) := rfl
@[simp, grind =] theorem isSkewedFront_iff {u v x y : V} : IsSkewedFront P F u v x y ↔
    ∃ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F u v v₂ v₃ v₄ v₅ ∧
      ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃)) := .rfl

/-- A regular front with base `(u, v)` forces `(u, v) ∈ P`. -/
theorem IsRegularFront.padj {u v x y : V} (h : IsRegularFront P F u v x y) : P.Adj u v :=
  let ⟨_, _, _, _, hobs, _⟩ := h; hobs.1
/-- A skewed front with base `(u, v)` forces `(u, v) ∈ P`. -/
theorem IsSkewedFront.padj {u v x y : V} (h : IsSkewedFront P F u v x y) : P.Adj u v :=
  let ⟨_, _, _, _, hobs, _⟩ := h; hobs.1
/-- A skewed front `(x, y)` lies in `F`. -/
theorem IsSkewedFront.adj {u v x y : V} (h : IsSkewedFront P F u v x y) : F.Adj x y := by
  rcases h with ⟨_, _, _, _, hobs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [hobs.2.2.2.2.1, hobs.2.2.2.2.2.2]
/-- Under no forbidden $\mathbf{2+2}$ or $\mathbf{2+1}$, a regular front `(x, y)` lies in `F`. -/
theorem IsRegularFront.adj (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v x y : V} (h : IsRegularFront P F u v x y) : F.Adj x y := by
  rcases h with ⟨_, _, _, _, hobs, hxy⟩
  obtain ⟨f52, f53, f42, -⟩ := hobs.extra_edges hP hF hno22 hno21
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hobs.2.2.2.2.1, f53, f42, f52]

/-- **Claim `claim:for base and fronts`**, regular case: if `(x, y)` is a regular front with
base `(u, v)`, then `(u, x), (v, x), (y, u), (y, v) ∈ F`. -/
theorem IsRegularFront.base_edges (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v x y : V} (h : IsRegularFront P F u v x y) :
    F.Adj u x ∧ F.Adj v x ∧ F.Adj y u ∧ F.Adj y v := by
  rcases h with ⟨_, _, _, _, hobs, hxy⟩
  obtain ⟨_, _, _, f14, f15, f04, f30, f31, f20⟩ := hobs.extra_edges hP hF hno22 hno21
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨f04, f14, f30, f31⟩, ⟨hobs.2.2.2.2.2, f15, f30, f31⟩,
    ⟨f04, f14, f20, hobs.2.2.2.1⟩, ⟨hobs.2.2.2.2.2, f15, f20, hobs.2.2.2.1⟩]

/-- **Claim `claim:for base and fronts`**, skewed case: if `(x, y)` is a skewed front with
base `(u, v)`, then `(u, x), (v, x), (y, u), (y, v) ∈ F`. -/
theorem IsSkewedFront.base_edges (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v x y : V} (h : IsSkewedFront P F u v x y) :
    F.Adj u x ∧ F.Adj v x ∧ F.Adj y u ∧ F.Adj y v := by
  rcases h with ⟨_, _, _, _, hobs, hxy⟩
  obtain ⟨_, f14, f15, f04, f30, f31⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨f04, f14, f30, f31⟩, ⟨hobs.2.2.2.2.2.1, f15, f30, f31⟩]

/-- **Claim `claim:for base and fronts`**: if `(u, v) ∈ P` is the base of a regular or skewed
obstruction and `(x, y) ∈ F` is its front, then `(u, x), (v, x), (y, u), (y, v) ∈ F`. -/
theorem base_and_front_edges_mem_F (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v x y : V} (h : IsRegularFront P F u v x y ∨ IsSkewedFront P F u v x y) :
    F.Adj u x ∧ F.Adj v x ∧ F.Adj y u ∧ F.Adj y v :=
  h.elim (fun hr ↦ hr.base_edges hP hF hno22 hno21)
    (fun hs ↦ hs.base_edges hP hF hno22 hno31 hno21)

/-- Orientation `(F \ A) ∪ A⁻¹` obtained from `F` by reversing every arc in `A`. -/
def reverseArcSet (F A : Digraph V) : Digraph V where
  Adj x y := (F.Adj x y ∧ ¬ A.Adj x y) ∨ A.Adj y x
lemma reverseArcSet_def (F A : Digraph V) :
    reverseArcSet F A = ⟨fun x y ↦ (F.Adj x y ∧ ¬ A.Adj x y) ∨ A.Adj y x⟩ := rfl
@[simp, grind =] theorem reverseArcSet_adj {F A : Digraph V} {x y : V} :
    (reverseArcSet F A).Adj x y ↔ (F.Adj x y ∧ ¬ A.Adj x y) ∨ A.Adj y x := .rfl

/-- Reversing a subdigraph `A ≤ F` preserves being an orientation of `E`. -/
theorem IsEdgeSetOrientation_reverseArcSet {F A : Digraph V} (hAF : A ≤ F)
    (hF : IsEdgeSetOrientation F E) : IsEdgeSetOrientation (reverseArcSet F A) E := by
  refine ⟨fun x y hxy hyx ↦ ?_, fun x y ↦ ⟨fun hm ↦ ?_, fun hd ↦ ?_⟩⟩
  · rcases hxy with ⟨hfxy, hnaxy⟩ | hayx <;> rcases hyx with ⟨hfyx, hnayx⟩ | haxy
    exacts [hF.isOriented.not_adj_symm hfxy hfyx, hnaxy haxy, hnayx hayx,
      hF.isOriented.not_adj_symm (hAF haxy) (hAF hayx)]
  · rcases hF.adj_or_adj_of_mem hm with hfxy | hfyx
    · by_cases ha : A.Adj x y
      exacts [.inr (.inr ha), .inl (.inl ⟨hfxy, ha⟩)]
    · by_cases ha : A.Adj y x
      exacts [.inl (.inr ha), .inr (.inl ⟨hfyx, ha⟩)]
  · rcases hd with (⟨hfxy, _⟩ | hayx) | (⟨hfyx, _⟩ | haxy)
    exacts [hF.mem_of_adj hfxy, Sym2.eq_swap ▸ hF.mem_of_adj (hAF hayx),
      Sym2.eq_swap ▸ hF.mem_of_adj hfyx, hF.mem_of_adj (hAF haxy)]

private lemma reverseArcSet_adj_of_not_rev {F A : Digraph V} {x y : V}
    (h : (reverseArcSet F A).Adj x y) (hn : ¬ A.Adj y x) : F.Adj x y ∧ ¬ A.Adj x y :=
  h.resolve_right hn

private lemma not_reverseArcSet_adj_of_dir {F A : Digraph V} (hAF : A ≤ F)
    (hFor : F.IsOriented) {x y : V} (h : A.Adj x y) : ¬ (reverseArcSet F A).Adj x y := by
  rintro (⟨_, hna⟩ | hayx)
  exacts [hna h, hFor.not_adj_symm (hAF h) (hAF hayx)]

/-- Digraph encoded by a finite arc set `A : Finset (V × V)`. -/
def digraphOfFinset (A : Finset (V × V)) : Digraph V where Adj x y := (x, y) ∈ A
@[simp, grind =] theorem digraphOfFinset_adj {A : Finset (V × V)} {x y : V} :
    (digraphOfFinset A).Adj x y ↔ (x, y) ∈ A := .rfl

/-- Computable finite-arc reversal `(F \ A) ∪ A⁻¹` for `A : Finset (V × V)`. -/
def reverseArcFinset (F : Digraph V) (A : Finset (V × V)) : Digraph V where
  Adj x y := (F.Adj x y ∧ (x, y) ∉ A) ∨ (y, x) ∈ A
lemma reverseArcFinset_def (F : Digraph V) (A : Finset (V × V)) :
    reverseArcFinset F A = ⟨fun x y ↦ (F.Adj x y ∧ (x, y) ∉ A) ∨ (y, x) ∈ A⟩ := rfl
@[simp, grind =] theorem reverseArcFinset_adj {F : Digraph V} {A : Finset (V × V)} {x y : V} :
    (reverseArcFinset F A).Adj x y ↔ (F.Adj x y ∧ (x, y) ∉ A) ∨ (y, x) ∈ A := .rfl
/-- `reverseArcFinset F A` agrees with `reverseArcSet F (digraphOfFinset A)`. -/
theorem reverseArcFinset_eq_reverseArcSet (F : Digraph V) (A : Finset (V × V)) :
    reverseArcFinset F A = reverseArcSet F (digraphOfFinset A) := rfl

/-- Regular-front arc set $A_{(u, v)}$ of `F` with base `(u, v)`. -/
def regFrontDigraph (P F : Digraph V) (u v : V) : Digraph V where
  Adj x y := F.Adj x y ∧ IsRegularFront P F u v x y
lemma regFrontDigraph_def (P F : Digraph V) (u v : V) :
    regFrontDigraph P F u v = ⟨fun x y ↦ F.Adj x y ∧ IsRegularFront P F u v x y⟩ := rfl
@[simp, grind =] theorem regFrontDigraph_adj {P F : Digraph V} {u v x y : V} :
    (regFrontDigraph P F u v).Adj x y ↔ F.Adj x y ∧ IsRegularFront P F u v x y := .rfl
/-- Every arc of `regFrontDigraph P F u v` belongs to `F`. -/
theorem regFrontDigraph_le (P F : Digraph V) (u v : V) : regFrontDigraph P F u v ≤ F :=
  fun _ _ h ↦ h.1
/-- Under no forbidden $\mathbf{2+2}$ or $\mathbf{2+1}$, `regFrontDigraph P F u v` coincides
with `IsRegularFront P F u v`. -/
theorem regFrontDigraph_adj_iff (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c) {u v x y : V} :
    (regFrontDigraph P F u v).Adj x y ↔ IsRegularFront P F u v x y :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.adj hP hF hno22 hno21, h⟩⟩

/-- Single regular-obstruction removal step $F' = (F \setminus A_{(u,v)}) \cup A_{(u,v)}^{-1}$. -/
def regStep (P F : Digraph V) (u v : V) : Digraph V :=
  reverseArcSet F (regFrontDigraph P F u v)
lemma regStep_def (P F : Digraph V) (u v : V) :
    regStep P F u v = reverseArcSet F (regFrontDigraph P F u v) := rfl
@[grind =] theorem regStep_adj {P F : Digraph V} {u v x y : V} : (regStep P F u v).Adj x y ↔
    (F.Adj x y ∧ ¬ (regFrontDigraph P F u v).Adj x y) ∨ (regFrontDigraph P F u v).Adj y x := .rfl
/-- `regStep P F u v` preserves being an orientation of `E`. -/
theorem isEdgeSetOrientation_regStep (hF : IsEdgeSetOrientation F E) (u v : V) :
    IsEdgeSetOrientation (regStep P F u v) E :=
  IsEdgeSetOrientation_reverseArcSet (regFrontDigraph_le P F u v) hF

end BasesFrontsAndReversal

/-! ### 2. Forbidden Configurations Under `regStep` (`claim:Lemma4:A:2+2`..`A:2+1`) -/

section ForbiddenPreservation
variable {V : Type*} {P F : Digraph V}

private lemma incomp_of_fadj (hF : IsEdgeSetOrientation F (edgeSetEo P)) {u v : V}
    (huv : F.Adj u v) : (incomparabilityGraph P).Adj u v :=
  (incomparabilityGraph_adj P u v).mpr
    (hF.disjoint_of_subset_incomparabilityGraph (edgeSetEo_subset_incomparabilityGraph P) huv)

private lemma regStep_twoPlusTwo_aux (hP : IsStrictPartialOrder P) {u v x y z w : V}
    (hxy : P.Adj x y) (hzw : P.Adj z w) (hyz : (regFrontDigraph P F u v).Adj y z)
    (hfxw : F.Adj x w) (hnA : ¬ (regFrontDigraph P F u v).Adj x w) : False := by
  rcases hyz.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
  have hv2w : P.Adj v₂ w := by
    rcases hfront with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    exacts [hP.trans hobs.2.1 hzw, hP.trans hobs.2.1 hzw, hzw, hzw]
  have hxv5 : P.Adj x v₅ := by
    rcases hfront with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [hP.trans hxy hobs.2.2.1, hxy, hP.trans hxy hobs.2.2.1, hxy]
  exact hnA ⟨hfxw, v₂, w, x, v₅, ⟨hobs.1, hv2w, hxv5, hobs.2.2.2.1, hfxw, hobs.2.2.2.2.2⟩,
    .inl ⟨rfl, rfl⟩⟩

/-- **Claim `claim:Lemma4:A:2+2`**: `P + regStep P F u v` avoids forbidden $\mathbf{2+2}$. -/
theorem regStep_not_isForbiddenTwoPlusTwo (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) (u v : V) :
    ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P (regStep P F u v) x y z w := by
  rintro x y z w ⟨hxy, hzw, hf'zy, hf'xw⟩
  by_cases hyz : (regFrontDigraph P F u v).Adj y z <;>
    by_cases hwx : (regFrontDigraph P F u v).Adj w x
  · refine not_isAlternatingCycle_two hP hF hno21
      (a := fun i ↦ if i.1 = 0 then x else z) (b := fun i ↦ if i.1 = 0 then y else w)
      ⟨le_rfl, fun ⟨i, hi⟩ ↦ ?_⟩
    rcases i with _ | _ | _; · simp [hxy, hyz.1]
    · simp [hzw, hwx.1]
    · omega
  · exact regStep_twoPlusTwo_aux hP hxy hzw hyz
      (reverseArcSet_adj_of_not_rev hf'xw hwx).1 (reverseArcSet_adj_of_not_rev hf'xw hwx).2
  · exact regStep_twoPlusTwo_aux hP hzw hxy hwx
      (reverseArcSet_adj_of_not_rev hf'zy hyz).1 (reverseArcSet_adj_of_not_rev hf'zy hyz).2
  · exact hno22 x y z w ⟨hxy, hzw,
      (reverseArcSet_adj_of_not_rev hf'zy hyz).1, (reverseArcSet_adj_of_not_rev hf'xw hwx).1⟩

private lemma regStep_threePlusOne_front_v2 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v v₂ v₃ v₄ v₅ x y : V} (hobs : IsRegularObstruction P F u v v₂ v₃ v₄ v₅)
    (hf53 : F.Adj v₅ v₃) (hf30 : F.Adj v₃ u) (hxy : P.Adj x y) (hyv5 : P.Adj y v₅)
    (hfxv2 : F.Adj x v₂) (hnA : ¬ (regFrontDigraph P F u v).Adj x v₂) : False := by
  have hxv5 := hP.trans hxy hyv5; have hiu := incomp_of_fadj hF hobs.2.2.2.2.2
  have hxpu : (incomparabilityGraph P).Adj x u := (incomparabilityGraph_adj P x u).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P u v₅).mp hiu).2.1 (h ▸ hxv5),
      fun hxu ↦ hno31 x u v v₂ ⟨hxu, hobs.1, hobs.2.2.2.1, hfxv2⟩,
      fun hux ↦ ((incomparabilityGraph_adj P u v₅).mp hiu).2.1 (hP.trans hux hxv5)⟩
  have hfux : F.Adj u x := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31 _ _ _ _
        (isClawWithCenter_incomparabilityGraph_of_adj hP hxy hyv5 hxpu hiu.symm) with
      ⟨_, _, hf5u⟩ | ⟨hfux, _, _⟩
    exacts [(hF.isOriented.not_adj_symm hobs.2.2.2.2.2 hf5u).elim, hfux]
  have hxv3 : (incomparabilityGraph P).Adj x v₃ := (incomparabilityGraph_adj P x v₃).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P x v₂).mp (incomp_of_fadj hF hfxv2)).2.2 (h ▸ hobs.2.1),
      fun h1 ↦ hno21 x v₃ u ⟨h1, hf30, hfux⟩,
      fun h2 ↦ ((incomparabilityGraph_adj P x v₂).mp (incomp_of_fadj hF hfxv2)).2.2
        (hP.trans hobs.2.1 h2)⟩
  have hfxv3 : F.Adj x v₃ := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31 _ _ _ _
        (isClawWithCenter_incomparabilityGraph_of_adj hP hxy hyv5 hxv3
          (incomp_of_fadj hF hf53)) with ⟨hfx3, _, _⟩ | ⟨_, _, hf35⟩
    exacts [hfx3, (hF.isOriented.not_adj_symm hf53 hf35).elim]
  exact hnA ⟨hfxv2, v₂, v₃, x, v₅, ⟨hobs.1, hobs.2.1, hxv5, hobs.2.2.2.1, hfxv3, hobs.2.2.2.2.2⟩,
    .inr (.inr (.inl ⟨rfl, rfl⟩))⟩

private lemma regStep_threePlusOne_front_v5 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v v₂ v₃ v₄ v₅ y z : V} (hobs : IsRegularObstruction P F u v v₂ v₃ v₄ v₅)
    (hf14 : F.Adj v v₄) (hf42 : F.Adj v₄ v₂) (hv2y : P.Adj v₂ y) (hyz : P.Adj y z)
    (hf5z : F.Adj v₅ z) (hnA : ¬ (regFrontDigraph P F u v).Adj v₅ z) : False := by
  have hv2z := hP.trans hv2y hyz; have hiv2 := incomp_of_fadj hF hobs.2.2.2.1
  have hzv : (incomparabilityGraph P).Adj z v := (incomparabilityGraph_adj P z v).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₂ v).mp hiv2).2.1 (h ▸ hv2z),
      fun hzv ↦ ((incomparabilityGraph_adj P v₂ v).mp hiv2).2.1 (hP.trans hv2z hzv),
      fun hvz ↦ hno31 u v z v₅ ⟨hobs.1, hvz, hf5z, hobs.2.2.2.2.2⟩⟩
  have hfzv : F.Adj z v := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31 _ _ _ _
        (isClawWithCenter_incomparabilityGraph_of_adj hP hv2y hyz hiv2 hzv) with
      ⟨_, _, hfzv⟩ | ⟨hfv2, _, _⟩
    exacts [hfzv, (hF.isOriented.not_adj_symm hobs.2.2.2.1 hfv2).elim]
  have hiv5z := incomp_of_fadj hF hf5z
  have hzv4 : (incomparabilityGraph P).Adj z v₄ := (incomparabilityGraph_adj P z v₄).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₅ z).mp hiv5z).2.2 (h ▸ hobs.2.2.1),
      fun hzv4 ↦ ((incomparabilityGraph_adj P v₅ z).mp hiv5z).2.2 (hP.trans hzv4 hobs.2.2.1),
      fun hv4z ↦ hno21 v₄ z v ⟨hv4z, hfzv, hf14⟩⟩
  have hf4z : F.Adj v₄ z := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31 _ _ _ _
        (isClawWithCenter_incomparabilityGraph_of_adj hP hv2y hyz
          (incomp_of_fadj hF hf42).symm hzv4) with ⟨hf24, _, _⟩ | ⟨_, _, hf4z⟩
    exacts [(hF.isOriented.not_adj_symm hf42 hf24).elim, hf4z]
  exact hnA ⟨hf5z, v₂, z, v₄, v₅, ⟨hobs.1, hv2z, hobs.2.2.1, hobs.2.2.2.1, hf4z, hobs.2.2.2.2.2⟩,
    .inr (.inl ⟨rfl, rfl⟩)⟩

/-- **Claim `claim:Lemma4:A:3+1`**: `P + regStep P F u v` avoids forbidden $\mathbf{3+1}$. -/
theorem regStep_not_isForbiddenThreePlusOne (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) (u v : V) :
    ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P (regStep P F u v) x y z w := by
  rintro x y z w ⟨hxy, hyz, hf'wz, hf'xw⟩
  by_cases hzw : (regFrontDigraph P F u v).Adj z w <;>
    by_cases hwx : (regFrontDigraph P F u v).Adj w x
  · exact hno21 x z w ⟨hP.trans hxy hyz, hzw.1, hwx.1⟩
  · have hfxw := reverseArcSet_adj_of_not_rev hf'xw hwx
    rcases hzw.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    obtain ⟨_, hf53, _, _, _, _, hf30, _⟩ := hobs.extra_edges hP hF hno22 hno21
    have h2 := regStep_threePlusOne_front_v2 hP hF hno31 hno21 hobs hf53 hf30 hxy
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hfxw.2 ⟨hfxw.1, _, _, x, _, ⟨hobs.1, hobs.2.1,
        hP.trans (hP.trans hxy hyz) hobs.2.2.1, hobs.2.2.2.1, hfxw.1, hobs.2.2.2.2.2⟩,
        .inl ⟨rfl, rfl⟩⟩,
      hfxw.2 ⟨hfxw.1, _, _, x, _, ⟨hobs.1, hobs.2.1, hP.trans hxy hyz,
        hobs.2.2.2.1, hfxw.1, hobs.2.2.2.2.2⟩, .inl ⟨rfl, rfl⟩⟩,
      h2 (hP.trans hyz hobs.2.2.1) hfxw.1 hfxw.2, h2 hyz hfxw.1 hfxw.2]
  · have hfwz := reverseArcSet_adj_of_not_rev hf'wz hzw
    rcases hwx.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    obtain ⟨_, _, hf42, hf14, _⟩ := hobs.extra_edges hP hF hno22 hno21
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hfwz.2 ⟨hfwz.1, _, z, _, _, ⟨hobs.1, hP.trans hobs.2.1 (hP.trans hxy hyz),
        hobs.2.2.1, hobs.2.2.2.1, hfwz.1, hobs.2.2.2.2.2⟩, .inl ⟨rfl, rfl⟩⟩,
      regStep_threePlusOne_front_v5 hP hF hno31 hno21 hobs hf14 hf42
        (hP.trans hobs.2.1 hxy) hyz hfwz.1 hfwz.2,
      hfwz.2 ⟨hfwz.1, _, z, _, _, ⟨hobs.1, hP.trans hxy hyz, hobs.2.2.1,
        hobs.2.2.2.1, hfwz.1, hobs.2.2.2.2.2⟩, .inl ⟨rfl, rfl⟩⟩,
      regStep_threePlusOne_front_v5 hP hF hno31 hno21 hobs hf14 hf42 hxy hyz hfwz.1 hfwz.2]
  · exact hno31 x y z w ⟨hxy, hyz,
      (reverseArcSet_adj_of_not_rev hf'wz hzw).1, (reverseArcSet_adj_of_not_rev hf'xw hwx).1⟩

private lemma regStep_twoPlusOne_case1 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v v₂ v₃ v₄ v₅ x z : V} (hobs : IsRegularObstruction P F u v v₂ v₃ v₄ v₅)
    (hxv3 : P.Adj x v₃) (hfzx : F.Adj z x) (hnA : ¬ (regFrontDigraph P F u v).Adj z x)
    (hz : z = v₄ ∨ z = v₅) : False := by
  obtain ⟨_, _, _, hf14, hf15, _, hf30, _⟩ := hobs.extra_edges hP hF hno22 hno21
  have hfvz : F.Adj v z := hz.elim (fun h ↦ h ▸ hf14) (fun h ↦ h ▸ hf15)
  have hiu := incomp_of_fadj hF hf30
  have hvx : (incomparabilityGraph P).Adj v x := (incomparabilityGraph_adj P v x).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₃ u).mp hiu).2.2 (hP.trans hobs.1 (h ▸ hxv3)),
      fun hvx ↦ ((incomparabilityGraph_adj P v₃ u).mp hiu).2.2
        (hP.trans hobs.1 (hP.trans hvx hxv3)),
      fun hxv ↦ hno21 x v z ⟨hxv, hfvz, hfzx⟩⟩
  have hfxv : F.Adj x v := by
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
        (isInducedC4_incomparabilityGraph_of_adj hP hobs.1 hxv3 hiu.symm hvx) with
      ⟨_, _, _, hfu3⟩ | ⟨_, hfxv, _, _⟩
    exacts [(hF.isOriented.not_adj_symm hf30 hfu3).elim, hfxv]
  exact hnA ⟨hfzx, x, v₃, v₄, v₅, ⟨hobs.1, hxv3, hobs.2.2.1, hfxv, hobs.2.2.2.2.1, hobs.2.2.2.2.2⟩,
    hz.elim (fun h ↦ .inr (.inr (.inl ⟨h, rfl⟩))) (fun h ↦ .inr (.inr (.inr ⟨h, rfl⟩)))⟩

private lemma regStep_twoPlusOne_case2 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v v₂ v₃ v₄ v₅ y z : V} (hobs : IsRegularObstruction P F u v v₂ v₃ v₄ v₅)
    (hv4y : P.Adj v₄ y) (hfyz : F.Adj y z) (hnA : ¬ (regFrontDigraph P F u v).Adj y z)
    (hz : z = v₃ ∨ z = v₂) : False := by
  obtain ⟨_, _, _, hf14, _, _, hf30, _, hf20⟩ := hobs.extra_edges hP hF hno22 hno21
  have hfzu : F.Adj z u := hz.elim (fun h ↦ h ▸ hf30) (fun h ↦ h ▸ hf20)
  have hiv := incomp_of_fadj hF hf14
  have huy : (incomparabilityGraph P).Adj u y := (incomparabilityGraph_adj P u y).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v v₄).mp hiv).2.2 (hP.trans hv4y (h ▸ hobs.1)),
      fun huy ↦ hno21 u y z ⟨huy, hfyz, hfzu⟩,
      fun hyu ↦ ((incomparabilityGraph_adj P v v₄).mp hiv).2.2
        (hP.trans (hP.trans hv4y hyu) hobs.1)⟩
  have hfuy : F.Adj u y := by
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
        (isInducedC4_incomparabilityGraph_of_adj hP hobs.1 hv4y huy hiv) with
      ⟨_, _, _, hfuy⟩ | ⟨_, hf41, _, _⟩
    exacts [hfuy, (hF.isOriented.not_adj_symm hf14 hf41).elim]
  exact hnA ⟨hfyz, v₂, v₃, v₄, y, ⟨hobs.1, hobs.2.1, hv4y, hobs.2.2.2.1, hobs.2.2.2.2.1, hfuy⟩,
    hz.elim (fun h ↦ .inr (.inl ⟨rfl, h⟩)) (fun h ↦ .inr (.inr (.inr ⟨rfl, h⟩)))⟩

/-- **Claim `claim:Lemma4:A:2+1`**: `P + regStep P F u v` avoids forbidden $\mathbf{2+1}$. -/
theorem regStep_not_isForbiddenTwoPlusOne (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) (u v : V) :
    ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P (regStep P F u v) x y z := by
  rintro x y z ⟨hxy, hf'yz, hf'zx⟩
  by_cases hzy : (regFrontDigraph P F u v).Adj z y <;>
    by_cases hxz : (regFrontDigraph P F u v).Adj x z
  · exact hF.isOriented.not_adj_symm (hzy.2.base_edges hP hF hno22 hno21).1
      (hxz.2.base_edges hP hF hno22 hno21).2.2.1
  · have hfzx := reverseArcSet_adj_of_not_rev hf'zx hxz
    rcases hzy.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [regStep_twoPlusOne_case1 hP hF hno22 hno21 hobs hxy hfzx.1 hfzx.2 (.inl rfl),
      regStep_twoPlusOne_case1 hP hF hno22 hno21 hobs hxy hfzx.1 hfzx.2 (.inr rfl),
      regStep_twoPlusOne_case1 hP hF hno22 hno21 hobs (hP.trans hxy hobs.2.1)
        hfzx.1 hfzx.2 (.inl rfl),
      regStep_twoPlusOne_case1 hP hF hno22 hno21 hobs (hP.trans hxy hobs.2.1)
        hfzx.1 hfzx.2 (.inr rfl)]
  · have hfyz := reverseArcSet_adj_of_not_rev hf'yz hzy
    rcases hxz.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [regStep_twoPlusOne_case2 hP hF hno22 hno21 hobs hxy hfyz.1 hfyz.2 (.inl rfl),
      regStep_twoPlusOne_case2 hP hF hno22 hno21 hobs (hP.trans hobs.2.2.1 hxy)
        hfyz.1 hfyz.2 (.inl rfl),
      regStep_twoPlusOne_case2 hP hF hno22 hno21 hobs hxy hfyz.1 hfyz.2 (.inr rfl),
      regStep_twoPlusOne_case2 hP hF hno22 hno21 hobs (hP.trans hobs.2.2.1 hxy)
        hfyz.1 hfyz.2 (.inr rfl)]
  · exact hno21 x y z
      ⟨hxy, (reverseArcSet_adj_of_not_rev hf'yz hzy).1, (reverseArcSet_adj_of_not_rev hf'zx hxz).1⟩

end ForbiddenPreservation

/-! ### 3. Obstruction Preservation & Base Removal (`claim:Lemma4:A:obstruction`, `A:remove`) -/

section RegularObstructionElimination
variable {V : Type*} {P F : Digraph V}

private lemma regStep_not_rev_v43 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsRegularObstruction P (regStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅) :
    ¬ (regFrontDigraph P F u v).Adj v₃ v₄ := by
  intro h34
  have huv : P.Adj u v := h34.2.padj
  obtain ⟨hf03, hf13, _, hf41⟩ := h34.2.base_edges hP hF hno22 hno21
  have hn50 : ¬ (regFrontDigraph P F u v).Adj v₅ v₀ := fun h50 ↦
    hno22 u v v₄ v₅ ⟨huv, hobs'.2.2.1, hf41, (h50.2.base_edges hP hF hno22 hno21).1⟩
  have hn12 : ¬ (regFrontDigraph P F u v).Adj v₁ v₂ := fun h12 ↦
    hno22 u v v₂ v₃ ⟨huv, hobs'.2.1, (h12.2.base_edges hP hF hno22 hno21).2.2.2, hf03⟩
  have hf05 := reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2 hn50
  have hf21 := reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn12
  have hiv0 : (incomparabilityGraph P).Adj v v₀ := (incomparabilityGraph_adj P v v₀).mpr
    ⟨fun h ↦ hno22 v₀ v₁ v₂ v₃ ⟨hobs'.1, hobs'.2.1, hf21.1, h ▸ hf13⟩,
      fun hvv0 ↦ hno22 v v₁ v₂ v₃ ⟨hP.trans hvv0 hobs'.1, hobs'.2.1, hf21.1, hf13⟩,
      fun hv0v ↦ hno22 v₀ v v₄ v₅ ⟨hv0v, hobs'.2.2.1, hf41, hf05.1⟩⟩
  have hiu1 : (incomparabilityGraph P).Adj u v₁ := (incomparabilityGraph_adj P u v₁).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v v₀).mp hiv0).2.2 (hP.trans hobs'.1 (h ▸ huv)),
      fun huv1 ↦ hno22 u v₁ v₂ v₃ ⟨huv1, hobs'.2.1, hf21.1, hf03⟩,
      fun hv1u ↦ ((incomparabilityGraph_adj P v v₀).mp hiv0).2.2
        (hP.trans hobs'.1 (hP.trans hv1u huv))⟩
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
      (isInducedC4_incomparabilityGraph_of_adj hP huv hobs'.1 hiu1 hiv0) with
    ⟨_, hfv0, _, hfu1⟩ | ⟨_, hfv0, _, _⟩
  · exact hf05.2 ⟨hf05.1, v₄, v₅, v₀, v₁, ⟨huv, hobs'.2.2.1, hobs'.1, hf41, hf05.1, hfu1⟩,
      .inl ⟨rfl, rfl⟩⟩
  · exact hf21.2 ⟨hf21.1, v₀, v₁, v₂, v₃, ⟨huv, hobs'.1, hobs'.2.1, hfv0, hf21.1, hf03⟩,
      .inl ⟨rfl, rfl⟩⟩

/-- **Claim `claim:Lemma4:A:obstruction` (arc exclusion)**: no arc of $A_{(u, v)}^{-1}$ belongs
to a regular obstruction of `P + regStep P F u v`. -/
theorem regStep_no_rev_in_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsRegularObstruction P (regStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅) :
    ¬ (regFrontDigraph P F u v).Adj v₁ v₂ ∧ ¬ (regFrontDigraph P F u v).Adj v₃ v₄ ∧
      ¬ (regFrontDigraph P F u v).Adj v₅ v₀ :=
  ⟨regStep_not_rev_v43 hP hF hno22 hno21 hobs'.rotate2.rotate2,
    regStep_not_rev_v43 hP hF hno22 hno21 hobs',
    regStep_not_rev_v43 hP hF hno22 hno21 hobs'.rotate2⟩

/-- **Claim `claim:Lemma4:A:obstruction`**: every regular obstruction of `P + regStep P F u v`
was already a regular obstruction of `P + F` with the same vertices and base. -/
theorem regStep_no_new_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsRegularObstruction P (regStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅) :
    IsRegularObstruction P F v₀ v₁ v₂ v₃ v₄ v₅ := by
  obtain ⟨hn12, hn34, hn50⟩ := regStep_no_rev_in_regular hP hF hno22 hno21 hobs'
  exact ⟨hobs'.1, hobs'.2.1, hobs'.2.2.1,
    (reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn12).1,
    (reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 hn34).1,
    (reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2 hn50).1⟩

/-- **Claim `claim:Lemma4:A:remove`**: `P + regStep P F u v` contains no regular obstructions
with base `(u, v)`. -/
theorem regStep_removes_base (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) (u v : V) :
    ∀ v₂ v₃ v₄ v₅ : V, ¬ IsRegularObstruction P (regStep P F u v) u v v₂ v₃ v₄ v₅ := by
  intro v₂ v₃ v₄ v₅ hobs'
  have hobs := regStep_no_new_regular hP hF hno22 hno21 hobs'
  exact not_reverseArcSet_adj_of_dir (regFrontDigraph_le P F u v) hF.isOriented
    ⟨hobs.2.2.2.2.1, v₂, v₃, v₄, v₅, hobs, .inl ⟨rfl, rfl⟩⟩ hobs'.2.2.2.2.1

end RegularObstructionElimination

/-! ### 4. Phase 1 of Algorithm 3 (`algo:lemma4`, `figs/algo3.tex:10-18`) -/

section Algo3Phase1
variable {V : Type*}

/-- Finite arc set $A_{(u, v)}$ computed by lines 11–16 of Algorithm 3 (`figs/algo3.tex`). -/
def algo3RegFinset (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (u v : V) : Finset (V × V) :=
  let arcs := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  (arcs ×ˢ arcs).biUnion fun q ↦
    if P.Adj q.2.2 q.1.2 ∧ P.Adj q.1.1 q.2.1 ∧ F.Adj q.2.2 v ∧ F.Adj u q.2.1 then
      {(q.1.1, q.1.2), (q.2.1, q.1.2), (q.1.1, q.2.2), (q.2.1, q.2.2)} else ∅

theorem mem_algo3RegFinset_iff {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] {u v x y : V} :
    (x, y) ∈ algo3RegFinset P F u v ↔
      ∃ v₂ v₃ v₄ v₅ : V, P.Adj v₂ v₃ ∧ P.Adj v₄ v₅ ∧
        F.Adj v₂ v ∧ F.Adj v₄ v₃ ∧ F.Adj u v₅ ∧ F.Adj v₅ v₂ ∧
        ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃) ∨ (x = v₄ ∧ y = v₂) ∨ (x = v₅ ∧ y = v₂)) := by
  simp only [algo3RegFinset, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨v₄, v₃⟩, ⟨v₅, v₂⟩⟩, ⟨hf43, hf52⟩, hmem⟩
    split_ifs at hmem with hcond
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hmem
      exact ⟨v₂, v₃, v₄, v₅, hcond.1, hcond.2.1, hcond.2.2.1, hf43, hcond.2.2.2, hf52, hmem⟩
    · simp at hmem
  · rintro ⟨v₂, v₃, v₄, v₅, hp23, hp45, hf21, hf43, hf05, hf52, hfront⟩
    refine ⟨((v₄, v₃), (v₅, v₂)), ⟨hf43, hf52⟩, ?_⟩
    split_ifs with hcond
    · simpa [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] using hfront
    · exact (hcond ⟨hp23, hp45, hf21, hf05⟩).elim

/-- Digraph of regular-front arcs $A_{(u, v)}$ computed by lines 11–16 of Algorithm 3. -/
def algo3RegEdges (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (u v : V) : Digraph V where
  Adj x y := (x, y) ∈ algo3RegFinset P F u v

/-- Correctness of lines 11–16 of Algorithm 3: `algo3RegEdges P F u v = regFrontDigraph P F u v`
whenever `P` is a strict partial order, `(u, v) ∈ P`, and `F` avoids forbidden $\mathbf{2+2}$ and
$\mathbf{2+1}$. -/
theorem algo3RegEdges_eq {P F : Digraph V} [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) {u v : V} (huv : P.Adj u v) :
    algo3RegEdges P F u v = regFrontDigraph P F u v := by
  ext x y; change (x, y) ∈ algo3RegFinset P F u v ↔ (regFrontDigraph P F u v).Adj x y
  rw [mem_algo3RegFinset_iff, regFrontDigraph_adj_iff hP hF hno22 hno21, isRegularFront_iff]
  constructor
  · rintro ⟨v₂, v₃, v₄, v₅, hp23, hp45, hf21, hf43, hf05, _, hfront⟩
    exact ⟨v₂, v₃, v₄, v₅, ⟨huv, hp23, hp45, hf21, hf43, hf05⟩, hfront⟩
  · rintro ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    exact ⟨v₂, v₃, v₄, v₅, hobs.2.1, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2.1, hobs.2.2.2.2.2,
      (hobs.extra_edges hP hF hno22 hno21).1, hfront⟩

/-- Single iteration of the Phase 1 loop of Algorithm 3 on arc-finset state `S`. -/
def algo3RegArcStep (P : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableEq V]
    (S : Finset (V × V)) (p : V × V) : Finset (V × V) :=
  let A := @algo3RegFinset V P (digraphOfFinset S) _ _
    (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2
  (S \ A) ∪ A.image Prod.swap

/-- Definitional unfolding of `algo3RegArcStep`. -/
lemma algo3RegArcStep_def (P : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableEq V]
    (S : Finset (V × V)) (p : V × V) :
    algo3RegArcStep P S p =
      let A := @algo3RegFinset V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2
      (S \ A) ∪ A.image Prod.swap := rfl

private lemma digraphOfFinset_algo3RegArcStep (P : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableEq V] (S : Finset (V × V)) (p : V × V) :
    digraphOfFinset (algo3RegArcStep P S p) =
      reverseArcSet (digraphOfFinset S) (@algo3RegEdges V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2) := by
  ext x y
  simp only [digraphOfFinset_adj, algo3RegArcStep, algo3RegEdges, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    reverseArcSet_adj]
  exact or_congr_right
    ⟨fun ⟨_, _, hab, h1, h2⟩ ↦ h1 ▸ h2 ▸ hab, fun hyx ↦ ⟨y, x, hyx, rfl, rfl⟩⟩

/-- Computable Phase 1 loop of Algorithm 3 folding over a given list `pairs` of `P`-arcs. -/
def algo3RemoveRegularOn (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (pairs : List (V × V)) : Digraph V :=
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  digraphOfFinset (pairs.foldl (algo3RegArcStep P) init)

/-- Definitional unfolding of `algo3RemoveRegularOn`. -/
lemma algo3RemoveRegularOn_def (P F : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (pairs : List (V × V)) :
    algo3RemoveRegularOn P F pairs =
      let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
      digraphOfFinset (pairs.foldl (algo3RegArcStep P) init) := rfl

private lemma algo3RemoveRegular_fold_inv {P : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableEq V] (hP : IsStrictPartialOrder P) :
    ∀ (pairs : List (V × V)) (S : Finset (V × V)), (∀ p ∈ pairs, P.Adj p.1 p.2) →
      IsEdgeSetOrientation (digraphOfFinset S) (edgeSetEo P) →
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P (digraphOfFinset S) x y z w) →
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P (digraphOfFinset S) x y z w) →
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P (digraphOfFinset S) x y z) →
      let F'' := digraphOfFinset (pairs.foldl (algo3RegArcStep P) S)
      IsEdgeSetOrientation F'' (edgeSetEo P) ∧
        (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F'' x y z w) ∧
        (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F'' x y z w) ∧
        (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F'' x y z) ∧
        (∀ v₀ v₁ v₂ v₃ v₄ v₅ : V, IsRegularObstruction P F'' v₀ v₁ v₂ v₃ v₄ v₅ →
          IsRegularObstruction P (digraphOfFinset S) v₀ v₁ v₂ v₃ v₄ v₅) ∧
        (∀ p ∈ pairs, ∀ v₂ v₃ v₄ v₅ : V, ¬ IsRegularObstruction P F'' p.1 p.2 v₂ v₃ v₄ v₅) := by
  intro pairs; induction pairs with
  | nil =>
    intro S _ hF hno22 hno31 hno21
    exact ⟨hF, hno22, hno31, hno21, fun _ _ _ _ _ _ h ↦ h, fun _ hm ↦ by cases hm⟩
  | cons p ps ih =>
    intro S hpadj hF hno22 hno31 hno21
    have hstep : digraphOfFinset (algo3RegArcStep P S p) =
        regStep P (digraphOfFinset S) p.1 p.2 := by
      rw [digraphOfFinset_algo3RegArcStep, regStep_def]; congr 1
      exact @algo3RegEdges_eq V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _
        hP hF hno22 hno21 p.1 p.2 (hpadj p (.head _))
    obtain ⟨hF'', h22'', h31'', h21'', hmono, helim⟩ := ih (algo3RegArcStep P S p)
      (fun q hq ↦ hpadj q (.tail p hq)) (hstep ▸ isEdgeSetOrientation_regStep hF p.1 p.2)
      (hstep ▸ regStep_not_isForbiddenTwoPlusTwo hP hF hno22 hno21 p.1 p.2)
      (hstep ▸ regStep_not_isForbiddenThreePlusOne hP hF hno22 hno31 hno21 p.1 p.2)
      (hstep ▸ regStep_not_isForbiddenTwoPlusOne hP hF hno22 hno21 p.1 p.2)
    refine ⟨hF'', h22'', h31'', h21'', fun v₀ v₁ v₂ v₃ v₄ v₅ hobs ↦
        regStep_no_new_regular hP hF hno22 hno21 (hstep ▸ hmono v₀ v₁ v₂ v₃ v₄ v₅ hobs),
      fun q hq v₂ v₃ v₄ v₅ hobs ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact regStep_removes_base hP hF hno22 hno21 q.1 q.2 v₂ v₃ v₄ v₅
        (hstep ▸ hmono q.1 q.2 v₂ v₃ v₄ v₅ hobs)
    · exact helim q hqps v₂ v₃ v₄ v₅ hobs

/-- Specification of `algo3RemoveRegularOn`: folding over any list `pairs` containing all
arcs of `P` eliminates all regular obstructions while preserving `edgeSetEo P` orientation and
absence of forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$. -/
theorem algo3RemoveRegularOn_spec {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) {pairs : List (V × V)}
    (hsub : ∀ p ∈ pairs, P.Adj p.1 p.2) (hcov : ∀ u v : V, P.Adj u v → (u, v) ∈ pairs) :
    let F'' := algo3RemoveRegularOn P F pairs
    IsEdgeSetOrientation F'' (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F'' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F'' x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F'' x y z) ∧
      ¬ HasRegularObstruction P F'' := by
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  have hinit : digraphOfFinset init = F := by ext x y; simp [init]
  obtain ⟨hF'', h22'', h31'', h21'', _, helim⟩ := algo3RemoveRegular_fold_inv hP pairs init hsub
    (hinit ▸ hF) (hinit ▸ hno22) (hinit ▸ hno31) (hinit ▸ hno21)
  exact ⟨hF'', h22'', h31'', h21'', fun ⟨v₀, v₁, v₂, v₃, v₄, v₅, hobs⟩ ↦
    helim (v₀, v₁) (hcov v₀ v₁ hobs.1) v₂ v₃ v₄ v₅ hobs⟩

/-- Phase 1 of Algorithm 3 (`algo:lemma4`, `figs/algo3.tex:10-18`): removes all regular
obstructions by iterating `regStep` over all `(u, v) ∈ P`. -/
noncomputable def algo3RemoveRegular (P F : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] : Digraph V :=
  algo3RemoveRegularOn P F ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).toList

/-- Correctness of Phase 1 of Algorithm 3: `algo3RemoveRegular P F` outputs an orientation `F''`
of `edgeSetEo P` avoiding forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, $\mathbf{2+1}$ and containing
no regular obstructions. -/
theorem algo3RemoveRegular_spec {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    let F'' := algo3RemoveRegular P F
    IsEdgeSetOrientation F'' (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F'' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F'' x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F'' x y z) ∧
      ¬ HasRegularObstruction P F'' :=
  algo3RemoveRegularOn_spec hP hF hno22 hno31 hno21
    (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2)
    (fun _ _ huv ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))

end Algo3Phase1

end Papers.arxiv_1907_07845
