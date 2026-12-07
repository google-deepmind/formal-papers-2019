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

public import Papers.arxiv_1907_07845.AcyclicityObstructions
public import Papers.arxiv_1907_07845.RegularRemoval

/-!
# Linear-Semiorders: Removing Skewed Obstructions and Algorithm 3 (Section 4, Part 2b)

Formalization of the skewed-obstruction removal step and full Lemma 17 (`lemma:recognition:4`) via
Algorithm 3 (`algo:lemma4`) in Section 4 of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Skewed fronts and arc reversal**: `skewFrontDigraph`, `skewStep`, and
   `isEdgeSetOrientation_skewStep`.
2. **Preservation of forbidden-configuration avoidance (`claim:Lemma4:B:2+2`, `B:3+1`, `B:2+1`)**:
   `skewStep_not_isForbiddenTwoPlusTwo`, `skewStep_not_isForbiddenThreePlusOne`, and
   `skewStep_not_isForbiddenTwoPlusOne`.
3. **Obstruction preservation and base removal (`claim:Lemma4:B:regular obstruction`,
   `B:skewed obstruction`, `B:remove`)**: `skewStep_no_new_regular`, `skewStep_no_new_skewed`,
   and `skewStep_removes_base`.
4. **Phase 2 and full Algorithm 3 (`algo:lemma4`, Lemma 17 `lemma:recognition:4`)**:
   - Repaired Phase 2 (`algo3SkewFinset`, `algo3SkewEdges`, `algo3RemoveSkewed`,
     `algo3RemoveSkewed_spec`), checking `(v₂, v₅) ∈ F` (Proposition 15) rather than `(v₅, v₂) ∈ F`
     in `figs/algo3.tex:21`, and combined `algo3RemoveObstructions` and
     `algo3RemoveObstructions_spec`.
   - Literal Phase 2 (`algo3LiteralSkewFinset`, `algo3LiteralRemoveObstructions`) proving
     `algo3LiteralSkewFinset_eq_empty` whenever `P + F` avoids forbidden configurations.

## Formalization Notes
- Algorithm 3 (, `figs/algo3.tex:21`) in `arXiv:1907.07845v2`: Phase 2 loops
  over pairs `(v₄, v₃), (v₅, v₂) ∈ F`, whereas Proposition 15 (`prop:for skewed obstruction`)
  requires `(v₂, v₅) ∈ F`; we verify the repaired algorithm and show the literal Phase 2 loop is a
  no-op on any orientation avoiding forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

open Finset

/-! ### 1. Skewed Fronts and Arc-Set Reversal -/

section SkewedFrontsAndReversal
variable {V : Type*} {P F : Digraph V} {E : Set (Sym2 V)}

private lemma skew_reverseArcSet_adj_of_not_rev {A : Digraph V} {x y : V}
    (h : (reverseArcSet F A).Adj x y) (hn : ¬ A.Adj y x) : F.Adj x y ∧ ¬ A.Adj x y :=
  h.resolve_right hn

private lemma skew_not_reverseArcSet_adj_of_dir {A : Digraph V} (hAF : A ≤ F)
    (hFor : F.IsOriented) {x y : V} (h : A.Adj x y) : ¬ (reverseArcSet F A).Adj x y := by
  rintro (⟨_, hna⟩ | hayx)
  exacts [hna h, hFor.not_adj_symm (hAF h) (hAF hayx)]

private lemma skew_incomp_of_fadj (hF : IsEdgeSetOrientation F (edgeSetEo P)) {u v : V}
    (huv : F.Adj u v) : (incomparabilityGraph P).Adj u v :=
  (incomparabilityGraph_adj P u v).mpr
    (hF.disjoint_of_subset_incomparabilityGraph (edgeSetEo_subset_incomparabilityGraph P) huv)

/-- Skewed-front arc set $B_{(u, v)}$ of `F` with base `(u, v)`. -/
def skewFrontDigraph (P F : Digraph V) (u v : V) : Digraph V where
  Adj x y := F.Adj x y ∧ IsSkewedFront P F u v x y
lemma skewFrontDigraph_def (P F : Digraph V) (u v : V) :
    skewFrontDigraph P F u v = ⟨fun x y ↦ F.Adj x y ∧ IsSkewedFront P F u v x y⟩ := rfl
@[simp, grind =] theorem skewFrontDigraph_adj {u v x y : V} :
    (skewFrontDigraph P F u v).Adj x y ↔ F.Adj x y ∧ IsSkewedFront P F u v x y := .rfl
/-- Every arc of `skewFrontDigraph P F u v` belongs to `F`. -/
theorem skewFrontDigraph_le (P F : Digraph V) (u v : V) : skewFrontDigraph P F u v ≤ F :=
  fun _ _ h ↦ h.1
/-- `skewFrontDigraph P F u v` coincides with `IsSkewedFront P F u v`. -/
theorem skewFrontDigraph_adj_iff {u v x y : V} :
    (skewFrontDigraph P F u v).Adj x y ↔ IsSkewedFront P F u v x y :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.adj, h⟩⟩

/-- Single skewed-obstruction removal step $F' = (F \setminus B_{(u,v)}) \cup B_{(u,v)}^{-1}$. -/
def skewStep (P F : Digraph V) (u v : V) : Digraph V :=
  reverseArcSet F (skewFrontDigraph P F u v)
lemma skewStep_def (P F : Digraph V) (u v : V) :
    skewStep P F u v = reverseArcSet F (skewFrontDigraph P F u v) := rfl
@[grind =] theorem skewStep_adj {u v x y : V} : (skewStep P F u v).Adj x y ↔
    (F.Adj x y ∧ ¬ (skewFrontDigraph P F u v).Adj x y) ∨ (skewFrontDigraph P F u v).Adj y x := .rfl
/-- `skewStep P F u v` preserves being an orientation of `E`. -/
theorem isEdgeSetOrientation_skewStep (hF : IsEdgeSetOrientation F E) (u v : V) :
    IsEdgeSetOrientation (skewStep P F u v) E :=
  IsEdgeSetOrientation_reverseArcSet (skewFrontDigraph_le P F u v) hF

end SkewedFrontsAndReversal

/-! ### 2. Forbidden Configurations Under `skewStep` (`claim:Lemma4:B:2+2`..`B:2+1`) -/

section SkewedForbiddenPreservation
variable {V : Type*} {P F : Digraph V}

private lemma skewStep_twoPlusTwo_aux (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    (hnoReg : ¬ HasRegularObstruction P F) {u v x y z w : V}
    (hxy : P.Adj x y) (hzw : P.Adj z w) (hyz : (skewFrontDigraph P F u v).Adj y z)
    (hfxw : F.Adj x w) : False := by
  rcases hyz.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
  obtain ⟨_, _, _, _, _, hf31⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  have hv3w : P.Adj v₃ w := hfront.elim (fun h ↦ h.2 ▸ hzw) (fun h ↦ h.2 ▸ hzw)
  have hxv5 : P.Adj x v₅ := by
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hP.trans hxy hobs.2.2.1, hxy]
  exact hnoReg ⟨u, v, v₃, w, x, v₅, hobs.1, hv3w, hxv5, hf31, hfxw, hobs.2.2.2.2.2.1⟩

/-- **Claim `claim:Lemma4:B:2+2`**: under no regular obstructions, `P + skewStep P F u v` avoids
forbidden $\mathbf{2+2}$. -/
theorem skewStep_not_isForbiddenTwoPlusTwo (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) (u v : V) :
    ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P (skewStep P F u v) x y z w := by
  rintro x y z w ⟨hxy, hzw, hf'zy, hf'xw⟩
  by_cases hyz : (skewFrontDigraph P F u v).Adj y z <;>
    by_cases hwx : (skewFrontDigraph P F u v).Adj w x
  · refine not_isAlternatingCycle_two hP hF hno21
      (a := fun i ↦ if i.1 = 0 then x else z) (b := fun i ↦ if i.1 = 0 then y else w)
      ⟨le_rfl, fun ⟨i, hi⟩ ↦ ?_⟩
    rcases i with _ | _ | _; · simp [hxy, hyz.1]
    · simp [hzw, hwx.1]
    · omega
  · exact skewStep_twoPlusTwo_aux hP hF hno22 hno31 hno21 hnoReg hxy hzw hyz
      (skew_reverseArcSet_adj_of_not_rev hf'xw hwx).1
  · exact skewStep_twoPlusTwo_aux hP hF hno22 hno31 hno21 hnoReg hzw hxy hwx
      (skew_reverseArcSet_adj_of_not_rev hf'zy hyz).1
  · exact hno22 x y z w ⟨hxy, hzw,
      (skew_reverseArcSet_adj_of_not_rev hf'zy hyz).1,
      (skew_reverseArcSet_adj_of_not_rev hf'xw hwx).1⟩

private lemma skewStep_threePlusOne_v5_v3 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    (hnoReg : ¬ HasRegularObstruction P F)
    {u v v₂ v₃ v₄ v₅ y z : V} (hobs : IsSkewedObstruction P F u v v₂ v₃ v₄ v₅)
    (hv3y : P.Adj v₃ y) (hyz : P.Adj y z) (hf5z : F.Adj v₅ z) : False := by
  obtain ⟨_, hf14, _, _, _, hf31⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  have hv3z := hP.trans hv3y hyz
  have hiv3 := skew_incomp_of_fadj hF hf31
  have hzv : (incomparabilityGraph P).Adj z v := (incomparabilityGraph_adj P z v).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₃ v).mp hiv3).2.1 (h ▸ hv3z),
      fun hzv ↦ ((incomparabilityGraph_adj P v₃ v).mp hiv3).2.1 (hP.trans hv3z hzv),
      fun hvz ↦ hno31 u v z v₅ ⟨hobs.1, hvz, hf5z, hobs.2.2.2.2.2.1⟩⟩
  have hfzv : F.Adj z v := by
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
        (isInducedC4_incomparabilityGraph_of_adj hP hobs.2.1 hv3z hzv.symm
          (skew_incomp_of_fadj hF hobs.2.2.2.1).symm) with
      ⟨_, hf23, _, _⟩ | ⟨_, _, _, hfzv⟩
    exacts [(hF.isOriented.not_adj_symm hobs.2.2.2.1 hf23).elim, hfzv]
  have hiv5z := skew_incomp_of_fadj hF hf5z
  have hzv4 : (incomparabilityGraph P).Adj z v₄ := (incomparabilityGraph_adj P z v₄).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₅ z).mp hiv5z).2.2 (h ▸ hobs.2.2.1),
      fun hzv4 ↦ ((incomparabilityGraph_adj P v₅ z).mp hiv5z).2.2 (hP.trans hzv4 hobs.2.2.1),
      fun hv4z ↦ hno21 v₄ z v ⟨hv4z, hfzv, hf14⟩⟩
  have hf4z : F.Adj v₄ z := by
    rcases (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31 _ _ _ _
        (isClawWithCenter_incomparabilityGraph_of_adj hP hv3y hyz
          (skew_incomp_of_fadj hF hobs.2.2.2.2.1).symm hzv4) with
      ⟨hf34, _, _⟩ | ⟨_, _, hf4z⟩
    exacts [(hF.isOriented.not_adj_symm hobs.2.2.2.2.1 hf34).elim, hf4z]
  exact hnoReg ⟨u, v, v₃, z, v₄, v₅, hobs.1, hv3z, hobs.2.2.1, hf31, hf4z, hobs.2.2.2.2.2.1⟩

/-- **Claim `claim:Lemma4:B:3+1`**: under no regular obstructions, `P + skewStep P F u v` avoids
forbidden $\mathbf{3+1}$. -/
theorem skewStep_not_isForbiddenThreePlusOne (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) (u v : V) :
    ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P (skewStep P F u v) x y z w := by
  rintro x y z w ⟨hxy, hyz, hf'wz, hf'xw⟩
  by_cases hzw : (skewFrontDigraph P F u v).Adj z w <;>
    by_cases hwx : (skewFrontDigraph P F u v).Adj w x
  · exact hno21 x z w ⟨hP.trans hxy hyz, hzw.1, hwx.1⟩
  · have hfxw := skew_reverseArcSet_adj_of_not_rev hf'xw hwx
    rcases hzw.2 with ⟨v₂, v₃, v₄, v₅, hobs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hfxw.2 ⟨hfxw.1, v₂, w, x, v₅, ⟨hobs.1, hobs.2.1,
        hP.trans (hP.trans hxy hyz) hobs.2.2.1, hobs.2.2.2.1, hfxw.1, hobs.2.2.2.2.2.1,
        hobs.2.2.2.2.2.2⟩, .inl ⟨rfl, rfl⟩⟩
    · exact hfxw.2 ⟨hfxw.1, v₂, w, x, z, ⟨hobs.1, hobs.2.1, hP.trans hxy hyz,
        hobs.2.2.2.1, hfxw.1, hobs.2.2.2.2.2.1, hobs.2.2.2.2.2.2⟩, .inl ⟨rfl, rfl⟩⟩
  · have hfwz := skew_reverseArcSet_adj_of_not_rev hf'wz hzw
    rcases hwx.2 with ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    obtain ⟨_, _, _, _, _, hf31⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
    rcases hfront with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnoReg ⟨u, v, x, z, w, v₅,
        hobs.1, hP.trans hxy hyz, hobs.2.2.1, hf31, hfwz.1, hobs.2.2.2.2.2.1⟩
    · exact skewStep_threePlusOne_v5_v3 hP hF hno22 hno31 hno21 hnoReg hobs hxy hyz hfwz.1
  · exact hno31 x y z w ⟨hxy, hyz,
      (skew_reverseArcSet_adj_of_not_rev hf'wz hzw).1,
      (skew_reverseArcSet_adj_of_not_rev hf'xw hwx).1⟩

private lemma skewStep_twoPlusOne_case1 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    (hnoReg : ¬ HasRegularObstruction P F)
    {u v v₂ v₃ v₄ v₅ x z : V} (hobs : IsSkewedObstruction P F u v v₂ v₃ v₄ v₅)
    (hxv3 : P.Adj x v₃) (hfzx : F.Adj z x) (hz : z = v₄ ∨ z = v₅) : False := by
  obtain ⟨_, hf14, hf15, _, hf30, _⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  have hfvz : F.Adj v z := hz.elim (fun h ↦ h ▸ hf14) (fun h ↦ h ▸ hf15)
  have hiu := skew_incomp_of_fadj hF hf30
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
  exact hnoReg ⟨u, v, x, v₃, v₄, v₅,
    hobs.1, hxv3, hobs.2.2.1, hfxv, hobs.2.2.2.2.1, hobs.2.2.2.2.2.1⟩

private lemma skewStep_twoPlusOne_case2 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ a b c d : V, ¬ IsForbiddenTwoPlusTwo P F a b c d)
    (hno31 : ∀ a b c d : V, ¬ IsForbiddenThreePlusOne P F a b c d)
    (hno21 : ∀ a b c : V, ¬ IsForbiddenTwoPlusOne P F a b c)
    {u v v₂ v₃ v₄ v₅ y : V} (hobs : IsSkewedObstruction P F u v v₂ v₃ v₄ v₅)
    (hv4y : P.Adj v₄ y) (hfyv3 : F.Adj y v₃) (hnB : ¬ (skewFrontDigraph P F u v).Adj y v₃) :
    False := by
  obtain ⟨_, hf14, _, _, hf30, _⟩ := hobs.extra_edges hP hF hno22 hno31 hno21
  have hiv := skew_incomp_of_fadj hF hf14
  have huy : (incomparabilityGraph P).Adj u y := (incomparabilityGraph_adj P u y).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v v₄).mp hiv).2.2 (hP.trans hv4y (h ▸ hobs.1)),
      fun huy ↦ hno21 u y v₃ ⟨huy, hfyv3, hf30⟩,
      fun hyu ↦ ((incomparabilityGraph_adj P v v₄).mp hiv).2.2
        (hP.trans (hP.trans hv4y hyu) hobs.1)⟩
  have hfuy : F.Adj u y := by
    rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
        (isInducedC4_incomparabilityGraph_of_adj hP hobs.1 hv4y huy hiv) with
      ⟨_, _, _, hfuy⟩ | ⟨_, hf41, _, _⟩
    exacts [hfuy, (hF.isOriented.not_adj_symm hf14 hf41).elim]
  exact hnB ⟨hfyv3, v₂, v₃, v₄, y,
    ⟨hobs.1, hobs.2.1, hv4y, hobs.2.2.2.1, hobs.2.2.2.2.1, hfuy, hfyv3⟩, .inr ⟨rfl, rfl⟩⟩

/-- **Claim `claim:Lemma4:B:2+1`**: under no regular obstructions, `P + skewStep P F u v` avoids
forbidden $\mathbf{2+1}$. -/
theorem skewStep_not_isForbiddenTwoPlusOne (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) (u v : V) :
    ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P (skewStep P F u v) x y z := by
  rintro x y z ⟨hxy, hf'yz, hf'zx⟩
  by_cases hzy : (skewFrontDigraph P F u v).Adj z y <;>
    by_cases hxz : (skewFrontDigraph P F u v).Adj x z
  · exact hF.isOriented.not_adj_symm (hzy.2.base_edges hP hF hno22 hno31 hno21).1
      (hxz.2.base_edges hP hF hno22 hno31 hno21).2.2.1
  · have hfzx := skew_reverseArcSet_adj_of_not_rev hf'zx hxz
    rcases hzy.2 with ⟨v₂, v₃, v₄, v₅, hobs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [skewStep_twoPlusOne_case1 hP hF hno22 hno31 hno21 hnoReg hobs hxy hfzx.1 (.inl rfl),
      skewStep_twoPlusOne_case1 hP hF hno22 hno31 hno21 hnoReg hobs hxy hfzx.1 (.inr rfl)]
  · have hfyz := skew_reverseArcSet_adj_of_not_rev hf'yz hzy
    rcases hxz.2 with ⟨v₂, v₃, v₄, v₅, hobs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [skewStep_twoPlusOne_case2 hP hF hno22 hno31 hno21 hobs hxy hfyz.1 hfyz.2,
      skewStep_twoPlusOne_case2 hP hF hno22 hno31 hno21 hobs (hP.trans hobs.2.2.1 hxy)
        hfyz.1 hfyz.2]
  · exact hno21 x y z
      ⟨hxy, (skew_reverseArcSet_adj_of_not_rev hf'yz hzy).1,
        (skew_reverseArcSet_adj_of_not_rev hf'zx hxz).1⟩

end SkewedForbiddenPreservation

/-!
### 3. Obstruction Preservation & Base Removal (`claim:Lemma4:B:regular obstruction`..`B:remove`)
-/

section SkewedObstructionElimination
variable {V : Type*} {P F : Digraph V}

private lemma skewStep_not_rev_v43 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F)
    {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsRegularObstruction P (skewStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅) :
    ¬ (skewFrontDigraph P F u v).Adj v₃ v₄ := by
  intro h34
  have huv : P.Adj u v := h34.2.padj
  obtain ⟨hf03, hf13, _, hf41⟩ := h34.2.base_edges hP hF hno22 hno31 hno21
  have hn50 : ¬ (skewFrontDigraph P F u v).Adj v₅ v₀ := fun h50 ↦
    hno22 u v v₄ v₅ ⟨huv, hobs'.2.2.1, hf41, (h50.2.base_edges hP hF hno22 hno31 hno21).1⟩
  have hn12 : ¬ (skewFrontDigraph P F u v).Adj v₁ v₂ := fun h12 ↦
    hno22 u v v₂ v₃ ⟨huv, hobs'.2.1, (h12.2.base_edges hP hF hno22 hno31 hno21).2.2.2, hf03⟩
  have hf05 := skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2 hn50
  have hf21 := skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn12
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
    ⟨_, _, _, hfu1⟩ | ⟨_, hfv0, _, _⟩
  · exact hnoReg ⟨u, v, v₄, v₅, v₀, v₁, huv, hobs'.2.2.1, hobs'.1, hf41, hf05.1, hfu1⟩
  · exact hnoReg ⟨u, v, v₀, v₁, v₂, v₃, huv, hobs'.1, hobs'.2.1, hfv0, hf21.1, hf03⟩

/-- **Claim `claim:Lemma4:B:regular obstruction`**: if `P + F` contains no regular
obstructions, then `P + skewStep P F u v` contains no regular obstructions. -/
theorem skewStep_no_new_regular (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) (u v : V) :
    ¬ HasRegularObstruction P (skewStep P F u v) := by
  rintro ⟨v₀, v₁, v₂, v₃, v₄, v₅, hobs'⟩
  have hn12 := skewStep_not_rev_v43 hP hF hno22 hno31 hno21 hnoReg hobs'.rotate2.rotate2
  have hn34 := skewStep_not_rev_v43 hP hF hno22 hno31 hno21 hnoReg hobs'
  have hn50 := skewStep_not_rev_v43 hP hF hno22 hno31 hno21 hnoReg hobs'.rotate2
  exact hnoReg ⟨v₀, v₁, v₂, v₃, v₄, v₅, hobs'.1, hobs'.2.1, hobs'.2.2.1,
    (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn12).1,
    (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 hn34).1,
    (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2 hn50).1⟩

private lemma skewStep_no_new_skewed_case_v50 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsSkewedObstruction P (skewStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅)
    (h50 : (skewFrontDigraph P F u v).Adj v₅ v₀) : False := by
  have huv := h50.2.padj
  obtain ⟨hfu5, _, hf0u, hf0v⟩ := h50.2.base_edges hP hF hno22 hno31 hno21
  have hn34 : ¬ (skewFrontDigraph P F u v).Adj v₃ v₄ := fun h34 ↦
    hno22 u v v₄ v₅ ⟨huv, hobs'.2.2.1, (h34.2.base_edges hP hF hno22 hno31 hno21).2.2.2, hfu5⟩
  have hn23 : ¬ (skewFrontDigraph P F u v).Adj v₂ v₃ := fun h23 ↦
    hno22 u v v₀ v₂ ⟨huv, hobs'.adj_v0_v2 hP, hf0v,
      (h23.2.base_edges hP hF hno22 hno31 hno21).1⟩
  have hf32 := (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn23).1
  have hf43 := (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 hn34).1
  have hv41 : (incomparabilityGraph P).Adj v₄ v₁ := (incomparabilityGraph_adj P v₄ v₁).mpr
    ⟨fun h ↦ ((incomparabilityGraph_adj P v₀ v₅).mp
        (skew_incomp_of_fadj hF h50.1).symm).2.1 (hP.trans hobs'.1 (h ▸ hobs'.2.2.1)),
      fun hv41 ↦ hno31 v₄ v₁ v₂ v₃ ⟨hv41, hobs'.2.1, hf32, hf43⟩,
      fun hv14 ↦ ((incomparabilityGraph_adj P v₀ v₅).mp
        (skew_incomp_of_fadj hF h50.1).symm).2.1 (hP.trans (hP.trans hobs'.1 hv14) hobs'.2.2.1)⟩
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
      (isInducedC4_incomparabilityGraph_of_adj hP hobs'.1 hobs'.2.2.1
        (skew_incomp_of_fadj hF h50.1).symm hv41.symm) with
    ⟨_, _, _, hf05⟩ | ⟨_, hf41, _, _⟩
  · exact (hF.isOriented.not_adj_symm h50.1 hf05).elim
  · exact hnoReg ⟨u, v, v₀, v₁, v₄, v₅, huv, hobs'.1, hobs'.2.2.1, hf0v, hf41, hfu5⟩

private lemma skewStep_no_new_skewed_case_v23 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsSkewedObstruction P (skewStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅)
    (hn50 : ¬ (skewFrontDigraph P F u v).Adj v₅ v₀)
    (h23 : (skewFrontDigraph P F u v).Adj v₂ v₃) : False := by
  have huv := h23.2.padj
  obtain ⟨_, _, hf30, _⟩ := h23.2.base_edges hP hF hno22 hno31 hno21
  have hn34 : ¬ (skewFrontDigraph P F u v).Adj v₃ v₄ := fun h34 ↦
    hF.isOriented.not_adj_symm hf30 (h34.2.base_edges hP hF hno22 hno31 hno21).1
  have hn35 : ¬ (skewFrontDigraph P F u v).Adj v₃ v₅ := fun h35 ↦
    hF.isOriented.not_adj_symm hf30 (h35.2.base_edges hP hF hno22 hno31 hno21).1
  have hf43 := skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 hn34
  have hf05 := skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.1 hn50
  have hf53 := (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.2 hn35).1
  rcases h23.2 with ⟨u₂, u₃, u₄, u₅, huobs, hfront⟩
  have hu3eq : u₃ = v₃ := hfront.elim (fun h ↦ h.2.symm) (fun h ↦ h.2.symm)
  have hf4u3 : F.Adj v₄ u₃ := hu3eq ▸ hf43.1
  have hv0u5 : P.Adj v₀ u₅ := by
    have hv02 := hobs'.adj_v0_v2 hP
    rcases hfront with ⟨rfl, _⟩ | ⟨rfl, _⟩
    exacts [hP.trans hv02 huobs.2.2.1, hv02]
  have huv5 : (incomparabilityGraph P).Adj u v₅ := (incomparabilityGraph_adj P u v₅).mpr
    ⟨fun h ↦ hno31 v₄ v u₂ u₃ ⟨hP.trans (h ▸ hobs'.2.2.1) huv,
        huobs.2.1, huobs.2.2.2.1, hf4u3⟩,
      fun huv5 ↦ hno22 u v₅ v₀ u₅ ⟨huv5, hv0u5, hf05.1, huobs.2.2.2.2.2.1⟩,
      fun hv5u ↦ hno31 v₄ v u₂ u₃ ⟨hP.trans (hP.trans hobs'.2.2.1 hv5u) huv,
        huobs.2.1, huobs.2.2.2.1, hf4u3⟩⟩
  have hvv4 : (incomparabilityGraph P).Adj v v₄ := (incomparabilityGraph_adj P v v₄).mpr
    ⟨fun h ↦ hno22 u v₅ v₀ u₅ ⟨hP.trans huv (h ▸ hobs'.2.2.1), hv0u5, hf05.1, huobs.2.2.2.2.2.1⟩,
      fun hvv4 ↦ hno22 u v₅ v₀ u₅ ⟨hP.trans (hP.trans huv hvv4) hobs'.2.2.1,
        hv0u5, hf05.1, huobs.2.2.2.2.2.1⟩,
      fun hv4v ↦ hno31 v₄ v u₂ u₃ ⟨hv4v, huobs.2.1, huobs.2.2.2.1, hf4u3⟩⟩
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
      (isInducedC4_incomparabilityGraph_of_adj hP huv hobs'.2.2.1 huv5 hvv4) with
    ⟨_, _, _, hfu5⟩ | ⟨_, hf41, _, _⟩
  · exact hf43.2 ⟨hf43.1, u₂, v₃, v₄, v₅,
      ⟨huv, huobs.2.1, hobs'.2.2.1, hu3eq ▸ huobs.2.2.2.1, hf43.1, hfu5, hf53⟩, .inl ⟨rfl, rfl⟩⟩
  · exact hnoReg ⟨u, v, v₄, v₅, v₀, u₅, huv, hobs'.2.2.1, hv0u5,
      hf41, hf05.1, huobs.2.2.2.2.2.1⟩

private lemma skewStep_no_new_skewed_case_v35 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsSkewedObstruction P (skewStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅)
    (hn50 : ¬ (skewFrontDigraph P F u v).Adj v₅ v₀)
    (hn23 : ¬ (skewFrontDigraph P F u v).Adj v₂ v₃)
    (h35 : (skewFrontDigraph P F u v).Adj v₃ v₅) :
    ∃ v₂' v₃' v₄' v₅' : V, IsSkewedObstruction P F v₀ v₁ v₂' v₃' v₄' v₅' := by
  have huv := h35.2.padj
  obtain ⟨_, _, hf50', _⟩ := h35.2.base_edges hP hF hno22 hno31 hno21
  have hf32 := (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn23).1
  have hf05 := skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.1 hn50
  have hF' := isEdgeSetOrientation_skewStep (P := P) hF u v
  have hno22' := skewStep_not_isForbiddenTwoPlusTwo hP hF hno22 hno31 hno21 hnoReg u v
  have hno31' := skewStep_not_isForbiddenThreePlusOne hP hF hno22 hno31 hno21 hnoReg u v
  have hno21' := skewStep_not_isForbiddenTwoPlusOne hP hF hno22 hno31 hno21 hnoReg u v
  have hf15' := (hobs'.extra_edges hP hF' hno22' hno31' hno21').2.2.1
  have hn51 : ¬ (skewFrontDigraph P F u v).Adj v₅ v₁ := fun h51 ↦
    hF.isOriented.not_adj_symm hf50' (h51.2.base_edges hP hF hno22 hno31 hno21).1
  have hf15 : F.Adj v₁ v₅ := (skew_reverseArcSet_adj_of_not_rev hf15' hn51).1
  rcases h35.2 with ⟨u₂, u₃, u₄, u₅, huobs, hfront⟩
  obtain rfl : v₅ = u₃ := hfront.elim (fun h ↦ h.2) (fun h ↦ h.2)
  have huv1 : (incomparabilityGraph P).Adj u v₁ := by
    rw [incomparabilityGraph_adj]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hno31 v₀ v u₂ v₅ ⟨hP.trans hobs'.1 (heq ▸ huv), huobs.2.1, huobs.2.2.2.1, hf05.1⟩
    · intro huv1
      rcases hfront with ⟨h34, -⟩ | ⟨h35_u, -⟩
      · obtain rfl : v₃ = u₄ := h34
        exact hno22 u v₂ v₃ u₅ ⟨hP.trans huv1 hobs'.2.1, huobs.2.2.1, hf32, huobs.2.2.2.2.2.1⟩
      · obtain rfl : v₃ = u₅ := h35_u
        exact hno31 u v₁ v₂ v₃ ⟨huv1, hobs'.2.1, hf32, huobs.2.2.2.2.2.1⟩
    · intro hv1u
      exact hno31 v₀ v u₂ v₅
        ⟨hP.trans (hP.trans hobs'.1 hv1u) huv, huobs.2.1, huobs.2.2.2.1, hf05.1⟩
  have hvv0 : (incomparabilityGraph P).Adj v v₀ := by
    rw [incomparabilityGraph_adj]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have huv1 : P.Adj u v₁ := hP.trans huv (heq ▸ hobs'.1)
      rcases hfront with ⟨h34, -⟩ | ⟨h35_u, -⟩
      · obtain rfl : v₃ = u₄ := h34
        exact hno22 u v₂ v₃ u₅ ⟨hP.trans huv1 hobs'.2.1, huobs.2.2.1, hf32, huobs.2.2.2.2.2.1⟩
      · obtain rfl : v₃ = u₅ := h35_u
        exact hno31 u v₁ v₂ v₃ ⟨huv1, hobs'.2.1, hf32, huobs.2.2.2.2.2.1⟩
    · intro hvv0
      have huv1 : P.Adj u v₁ := hP.trans (hP.trans huv hvv0) hobs'.1
      rcases hfront with ⟨h34, -⟩ | ⟨h35_u, -⟩
      · obtain rfl : v₃ = u₄ := h34
        exact hno22 u v₂ v₃ u₅ ⟨hP.trans huv1 hobs'.2.1, huobs.2.2.1, hf32, huobs.2.2.2.2.2.1⟩
      · obtain rfl : v₃ = u₅ := h35_u
        exact hno31 u v₁ v₂ v₃ ⟨huv1, hobs'.2.1, hf32, huobs.2.2.2.2.2.1⟩
    · intro hv0v
      exact hno31 v₀ v u₂ v₅ ⟨hv0v, huobs.2.1, huobs.2.2.2.1, hf05.1⟩
  rcases (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22 _ _ _ _
      (isInducedC4_incomparabilityGraph_of_adj hP huv hobs'.1 huv1 hvv0) with
    ⟨_, _, _, hfu1⟩ | ⟨_, hfv0, _, _⟩
  · exact (hf05.2 ⟨hf05.1, u₂, v₅, v₀, v₁,
      ⟨huv, huobs.2.1, hobs'.1, huobs.2.2.2.1, hf05.1, hfu1, hf15⟩, .inl ⟨rfl, rfl⟩⟩).elim
  · rcases hfront with ⟨h34, -⟩ | ⟨h35_u, -⟩
    · obtain rfl : v₃ = u₄ := h34
      exact (hnoReg ⟨u, v, v₀, v₂, v₃, u₅,
        huv, hobs'.adj_v0_v2 hP, huobs.2.2.1, hfv0, hf32, huobs.2.2.2.2.2.1⟩).elim
    · obtain rfl : v₃ = u₅ := h35_u
      obtain ⟨_, _, hf15_u, _⟩ := huobs.extra_edges hP hF hno22 hno31 hno21
      exact ⟨v₂, v₃, u, v, hobs'.1, hobs'.2.1, huv, hf32, huobs.2.2.2.2.2.1, hfv0, hf15_u⟩

/-- **Claim `claim:Lemma4:B:skewed obstruction`**: if `P + skewStep P F u v` contains a skewed
obstruction with base `(v₀, v₁)`, then `P + F` already contains a skewed obstruction with base
`(v₀, v₁)`. -/
theorem skewStep_no_new_skewed (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) {u v v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (hobs' : IsSkewedObstruction P (skewStep P F u v) v₀ v₁ v₂ v₃ v₄ v₅) :
    ∃ v₂' v₃' v₄' v₅' : V, IsSkewedObstruction P F v₀ v₁ v₂' v₃' v₄' v₅' := by
  by_cases h50 : (skewFrontDigraph P F u v).Adj v₅ v₀
  · exact (skewStep_no_new_skewed_case_v50 hP hF hno22 hno31 hno21 hnoReg hobs' h50).elim
  · by_cases h23 : (skewFrontDigraph P F u v).Adj v₂ v₃
    · exact (skewStep_no_new_skewed_case_v23 hP hF hno22 hno31 hno21 hnoReg hobs' h50 h23).elim
    · by_cases h35 : (skewFrontDigraph P F u v).Adj v₃ v₅
      · exact skewStep_no_new_skewed_case_v35 hP hF hno22 hno31 hno21 hnoReg hobs' h50 h23 h35
      · by_cases h34 : (skewFrontDigraph P F u v).Adj v₃ v₄
        · exact (hno21 v₄ v₅ v₃ ⟨hobs'.2.2.1,
            (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.2 h35).1, h34.1⟩).elim
        · exact ⟨v₂, v₃, v₄, v₅, hobs'.1, hobs'.2.1, hobs'.2.2.1,
            (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 h23).1,
            (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 h34).1,
            (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.1 h50).1,
            (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.2 h35).1⟩

/-- **Claim `claim:Lemma4:B:remove`**: `P + skewStep P F u v` contains no skewed obstructions
with base `(u, v)`. -/
theorem skewStep_removes_base (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) (u v : V) :
    ∀ v₂ v₃ v₄ v₅ : V, ¬ IsSkewedObstruction P (skewStep P F u v) u v v₂ v₃ v₄ v₅ := by
  intro v₂ v₃ v₄ v₅ hobs'
  have hn50 : ¬ (skewFrontDigraph P F u v).Adj v₅ u := fun h50 ↦
    hF.isLoopless.not_adj_self u (h50.2.base_edges hP hF hno22 hno31 hno21).2.2.1
  have hn23 : ¬ (skewFrontDigraph P F u v).Adj v₂ v₃ := fun h23 ↦
    ((incomparabilityGraph_adj P v v₂).mp
      (skew_incomp_of_fadj hF (h23.2.base_edges hP hF hno22 hno31 hno21).2.1)).2.1 hobs'.2.1
  have hn35 : ¬ (skewFrontDigraph P F u v).Adj v₃ v₅ := fun h35 ↦
    hF.isOriented.not_adj_symm
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.1 hn50).1
      (h35.2.base_edges hP hF hno22 hno31 hno21).2.2.1
  have hn34 : ¬ (skewFrontDigraph P F u v).Adj v₃ v₄ := fun h34 ↦
    hno21 v₄ v₅ v₃ ⟨hobs'.2.2.1,
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.2 hn35).1, h34.1⟩
  have hobs : IsSkewedObstruction P F u v v₂ v₃ v₄ v₅ :=
    ⟨hobs'.1, hobs'.2.1, hobs'.2.2.1,
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.1 hn23).1,
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.1 hn34).1,
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.1 hn50).1,
      (skew_reverseArcSet_adj_of_not_rev hobs'.2.2.2.2.2.2 hn35).1⟩
  exact skew_not_reverseArcSet_adj_of_dir (skewFrontDigraph_le P F u v) hF.isOriented
    ⟨hobs.2.2.2.2.1, v₂, v₃, v₄, v₅, hobs, .inl ⟨rfl, rfl⟩⟩ hobs'.2.2.2.2.1

end SkewedObstructionElimination

/-! ### 4. Phase 2 and Full Algorithm 3 (`algo:lemma4`, Lemma 17 `lemma:recognition:4`) -/

section Algo3Phase2AndLemma17
variable {V : Type*}

/-- Repaired finite arc set $B_{(u, v)}$ for Phase 2 of Algorithm 3 (`figs/algo3.tex:19-27`),
scanning pairs `(v₄, v₃), (v₂, v₅) ∈ F` (per Proposition 15) rather than `(v₅, v₂) ∈ F`. -/
def algo3SkewFinset (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (u v : V) : Finset (V × V) :=
  let arcs := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  (arcs ×ˢ arcs).biUnion fun q ↦
    if P.Adj v q.2.1 ∧ P.Adj q.1.1 q.2.2 ∧
        F.Adj q.1.2 q.2.1 ∧ F.Adj q.2.2 q.1.2 ∧ F.Adj u q.2.2 then
      {(q.1.1, q.1.2), (q.2.2, q.1.2)} else ∅

theorem mem_algo3SkewFinset_iff {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] {u v x y : V} :
    (x, y) ∈ algo3SkewFinset P F u v ↔
      ∃ v₂ v₃ v₄ v₅ : V, P.Adj v v₂ ∧ P.Adj v₄ v₅ ∧
        F.Adj v₃ v₂ ∧ F.Adj v₄ v₃ ∧ F.Adj u v₅ ∧ F.Adj v₅ v₃ ∧ F.Adj v₂ v₅ ∧
        ((x = v₄ ∧ y = v₃) ∨ (x = v₅ ∧ y = v₃)) := by
  simp only [algo3SkewFinset, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨v₄, v₃⟩, ⟨v₂, v₅⟩⟩, ⟨hf43, hf25⟩, hmem⟩
    split_ifs at hmem with hcond
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hmem
      exact ⟨v₂, v₃, v₄, v₅, hcond.1, hcond.2.1, hcond.2.2.1, hf43,
        hcond.2.2.2.2, hcond.2.2.2.1, hf25, hmem⟩
    · simp at hmem
  · rintro ⟨v₂, v₃, v₄, v₅, hp12, hp45, hf32, hf43, hf05, hf53, hf25, hfront⟩
    refine ⟨((v₄, v₃), (v₂, v₅)), ⟨hf43, hf25⟩, ?_⟩
    split_ifs with hcond
    · simpa [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] using hfront
    · exact (hcond ⟨hp12, hp45, hf32, hf53, hf05⟩).elim

/-- Digraph of skewed-front arcs $B_{(u, v)}$ computed by repaired Phase 2 of Algorithm 3. -/
def algo3SkewEdges (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (u v : V) : Digraph V where
  Adj x y := (x, y) ∈ algo3SkewFinset P F u v

/-- Correctness of repaired Phase 2 inner loop: `algo3SkewEdges P F u v = skewFrontDigraph P F u v`
whenever `P` is a strict partial order, `(u, v) ∈ P`, and `P + F` avoids forbidden $\mathbf{2+2}$,
$\mathbf{3+1}$, and $\mathbf{2+1}$. -/
theorem algo3SkewEdges_eq {P F : Digraph V} [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) {u v : V} (huv : P.Adj u v) :
    algo3SkewEdges P F u v = skewFrontDigraph P F u v := by
  ext x y; change (x, y) ∈ algo3SkewFinset P F u v ↔ (skewFrontDigraph P F u v).Adj x y
  rw [mem_algo3SkewFinset_iff, skewFrontDigraph_adj_iff, isSkewedFront_iff]
  constructor
  · rintro ⟨v₂, v₃, v₄, v₅, hp12, hp45, hf32, hf43, hf05, hf53, _, hfront⟩
    exact ⟨v₂, v₃, v₄, v₅, ⟨huv, hp12, hp45, hf32, hf43, hf05, hf53⟩, hfront⟩
  · rintro ⟨v₂, v₃, v₄, v₅, hobs, hfront⟩
    exact ⟨v₂, v₃, v₄, v₅, hobs.2.1, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2.1,
      hobs.2.2.2.2.2.1, hobs.2.2.2.2.2.2, (hobs.extra_edges hP hF hno22 hno31 hno21).1, hfront⟩

/-- Single iteration of repaired Phase 2 of Algorithm 3 on arc-finset state `S`. -/
def algo3SkewArcStep (P : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableEq V]
    (S : Finset (V × V)) (p : V × V) : Finset (V × V) :=
  let B := @algo3SkewFinset V P (digraphOfFinset S) _ _
    (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2
  (S \ B) ∪ B.image Prod.swap

private lemma digraphOfFinset_algo3SkewArcStep (P : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableEq V] (S : Finset (V × V)) (p : V × V) :
    digraphOfFinset (algo3SkewArcStep P S p) =
      reverseArcSet (digraphOfFinset S) (@algo3SkewEdges V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2) := by
  ext x y
  simp only [digraphOfFinset_adj, algo3SkewArcStep, algo3SkewEdges, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq,
    reverseArcSet_adj]
  exact or_congr_right
    ⟨fun ⟨_, _, hab, h1, h2⟩ ↦ h1 ▸ h2 ▸ hab, fun hyx ↦ ⟨y, x, hyx, rfl, rfl⟩⟩

/-- Computable Phase 2 loop of Algorithm 3 folding over a given list `pairs` of `P`-arcs. -/
def algo3RemoveSkewedOn (P F : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableRel F.Adj]
    [DecidableEq V] (pairs : List (V × V)) : Digraph V :=
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  digraphOfFinset (pairs.foldl (algo3SkewArcStep P) init)

private lemma algo3RemoveSkewed_fold_inv {P : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableEq V] (hP : IsStrictPartialOrder P) :
    ∀ (pairs : List (V × V)) (S : Finset (V × V)), (∀ p ∈ pairs, P.Adj p.1 p.2) →
      IsEdgeSetOrientation (digraphOfFinset S) (edgeSetEo P) →
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P (digraphOfFinset S) x y z w) →
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P (digraphOfFinset S) x y z w) →
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P (digraphOfFinset S) x y z) →
      ¬ HasRegularObstruction P (digraphOfFinset S) →
      let F'' := digraphOfFinset (pairs.foldl (algo3SkewArcStep P) S)
      IsEdgeSetOrientation F'' (edgeSetEo P) ∧
        (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F'' x y z w) ∧
        (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F'' x y z w) ∧
        (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F'' x y z) ∧
        ¬ HasRegularObstruction P F'' ∧
        (∀ v₀ v₁ : V, (∃ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P F'' v₀ v₁ v₂ v₃ v₄ v₅) →
          ∃ v₂ v₃ v₄ v₅ : V, IsSkewedObstruction P (digraphOfFinset S) v₀ v₁ v₂ v₃ v₄ v₅) ∧
        (∀ p ∈ pairs, ∀ v₂ v₃ v₄ v₅ : V, ¬ IsSkewedObstruction P F'' p.1 p.2 v₂ v₃ v₄ v₅) := by
  intro pairs; induction pairs with
  | nil =>
    intro S _ hF hno22 hno31 hno21 hnoReg
    exact ⟨hF, hno22, hno31, hno21, hnoReg, fun _ _ h ↦ h, fun _ hm ↦ by cases hm⟩
  | cons p ps ih =>
    intro S hpadj hF hno22 hno31 hno21 hnoReg
    have hstep : digraphOfFinset (algo3SkewArcStep P S p) =
        skewStep P (digraphOfFinset S) p.1 p.2 := by
      rw [digraphOfFinset_algo3SkewArcStep, skewStep_def]; congr 1
      exact @algo3SkewEdges_eq V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _
        hP hF hno22 hno31 hno21 p.1 p.2 (hpadj p (.head _))
    obtain ⟨hF'', h22'', h31'', h21'', hreg'', hmono, helim⟩ := ih (algo3SkewArcStep P S p)
      (fun q hq ↦ hpadj q (.tail p hq)) (hstep ▸ isEdgeSetOrientation_skewStep hF p.1 p.2)
      (hstep ▸ skewStep_not_isForbiddenTwoPlusTwo hP hF hno22 hno31 hno21 hnoReg p.1 p.2)
      (hstep ▸ skewStep_not_isForbiddenThreePlusOne hP hF hno22 hno31 hno21 hnoReg p.1 p.2)
      (hstep ▸ skewStep_not_isForbiddenTwoPlusOne hP hF hno22 hno31 hno21 hnoReg p.1 p.2)
      (hstep ▸ skewStep_no_new_regular hP hF hno22 hno31 hno21 hnoReg p.1 p.2)
    refine ⟨hF'', h22'', h31'', h21'', hreg'', fun v₀ v₁ hobs ↦ ?_,
      fun q hq v₂ v₃ v₄ v₅ hobs ↦ ?_⟩
    · obtain ⟨v₂, v₃, v₄, v₅, hobs₁⟩ := hmono v₀ v₁ hobs
      rw [hstep] at hobs₁
      exact skewStep_no_new_skewed hP hF hno22 hno31 hno21 hnoReg hobs₁
    · rcases List.mem_cons.mp hq with rfl | hqps
      · obtain ⟨v₂', v₃', v₄', v₅', hobs₁⟩ := hmono q.1 q.2 ⟨v₂, v₃, v₄, v₅, hobs⟩
        rw [hstep] at hobs₁
        exact skewStep_removes_base hP hF hno22 hno31 hno21 q.1 q.2 v₂' v₃' v₄' v₅' hobs₁
      · exact helim q hqps v₂ v₃ v₄ v₅ hobs

/-- Specification of `algo3RemoveSkewedOn`: folding over any list `pairs` covering all `P`-arcs
eliminates all skewed obstructions while preserving orientation, forbidden-configuration avoidance,
and absence of regular obstructions. -/
theorem algo3RemoveSkewedOn_spec {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) {pairs : List (V × V)}
    (hsub : ∀ p ∈ pairs, P.Adj p.1 p.2) (hcov : ∀ u v : V, P.Adj u v → (u, v) ∈ pairs) :
    let F' := algo3RemoveSkewedOn P F pairs
    IsEdgeSetOrientation F' (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F' x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F' x y z) ∧
      ¬ HasObstruction P F' := by
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  have hinit : digraphOfFinset init = F := by ext x y; simp [init]
  obtain ⟨hF', h22', h31', h21', hreg', _, helim⟩ := algo3RemoveSkewed_fold_inv hP pairs init hsub
    (hinit ▸ hF) (hinit ▸ hno22) (hinit ▸ hno31) (hinit ▸ hno21) (hinit ▸ hnoReg)
  refine ⟨hF', h22', h31', h21', fun hobs ↦ hobs.elim hreg' ?_⟩
  rintro ⟨v₀, v₁, v₂, v₃, v₄, v₅, hsk⟩
  exact helim (v₀, v₁) (hcov v₀ v₁ hsk.1) v₂ v₃ v₄ v₅ hsk

/-- Phase 2 of repaired Algorithm 3: removes all skewed obstructions from a regular-obstruction-free
orientation `F`. -/
noncomputable def algo3RemoveSkewed (P F : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] : Digraph V :=
  algo3RemoveSkewedOn P F ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).toList

/-- Correctness of Phase 2 of repaired Algorithm 3. -/
theorem algo3RemoveSkewed_spec {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) :
    let F' := algo3RemoveSkewed P F
    IsEdgeSetOrientation F' (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F' x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F' x y z) ∧
      ¬ HasObstruction P F' :=
  algo3RemoveSkewedOn_spec hP hF hno22 hno31 hno21 hnoReg
    (fun _ hp ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2)
    (fun _ _ huv ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))

/-- **Repaired Algorithm 3 (`algo:lemma4`)**: removes all regular and skewed obstructions from `F`
while preserving orientation of `edgeSetEo P` and avoidance of forbidden $\mathbf{2+2}$,
$\mathbf{3+1}$, and $\mathbf{2+1}$. -/
noncomputable def algo3RemoveObstructions (P F : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] : Digraph V :=
  let F'' := algo3RemoveRegular P F
  let _ : DecidableRel F''.Adj := Classical.decRel F''.Adj
  algo3RemoveSkewed P F''

/-- **Lemma 17 (`lemma:recognition:4`)**: given an orientation `F` of `edgeSetEo P` avoiding
forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$, `algo3RemoveObstructions P F` outputs
an orientation `F'` of `edgeSetEo P` avoiding all forbidden configurations and all obstructions. -/
theorem algo3RemoveObstructions_spec {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    let F' := algo3RemoveObstructions P F
    IsEdgeSetOrientation F' (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F' x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F' x y z) ∧
      ¬ HasObstruction P F' := by
  classical
  dsimp only [algo3RemoveObstructions]
  obtain ⟨hF'', h22'', h31'', h21'', hreg''⟩ :=
    algo3RemoveRegular_spec hP hF hno22 hno31 hno21
  exact algo3RemoveSkewed_spec hP hF'' h22'' h31'' h21'' hreg''

/-- Literal finite arc set computed by line 21 of `figs/algo3.tex` checking `(v₅, v₂) ∈ F`. -/
def algo3LiteralSkewFinset (P F : Digraph V) [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (u v : V) : Finset (V × V) :=
  let arcs := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  (arcs ×ˢ arcs).biUnion fun q ↦
    if P.Adj v q.2.2 ∧ P.Adj q.1.1 q.2.1 ∧
        F.Adj q.1.2 q.2.2 ∧ F.Adj q.2.1 q.1.2 ∧ F.Adj u q.2.1 then
      {(q.1.1, q.1.2), (q.2.1, q.1.2)} else ∅

/-- Single iteration of the literal Phase 2 loop from `figs/algo3.tex:19-27`. -/
def algo3LiteralSkewArcStep (P : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableEq V]
    (S : Finset (V × V)) (p : V × V) : Finset (V × V) :=
  let B := @algo3LiteralSkewFinset V P (digraphOfFinset S) _ _
    (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2
  (S \ B) ∪ B.image Prod.swap

/-- Definitional unfolding of `algo3LiteralSkewArcStep`. -/
lemma algo3LiteralSkewArcStep_def (P : Digraph V) [Fintype V] [DecidableRel P.Adj] [DecidableEq V]
    (S : Finset (V × V)) (p : V × V) :
    algo3LiteralSkewArcStep P S p =
      let B := @algo3LiteralSkewFinset V P (digraphOfFinset S) _ _
        (fun x y ↦ inferInstanceAs (Decidable ((x, y) ∈ S))) _ p.1 p.2
      (S \ B) ∪ B.image Prod.swap := rfl

/-- Literal Algorithm 3 (`figs/algo3.tex`) running Phase 1 followed by literal Phase 2. -/
noncomputable def algo3LiteralRemoveObstructions (P F : Digraph V) [Fintype V]
    [DecidableRel P.Adj] [DecidableRel F.Adj] [DecidableEq V] : Digraph V :=
  let pairs := ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).toList
  let F'' := algo3RemoveRegularOn P F pairs
  let _ : DecidableRel F''.Adj := Classical.decRel F''.Adj
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F''.Adj p.1 p.2
  digraphOfFinset (pairs.foldl (algo3LiteralSkewArcStep P) init)

/-- Definitional unfolding of `algo3LiteralRemoveObstructions`. -/
lemma algo3LiteralRemoveObstructions_def (P F : Digraph V) [Fintype V]
    [DecidableRel P.Adj] [DecidableRel F.Adj] [DecidableEq V] :
    algo3LiteralRemoveObstructions P F =
      let pairs := ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).toList
      let F'' := algo3RemoveRegularOn P F pairs
      let _ : DecidableRel F''.Adj := Classical.decRel F''.Adj
      let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F''.Adj p.1 p.2
      digraphOfFinset (pairs.foldl (algo3LiteralSkewArcStep P) init) := rfl

/-- On any orientation `F` of `edgeSetEo P` avoiding forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and
$\mathbf{2+1}$ with `(u, v) ∈ P`, the literal Phase 2 set `algo3LiteralSkewFinset P F u v` is empty
because Proposition 15 forces `(v₂, v₅) ∈ F`, contradicting asymmetry when `(v₅, v₂) ∈ F` is
checked (`figs/algo3.tex:21`). -/
theorem algo3LiteralSkewFinset_eq_empty {P F : Digraph V} [Fintype V] [DecidableRel P.Adj]
    [DecidableRel F.Adj] [DecidableEq V] (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) {u v : V} (huv : P.Adj u v) :
    algo3LiteralSkewFinset P F u v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ hm
  simp only [algo3LiteralSkewFinset, Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and] at hm
  rcases hm with ⟨⟨⟨v₄, v₃⟩, ⟨v₅, v₂⟩⟩, ⟨hf43, hf52⟩, hmem⟩
  split_ifs at hmem with hcond
  · have hobs : IsSkewedObstruction P F u v v₂ v₃ v₄ v₅ :=
      ⟨huv, hcond.1, hcond.2.1, hcond.2.2.1, hf43, hcond.2.2.2.2, hcond.2.2.2.1⟩
    exact hF.isOriented.not_adj_symm hf52 (hobs.extra_edges hP hF hno22 hno31 hno21).1
  · simp at hmem

end Algo3Phase2AndLemma17

end Papers.arxiv_1907_07845
