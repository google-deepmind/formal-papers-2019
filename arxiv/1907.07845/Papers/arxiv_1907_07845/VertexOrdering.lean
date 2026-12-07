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

public import PaperLib.Combinatorics.SimpleGraph.Strength
public import Papers.arxiv_1907_07845.RecognitionMain
public import Papers.arxiv_1907_07845.OrderSeparations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Linear-Semiorders: Vertex Ordering Characterization and Algorithm 3 Erratum Witness

Formalization of Section 6.1 (`sec:byproducts`, vertex ordering characterization Corollary and
`figs/forbidden/{cpc,p1,p2,k1,k2}.tex`) and the counterexample for Algorithm 3 (`algo:lemma4`,
`figs/algo3.tex:21`) in Asahi Takaoka, *"Linear-semiorders and their incomparability graphs"*
(`arXiv:1907.07845v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Forbidden vertex-ordering patterns (`figs/forbidden/{cpc,p1,p2,k1,k2}.tex`)**:
   `HasCPCPattern`, `HasP1Pattern`, `HasP2Pattern`, `HasK1Pattern`, `HasK2Pattern`,
   `AvoidsLinearSemiorderPatterns`, and canonical bridge to `SimpleGraph.IsVertexOrdering`.
2. **Vertex ordering characterization (Section 6.1 Corollary)**:
   `isIncomparabilityGraphOfLinearSemiorder_iff_exists_vertexOrdering_strictLinear`,
   `isIncomparabilityGraphOfLinearSemiorder_iff_exists_isVertexOrdering`,
   noncomputable synthesis `computeLinearSemiorderVertexOrdering`, complement edge-count bridge
   for the $O(m^2 \bar{m})$ bound, and worked witness on `chevronOrder`.
3. **Negative graph recognition witness**: `not_isComparabilityGraphOfLinearSemiorder_orderPI`.
4. **Algorithm 3 erratum witness (`figs/algo3.tex:21`)**: `skewObstructionPoset` and
   `skewObstructionOrient` on `Fin 7`, showing that literal Phase 2 preserves a skewed
   obstruction and cycle (`HasSkewedObstruction`, `¬ IsAcyclic`), whereas repaired
   `algo3RemoveObstructions` removes all obstructions and renders `P ⊔ F''` acyclic.

## Formalization Notes
- Algorithm 3 (, `figs/algo3.tex:21`) in `arXiv:1907.07845v2`: Phase 2 scans
  `(v₅, v₂) ∈ F` instead of `(v₂, v₅) ∈ F`. Witnessed here by `(skewObstructionPoset,
  skewObstructionOrient)` on `Fin 7`.
- Minor figure label typo in `figs/forbidden/cpc.tex`: the rightmost vertex is labeled `$x$` while
  the main text (`main.tex:2968`) writes `u ≺ v ≺ w`.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

open Finset Function

/-! ### 1. Forbidden Vertex-Ordering Patterns and Section 6.1 Corollary -/

section VertexOrderingCharacterization
variable {V : Type*}

/-- Co-comparability transitivity obstruction (`figs/forbidden/cpc.tex`): `u ≺_L v ≺_L w`,
`¬ G.Adj u v`, `¬ G.Adj v w`, and `G.Adj u w`. -/
def HasCPCPattern (G : SimpleGraph V) (L : Digraph V) (u v w : V) : Prop :=
  L.Adj u v ∧ L.Adj v w ∧ ¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w
lemma hasCPCPattern_def (G : SimpleGraph V) (L : Digraph V) (u v w : V) :
    HasCPCPattern G L u v w =
      (L.Adj u v ∧ L.Adj v w ∧ ¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w) := rfl
@[simp, grind =] theorem hasCPCPattern_iff {G : SimpleGraph V} {L : Digraph V} {u v w : V} :
    HasCPCPattern G L u v w ↔
      L.Adj u v ∧ L.Adj v w ∧ ¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w := .rfl

/-- Forbidden vertex-ordering pattern $P_1$ (`figs/forbidden/p1.tex`): `u ≺_L v ≺_L w ≺_L x`,
`G.Adj u w`, `G.Adj v x`, `¬ G.Adj u x`, `¬ G.Adj v w`. -/
def HasP1Pattern (G : SimpleGraph V) (L : Digraph V) (u v w x : V) : Prop :=
  L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj v x ∧ ¬ G.Adj u x ∧ ¬ G.Adj v w
lemma hasP1Pattern_def (G : SimpleGraph V) (L : Digraph V) (u v w x : V) :
    HasP1Pattern G L u v w x =
      (L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj v x ∧
        ¬ G.Adj u x ∧ ¬ G.Adj v w) := rfl
@[simp, grind =] theorem hasP1Pattern_iff {G : SimpleGraph V} {L : Digraph V} {u v w x : V} :
    HasP1Pattern G L u v w x ↔
      L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj v x ∧
        ¬ G.Adj u x ∧ ¬ G.Adj v w := .rfl

/-- Forbidden vertex-ordering pattern $P_2$ (`figs/forbidden/p2.tex`): `u ≺_L v ≺_L w ≺_L x`,
`¬ G.Adj u w`, `¬ G.Adj v x`, `G.Adj u x`, `G.Adj v w`. -/
def HasP2Pattern (G : SimpleGraph V) (L : Digraph V) (u v w x : V) : Prop :=
  L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v x ∧ G.Adj u x ∧ G.Adj v w
lemma hasP2Pattern_def (G : SimpleGraph V) (L : Digraph V) (u v w x : V) :
    HasP2Pattern G L u v w x =
      (L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v x ∧
        G.Adj u x ∧ G.Adj v w) := rfl
@[simp, grind =] theorem hasP2Pattern_iff {G : SimpleGraph V} {L : Digraph V} {u v w x : V} :
    HasP2Pattern G L u v w x ↔
      L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj v x ∧
        G.Adj u x ∧ G.Adj v w := .rfl

/-- Forbidden vertex-ordering pattern $K_1$ (`figs/forbidden/k1.tex`): `u ≺_L v ≺_L w ≺_L x`,
`G.Adj u w`, `G.Adj w x`, `¬ G.Adj u v`, `¬ G.Adj v x`. -/
def HasK1Pattern (G : SimpleGraph V) (L : Digraph V) (u v w x : V) : Prop :=
  L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj w x ∧ ¬ G.Adj u v ∧ ¬ G.Adj v x
lemma hasK1Pattern_def (G : SimpleGraph V) (L : Digraph V) (u v w x : V) :
    HasK1Pattern G L u v w x =
      (L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj w x ∧
        ¬ G.Adj u v ∧ ¬ G.Adj v x) := rfl
@[simp, grind =] theorem hasK1Pattern_iff {G : SimpleGraph V} {L : Digraph V} {u v w x : V} :
    HasK1Pattern G L u v w x ↔
      L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ G.Adj u w ∧ G.Adj w x ∧
        ¬ G.Adj u v ∧ ¬ G.Adj v x := .rfl

/-- Forbidden vertex-ordering pattern $K_2$ (`figs/forbidden/k2.tex`): `u ≺_L v ≺_L w ≺_L x`,
`¬ G.Adj u w`, `¬ G.Adj w x`, `G.Adj u v`, `G.Adj v x`. -/
def HasK2Pattern (G : SimpleGraph V) (L : Digraph V) (u v w x : V) : Prop :=
  L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj w x ∧ G.Adj u v ∧ G.Adj v x
lemma hasK2Pattern_def (G : SimpleGraph V) (L : Digraph V) (u v w x : V) :
    HasK2Pattern G L u v w x =
      (L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj w x ∧
        G.Adj u v ∧ G.Adj v x) := rfl
@[simp, grind =] theorem hasK2Pattern_iff {G : SimpleGraph V} {L : Digraph V} {u v w x : V} :
    HasK2Pattern G L u v w x ↔
      L.Adj u v ∧ L.Adj v w ∧ L.Adj w x ∧ ¬ G.Adj u w ∧ ¬ G.Adj w x ∧
        G.Adj u v ∧ G.Adj v x := .rfl

/-- A vertex ordering `L` of `G` avoids all five forbidden patterns (`cpc`, `p1`, `p2`, `k1`, `k2`).
-/
def AvoidsLinearSemiorderPatterns (G : SimpleGraph V) (L : Digraph V) : Prop :=
  (∀ u v w : V, ¬ HasCPCPattern G L u v w) ∧
  (∀ u v w x : V, ¬ HasP1Pattern G L u v w x) ∧
  (∀ u v w x : V, ¬ HasP2Pattern G L u v w x) ∧
  (∀ u v w x : V, ¬ HasK1Pattern G L u v w x) ∧
  (∀ u v w x : V, ¬ HasK2Pattern G L u v w x)

lemma avoidsLinearSemiorderPatterns_def (G : SimpleGraph V) (L : Digraph V) :
    AvoidsLinearSemiorderPatterns G L =
      ((∀ u v w : V, ¬ HasCPCPattern G L u v w) ∧
       (∀ u v w x : V, ¬ HasP1Pattern G L u v w x) ∧
       (∀ u v w x : V, ¬ HasP2Pattern G L u v w x) ∧
       (∀ u v w x : V, ¬ HasK1Pattern G L u v w x) ∧
       (∀ u v w x : V, ¬ HasK2Pattern G L u v w x)) := rfl

@[grind =] theorem avoidsLinearSemiorderPatterns_iff {G : SimpleGraph V} {L : Digraph V} :
    AvoidsLinearSemiorderPatterns G L ↔
      (∀ u v w : V, ¬ HasCPCPattern G L u v w) ∧
      (∀ u v w x : V, ¬ HasP1Pattern G L u v w x) ∧
      (∀ u v w x : V, ¬ HasP2Pattern G L u v w x) ∧
      (∀ u v w x : V, ¬ HasK1Pattern G L u v w x) ∧
      (∀ u v w x : V, ¬ HasK2Pattern G L u v w x) := .rfl

/-- Strict linear order `u ≺ v ↔ f u < f v` induced by a numbering `f : V → ℕ`. -/
def orderOfVertexOrdering (f : V → ℕ) : Digraph V where
  Adj u v := f u < f v
lemma orderOfVertexOrdering_def (f : V → ℕ) :
    orderOfVertexOrdering f = ⟨fun u v ↦ f u < f v⟩ := rfl
@[simp, grind =] theorem orderOfVertexOrdering_adj (f : V → ℕ) (u v : V) :
    (orderOfVertexOrdering f).Adj u v ↔ f u < f v := .rfl

/-- A `SimpleGraph.IsVertexOrdering V f` induces a strict linear order `orderOfVertexOrdering f`. -/
theorem isStrictLinearOrder_orderOfVertexOrdering [Finite V] {f : V → ℕ}
    (hf : SimpleGraph.IsVertexOrdering V f) :
    IsStrictLinearOrder (orderOfVertexOrdering f) :=
  ⟨⟨fun _ h ↦ lt_irrefl _ h, fun _ _ _ ↦ lt_trans⟩,
    fun _ _ hne ↦ lt_or_gt_of_ne (hf.injective.ne hne)⟩

/-- Every strict linear order `L` on a finite type `V` comes from some canonical
`SimpleGraph.IsVertexOrdering V f`. -/
theorem exists_isVertexOrdering_orderOfVertexOrdering_eq [Finite V] {L : Digraph V}
    (hL : IsStrictLinearOrder L) :
    ∃ f : V → ℕ, SimpleGraph.IsVertexOrdering V f ∧ orderOfVertexOrdering f = L := by
  have := Fintype.ofFinite V
  let linV : LinearOrder V := hL.toLinearOrder
  let e : V ≃ Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm.toEquiv
  refine ⟨fun v ↦ (e v : ℕ) + 1, SimpleGraph.isVertexOrdering_of_fintype_equiv e, ?_⟩
  ext u v
  change (e u : ℕ) + 1 < (e v : ℕ) + 1 ↔ L.Adj u v
  rw [Nat.add_lt_add_iff_right, ← Fin.lt_def]
  exact (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm.lt_iff_lt

private lemma avoidsPatterns_of_rules {P L : Digraph V} (hP : IsStrictPartialOrder P)
    (hL : IsLinearExtension L P) (h22 : FulfillsTwoPlusTwoRule L P)
    (h31 : FulfillsThreePlusOneRule L P) :
    AvoidsLinearSemiorderPatterns (incomparabilityGraph P) L := by
  have padj_of : ∀ {a b : V}, L.Adj a b → ¬ (incomparabilityGraph P).Adj a b → P.Adj a b := by
    intro a b hlab hninc
    rcases (not_incomparabilityGraph_adj_iff_areComparable (hL.1.ne_of_adj hlab)).mp hninc with
      hp | hp
    · exact hp
    · exact (hL.1.not_adj_symm hlab (hL.le hp)).elim
  have ncmp_of : ∀ {a b : V}, (incomparabilityGraph P).Adj a b → ¬ AreComparable P a b :=
    fun hab ↦ not_or.mpr ((incomparabilityGraph_adj P _ _).mp hab).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro u v w ⟨hl1, hl2, hn1, hn2, hinc⟩
    exact ((incomparabilityGraph_adj P u w).mp hinc).2.1
      (hP.trans (padj_of hl1 hn1) (padj_of hl2 hn2))
  · rintro u v w x ⟨hl1, hl2, hl3, huw, hvx, hnux, hnvw⟩
    have h22_inst : IsTwoPlusTwo P u x v w :=
      ⟨padj_of (hL.1.trans (hL.1.trans hl1 hl2) hl3) hnux, padj_of hl2 hnvw,
        ncmp_of huw, ncmp_of hvx⟩
    rcases h22 h22_inst with hxv | hwu
    exacts [hL.1.not_adj_symm (hL.1.trans hl2 hl3) hxv, hL.1.not_adj_symm (hL.1.trans hl1 hl2) hwu]
  · rintro u v w x ⟨hl1, hl2, hl3, hnuw, hnvx, hux, hvw⟩
    have h22_inst : IsTwoPlusTwo P u w v x :=
      ⟨padj_of (hL.1.trans hl1 hl2) hnuw, padj_of (hL.1.trans hl2 hl3) hnvx,
        ncmp_of hux, ncmp_of hvw⟩
    rcases h22 h22_inst with hwv | hxu
    exacts [hL.1.not_adj_symm hl2 hwv,
      hL.1.not_adj_symm (hL.1.trans (hL.1.trans hl1 hl2) hl3) hxu]
  · rintro u v w x ⟨hl1, hl2, hl3, huw, hwx, hnuv, hnvx⟩
    have h31_inst : IsThreePlusOne P u v x w :=
      ⟨padj_of hl1 hnuv, padj_of (hL.1.trans hl2 hl3) hnvx, ncmp_of huw, ncmp_of hwx⟩
    rcases h31 h31_inst with hwu | hxw
    exacts [hL.1.not_adj_symm (hL.1.trans hl1 hl2) hwu, hL.1.not_adj_symm hl3 hxw]
  · rintro u v w x ⟨hl1, hl2, hl3, hnuw, hnwx, huv, hvx⟩
    have h31_inst : IsThreePlusOne P u w x v :=
      ⟨padj_of (hL.1.trans hl1 hl2) hnuw, padj_of hl3 hnwx, ncmp_of huv, ncmp_of hvx⟩
    rcases h31 h31_inst with hvu | hxv
    exacts [hL.1.not_adj_symm hl1 hvu, hL.1.not_adj_symm (hL.1.trans hl2 hl3) hxv]

private def orderFromPatterns (G : SimpleGraph V) (L : Digraph V) : Digraph V where
  Adj u v := u ≠ v ∧ ¬ G.Adj u v ∧ L.Adj u v

private lemma rules_of_avoidsPatterns {G : SimpleGraph V} {L : Digraph V}
    (hL : IsStrictLinearOrder L) (hav : AvoidsLinearSemiorderPatterns G L) :
    let P := orderFromPatterns G L
    IsStrictPartialOrder P ∧ incomparabilityGraph P = G ∧
      IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P := by
  intro P
  have hP : IsStrictPartialOrder P := by
    refine ⟨fun v hv ↦ hv.1 rfl, fun a b c ⟨_, hnab, hlab⟩ ⟨_, hnbc, hlbc⟩ ↦ ?_⟩
    have hlac := hL.trans hlab hlbc
    exact ⟨hL.ne_of_adj hlac, fun hac ↦ hav.1 a b c ⟨hlab, hlbc, hnab, hnbc, hac⟩, hlac⟩
  have hinc : incomparabilityGraph P = G := by
    ext u v
    rw [incomparabilityGraph_adj]
    refine ⟨fun ⟨hne, hnuv, hnvu⟩ ↦ ?_, fun huv ↦ ?_⟩
    · by_contra hn
      rcases hL.adj_or_adj_of_ne hne with h | h
      exacts [hnuv ⟨hne, hn, h⟩, hnvu ⟨hne.symm, fun hvu ↦ hn hvu.symm, h⟩]
    · exact ⟨G.ne_of_adj huv, fun h ↦ h.2.1 huv, fun h ↦ h.2.1 huv.symm⟩
  have hLP : IsLinearExtension L P := ⟨hL, fun _ _ h ↦ h.2.2⟩
  have hninc : ∀ {a b : V}, ¬ AreComparable P a b → a ≠ b → G.Adj a b := by
    intro a b hnc hne
    rw [← hinc, incomparabilityGraph_adj_iff_areIncomparable,
      areIncomparable_iff_ne_and_not_areComparable]
    exact ⟨hne, hnc⟩
  refine ⟨hP, hinc, hLP, ?_, ?_⟩
  · intro x y z w h22
    by_contra hnot; push Not at hnot
    have hlzy := hL.adj_of_ne_of_not_adj (h22.ne_yz hP) hnot.1
    have hlxw := hL.adj_of_ne_of_not_adj (h22.ne_xw hP).symm hnot.2
    have gx_w : G.Adj x w := hninc h22.not_areComparable_xw (h22.ne_xw hP)
    have gz_y : G.Adj z y := hninc h22.not_areComparable_zy (h22.ne_yz hP).symm
    rcases hL.adj_or_adj_of_ne h22.ne_xz with hlxz | hlzx <;>
      rcases hL.adj_or_adj_of_ne h22.ne_yw with hlyw | hlwy
    · exact hav.2.2.1 x z y w ⟨hlxz, hlzy, hlyw, h22.adj_xy.2.1, h22.adj_zw.2.1, gx_w, gz_y⟩
    · exact hav.2.1 x z w y ⟨hlxz, h22.adj_zw.2.2, hlwy, gx_w, gz_y, h22.adj_xy.2.1,
        h22.adj_zw.2.1⟩
    · exact hav.2.1 z x y w ⟨hlzx, h22.adj_xy.2.2, hlyw, gz_y, gx_w, h22.adj_zw.2.1,
        h22.adj_xy.2.1⟩
    · exact hav.2.2.1 z x w y ⟨hlzx, hlxw, hlwy, h22.adj_zw.2.1, h22.adj_xy.2.1, gz_y, gx_w⟩
  · intro x y z w h31
    by_contra hnot; push Not at hnot
    have hlxw := hL.adj_of_ne_of_not_adj (h31.ne_xw hP).symm hnot.1
    have hlwz := hL.adj_of_ne_of_not_adj (h31.ne_zw hP) hnot.2
    have gx_w : G.Adj x w := hninc h31.not_areComparable_xw (h31.ne_xw hP)
    have gw_z : G.Adj w z := hninc h31.not_areComparable_wz (h31.ne_zw hP).symm
    rcases hL.adj_or_adj_of_ne h31.ne_yw with hlyw | hlwy
    · exact hav.2.2.2.1 x y w z ⟨h31.adj_xy.2.2, hlyw, hlwz, gx_w, gw_z,
        h31.adj_xy.2.1, h31.adj_yz.2.1⟩
    · exact hav.2.2.2.2 x w y z ⟨hlxw, hlwy, h31.adj_yz.2.2, h31.adj_xy.2.1,
        h31.adj_yz.2.1, gx_w, gw_z⟩

/-- **Section 6.1 Corollary (strict-linear-order form)**: on a finite vertex type `V`, `G` is the
incomparability graph of a linear-semiorder if and only if `G` admits a strict linear order `L`
avoiding the five forbidden patterns (`cpc`, `p1`, `p2`, `k1`, `k2`). -/
theorem isIncomparabilityGraphOfLinearSemiorder_iff_exists_vertexOrdering_strictLinear [Finite V]
    (G : SimpleGraph V) :
    IsIncomparabilityGraphOfLinearSemiorder G ↔
      ∃ L : Digraph V, IsStrictLinearOrder L ∧ AvoidsLinearSemiorderPatterns G L := by
  constructor
  · rintro ⟨P, hP, hlin, rfl⟩
    obtain ⟨L, hL, h22, h31⟩ := isLinearSemiorder_iff_exists_isLinearExtension_and_rules.mp hlin
    exact ⟨L, hL.isStrictLinearOrder, avoidsPatterns_of_rules hP hL h22 h31⟩
  · rintro ⟨L, hL, hav⟩
    obtain ⟨hP, hinc, hLP, h22, h31⟩ := rules_of_avoidsPatterns hL hav
    exact ⟨orderFromPatterns G L, hP,
      isLinearSemiorder_iff_exists_isLinearExtension_and_rules.mpr ⟨L, hLP, h22, h31⟩, hinc⟩

/-- **Section 6.1 Corollary (canonical `SimpleGraph.IsVertexOrdering` form)**: on a finite vertex
type `V`, `G` is the incomparability graph of a linear-semiorder iff there exists a canonical
vertex ordering `f : V → ℕ` (`SimpleGraph.IsVertexOrdering V f`) avoiding the five forbidden
patterns (`cpc`, `p1`, `p2`, `k1`, `k2`). -/
theorem isIncomparabilityGraphOfLinearSemiorder_iff_exists_isVertexOrdering [Finite V]
    (G : SimpleGraph V) :
    IsIncomparabilityGraphOfLinearSemiorder G ↔
      ∃ f : V → ℕ, SimpleGraph.IsVertexOrdering V f ∧
        AvoidsLinearSemiorderPatterns G (orderOfVertexOrdering f) := by
  rw [isIncomparabilityGraphOfLinearSemiorder_iff_exists_vertexOrdering_strictLinear]
  constructor
  · rintro ⟨L, hL, hav⟩
    obtain ⟨f, hf, rfl⟩ := exists_isVertexOrdering_orderOfVertexOrdering_eq hL
    exact ⟨f, hf, hav⟩
  · rintro ⟨f, hf, hav⟩
    exact ⟨orderOfVertexOrdering f, isStrictLinearOrder_orderOfVertexOrdering hf, hav⟩

/-- Vertex-ordering synthesis for the incomparability graph of a linear-semiorder: selects a
transitive orientation `P` of `Gᶜ` via `obtainTransitiveOrientation` (`Classical.choice`),
extracts a rule-fulfilling linear extension `L` of `P` via
`computeRuleFulfillingLinearExtension`, and returns its canonical bijection
`V → {1, …, |V|}`. -/
noncomputable def computeLinearSemiorderVertexOrdering [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Option (V → ℕ) := by
  classical
  exact if hGc : Gᶜ.IsComparabilityGraph then
    let P := (obtainTransitiveOrientation hGc).toDigraph
    (computeRuleFulfillingLinearExtension P).map fun L v ↦
      if hL : IsStrictLinearOrder L then
        let linV : LinearOrder V := hL.toLinearOrder
        let e := (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm
        (e v : ℕ) + 1
      else 1
  else none

/-- Soundness of `computeLinearSemiorderVertexOrdering`: any returned `f : V → ℕ` is a canonical
`SimpleGraph.IsVertexOrdering V f` avoiding all five forbidden patterns on `G`. -/
theorem computeLinearSemiorderVertexOrdering_sound [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} {f : V → ℕ}
    (hf : computeLinearSemiorderVertexOrdering G = some f) :
    SimpleGraph.IsVertexOrdering V f ∧
      AvoidsLinearSemiorderPatterns G (orderOfVertexOrdering f) := by
  classical
  dsimp only [computeLinearSemiorderVertexOrdering] at hf
  split_ifs at hf with hGc
  obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp hf
  have hP := isTransitiveOrientationOf_obtainTransitiveOrientation hGc
  obtain ⟨hPs, hcomp⟩ := isStrictPartialOrder_of_isTransitiveOrientationOf hP
  obtain ⟨hLP, h22, h31⟩ := computeRuleFulfillingLinearExtension_sound hPs hL
  have hLs := hLP.isStrictLinearOrder
  let linV : LinearOrder V := hLs.toLinearOrder
  let e : V ≃ Fin (Fintype.card V) := (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm.toEquiv
  have hf_eq : (fun v ↦ if h : IsStrictLinearOrder L then
      ((@Fintype.orderIsoFinOfCardEq V h.toLinearOrder _ _ rfl).symm v : ℕ) + 1 else 1) =
      fun v ↦ (e v : ℕ) + 1 := by
    ext v; simp only [hLs, ↓reduceDIte]; rfl
  rw [hf_eq]
  refine ⟨SimpleGraph.isVertexOrdering_of_fintype_equiv e, ?_⟩
  have hord : orderOfVertexOrdering (fun v ↦ (e v : ℕ) + 1) = L := by
    ext u v
    change (e u : ℕ) + 1 < (e v : ℕ) + 1 ↔ L.Adj u v
    rw [Nat.add_lt_add_iff_right, ← Fin.lt_def]
    exact (@Fintype.orderIsoFinOfCardEq V linV _ _ rfl).symm.lt_iff_lt
  have hinc : incomparabilityGraph (obtainTransitiveOrientation hGc).toDigraph = G := by
    rw [incomparabilityGraph_def, hcomp, compl_compl]
  rw [hord, ← hinc]
  exact avoidsPatterns_of_rules hPs hLP h22 h31

/-- Completeness of `computeLinearSemiorderVertexOrdering`: it succeeds iff `G` is the
incomparability graph of a linear-semiorder. -/
theorem isIncomparabilityGraphOfLinearSemiorder_iff_computeLinearSemiorderVertexOrdering_isSome
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    IsIncomparabilityGraphOfLinearSemiorder G ↔
      (computeLinearSemiorderVertexOrdering G).isSome := by
  classical
  constructor
  · intro hG
    have hGc : Gᶜ.IsComparabilityGraph :=
      (isIncomparabilityGraphOfLinearSemiorder_iff_compl.mp hG).isComparabilityGraph
    have hP := isTransitiveOrientationOf_obtainTransitiveOrientation hGc
    have hPs := (isStrictPartialOrder_of_isTransitiveOrientationOf hP).1
    have hlin := (isComparabilityGraphOfLinearSemiorder_iff_of_transitive hP).mp
      (isIncomparabilityGraphOfLinearSemiorder_iff_compl.mp hG)
    obtain ⟨L, hL⟩ :=
      (isLinearSemiorder_iff_exists_computeRuleFulfillingLinearExtension hPs).mp hlin
    dsimp only [computeLinearSemiorderVertexOrdering]
    simp only [hGc, ↓reduceDIte, hL, Option.map_some, Option.isSome_some]
  · intro hsome
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsome
    exact (isIncomparabilityGraphOfLinearSemiorder_iff_exists_isVertexOrdering G).mpr
      ⟨f, computeLinearSemiorderVertexOrdering_sound hf⟩

/-- Complement-graph edge count identities for the $O(m^2 \bar{m})$ complexity analysis in
Section 6.1: when `P` is a transitive orientation of `Gᶜ`, its comparability graph has
$\bar{m} = \lvert E(Gᶜ)\rvert$ edges and its incomparability graph has $m = \lvert E(G)\rvert$
edges (matching Theorem 5's $O(m_P \bar{m}_P^2) = O(\bar{m} m^2)$ bound). -/
theorem card_edges_compl_transitive [Fintype V] {G : SimpleGraph V} {P : Digraph V}
    (hP : P.IsTransitiveOrientationOf Gᶜ)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    [DecidableRel (comparabilityGraph P).Adj] [DecidableRel (incomparabilityGraph P).Adj] :
    (comparabilityGraph P).edgeFinset.card = Gᶜ.edgeFinset.card ∧
      (incomparabilityGraph P).edgeFinset.card = G.edgeFinset.card := by
  obtain ⟨_, hcomp⟩ := isStrictPartialOrder_of_isTransitiveOrientationOf hP
  have hinc : incomparabilityGraph P = G := by rw [incomparabilityGraph_def, hcomp, compl_compl]
  exact ⟨congrArg Finset.card (Finset.ext fun e ↦ by simp [hcomp]),
    congrArg Finset.card (Finset.ext fun e ↦ by simp [hinc])⟩

/-- Concrete worked witness for Section 6.1: `chevronVertexOrdering` is a canonical
`SimpleGraph.IsVertexOrdering` on `Fin 6` avoiding all five forbidden patterns in
`incomparabilityGraph chevronOrder`. -/
theorem chevronVertexOrdering_avoidsPatterns :
    let f : Fin 6 → ℕ := fun v ↦ (v.1 : ℕ) + 1
    SimpleGraph.IsVertexOrdering (Fin 6) f ∧
      AvoidsLinearSemiorderPatterns (incomparabilityGraph chevronOrder)
        (orderOfVertexOrdering f) := by
  refine ⟨SimpleGraph.isVertexOrdering_of_fintype_equiv (Equiv.refl (Fin 6)), ?_⟩
  have hord : orderOfVertexOrdering (fun v : Fin 6 ↦ (v.1 : ℕ) + 1) = chevronLinearOrder := by
    ext u v
    simp only [orderOfVertexOrdering_adj, chevronLinearOrder_adj, Nat.add_lt_add_iff_right,
      Fin.lt_def]
  rw [hord]
  exact avoidsPatterns_of_rules isLinearSemiorder_chevronOrder.isStrictPartialOrder
    chevronLinearOrder_fulfillsRules.1 chevronLinearOrder_fulfillsRules.2.1
    chevronLinearOrder_fulfillsRules.2.2

end VertexOrderingCharacterization

/-! ### 2. Negative Graph Recognition Witness on `orderPI` -/

section OrderPINegativeWitness

/-- `orderPI` yields a comparability graph and incomparability graph that do not arise from any
linear-semiorder. -/
theorem not_isComparabilityGraphOfLinearSemiorder_orderPI :
    ¬ IsComparabilityGraphOfLinearSemiorder (comparabilityGraph orderPI) ∧
      ¬ IsIncomparabilityGraphOfLinearSemiorder (incomparabilityGraph orderPI) := by
  have hnot : ¬ IsComparabilityGraphOfLinearSemiorder (comparabilityGraph orderPI) := by
    rw [isComparabilityGraphOfLinearSemiorder_iff_of_transitive
      isStrictPartialOrder_orderPI.isTransitiveOrientationOf_comparabilityGraph]
    exact not_isLinearSemiorder_orderPI
  refine ⟨hnot, fun hinc ↦ hnot ?_⟩
  rw [isIncomparabilityGraphOfLinearSemiorder_iff_compl, compl_incomparabilityGraph] at hinc
  exact hinc

end OrderPINegativeWitness

/-! ### 3. Algorithm 3 Erratum Counterexample (`figs/algo3.tex:21`) -/

section Algo3ErratumWitness

/-- 7-element poset `0 < 1 < 2`, `4 < 5 < 6`, with `3` isolated, witnessing the Phase 2 loop typo
in `figs/algo3.tex:21`. -/
def skewObstructionPoset : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨
    (u = 4 ∧ (v = 5 ∨ v = 6)) ∨ (u = 5 ∧ v = 6)

@[simp, grind =] theorem skewObstructionPoset_adj (u v : Fin 7) :
    skewObstructionPoset.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ v = 2) ∨
      (u = 4 ∧ (v = 5 ∨ v = 6)) ∨ (u = 5 ∧ v = 6) := .rfl

instance instDecidableRelSkewObstructionPoset : DecidableRel skewObstructionPoset.Adj :=
  fun u v ↦ decidable_of_iff _ (skewObstructionPoset_adj u v).symm

/-- Orientation of `edgeSetEo skewObstructionPoset`: `{0,1,2} → {4,5,6}`, `3 → {0,1,2}`, and
`{4,5,6} → 3`. -/
def skewObstructionOrient : Digraph (Fin 7) where
  Adj u v := (u.1 < 3 ∧ 4 ≤ v.1) ∨ (u = 3 ∧ v.1 < 3) ∨ (4 ≤ u.1 ∧ v = 3)

@[simp, grind =] theorem skewObstructionOrient_adj (u v : Fin 7) :
    skewObstructionOrient.Adj u v ↔
      (u.1 < 3 ∧ 4 ≤ v.1) ∨ (u = 3 ∧ v.1 < 3) ∨ (4 ≤ u.1 ∧ v = 3) := .rfl

instance instDecidableRelSkewObstructionOrient : DecidableRel skewObstructionOrient.Adj :=
  fun u v ↦ decidable_of_iff _ (skewObstructionOrient_adj u v).symm

/-- `skewObstructionPoset` is a strict partial order on `Fin 7`. -/
theorem isStrictPartialOrder_skewObstructionPoset :
    IsStrictPartialOrder skewObstructionPoset := by
  refine ⟨fun u ↦ ?_, fun a b c hab hbc ↦ ?_⟩
  · fin_cases u <;> simp
  · rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp_all

/-- `skewObstructionPoset` is in fact a valid linear-semiorder (with linear extension
`3 < 0 < 1 < 2 < 4 < 5 < 6`). -/
theorem isLinearSemiorder_skewObstructionPoset :
    IsLinearSemiorder skewObstructionPoset := by
  let L : Digraph (Fin 7) := ⟨fun u v ↦
    (if u = 3 then 0 else u.1 + 1) < (if v = 3 then 0 else v.1 + 1)⟩
  have hL : IsStrictLinearOrder L := by
    refine ⟨⟨fun _ h ↦ lt_irrefl _ h, fun _ _ _ ↦ lt_trans⟩, fun u v hne ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [L]
  let I : IntervalRepr (Fin 7) := IntervalRepr.ofUnitLeft fun v ↦
    match v with
    | 0 => (5 : ℝ) | 1 => 7 | 2 => 9 | 3 => 11 | 4 => 0 | 5 => 2 | 6 => 4
  have hS : IsSemiorder I.toOrder := ⟨I, IntervalRepr.isUnit_ofUnitLeft _, rfl⟩
  refine ⟨L, I.toOrder, hL, hS, ?_⟩
  ext u v
  rw [Digraph.inf_adj, IntervalRepr.toOrder_adj, skewObstructionPoset_adj]
  fin_cases u <;> fin_cases v <;> simp [L, I] <;> norm_num

private lemma incomp_skewObstructionPoset_mem_eo {u v : Fin 7}
    (h : (incomparabilityGraph skewObstructionPoset).Adj u v) :
    s(u, v) ∈ edgeSetEo skewObstructionPoset := by
  have hc4_02 : ∀ a b : Fin 7, (a = 0 ∨ a = 1 ∨ a = 2) → (b = 4 ∨ b = 5 ∨ b = 6) →
      s(a, b) ∈ edgeSetEo skewObstructionPoset := by
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl)
    · exact (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 0) (y := 1) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).1
    · exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 0) (y := 1) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).2.2.2
    · exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 0) (y := 1) (z := 4) (w := 6)
        (by simp) (by simp) (by simp) (by simp))).2.2.2
    · exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 0) (y := 1) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).2.1
    · exact (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 0) (y := 1) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).2.2.1
    · exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 1) (y := 2) (z := 4) (w := 6)
        (by simp) (by simp) (by simp) (by simp))).2.2.2
    · exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 1) (y := 2) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).2.1
    · exact (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 1) (y := 2) (z := 4) (w := 5)
        (by simp) (by simp) (by simp) (by simp))).2.2.1
    · exact (mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
        isStrictPartialOrder_skewObstructionPoset (x := 1) (y := 2) (z := 5) (w := 6)
        (by simp) (by simp) (by simp) (by simp))).2.2.1
  have k1 : IsClawWithCenter (incomparabilityGraph skewObstructionPoset) 3 0 1 2 :=
    isClawWithCenter_incomparabilityGraph_of_adj isStrictPartialOrder_skewObstructionPoset
      (by simp) (by simp) (by simp) (by simp)
  have k2 : IsClawWithCenter (incomparabilityGraph skewObstructionPoset) 3 4 5 6 :=
    isClawWithCenter_incomparabilityGraph_of_adj isStrictPartialOrder_skewObstructionPoset
      (by simp) (by simp) (by simp) (by simp)
  fin_cases u <;> fin_cases v <;> simp_all only [incomparabilityGraph_adj, skewObstructionPoset_adj,
    ne_eq, not_true_eq_false, false_and, Fin.isValue]
  all_goals first
    | exact hc4_02 _ _ (by decide) (by decide)
    | exact Sym2.eq_swap ▸ hc4_02 _ _ (by decide) (by decide)
    | exact (mem_edgeSetEo_of_isClawWithCenter k1).1
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k1).1
    | exact (mem_edgeSetEo_of_isClawWithCenter k1).2.1
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k1).2.1
    | exact (mem_edgeSetEo_of_isClawWithCenter k1).2.2
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k1).2.2
    | exact (mem_edgeSetEo_of_isClawWithCenter k2).1
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k2).1
    | exact (mem_edgeSetEo_of_isClawWithCenter k2).2.1
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k2).2.1
    | exact (mem_edgeSetEo_of_isClawWithCenter k2).2.2
    | exact Sym2.eq_swap ▸ (mem_edgeSetEo_of_isClawWithCenter k2).2.2
    | contradiction

/-- `skewObstructionOrient` is an orientation of `edgeSetEo skewObstructionPoset`. -/
theorem isEdgeSetOrientation_skewObstructionOrient :
    IsEdgeSetOrientation skewObstructionOrient (edgeSetEo skewObstructionPoset) := by
  refine ⟨fun u v huv hvu ↦ ?_, fun u v ↦ ⟨fun hm ↦ ?_, fun hd ↦ ?_⟩⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · have hinc := (incomparabilityGraph_adj skewObstructionPoset u v).mp
      (edgeSetEo_subset_incomparabilityGraph skewObstructionPoset hm)
    fin_cases u <;> fin_cases v <;> simp_all
  · have hinc : (incomparabilityGraph skewObstructionPoset).Adj u v := by
      rw [incomparabilityGraph_adj]
      fin_cases u <;> fin_cases v <;> simp_all
    exact incomp_skewObstructionPoset_mem_eo hinc

/-- `(skewObstructionPoset, skewObstructionOrient)` avoids forbidden $\mathbf{2+2}$,
$\mathbf{3+1}$, and $\mathbf{2+1}$ configurations and has no regular obstructions. -/
theorem skewObstruction_avoids_forbidden_and_regular :
    (∀ x y z w : Fin 7,
      ¬ IsForbiddenTwoPlusTwo skewObstructionPoset skewObstructionOrient x y z w) ∧
    (∀ x y z w : Fin 7,
      ¬ IsForbiddenThreePlusOne skewObstructionPoset skewObstructionOrient x y z w) ∧
    (∀ x y z : Fin 7,
      ¬ IsForbiddenTwoPlusOne skewObstructionPoset skewObstructionOrient x y z) ∧
    ¬ HasRegularObstruction skewObstructionPoset skewObstructionOrient := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y z w ⟨hxy, hzw, hzy, hxw⟩
    rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hzw with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all
  · rintro x y z w ⟨hxy, hyz, hwz, hxw⟩
    have hxyz : (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 4 ∧ y = 5 ∧ z = 6) := by
      rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩ <;> simp_all
    rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> fin_cases w <;> simp_all
  · rintro x y z ⟨hxy, hyz, hzx⟩
    rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases z <;> simp_all
  · rintro ⟨v₀, v₁, v₂, v₃, v₄, v₅, hp01, hp23, hp45, hf21, hf43, hf05⟩
    have half : ∀ a b : Fin 7, skewObstructionPoset.Adj a b → (a.1 < 3 ∧ b.1 < 3) ∨
        (4 ≤ a.1 ∧ 4 ≤ b.1) := by
      intro a b hab
      rcases hab with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rcases half v₀ v₁ hp01 with ⟨_, h1⟩ | ⟨h0, _⟩ <;>
      rcases half v₂ v₃ hp23 with ⟨h2, _⟩ | ⟨_, h3⟩ <;>
      rcases half v₄ v₅ hp45 with ⟨h4, _⟩ | ⟨h4, h5⟩ <;>
      simp_all [skewObstructionOrient_adj] <;> omega

/-- `(0, 1, 2, 3, 4, 5)` is a skewed obstruction in
`(skewObstructionPoset, skewObstructionOrient)`. -/
theorem isSkewedObstruction_skewObstruction :
    IsSkewedObstruction skewObstructionPoset skewObstructionOrient 0 1 2 3 4 5 := by
  simp [isSkewedObstruction_iff]

private lemma algo3RemoveRegularOn_noop {V : Type*} {P F : Digraph V} [Fintype V]
    [DecidableRel P.Adj] [DecidableRel F.Adj] [DecidableEq V]
    (hnoReg : ¬ HasRegularObstruction P F)
    (pairs : List (V × V)) (hsub : ∀ p ∈ pairs, P.Adj p.1 p.2) :
    algo3RemoveRegularOn P F pairs = F := by
  let init : Finset (V × V) := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
  have hinit : digraphOfFinset init = F := by ext x y; simp [init]
  have hstep : ∀ p : V × V, P.Adj p.1 p.2 → algo3RegArcStep P init p = init := by
    intro p hp
    have hA : ∀ inst : DecidableRel (digraphOfFinset init).Adj,
        @algo3RegFinset V P (digraphOfFinset init) _ _ inst _ p.1 p.2 = ∅ := by
      intro inst
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hm
      rw [@mem_algo3RegFinset_iff V P (digraphOfFinset init) _ _ inst _] at hm
      obtain ⟨v₂, v₃, v₄, v₅, hp23, hp45, hf21, hf43, hf05, _, _⟩ := hm
      rw [hinit] at hf21 hf43 hf05
      exact hnoReg ⟨p.1, p.2, v₂, v₃, v₄, v₅, hp, hp23, hp45, hf21, hf43, hf05⟩
    rw [algo3RegArcStep_def]
    dsimp only
    rw [hA _]
    simp
  have hfold : ∀ l : List (V × V), (∀ p ∈ l, P.Adj p.1 p.2) →
      l.foldl (algo3RegArcStep P) init = init := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons, hstep p (hl p (.head _))]
      exact ih fun q hq ↦ hl q (.tail _ hq)
  rw [algo3RemoveRegularOn_def]
  dsimp only
  rw [hfold pairs hsub, hinit]

/-- Whenever `P` is a strict partial order and `F` is an orientation of `edgeSetEo P` avoiding
forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, $\mathbf{2+1}$ and containing no regular obstructions,
literal Algorithm 3 (`figs/algo3.tex:21`) returns `F` unchanged. -/
theorem algo3LiteralRemoveObstructions_eq_self {V : Type*} {P F : Digraph V} [Fintype V]
    [DecidableRel P.Adj] [DecidableRel F.Adj] [DecidableEq V]
    (hP : IsStrictPartialOrder P) (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z)
    (hnoReg : ¬ HasRegularObstruction P F) :
    algo3LiteralRemoveObstructions P F = F := by
  classical
  rw [algo3LiteralRemoveObstructions_def]
  dsimp only
  set pairs := ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).toList
  have hsub : ∀ p ∈ pairs, P.Adj p.1 p.2 := fun _ hp ↦
    (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
  have hF'' : algo3RemoveRegularOn P F pairs = F := algo3RemoveRegularOn_noop hnoReg pairs hsub
  let instF'' : DecidableRel (algo3RemoveRegularOn P F pairs).Adj := Classical.decRel _
  let init : Finset (V × V) :=
    (Finset.univ : Finset (V × V)).filter fun p ↦ (algo3RemoveRegularOn P F pairs).Adj p.1 p.2
  have hinit : digraphOfFinset init = F := by
    rw [← hF'']; ext x y; simp [init]
  have hstep : ∀ p : V × V, P.Adj p.1 p.2 → algo3LiteralSkewArcStep P init p = init := by
    intro p hp
    have hB : ∀ inst : DecidableRel (digraphOfFinset init).Adj,
        @algo3LiteralSkewFinset V P (digraphOfFinset init) _ _ inst _ p.1 p.2 = ∅ := fun inst ↦
      @algo3LiteralSkewFinset_eq_empty V P (digraphOfFinset init) _ _ inst _
        hP (hinit ▸ hF) (hinit ▸ hno22) (hinit ▸ hno31) (hinit ▸ hno21) p.1 p.2 hp
    rw [algo3LiteralSkewArcStep_def]
    dsimp only
    rw [hB _]
    simp
  have hfold : ∀ l : List (V × V), (∀ p ∈ l, P.Adj p.1 p.2) →
      l.foldl (algo3LiteralSkewArcStep P) init = init := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldl_cons, hstep p (hl p (.head _))]
      exact ih fun q hq ↦ hl q (.tail _ hq)
  change digraphOfFinset (pairs.foldl (algo3LiteralSkewArcStep P) init) = F
  rw [hfold pairs hsub, hinit]

/-- Counterexample witnessing the Phase 2 loop typo in `figs/algo3.tex:21`: literal Algorithm 3
applied to the valid orientation `(skewObstructionPoset, skewObstructionOrient)` leaves the skewed
obstruction intact, so `P ⊔ F'` retains a directed cycle (`0 → 5 → 3 → 0`). -/
theorem algo3LiteralRemoveObstructions_skewObstruction :
    let F' := algo3LiteralRemoveObstructions skewObstructionPoset skewObstructionOrient
    HasSkewedObstruction skewObstructionPoset F' ∧
      ¬ (skewObstructionPoset ⊔ F').IsAcyclic := by
  have hF' : algo3LiteralRemoveObstructions skewObstructionPoset skewObstructionOrient =
      skewObstructionOrient :=
    algo3LiteralRemoveObstructions_eq_self isStrictPartialOrder_skewObstructionPoset
      isEdgeSetOrientation_skewObstructionOrient
      skewObstruction_avoids_forbidden_and_regular.1
      skewObstruction_avoids_forbidden_and_regular.2.1
      skewObstruction_avoids_forbidden_and_regular.2.2.1
      skewObstruction_avoids_forbidden_and_regular.2.2.2
  rw [hF']
  refine ⟨⟨0, 1, 2, 3, 4, 5, isSkewedObstruction_skewObstruction⟩, fun hcyc ↦ ?_⟩
  have h05 : (skewObstructionPoset ⊔ skewObstructionOrient).Adj 0 5 := Or.inr (by decide)
  have h53 : (skewObstructionPoset ⊔ skewObstructionOrient).Adj 5 3 := Or.inr (by decide)
  have h30 : (skewObstructionPoset ⊔ skewObstructionOrient).Adj 3 0 := Or.inr (by decide)
  have h00 : Relation.TransGen (skewObstructionPoset ⊔ skewObstructionOrient).Adj 0 0 :=
    Relation.TransGen.head h05 (Relation.TransGen.head h53 (Relation.TransGen.single h30))
  exact hcyc 0 h00

/-- On `(skewObstructionPoset, skewObstructionOrient)`, repaired Algorithm 3
(`algo3RemoveObstructions`) removes every obstruction and makes `P ⊔ F''` acyclic. -/
theorem algo3RemoveObstructions_skewObstruction :
    let F'' := algo3RemoveObstructions skewObstructionPoset skewObstructionOrient
    ¬ HasObstruction skewObstructionPoset F'' ∧
      (skewObstructionPoset ⊔ F'').IsAcyclic := by
  obtain ⟨hF'', h22'', h31'', h21'', hnoObs''⟩ := algo3RemoveObstructions_spec
    isStrictPartialOrder_skewObstructionPoset
    isEdgeSetOrientation_skewObstructionOrient
    skewObstruction_avoids_forbidden_and_regular.1
    skewObstruction_avoids_forbidden_and_regular.2.1
    skewObstruction_avoids_forbidden_and_regular.2.2.1
  exact ⟨hnoObs'', (isAcyclic_sup_iff_not_hasObstruction isStrictPartialOrder_skewObstructionPoset
    hF'' h22'' h31'' h21'').mpr hnoObs''⟩

end Algo3ErratumWitness

end Papers.arxiv_1907_07845
