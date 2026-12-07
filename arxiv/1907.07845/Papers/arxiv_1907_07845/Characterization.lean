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

public import Papers.arxiv_1907_07845.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Semiorders: Characterization via Linear Extensions (Section 3)

Formalization of Section 3 of Asahi Takaoka, *"Linear-semiorders and their incomparability
graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Necessity (, Lemma 3)**: `isLinearExtension_and_rules_of_inf_eq`.
2. **Auxiliary relations & acyclicity (, Claim 1)**: `charR1`, `charR2`, `charQ`,
   `charQ_isAcyclic`, `exists_isLinearExtension_charQ`.
3. **Threshold & sufficiency**: `claim_L_Q_a`–`c`, `charThreshold`, `charIntervalRepr`,
   `exists_isSemiorder_inf_eq_of_fulfillsRules`,
   `isLinearSemiorder_iff_exists_isLinearExtension_and_rules`.
4. **Worked examples (`figs/chevron`, `figs/S`, `figs/intransitivity.tex`)**: `chevronOrder`,
   `chevronTriangleRepr`, `chevronSRepr`, `exists_isLinearSemiorder_not_isSemiorder`,
   `exists_charQ_not_isTransitive`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1907_07845

/-! ### 1. Necessity: Lemma 3 (`lemma:rightarrow`) -/

section Necessity
variable {V : Type*} {P L S : Digraph V}

/-- Every interval order avoids $\mathbf{2+2}$ as an induced suborder. -/
theorem IsIntervalOrder.not_isTwoPlusTwo (hS : IsIntervalOrder S) (x y z w : V) :
    ¬ IsTwoPlusTwo S x y z w := by
  obtain ⟨I, hI⟩ := isIntervalOrder_iff.mp hS; intro h22
  have hxy : I.r x < I.l y := hI.adj_iff.mp h22.adj_xy
  have hzw : I.r z < I.l w := hI.adj_iff.mp h22.adj_zw
  have hyz : I.l y ≤ I.r z := not_lt.mp fun h ↦ h22.not_adj_zy (hI.adj_iff.mpr h)
  have hwx : I.l w ≤ I.r x := not_lt.mp fun h ↦ h22.not_adj_xw (hI.adj_iff.mpr h)
  linarith

/-- Every semiorder avoids $\mathbf{2+2}$ as an induced suborder. -/
theorem IsSemiorder.not_isTwoPlusTwo (hS : IsSemiorder S) (x y z w : V) :
    ¬ IsTwoPlusTwo S x y z w := hS.isIntervalOrder.not_isTwoPlusTwo x y z w

/-- If `L` is a strict linear order and `S` is an interval order with `L ⊓ S = P`, then `L`
fulfills the $\mathbf{2+2}$ rule for `P`. -/
theorem fulfillsTwoPlusTwoRule_of_inf_eq (hL : IsStrictLinearOrder L) (hS : IsIntervalOrder S)
    (hLS : L ⊓ S = P) : FulfillsTwoPlusTwoRule L P := by
  obtain ⟨I, hI⟩ := isIntervalOrder_iff.mp hS
  have hP : IsStrictPartialOrder P := hLS ▸ hL.isStrictPartialOrder.inf hS.isStrictPartialOrder
  rw [fulfillsTwoPlusTwoRule_iff]; intro x y z w h22; by_contra hnot; push Not at hnot
  have hlzy := hL.adj_of_ne_of_not_adj (h22.ne_yz hP) hnot.1
  have hlxw := hL.adj_of_ne_of_not_adj (h22.ne_xw hP).symm hnot.2
  have h1 : I.r x < I.l y := hI.adj_iff.mp (hLS ▸ h22.adj_xy).2
  have h2 : I.r z < I.l w := hI.adj_iff.mp (hLS ▸ h22.adj_zw).2
  have h3 : I.l y ≤ I.r z := not_lt.mp fun h ↦ h22.not_adj_zy (hLS ▸ ⟨hlzy, hI.adj_iff.mpr h⟩)
  have h4 : I.l w ≤ I.r x := not_lt.mp fun h ↦ h22.not_adj_xw (hLS ▸ ⟨hlxw, hI.adj_iff.mpr h⟩)
  linarith

/-- If `L` is a strict linear order and `S` is a semiorder with `L ⊓ S = P`, then `L` fulfills
the $\mathbf{3+1}$ rule for `P`. -/
theorem fulfillsThreePlusOneRule_of_inf_eq (hL : IsStrictLinearOrder L) (hS : IsSemiorder S)
    (hLS : L ⊓ S = P) : FulfillsThreePlusOneRule L P := by
  obtain ⟨I, hunit, hI⟩ := isSemiorder_iff.mp hS
  have hP : IsStrictPartialOrder P := hLS ▸ hL.isStrictPartialOrder.inf hS.isStrictPartialOrder
  rw [fulfillsThreePlusOneRule_iff]; intro x y z w h31; by_contra hnot; push Not at hnot
  have hlxw := hL.adj_of_ne_of_not_adj (h31.ne_xw hP).symm hnot.1
  have hlwz := hL.adj_of_ne_of_not_adj (h31.ne_zw hP) hnot.2
  have h1 : I.r x < I.l y := hI.adj_iff.mp (hLS ▸ h31.adj_xy).2
  have h2 : I.r y < I.l z := hI.adj_iff.mp (hLS ▸ h31.adj_yz).2
  have h3 : I.l w ≤ I.r x := not_lt.mp fun h ↦ h31.not_adj_xw (hLS ▸ ⟨hlxw, hI.adj_iff.mpr h⟩)
  have h4 : I.l z ≤ I.r w := not_lt.mp fun h ↦ h31.not_adj_wz (hLS ▸ ⟨hlwz, hI.adj_iff.mpr h⟩)
  exact hunit.isProper.not_strict_contains ⟨h3.trans_lt h1, h2.trans_le h4⟩

/-- **Lemma 3 (`lemma:rightarrow`)**: if `L` is a strict linear order and `S` is a semiorder on
`V` with `L ⊓ S = P`, then `L` is a linear extension of `P` fulfilling both rules. -/
theorem isLinearExtension_and_rules_of_inf_eq (hL : IsStrictLinearOrder L) (hS : IsSemiorder S)
    (hLS : L ⊓ S = P) :
    IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P :=
  ⟨hL.isLinearExtension_of_inf_eq hLS,
    fulfillsTwoPlusTwoRule_of_inf_eq hL hS.isIntervalOrder hLS,
    fulfillsThreePlusOneRule_of_inf_eq hL hS hLS⟩

end Necessity

/-! ### 2. Auxiliary Digraphs $R_1, R_2, Q$ and Claim 1 (`claim:Q`) -/

section RelationsAndClaimQ
variable {V : Type*} {P L : Digraph V}

/-- Auxiliary relation $R_1(P, L)$: `(x, y)` is an arc when `∃ z, P.Adj x z ∧ (L \ P).Adj y z`. -/
def charR1 (P L : Digraph V) : Digraph V where
  Adj x y := ∃ z : V, P.Adj x z ∧ (L \ P).Adj y z
lemma charR1_def (P L : Digraph V) :
    charR1 P L = ⟨fun x y ↦ ∃ z : V, P.Adj x z ∧ (L \ P).Adj y z⟩ := rfl
@[simp, grind =] theorem charR1_adj (P L : Digraph V) (x y : V) :
    (charR1 P L).Adj x y ↔ ∃ z : V, P.Adj x z ∧ (L \ P).Adj y z := .rfl

/-- Auxiliary relation $R_2(P, L)$: `(x, y)` is an arc when `∃ z, (L \ P).Adj z x ∧ P.Adj z y`. -/
def charR2 (P L : Digraph V) : Digraph V where
  Adj x y := ∃ z : V, (L \ P).Adj z x ∧ P.Adj z y
lemma charR2_def (P L : Digraph V) :
    charR2 P L = ⟨fun x y ↦ ∃ z : V, (L \ P).Adj z x ∧ P.Adj z y⟩ := rfl
@[simp, grind =] theorem charR2_adj (P L : Digraph V) (x y : V) :
    (charR2 P L).Adj x y ↔ ∃ z : V, (L \ P).Adj z x ∧ P.Adj z y := .rfl

/-- Combined ordering digraph $Q = P \cup R_1 \cup R_2$ used in Claim 1. -/
def charQ (P L : Digraph V) : Digraph V := P ⊔ charR1 P L ⊔ charR2 P L
lemma charQ_def (P L : Digraph V) : charQ P L = P ⊔ charR1 P L ⊔ charR2 P L := rfl
@[simp, grind =] theorem charQ_adj (P L : Digraph V) (x y : V) :
    (charQ P L).Adj x y ↔ P.Adj x y ∨ (charR1 P L).Adj x y ∨ (charR2 P L).Adj x y := by
  rw [charQ_def, Digraph.sup_adj, Digraph.sup_adj, or_assoc]

/-- `P` is a spanning subdigraph of `charQ P L`. -/
theorem le_charQ (P L : Digraph V) : P ≤ charQ P L := fun _ _ h ↦ (charQ_adj P L _ _).mpr (.inl h)
/-- `charR1 P L` is a spanning subdigraph of `charQ P L`. -/
theorem charR1_le_charQ (P L : Digraph V) : charR1 P L ≤ charQ P L :=
  fun _ _ h ↦ (charQ_adj P L _ _).mpr (.inr (.inl h))
/-- `charR2 P L` is a spanning subdigraph of `charQ P L`. -/
theorem charR2_le_charQ (P L : Digraph V) : charR2 P L ≤ charQ P L :=
  fun _ _ h ↦ (charQ_adj P L _ _).mpr (.inr (.inr h))

/-- Any linear extension `L` of `P` fulfilling the $\mathbf{2+2}$ rule forces `P` to be a strict
partial order. -/
theorem isStrictPartialOrder_of_fulfillsTwoPlusTwoRule (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) : IsStrictPartialOrder P := by
  refine isStrictPartialOrder_iff.mpr ⟨hL.isStrictLinearOrder.isLoopless.anti hL.le,
    fun a b c hab hbc ↦ ?_⟩
  by_contra hnac; have hlac := hL.isStrictLinearOrder.trans (hL.le hab) (hL.le hbc)
  have h22_inst : IsTwoPlusTwo P a b b c := by
    rw [isTwoPlusTwo_iff, areComparable_iff, areComparable_iff]
    exact ⟨hab, hbc, not_or.mpr ⟨hnac, fun hca ↦ hL.isStrictLinearOrder.not_adj_symm hlac
      (hL.le hca)⟩, not_or.mpr ⟨hL.isStrictLinearOrder.isLoopless.anti hL.le b,
      hL.isStrictLinearOrder.isLoopless.anti hL.le b⟩⟩
  rcases (fulfillsTwoPlusTwoRule_iff.mp h22) h22_inst with hbb | hca
  · exact hL.isStrictLinearOrder.isLoopless b hbb
  · exact hL.isStrictLinearOrder.not_adj_symm hlac hca

private theorem charR1_reverse (P L : Digraph V) :
    charR1 P.reverse L.reverse = (charR2 P L).reverse := by
  ext x y; simp only [charR1_adj, Digraph.reverse_adj, Digraph.sdiff_adj, charR2_adj, and_comm]

private theorem charQ_reverse (P L : Digraph V) :
    charQ P.reverse L.reverse = (charQ P L).reverse := by
  ext x y; simp only [charQ_adj, Digraph.reverse_adj, Digraph.sdiff_adj, charR1_adj, charR2_adj,
    and_comm]; exact or_congr_right or_comm

private theorem isLinearExtension_reverse (hL : IsLinearExtension L P) :
    IsLinearExtension L.reverse P.reverse :=
  ⟨hL.isStrictLinearOrder.reverse, Digraph.reverse_mono hL.le⟩

private theorem fulfillsTwoPlusTwoRule_reverse (h22 : FulfillsTwoPlusTwoRule L P) :
    FulfillsTwoPlusTwoRule L.reverse P.reverse := by
  rw [fulfillsTwoPlusTwoRule_iff] at h22 ⊢; intro x y z w h; rw [isTwoPlusTwo_iff] at h
  have h' : IsTwoPlusTwo P y x w z := by
    rw [isTwoPlusTwo_iff]
    refine ⟨h.1, h.2.1, fun hc ↦ h.2.2.2 ?_, fun hc ↦ h.2.2.1 ?_⟩ <;>
      simpa only [areComparable_reverse_iff] using hc.symm
  exact (h22 h').symm

private lemma not_charR1_adj_charR1_adj_self {P L : Digraph V} (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) {x y : V} (hxy : (charR1 P L).Adj x y)
    (hyx : (charR1 P L).Adj y x) : False := by
  obtain ⟨u, hxu, hyu⟩ := (charR1_adj P L x y).mp hxy
  obtain ⟨w, hyw, hxw⟩ := (charR1_adj P L y x).mp hyx
  exact (fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo
    (isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22) hL).mp h22 x u y w ⟨hxu, hyw, hyu, hxw⟩

private lemma not_charR1_adj_charR2_adj_self {P L : Digraph V} (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) (h31 : FulfillsThreePlusOneRule L P) {x y : V}
    (hxy : (charR1 P L).Adj x y) (hyx : (charR2 P L).Adj y x) : False := by
  obtain ⟨u, hxu, hyu⟩ := (charR1_adj P L x y).mp hxy
  obtain ⟨w, hwy, hwx⟩ := (charR2_adj P L y x).mp hyx
  exact (fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne
    (isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22) hL).mp h31 w x u y ⟨hwx, hxu, hyu, hwy⟩

/-- `charQ P L` is oriented (asymmetric, and hence loopless), ruling out 1- and 2-cycles in
Claim 1. -/
theorem charQ_isOriented (hL : IsLinearExtension L P) (h22 : FulfillsTwoPlusTwoRule L P)
    (h31 : FulfillsThreePlusOneRule L P) : (charQ P L).IsOriented := by
  have hP := isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22
  rw [Digraph.isOriented_iff]; intro x y hxy hyx
  rcases (charQ_adj P L x y).mp hxy with hpxy | hr1xy | hr2xy <;>
    rcases (charQ_adj P L y x).mp hyx with hpyx | hr1yx | hr2yx
  · exact hP.not_adj_symm hpxy hpyx
  · obtain ⟨w, hyw, hxw⟩ := (charR1_adj P L y x).mp hr1yx; exact hxw.2 (hP.trans hpxy hyw)
  · obtain ⟨w, hwy, hwx⟩ := (charR2_adj P L y x).mp hr2yx; exact hwy.2 (hP.trans hwx hpxy)
  · obtain ⟨u, hxu, hyu⟩ := (charR1_adj P L x y).mp hr1xy; exact hyu.2 (hP.trans hpyx hxu)
  · exact not_charR1_adj_charR1_adj_self hL h22 hr1xy hr1yx
  · exact not_charR1_adj_charR2_adj_self hL h22 h31 hr1xy hr2yx
  · obtain ⟨u, hux, huy⟩ := (charR2_adj P L x y).mp hr2xy; exact hux.2 (hP.trans huy hpyx)
  · exact not_charR1_adj_charR2_adj_self hL h22 h31 hr1yx hr2xy
  · exact not_charR1_adj_charR1_adj_self (isLinearExtension_reverse hL)
      (fulfillsTwoPlusTwoRule_reverse h22) (by rwa [charR1_reverse, Digraph.reverse_adj])
      (by rwa [charR1_reverse, Digraph.reverse_adj])

private lemma not_P_adj_charQ_adj_of_minimal {P L : Digraph V} (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) (hQor : (charQ P L).IsOriented) {a b c : V}
    (hab : P.Adj a b) (hbc : (charQ P L).Adj b c) (hnac : ¬ (charQ P L).Adj a c) : False := by
  have hP := isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22
  rcases (charQ_adj P L b c).mp hbc with hpbc | hr1bc | hr2bc
  · exact hnac (le_charQ P L (hP.trans hab hpbc))
  · obtain ⟨u, hbu, hcu⟩ := (charR1_adj P L b c).mp hr1bc
    exact hnac (charR1_le_charQ P L ((charR1_adj P L a c).mpr ⟨u, hP.trans hab hbu, hcu⟩))
  · obtain ⟨u, hub, huc⟩ := (charR2_adj P L b c).mp hr2bc
    have h22_inst : IsTwoPlusTwo P u c a b := by
      rw [isTwoPlusTwo_iff, areComparable_iff, areComparable_iff]
      exact ⟨huc, hab,
        not_or.mpr ⟨hub.2, fun hbu ↦ hL.isStrictLinearOrder.not_adj_symm hub.1 (hL.le hbu)⟩,
        not_or.mpr ⟨fun hac ↦ hnac (le_charQ P L hac),
          fun hca ↦ hQor.not_adj_symm hbc (le_charQ P L (hP.trans hca hab))⟩⟩
    rcases (fulfillsTwoPlusTwoRule_iff.mp h22) h22_inst with hca | hbu
    · exact hnac (charR2_le_charQ P L ((charR2_adj P L a c).mpr
        ⟨u, ⟨hL.isStrictLinearOrder.trans (hL.le huc) hca, fun hua ↦ hub.2 (hP.trans hua hab)⟩,
          huc⟩))
    · exact hL.isStrictLinearOrder.not_adj_symm hub.1 hbu

private lemma not_charR1_adj_charR1_adj_of_minimal {P L : Digraph V} (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) (hQor : (charQ P L).IsOriented) {a b c : V}
    (hab : (charR1 P L).Adj a b) (hbc : (charR1 P L).Adj b c) (hnac : ¬ (charQ P L).Adj a c) :
    False := by
  have hP := isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22
  have hno := (fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo hP hL).mp h22
  obtain ⟨u₀, hau₀, hbu₀⟩ := (charR1_adj P L a b).mp hab
  obtain ⟨u₁, hbu₁, hcu₁⟩ := (charR1_adj P L b c).mp hbc
  rcases hL.isStrictLinearOrder.trichotomy a u₁ with hlau₁ | rfl | hlu₁a
  · by_cases hpau₁ : P.Adj a u₁
    · exact hnac (charR1_le_charQ P L ((charR1_adj P L a c).mpr ⟨u₁, hpau₁, hcu₁⟩))
    · exact hno a u₀ b u₁ ((isForbiddenTwoPlusTwo_iff).mpr ⟨hau₀, hbu₁, hbu₀, ⟨hlau₁, hpau₁⟩⟩)
  · exact hQor.not_adj_symm (charR1_le_charQ P L hab) (le_charQ P L hbu₁)
  · have hlcu₀ :=
      hL.isStrictLinearOrder.trans hcu₁.1 (hL.isStrictLinearOrder.trans hlu₁a (hL.le hau₀))
    by_cases hpcu₀ : P.Adj c u₀
    · exact hno c u₀ b u₁ ((isForbiddenTwoPlusTwo_iff).mpr ⟨hpcu₀, hbu₁, hbu₀, hcu₁⟩)
    · exact hnac (charR1_le_charQ P L ((charR1_adj P L a c).mpr ⟨u₀, hau₀, ⟨hlcu₀, hpcu₀⟩⟩))

private lemma not_charR1_charR2_charR1_of_minimal {P L : Digraph V} (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) (h31 : FulfillsThreePlusOneRule L P) {a b c d : V}
    (hab : (charR1 P L).Adj a b) (hbc : (charR2 P L).Adj b c) (hcd : (charR1 P L).Adj c d)
    (hnac : ¬ (charQ P L).Adj a c) (hnbd : ¬ (charQ P L).Adj b d) : False := by
  have hP := isStrictPartialOrder_of_fulfillsTwoPlusTwoRule hL h22
  have hno := (fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne hP hL).mp h31
  obtain ⟨u₀, hau₀, hbu₀⟩ := (charR1_adj P L a b).mp hab
  obtain ⟨u₁, hu₁b, hu₁c⟩ := (charR2_adj P L b c).mp hbc
  obtain ⟨u₂, hcu₂, hdu₂⟩ := (charR1_adj P L c d).mp hcd
  rcases hL.isStrictLinearOrder.trichotomy u₀ c with hlu₀c | rfl | hlcu₀
  · have hlbu₂ :=
      hL.isStrictLinearOrder.trans hbu₀.1 (hL.isStrictLinearOrder.trans hlu₀c (hL.le hcu₂))
    by_cases hpbu₂ : P.Adj b u₂
    · exact hnbd (charR1_le_charQ P L ((charR1_adj P L b d).mpr ⟨u₂, hpbu₂, hdu₂⟩))
    · exact hno u₁ c u₂ b ((isForbiddenThreePlusOne_iff).mpr ⟨hu₁c, hcu₂, ⟨hlbu₂, hpbu₂⟩, hu₁b⟩)
  · exact hnac (le_charQ P L hau₀)
  · by_cases hpcu₀ : P.Adj c u₀
    · exact hno u₁ c u₀ b ((isForbiddenThreePlusOne_iff).mpr ⟨hu₁c, hpcu₀, hbu₀, hu₁b⟩)
    · exact hnac (charR1_le_charQ P L ((charR1_adj P L a c).mpr ⟨u₀, hau₀, ⟨hlcu₀, hpcu₀⟩⟩))

private lemma exists_walk_of_transGen {D : Digraph V} {x y : V} (h : TransGen D.Adj x y) :
    ∃ k > 0, ∃ p : ℕ → V, p 0 = x ∧ p k = y ∧ ∀ i < k, D.Adj (p i) (p (i + 1)) := by
  induction h with
  | @single b hxy =>
    refine ⟨1, one_pos, fun i ↦ if i = 0 then x else b, by simp, by simp, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simpa using hxy
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk, p, hp0, hpk, hstep⟩ := ih
    refine ⟨k + 1, k.succ_pos, fun i ↦ if i ≤ k then p i else c, by simp [hp0],
      by simp [show ¬ (k + 1 ≤ k) by omega], fun i hi ↦ ?_⟩
    by_cases hik : i < k
    · simpa [hik.le, hik] using hstep i hik
    · obtain rfl : i = k := by omega
      simpa [hpk] using hbc

private lemma exists_periodic_walk_of_transGen_self {D : Digraph V} {x : V}
    (hx : TransGen D.Adj x x) : ∃ k > 0, ∃ v : ℕ → V,
      (∀ i, D.Adj (v i) (v (i + 1))) ∧ (∀ i, v (i + k) = v i) := by
  obtain ⟨k, hk, p, hp0, hpk, hstep⟩ := exists_walk_of_transGen hx
  refine ⟨k, hk, fun i ↦ p (i % k), fun i ↦ ?_, fun i ↦ by simp [Nat.add_mod_right]⟩
  have hlt := Nat.mod_lt i hk; dsimp only; rw [(Nat.mod_add_mod i k 1).symm]
  by_cases hlast : i % k + 1 < k
  · rw [Nat.mod_eq_of_lt hlast]; exact hstep (i % k) hlt
  · have hreq : i % k + 1 = k := by omega
    have hstep' := hstep (i % k) hlt; rw [hreq] at hstep'
    rw [hreq, Nat.mod_self, hp0, ← hpk]; exact hstep'

private lemma bypass_periodic_walk {D : Digraph V} {k : ℕ} (hk : 4 ≤ k) (u : ℕ → V)
    (hu : ∀ i, D.Adj (u i) (u (i + 1))) (huper : ∀ i, u (i + k) = u i)
    (h02 : D.Adj (u 0) (u 2)) :
    ∃ w : ℕ → V, (∀ i, D.Adj (w i) (w (i + 1))) ∧ (∀ i, w (i + (k - 1)) = w i) := by
  let w : ℕ → V := fun i ↦ if i % (k - 1) = 0 then u 0 else u (i % (k - 1) + 1)
  refine ⟨w, fun i ↦ ?_, fun i ↦ by dsimp [w]; rw [Nat.add_mod_right]⟩
  have hr := Nat.mod_lt i (by omega : 0 < k - 1)
  have hsucc : (i + 1) % (k - 1) = (i % (k - 1) + 1) % (k - 1) :=
    (Nat.mod_add_mod i (k - 1) 1).symm
  dsimp [w]
  by_cases hr0 : i % (k - 1) = 0
  · simp only [hr0, ↓reduceIte, hsucc, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k - 1),
      one_ne_zero]; exact h02
  · by_cases hrlast : i % (k - 1) + 1 < k - 1
    · simp only [hr0, ↓reduceIte, hsucc, Nat.mod_eq_of_lt hrlast, show i % (k - 1) + 1 ≠ 0 by omega]
      exact hu _
    · have hreq : i % (k - 1) + 1 = k - 1 := by omega
      have huk : u (k - 1 + 1) = u 0 := by rw [show k - 1 + 1 = 0 + k by omega]; exact huper 0
      simp only [hr0, ↓reduceIte, hsucc, hreq, Nat.mod_self]; exact huk ▸ hu (k - 1)

/-- **Claim 1 (`claim:Q`), acyclicity**: for any linear extension `L` of `P` fulfilling the
$\mathbf{2+2}$ and $\mathbf{3+1}$ rules on an arbitrary vertex type `V`, `charQ P L` is acyclic. -/
theorem charQ_isAcyclic (hL : IsLinearExtension L P) (h22 : FulfillsTwoPlusTwoRule L P)
    (h31 : FulfillsThreePlusOneRule L P) : (charQ P L).IsAcyclic := by
  classical
  have hQor : (charQ P L).IsOriented := charQ_isOriented hL h22 h31
  rw [Digraph.isAcyclic_iff]; intro x hxx
  have hex := exists_periodic_walk_of_transGen_self hxx
  let k := Nat.find hex; obtain ⟨hkpos, v, hv, hvper⟩ := Nat.find_spec hex
  have hmin : ∀ k' < k, ¬ (0 < k' ∧ ∃ w : ℕ → V,
      (∀ i, (charQ P L).Adj (w i) (w (i + 1))) ∧ (∀ i, w (i + k') = w i)) :=
    fun k' hk' ↦ Nat.find_min hex hk'
  rcases Nat.lt_or_ge k 3 with hk_lt | hk_ge
  · rcases (by omega : k = 1 ∨ k = 2) with hk1 | hk2
    · exact hQor.isLoopless (v 0)
        ((by rw [← hk1, ← zero_add k]; exact hvper 0 : v 1 = v 0) ▸ hv 0)
    · exact hQor.not_adj_symm (hv 0)
        ((by rw [← hk2, ← zero_add k]; exact hvper 0 : v 2 = v 0) ▸ hv 1)
  · have hno2 : ∀ i : ℕ, ¬ (charQ P L).Adj (v i) (v (i + 2)) := by
      intro i hadj
      rcases eq_or_lt_of_le hk_ge with hk3 | hk4
      · exact hQor.not_adj_symm hadj ((by rw [hk3]; exact hvper i : v (i + 3) = v i) ▸ hv (i + 2))
      · obtain ⟨w, hw, hwper⟩ := bypass_periodic_walk hk4 (fun j ↦ v (i + j))
          (fun j ↦ add_assoc i j 1 ▸ hv (i + j)) (fun j ↦ add_assoc i j k ▸ hvper (i + j)) hadj
        exact hmin (k - 1) (by omega) ⟨by omega, w, hw, hwper⟩
    have hnoP : ∀ i, ¬ P.Adj (v i) (v (i + 1)) := fun i hp ↦
      not_P_adj_charQ_adj_of_minimal hL h22 hQor hp (hv (i + 1)) (hno2 i)
    have hnoR1 : ∀ i, ¬ ((charR1 P L).Adj (v i) (v (i + 1)) ∧
        (charR1 P L).Adj (v (i + 1)) (v (i + 2))) :=
      fun i ⟨h1, h2⟩ ↦ not_charR1_adj_charR1_adj_of_minimal hL h22 hQor h1 h2 (hno2 i)
    have hnoR2 : ∀ i, ¬ ((charR2 P L).Adj (v i) (v (i + 1)) ∧
        (charR2 P L).Adj (v (i + 1)) (v (i + 2))) := fun i ⟨h1, h2⟩ ↦
      not_charR1_adj_charR1_adj_of_minimal (isLinearExtension_reverse hL)
        (fulfillsTwoPlusTwoRule_reverse h22)
        (by rw [charQ_reverse]; exact Digraph.isOriented_reverse_iff.mpr hQor)
        (by rwa [charR1_reverse, Digraph.reverse_adj])
        (by rwa [charR1_reverse, Digraph.reverse_adj])
        (by rw [charQ_reverse, Digraph.reverse_adj]; exact hno2 i)
    have hstep : ∀ i, (charR1 P L).Adj (v i) (v (i + 1)) ∨ (charR2 P L).Adj (v i) (v (i + 1)) :=
      fun i ↦ ((charQ_adj P L _ _).mp (hv i)).resolve_left (hnoP i)
    have h_contra : ∀ i, (charR1 P L).Adj (v i) (v (i + 1)) → False := fun i hi1 ↦
      have hi2 := (hstep (i + 1)).resolve_left fun h ↦ hnoR1 i ⟨hi1, h⟩
      have hi3 := (hstep (i + 2)).resolve_right fun h ↦ hnoR2 (i + 1) ⟨hi2, h⟩
      not_charR1_charR2_charR1_of_minimal hL h22 h31 hi1 hi2 hi3 (hno2 i) (hno2 (i + 1))
    exact (hstep 0).elim (h_contra 0) fun h0 ↦
      h_contra 1 ((hstep 1).resolve_right fun h1 ↦ hnoR2 0 ⟨h0, h1⟩)

/-- **Claim 1 (`claim:Q`), linear extension**: `charQ P L` admits a linear extension `L_Q`. -/
theorem exists_isLinearExtension_charQ (hL : IsLinearExtension L P)
    (h22 : FulfillsTwoPlusTwoRule L P) (h31 : FulfillsThreePlusOneRule L P) :
    ∃ L_Q : Digraph V, IsLinearExtension L_Q (charQ P L) :=
  Digraph.IsAcyclic.exists_isLinearExtension (charQ_isAcyclic hL h22 h31)

end RelationsAndClaimQ

/-! ### 3. Claims 2–3, Lemma 4 (`lemma:leftarrow`), and Theorem 2 (`theorem:characterization`) -/

section Sufficiency
variable {V : Type*}

/-- **Claim 2(a) (`claim:L_Q`)**: along `L_Q`, no `i < j` and `k` satisfy `(σ i, σ k) ∈ L \ P` and
`(σ j, σ k) ∈ P` (in particular no `i < j < k`). -/
theorem claim_L_Q_a {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j)) {i j k : Fin n}
    (hij : i < j) (hik : (L \ P).Adj (σ i) (σ k)) : ¬ P.Adj (σ j) (σ k) :=
  fun hjkP ↦ lt_asymm hij ((hσ).mpr (hLQ.le (charR1_le_charQ P L
    ((charR1_adj P L _ _).mpr ⟨σ k, hjkP, hik⟩))))

/-- **Claim 2(b) (`claim:L_Q`)**: along `L_Q`, no `i` and `j < k` satisfy `(σ i, σ k) ∈ L \ P` and
`(σ i, σ j) ∈ P` (in particular no `i < j < k`). -/
theorem claim_L_Q_b {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j)) {i j k : Fin n}
    (hjk : j < k) (hik : (L \ P).Adj (σ i) (σ k)) : ¬ P.Adj (σ i) (σ j) :=
  fun hijP ↦ lt_asymm hjk ((hσ).mpr (hLQ.le (charR2_le_charQ P L
    ((charR2_adj P L _ _).mpr ⟨σ i, hik, hijP⟩))))

/-- **Claim 2(c) (`claim:L_Q`)**: along `L_Q`, no `i < j < k < h` satisfy `(σ i, σ h) ∈ L \ P` and
`(σ j, σ k) ∈ P`. -/
theorem claim_L_Q_c {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hL : IsLinearExtension L P) (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j)) {i j k h : Fin n}
    (hij : i < j) (hjk : j < k) (hkh : k < h) (hih : (L \ P).Adj (σ i) (σ h)) :
    ¬ P.Adj (σ j) (σ k) := by
  intro hjkP
  have hki : L.Adj (σ k) (σ i) := by
    by_contra hnki
    have hl_ik := hL.isStrictLinearOrder.adj_of_ne_of_not_adj
      (σ.injective.ne (ne_of_lt (hij.trans hjk))).symm hnki
    by_cases hp_ik : P.Adj (σ i) (σ k)
    · exact claim_L_Q_b hLQ hσ hkh hih hp_ik
    · exact claim_L_Q_a hLQ hσ hij ⟨hl_ik, hp_ik⟩ hjkP
  have hhj : L.Adj (σ h) (σ j) := by
    by_contra hnhj
    have hl_jh := hL.isStrictLinearOrder.adj_of_ne_of_not_adj
      (σ.injective.ne (ne_of_lt (hjk.trans hkh))).symm hnhj
    by_cases hp_jh : P.Adj (σ j) (σ h)
    · exact claim_L_Q_a hLQ hσ hij hih hp_jh
    · exact claim_L_Q_b hLQ hσ hkh ⟨hl_jh, hp_jh⟩ hjkP
  exact hL.isStrictLinearOrder.isLoopless (σ i) (hL.isStrictLinearOrder.trans hih.1
    (hL.isStrictLinearOrder.trans hhj (hL.isStrictLinearOrder.trans (hL.le hjkP) hki)))

/-- Candidate predecessor indices for one step of `charThresholdNat`. -/
noncomputable def charThresholdCands {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V)
    (j prev : ℕ) (hj : j + 1 < n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ i.1 ≤ j ∧ prev ≤ i.1 ∧ P.Adj (σ i) (σ ⟨j + 1, hj⟩))
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private lemma mem_charThresholdCands {n : ℕ} {P : Digraph V} {σ : Fin n ≃ V}
    {j prev : ℕ} {hj : j + 1 < n} {i : Fin n} :
    i ∈ charThresholdCands P σ j prev hj ↔
      i.1 ≤ j ∧ prev ≤ i.1 ∧ P.Adj (σ i) (σ ⟨j + 1, hj⟩) := by
  classical
  simp [charThresholdCands]

/-- Auxiliary 0-indexed threshold recurrence over `ℕ` for `charThreshold`. -/
noncomputable def charThresholdNat {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let prev := charThresholdNat P σ j
    if hj : j + 1 < n then
      if hne : (charThresholdCands P σ j prev hj).Nonempty
      then 1 + ((charThresholdCands P σ j prev hj).max' hne).1
      else prev
    else prev

/-- The 0-indexed recursive threshold function $f : \mathrm{Fin}\, n \to \mathbb{N}$ along `σ`. -/
noncomputable def charThreshold {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (j : Fin n) : ℕ :=
  charThresholdNat P σ j.1

/-- Base case `charThreshold P σ 0 = 0`. -/
@[simp] theorem charThreshold_zero {n : ℕ} [NeZero n] (P : Digraph V) (σ : Fin n ≃ V) :
    charThreshold P σ 0 = 0 := rfl

private lemma charThresholdNat_step_bounds {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (j : ℕ) :
    charThresholdNat P σ j ≤ charThresholdNat P σ (j + 1) ∧
      (charThresholdNat P σ j ≤ j → charThresholdNat P σ (j + 1) ≤ j + 1) := by
  dsimp [charThresholdNat]
  by_cases hj : j + 1 < n
  · by_cases hne : (charThresholdCands P σ j (charThresholdNat P σ j) hj).Nonempty
    · have hmem := mem_charThresholdCands.mp (Finset.max'_mem _ hne)
      simp only [hj, hne, ↓reduceDIte]; exact ⟨by omega, fun _ ↦ by omega⟩
    · simp only [hj, hne, ↓reduceDIte]; exact ⟨le_rfl, fun _ ↦ by omega⟩
  · simp only [hj, ↓reduceDIte]; exact ⟨le_rfl, fun _ ↦ by omega⟩

/-- **Claim 3(a) (`claim:f`)**: `charThreshold P σ j ≤ j.1` for all `j : Fin n`. -/
theorem charThreshold_le {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (j : Fin n) :
    charThreshold P σ j ≤ j.1 :=
  Nat.rec (motive := fun m ↦ charThresholdNat P σ m ≤ m)
    le_rfl (fun m ih ↦ (charThresholdNat_step_bounds P σ m).2 ih) j.1

/-- **Claim 3(b) (`claim:f`)**: `charThreshold P σ` is monotone along `Fin n`. -/
theorem charThreshold_monotone {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) :
    Monotone (charThreshold P σ) :=
  fun _ _ hij ↦ monotone_nat_of_le_succ (fun m ↦ (charThresholdNat_step_bounds P σ m).1) hij

/-- **Claim 3(c) (`claim:f`)**: if `P.Adj (σ i) (σ j)` then `i.1 < charThreshold P σ j`. -/
theorem lt_charThreshold_of_adj {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j))
    {i j : Fin n} (hij : P.Adj (σ i) (σ j)) : i.1 < charThreshold P σ j := by
  have hilt : i < j := (hσ).mpr (hLQ.le (le_charQ P L hij))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.1 ≠ 0)
  have hmn : m + 1 < n := by omega
  change i.1 < charThresholdNat P σ j.1; rw [hm]
  by_cases hlt : i.1 < charThresholdNat P σ m
  · exact hlt.trans_le (charThresholdNat_step_bounds P σ m).1
  · have hmem : i ∈ charThresholdCands P σ m (charThresholdNat P σ m) hmn :=
      mem_charThresholdCands.mpr ⟨by omega, Nat.le_of_not_lt hlt,
        by convert hij using 2; exact Fin.ext hm.symm⟩
    have hne : (charThresholdCands P σ m (charThresholdNat P σ m) hmn).Nonempty := ⟨i, hmem⟩
    dsimp [charThresholdNat]; simp only [hmn, hne, ↓reduceDIte]
    have hle := Finset.le_max' _ i hmem; change i.1 ≤ _ at hle; omega

private lemma exists_witness_of_charThreshold_pos {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V)
    {m : ℕ} (hm : m < n) (hpos : 0 < charThresholdNat P σ m) :
    ∃ k f : Fin n, f.1 + 1 = charThresholdNat P σ m ∧ k.1 ≤ m ∧
      charThreshold P σ k = charThresholdNat P σ m ∧ P.Adj (σ f) (σ k) := by
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hpos).elim
  | succ m ih =>
    by_cases hne : (charThresholdCands P σ m (charThresholdNat P σ m) hm).Nonempty
    · have hval : charThresholdNat P σ (m + 1) =
          1 + ((charThresholdCands P σ m (charThresholdNat P σ m) hm).max' hne).1 := by
        dsimp [charThresholdNat]; simp only [hm, hne, ↓reduceDIte]
      have hmem := mem_charThresholdCands.mp (Finset.max'_mem _ hne)
      exact ⟨⟨m + 1, hm⟩, (charThresholdCands P σ m (charThresholdNat P σ m) hm).max' hne,
        by omega, le_rfl, rfl, hmem.2.2⟩
    · have hval : charThresholdNat P σ (m + 1) = charThresholdNat P σ m := by
        dsimp [charThresholdNat]; simp only [hm, hne, ↓reduceDIte]
      obtain ⟨k, f, hf, hk_le, hk_eq, hadj⟩ :=
        ih (Nat.lt_of_succ_lt hm) (by rw [← hval]; exact hpos)
      exact ⟨k, f, hf.trans hval.symm, hk_le.trans (Nat.le_succ m), hk_eq.trans hval.symm, hadj⟩

/-- **Claim 3(d) (`claim:f`)**: if `(L \ P).Adj (σ i) (σ j)` then `charThreshold P σ j ≤ i.1`. -/
theorem charThreshold_le_of_sdiff_adj {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hL : IsLinearExtension L P) (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j))
    {i j : Fin n} (hij : (L \ P).Adj (σ i) (σ j)) : charThreshold P σ j ≤ i.1 := by
  by_contra hlt; push Not at hlt; change i.1 < charThresholdNat P σ j.1 at hlt
  obtain ⟨k, f, hf, hk_le, hk_eq, hadj⟩ :=
    exists_witness_of_charThreshold_pos P σ j.2 (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  have hf_lt_k : f < k := by
    have := charThreshold_le P σ k; rw [hk_eq] at this; exact Fin.lt_def.mpr (by omega)
  have hi_le_f : i ≤ f := Fin.le_def.mpr (by omega)
  rcases eq_or_lt_of_le (Fin.le_def.mpr hk_le) with rfl | hkj
  · rcases eq_or_lt_of_le hi_le_f with rfl | hif
    exacts [hij.2 hadj, claim_L_Q_a hLQ hσ hif hij hadj]
  · rcases eq_or_lt_of_le hi_le_f with rfl | hif
    exacts [claim_L_Q_b hLQ hσ hkj hij hadj,
      claim_L_Q_c hL hLQ hσ hif hf_lt_k hkj hij hadj]

/-- Explicit interval representation $\mathcal{I}(v_i) = [f(i) + i/n, i + 1]$ in Lemma 4. -/
noncomputable def charIntervalRepr {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) : IntervalRepr V where
  l v := (charThreshold P σ (σ.symm v) : ℝ) + ((σ.symm v).1 : ℝ) / (n : ℝ)
  r v := ((σ.symm v).1 : ℝ) + 1
  le v := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (σ.symm v).isLt)
    have hlt := (div_lt_one hn).mpr (Nat.cast_lt (α := ℝ).mpr (σ.symm v).isLt)
    have hle : (charThreshold P σ (σ.symm v) : ℝ) ≤ ((σ.symm v).1 : ℝ) :=
      Nat.cast_le.mpr (charThreshold_le P σ (σ.symm v))
    linarith

@[simp] theorem charIntervalRepr_l {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (i : Fin n) :
    (charIntervalRepr P σ).l (σ i) = (charThreshold P σ i : ℝ) + (i.1 : ℝ) / (n : ℝ) := by
  simp [charIntervalRepr]
@[simp] theorem charIntervalRepr_r {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (i : Fin n) :
    (charIntervalRepr P σ).r (σ i) = (i.1 : ℝ) + 1 := by simp [charIntervalRepr]

/-- `charIntervalRepr P σ` is a proper interval representation. -/
theorem charIntervalRepr_isProper {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) :
    (charIntervalRepr P σ).IsProper := by
  rw [IntervalRepr.isProper_iff]; intro u v ⟨hl, hr, hlt⟩
  obtain ⟨i, rfl⟩ := σ.surjective u; obtain ⟨j, rfl⟩ := σ.surjective v
  rw [charIntervalRepr_l, charIntervalRepr_l] at hl hlt
  rw [charIntervalRepr_r, charIntervalRepr_r] at hr hlt
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hji_r : (j.1 : ℝ) ≤ (i.1 : ℝ) := by linarith
  have hf_r : (charThreshold P σ j : ℝ) ≤ (charThreshold P σ i : ℝ) :=
    Nat.cast_le.mpr (charThreshold_monotone P σ (Fin.le_def.mpr (Nat.cast_le.mp hji_r)))
  rcases hlt with hlt_l | hlt_r
  · have := div_le_div_of_nonneg_right hji_r hn.le; linarith
  · have := div_lt_div_of_pos_right (by linarith : (j.1 : ℝ) < (i.1 : ℝ)) hn; linarith

/-- Adjacency in `(charIntervalRepr P σ).toOrder` coincides with `i.1 < charThreshold P σ j`. -/
theorem charIntervalRepr_toOrder_adj_iff {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) (i j : Fin n) :
    (charIntervalRepr P σ).toOrder.Adj (σ i) (σ j) ↔ i.1 < charThreshold P σ j := by
  rw [IntervalRepr.toOrder_adj, charIntervalRepr_r, charIntervalRepr_l]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have hj_lt_1 : ((j.1 : ℝ) / (n : ℝ)) < 1 := (div_lt_one hn).mpr (Nat.cast_lt.mpr j.isLt)
  have hj_nonneg : (0 : ℝ) ≤ (j.1 : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn.le
  refine ⟨fun h ↦ Nat.lt_of_succ_lt_succ (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)),
    fun h ↦ ?_⟩
  have hdiv : (0 : ℝ) < (j.1 : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by have := charThreshold_le P σ j; omega)) hn
  have hle_r : ((i.1 + 1 : ℕ) : ℝ) ≤ (charThreshold P σ j : ℝ) := Nat.cast_le.mpr (by omega)
  push_cast at hle_r; linarith

/-- The digraph `(charIntervalRepr P σ).toOrder` is a semiorder. -/
theorem isSemiorder_charIntervalRepr_toOrder {n : ℕ} (P : Digraph V) (σ : Fin n ≃ V) :
    IsSemiorder (charIntervalRepr P σ).toOrder :=
  have : Finite V := Finite.of_equiv (Fin n) σ
  isSemiorder_iff_hasProperIntervalRepr.mpr
    ⟨charIntervalRepr P σ, charIntervalRepr_isProper P σ, rfl⟩

/-- `L ⊓ (charIntervalRepr P σ).toOrder = P`. -/
theorem inf_charIntervalRepr_toOrder_eq {n : ℕ} {P L LQ : Digraph V} {σ : Fin n ≃ V}
    (hL : IsLinearExtension L P) (hLQ : IsLinearExtension LQ (charQ P L))
    (hσ : ∀ ⦃i j : Fin n⦄, i < j ↔ LQ.Adj (σ i) (σ j)) :
    L ⊓ (charIntervalRepr P σ).toOrder = P := by
  ext u v; obtain ⟨i, rfl⟩ := σ.surjective u; obtain ⟨j, rfl⟩ := σ.surjective v
  rw [Digraph.inf_adj, charIntervalRepr_toOrder_adj_iff]
  refine ⟨fun ⟨hl, hlt⟩ ↦ ?_, fun hp ↦ ⟨hL.le hp, lt_charThreshold_of_adj hLQ hσ hp⟩⟩
  by_contra hnp; have := charThreshold_le_of_sdiff_adj hL hLQ hσ ⟨hl, hnp⟩; omega

/-- **Lemma 4 (`lemma:leftarrow`)**: on finite `V`, if `L` is a linear extension of `P` fulfilling
both rules, then `L ⊓ S = P` for some semiorder `S`. -/
theorem exists_isSemiorder_inf_eq_of_fulfillsRules [Finite V] {P L : Digraph V}
    (hL : IsLinearExtension L P) (h22 : FulfillsTwoPlusTwoRule L P)
    (h31 : FulfillsThreePlusOneRule L P) :
    ∃ S : Digraph V, IsSemiorder S ∧ L ⊓ S = P := by
  classical
  cases nonempty_fintype V; obtain ⟨LQ, hLQ⟩ := exists_isLinearExtension_charQ hL h22 h31
  let linQ : LinearOrder V := hLQ.isStrictLinearOrder.toLinearOrder
  let iso : Fin (Fintype.card V) ≃o V := @Fintype.orderIsoFinOfCardEq V linQ _ _ rfl
  let σ : Fin (Fintype.card V) ≃ V := iso.toEquiv
  have hσ : ∀ ⦃i j : Fin (Fintype.card V)⦄, i < j ↔ LQ.Adj (σ i) (σ j) := fun i j ↦ by
    change i < j ↔ @LT.lt V linQ.toLT (iso i) (iso j); exact iso.lt_iff_lt.symm
  exact ⟨(charIntervalRepr P σ).toOrder, isSemiorder_charIntervalRepr_toOrder P σ,
    inf_charIntervalRepr_toOrder_eq hL hLQ hσ⟩

/-- **Theorem 2 (`theorem:characterization`)**: on finite `V`, `P` is a linear-semiorder iff `P`
admits a linear extension `L` fulfilling both the $\mathbf{2+2}$ and $\mathbf{3+1}$ rules. -/
theorem isLinearSemiorder_iff_exists_isLinearExtension_and_rules [Finite V] {P : Digraph V} :
    IsLinearSemiorder P ↔
      ∃ L : Digraph V,
        IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P := by
  constructor
  · rintro ⟨L, S, hL, hS, rfl⟩; exact ⟨L, isLinearExtension_and_rules_of_inf_eq hL hS rfl⟩
  · rintro ⟨L, hL, h22, h31⟩
    obtain ⟨S, hS, hLS⟩ := exists_isSemiorder_inf_eq_of_fulfillsRules hL h22 h31
    exact ⟨L, S, hL.isStrictLinearOrder, hS, hLS⟩

end Sufficiency

/-! ### 4. Worked Examples: Dual Chevron and Intransitivity of `charQ` -/

section Examples

/-- The dual-chevron partial order on `Fin 6` ($a=0, b=1, c=2, d=3, e=4, f=5$). -/
def chevronOrder : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (u = 4 ∧ v = 5)
@[simp, grind =] theorem chevronOrder_adj (u v : Fin 6) :
    chevronOrder.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5)) ∨
      (u = 1 ∧ v = 3) ∨ (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (u = 4 ∧ v = 5) := .rfl

/-- The linear order $a \prec b \prec c \prec d \prec e \prec f$ (`0 < 1 < 2 < 3 < 4 < 5`). -/
def chevronLinearOrder : Digraph (Fin 6) where Adj u v := u < v
@[simp, grind =] theorem chevronLinearOrder_adj (u v : Fin 6) :
    chevronLinearOrder.Adj u v ↔ u < v := .rfl
/-- `chevronLinearOrder` is a strict linear order on `Fin 6`. -/
theorem isStrictLinearOrder_chevronLinearOrder : IsStrictLinearOrder chevronLinearOrder :=
  isStrictLinearOrder_strictLinearOrderOfLinearOrder (Fin 6)

private def chevronLeftNum : Fin 6 → ℕ
  | 0 => 1 | 1 => 11 | 2 => 3 | 3 => 15 | 4 => 5 | 5 => 9

/-- Rescaled unit triangle representation of `chevronOrder` from `figs/chevron/representation.tex`
(rescaled by $1/1.2$, with $p(i) = i+1$). -/
noncomputable def chevronTriangleRepr : TriangleRepr (Fin 6) where
  p v := ((v.1 + 1 : ℕ) : ℝ)
  base := IntervalRepr.ofUnitLeft fun v ↦
    (match v with | 0 => (1 : ℝ) | 1 => 11 | 2 => 3 | 3 => 15 | 4 => 5 | 5 => 9) / 3

private lemma chevronTriangleRepr_l_eq (v : Fin 6) :
    chevronTriangleRepr.base.l v = (chevronLeftNum v : ℝ) / 3 := by
  fin_cases v <;> simp [chevronTriangleRepr, chevronLeftNum]
private lemma chevronTriangleRepr_r_eq (v : Fin 6) :
    chevronTriangleRepr.base.r v = ((chevronLeftNum v + 3 : ℕ) : ℝ) / 3 := by
  fin_cases v <;> simp [chevronTriangleRepr, chevronLeftNum] <;> norm_num

/-- `chevronTriangleRepr` is a well-formed unit triangle representation. -/
theorem chevronTriangleRepr_isWellFormed : chevronTriangleRepr.IsWellFormed := by
  rw [TriangleRepr.isWellFormed_iff]
  refine ⟨fun u v huv ↦ Fin.ext (by have := Nat.cast_injective huv; omega),
    IntervalRepr.isUnit_ofUnitLeft _, ?_⟩
  rw [IntervalRepr.hasDistinctEndpoints_iff]; have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hl_eq : ∀ u v : Fin 6,
      chevronTriangleRepr.base.l u = chevronTriangleRepr.base.l v → u = v := fun u v h ↦ by
    rw [chevronTriangleRepr_l_eq, chevronTriangleRepr_l_eq] at h
    have hnat := Nat.cast_injective (R := ℝ) ((div_left_inj₀ h3).mp h)
    fin_cases u <;> fin_cases v <;> revert hnat <;> decide
  refine ⟨hl_eq, fun u v h ↦ hl_eq u v (by
    change chevronTriangleRepr.base.l u + 1 = chevronTriangleRepr.base.l v + 1 at h; linarith),
    fun u v h ↦ ?_⟩
  rw [chevronTriangleRepr_l_eq, chevronTriangleRepr_r_eq] at h
  have hnat := Nat.cast_injective (R := ℝ) ((div_left_inj₀ h3).mp h)
  fin_cases u <;> fin_cases v <;> revert hnat <;> decide

/-- `chevronTriangleRepr` represents `chevronOrder`. -/
theorem chevronTriangleRepr_toOrder : chevronTriangleRepr.toOrder = chevronOrder := by
  ext u v
  rw [TriangleRepr.toOrder_adj, chevronOrder_adj, chevronTriangleRepr_r_eq,
    chevronTriangleRepr_l_eq]
  have hp : chevronTriangleRepr.p u < chevronTriangleRepr.p v ↔ u < v := by
    change ((u.1 + 1 : ℕ) : ℝ) < ((v.1 + 1 : ℕ) : ℝ) ↔ u < v; rw [Nat.cast_lt, Fin.lt_def]; omega
  rw [hp, (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).trans Nat.cast_lt]
  fin_cases u <;> fin_cases v <;> decide

/-- `chevronOrder` is a linear-semiorder. -/
theorem isLinearSemiorder_chevronOrder : IsLinearSemiorder chevronOrder :=
  isLinearSemiorder_iff_exists_triangleRepr.mpr
    ⟨chevronTriangleRepr, chevronTriangleRepr_isWellFormed, chevronTriangleRepr_toOrder⟩
/-- The elements `(b, d, e, f)` (`1, 3, 4, 5`) form an induced $\mathbf{2+2}$ in `chevronOrder`. -/
theorem chevronOrder_isTwoPlusTwo : IsTwoPlusTwo chevronOrder 1 3 4 5 := by
  simp [isTwoPlusTwo_iff, areComparable_iff]
/-- `chevronOrder` is not a semiorder (witnessed by `IsTwoPlusTwo chevronOrder 1 3 4 5`). -/
theorem not_isSemiorder_chevronOrder : ¬ IsSemiorder chevronOrder :=
  fun h ↦ h.not_isTwoPlusTwo 1 3 4 5 chevronOrder_isTwoPlusTwo

private def chevronSLeftNum : Fin 6 → ℕ
  | 0 => 0 | 1 => 22 | 2 => 1 | 3 => 35 | 4 => 8 | 5 => 21
private def chevronSRightNum : Fin 6 → ℕ
  | 0 => 6 | 1 => 30 | 2 => 12 | 3 => 36 | 4 => 18 | 5 => 24

/-- Proper interval representation from `figs/S/representation.tex` for
$L_Q : a \prec c \prec e \prec f \prec b \prec d$. -/
noncomputable def chevronSRepr : IntervalRepr (Fin 6) where
  l v := (match v with | 0 => (0 : ℝ) | 1 => 22 | 2 => 1 | 3 => 35 | 4 => 8 | 5 => 21) / 6
  r v := (match v with | 0 => (6 : ℝ) | 1 => 30 | 2 => 12 | 3 => 36 | 4 => 18 | 5 => 24) / 6
  le v := by fin_cases v <;> norm_num

private lemma chevronSRepr_l_eq (v : Fin 6) : chevronSRepr.l v = (chevronSLeftNum v : ℝ) / 6 := by
  fin_cases v <;> simp [chevronSRepr, chevronSLeftNum]
private lemma chevronSRepr_r_eq (v : Fin 6) : chevronSRepr.r v = (chevronSRightNum v : ℝ) / 6 := by
  fin_cases v <;> simp [chevronSRepr, chevronSRightNum]

/-- `chevronSRepr` is a proper interval representation. -/
theorem chevronSRepr_isProper : chevronSRepr.IsProper := by
  rw [IntervalRepr.isProper_iff]; intro u v ⟨hl, hr, hlt⟩
  rw [chevronSRepr_l_eq, chevronSRepr_l_eq] at hl hlt
  rw [chevronSRepr_r_eq, chevronSRepr_r_eq] at hr hlt
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hl' := ((div_le_div_iff_of_pos_right h6).trans Nat.cast_le).mp hl
  have hr' := ((div_le_div_iff_of_pos_right h6).trans Nat.cast_le).mp hr
  have hlt' : chevronSLeftNum u < chevronSLeftNum v ∨ chevronSRightNum v < chevronSRightNum u :=
    hlt.imp ((div_lt_div_iff_of_pos_right h6).trans Nat.cast_lt).mp
      ((div_lt_div_iff_of_pos_right h6).trans Nat.cast_lt).mp
  fin_cases u <;> fin_cases v <;> revert hl' hr' hlt' <;> decide

/-- `chevronSRepr.toOrder` is a semiorder. -/
theorem isSemiorder_chevronSRepr_toOrder : IsSemiorder chevronSRepr.toOrder :=
  isSemiorder_iff_hasProperIntervalRepr.mpr ⟨chevronSRepr, chevronSRepr_isProper, rfl⟩
/-- `chevronLinearOrder ⊓ chevronSRepr.toOrder = chevronOrder`. -/
theorem chevronLinearOrder_inf_chevronSRepr_eq :
    chevronLinearOrder ⊓ chevronSRepr.toOrder = chevronOrder := by
  ext u v
  rw [Digraph.inf_adj, chevronLinearOrder_adj, IntervalRepr.toOrder_adj, chevronOrder_adj,
    chevronSRepr_r_eq, chevronSRepr_l_eq,
    (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 6)).trans Nat.cast_lt]
  fin_cases u <;> fin_cases v <;> decide
/-- `chevronLinearOrder` is a linear extension of `chevronOrder` fulfilling both rules. -/
theorem chevronLinearOrder_fulfillsRules :
    IsLinearExtension chevronLinearOrder chevronOrder ∧
      FulfillsTwoPlusTwoRule chevronLinearOrder chevronOrder ∧
      FulfillsThreePlusOneRule chevronLinearOrder chevronOrder :=
  isLinearExtension_and_rules_of_inf_eq isStrictLinearOrder_chevronLinearOrder
    isSemiorder_chevronSRepr_toOrder chevronLinearOrder_inf_chevronSRepr_eq

/-- Nontrivial witness for Theorem 2: `chevronOrder` on `Fin 6` is a nonempty linear-semiorder
that is not a semiorder and admits a linear extension fulfilling both rules. -/
theorem exists_isLinearSemiorder_not_isSemiorder :
    ∃ P : Digraph (Fin 6), P ≠ ⊥ ∧ IsLinearSemiorder P ∧ ¬ IsSemiorder P ∧
      ∃ L : Digraph (Fin 6),
        IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P := by
  refine ⟨chevronOrder, ?_, isLinearSemiorder_chevronOrder, not_isSemiorder_chevronOrder,
    chevronLinearOrder, chevronLinearOrder_fulfillsRules⟩
  intro hbot; have h01 : chevronOrder.Adj 0 1 := by simp
  rw [hbot] at h01; exact h01

/-- Witness from `figs/intransitivity.tex` on `Fin 5`: `charQ P L` need not be transitive. -/
theorem exists_charQ_not_isTransitive :
    ∃ P L : Digraph (Fin 5),
      IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P ∧
      ¬ (charQ P L).IsTransitive := by
  let P : Digraph (Fin 5) := ⟨fun a b ↦ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3)⟩
  let L : Digraph (Fin 5) := ⟨fun a b ↦ a < b⟩
  refine ⟨P, L, ?_, ?_, ?_, ?_⟩
  · rw [isLinearExtension_iff]
    refine ⟨isStrictLinearOrder_strictLinearOrderOfLinearOrder (Fin 5), fun a b hab ↦ ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rw [fulfillsTwoPlusTwoRule_iff]; intro a b c d ⟨hab, hcd, h1, h2⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [P, areComparable_iff]
  · rw [fulfillsThreePlusOneRule_iff]; intro a b c d ⟨hab, hbc, h1, h2⟩
    have hchain : a = 1 ∧ b = 2 ∧ c = 3 := by
      dsimp only [P] at hab hbc
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩ <;> simp_all
    rcases hchain with ⟨rfl, rfl, rfl⟩
    rw [areComparable_iff] at h1 h2; dsimp only [P, L] at h1 h2 ⊢
    fin_cases d <;> revert h1 h2 <;> decide
  · intro htr
    have h42 : (charQ P L).Adj 4 2 := charR2_le_charQ P L ⟨1, ⟨by decide, by simp [P]⟩, by simp [P]⟩
    have h20 : (charQ P L).Adj 2 0 := charR1_le_charQ P L ⟨3, by simp [P], ⟨by decide, by simp [P]⟩⟩
    rcases (charQ_adj P L 4 0).mp (htr h42 h20) with hp | ⟨w, hw1, _⟩ | ⟨w, _, hw2⟩ <;>
      simp [P] at *

end Examples

end Papers.arxiv_1907_07845
