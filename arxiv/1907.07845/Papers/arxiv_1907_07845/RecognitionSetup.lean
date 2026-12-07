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

public import Papers.arxiv_1907_07845.Characterization

import Mathlib.Tactic.FinCases

/-!
# Linear-Semiorders: Recognition Setup, $E_o$, and 2-SAT Orientation (Section 4, Part 1)

Formalization of Section 4 (Part 1) of Asahi Takaoka, *"Linear-semiorders and their
incomparability graphs"* (`arXiv:1907.07845v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): Props 6, 8, 9, `edgeSetEo`, Lemma 7 (`lemma:recognition:1`),
Props 11–12, neighborhoods/Claims 2-1..2-4 and Algorithm 1 (`computeEo`, `algo:E_o`), a verified
2-SAT solver (`solveTwoSat`), Algorithm 2 (`buildTwoSatFormula`, `algoTwoOrientation`,
`algo:lemma2`), and repaired Lemma 10 (`lemma:recognition:2`).

## Formalization Notes
- Lemma 10 in `arXiv:1907.07845v2`: omitted satisfiability
  precondition on $\varphi$ when $P$ is not a linear-semiorder (repaired here via `Option`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1907_07845

/-! ### 1. Proposition 6, Propositions 8–9, $E_o$, and Lemma 7 -/

section RecognitionReduction
variable {V : Type*} {P F L : Digraph V}

/-- **Proposition 6 (`prop:consequence of characterization`)**: on finite `V`, `P` is a
linear-semiorder iff `incomparabilityGraph P` admits an orientation `F` with `P ⊔ F` acyclic and
avoiding forbidden configurations for $\mathbf{2+2}$ and $\mathbf{3+1}$. -/
theorem isLinearSemiorder_iff_exists_isOrientationOf_incomparabilityGraph [Finite V]
    {P : Digraph V} (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ F : Digraph V, F.IsOrientationOf (incomparabilityGraph P) ∧
      (P ⊔ F).IsAcyclic ∧ (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) := by
  rw [isLinearSemiorder_iff_exists_isLinearExtension_and_rules]; constructor
  · rintro ⟨L, hL, h22, h31⟩; obtain ⟨hFor, hsup⟩ := hL.isOrientationOf_incomparabilityGraph_sdiff
    exact ⟨L \ P, hFor, by rw [hsup]; exact hL.isStrictLinearOrder.isAcyclic,
      (fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo hP hL).mp h22,
      (fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne hP hL).mp h31⟩
  · rintro ⟨F, hF, hacyc, hno22, hno31⟩
    have hL := (isLinearExtension_sup_iff_isAcyclic hP hF).mpr hacyc
    obtain ⟨_, _, hs⟩ := isOrientationOf_top_sup_of_isOrientationOf_incomparabilityGraph hP hF
    refine ⟨P ⊔ F, hL, (fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo hP hL).mpr ?_,
      (fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne hP hL).mpr ?_⟩ <;> simpa [hs]

/-- **Proposition 8 (`prop:for 2+2`)**: `(x, y), (z, w) ∈ P` and `xw, yz ∈ E(incomp)` yield
`IsInducedC4 (incomparabilityGraph P) x z y w`. -/
theorem isInducedC4_incomparabilityGraph_of_adj (hP : IsStrictPartialOrder P) {x y z w : V}
    (hxy : P.Adj x y) (hzw : P.Adj z w) (hxw : (incomparabilityGraph P).Adj x w)
    (hyz : (incomparabilityGraph P).Adj y z) : IsInducedC4 (incomparabilityGraph P) x z y w :=
  IsTwoPlusTwo.isInducedC4_incomparabilityGraph hP ⟨hxy, hzw,
    not_or.mpr ((incomparabilityGraph_adj P x w).mp hxw).2,
    not_or.mpr ((incomparabilityGraph_adj P z y).mp hyz.symm).2⟩

/-- **Proposition 9 (`prop:for 3+1`)**: `(x, y), (y, z) ∈ P` and `xw, zw ∈ E(incomp)` yield
`IsClawWithCenter (incomparabilityGraph P) w x y z`. -/
theorem isClawWithCenter_incomparabilityGraph_of_adj (hP : IsStrictPartialOrder P) {x y z w : V}
    (hxy : P.Adj x y) (hyz : P.Adj y z) (hxw : (incomparabilityGraph P).Adj x w)
    (hzw : (incomparabilityGraph P).Adj z w) : IsClawWithCenter (incomparabilityGraph P) w x y z :=
  IsThreePlusOne.isClawWithCenter_incomparabilityGraph hP ⟨hxy, hyz,
    not_or.mpr ((incomparabilityGraph_adj P x w).mp hxw).2,
    not_or.mpr ((incomparabilityGraph_adj P w z).mp hzw.symm).2⟩

/-- Edge set $E_o(P)$ of edges in some induced $C_4$ or $K_{1,3}$ of `incomparabilityGraph P`. -/
def edgeSetEo (P : Digraph V) : Set (Sym2 V) :=
  {e | (∃ a b c d : V, IsInducedC4 (incomparabilityGraph P) a b c d ∧ e = s(a, b)) ∨
    (∃ w x y z : V, IsClawWithCenter (incomparabilityGraph P) w x y z ∧ e = s(x, w))}
lemma edgeSetEo_def (P : Digraph V) : edgeSetEo P =
    {e | (∃ a b c d : V, IsInducedC4 (incomparabilityGraph P) a b c d ∧ e = s(a, b)) ∨
      (∃ w x y z : V, IsClawWithCenter (incomparabilityGraph P) w x y z ∧ e = s(x, w))} := rfl
@[grind =] theorem mem_edgeSetEo_iff {e : Sym2 V} : e ∈ edgeSetEo P ↔
    (∃ a b c d : V, IsInducedC4 (incomparabilityGraph P) a b c d ∧ e = s(a, b)) ∨
    (∃ w x y z : V, IsClawWithCenter (incomparabilityGraph P) w x y z ∧ e = s(x, w)) := .rfl
/-- Every edge of `edgeSetEo P` is an edge of `incomparabilityGraph P`. -/
theorem edgeSetEo_subset_incomparabilityGraph (P : Digraph V) :
    edgeSetEo P ⊆ (incomparabilityGraph P).edgeSet := by
  rintro e (⟨_, _, _, _, hc4, rfl⟩ | ⟨_, _, _, _, hclaw, rfl⟩); exacts [hc4.2.2.1, hclaw.2.2.2.1]
/-- Every cycle edge of an induced $C_4$ in `incomparabilityGraph P` lies in `edgeSetEo P`. -/
theorem mem_edgeSetEo_of_isInducedC4 {a b c d : V}
    (h : IsInducedC4 (incomparabilityGraph P) a b c d) : s(a, b) ∈ edgeSetEo P ∧
      s(b, c) ∈ edgeSetEo P ∧ s(c, d) ∈ edgeSetEo P ∧ s(d, a) ∈ edgeSetEo P :=
  ⟨.inl ⟨a, b, c, d, h, rfl⟩, .inl ⟨b, c, d, a, h.rotate, rfl⟩,
    .inl ⟨c, d, a, b, h.rotate.rotate, rfl⟩, .inl ⟨d, a, b, c, h.rotate.rotate.rotate, rfl⟩⟩
/-- Every edge of a claw $K_{1,3}$ in `incomparabilityGraph P` lies in `edgeSetEo P`. -/
theorem mem_edgeSetEo_of_isClawWithCenter {w x y z : V}
    (h : IsClawWithCenter (incomparabilityGraph P) w x y z) :
    s(x, w) ∈ edgeSetEo P ∧ s(y, w) ∈ edgeSetEo P ∧ s(z, w) ∈ edgeSetEo P :=
  ⟨.inr ⟨w, x, y, z, h, rfl⟩, .inr ⟨w, y, z, x, h.rotate_leaves, rfl⟩,
    .inr ⟨w, z, x, y, h.rotate_leaves.rotate_leaves, rfl⟩⟩

/-- **Lemma 7 (`lemma:recognition:1`), Part 2**: any linear extension `L` of `P ⊔ F` (where `F`
orients `edgeSetEo P` without forbidden `2+2`/`3+1`) fulfills the $\mathbf{2+2}$ and $\mathbf{3+1}$
rules for `P`. -/
theorem isLinearExtension_and_rules_of_edgeSetEo (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno22 : ∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w)
    (hno31 : ∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w)
    (hL : IsLinearExtension L (P ⊔ F)) :
    IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P := by
  obtain ⟨hLP, hFL⟩ := hF.le_sdiff_of_isLinearExtension (edgeSetEo_subset_incomparabilityGraph P) hL
  have hLd := hLP.isOrientationOf_incomparabilityGraph_sdiff.1
  have hor : ∀ {u v : V}, (L \ P).Adj u v → s(u, v) ∈ edgeSetEo P → F.Adj u v := fun huv hm ↦
    (hF.adj_or_adj_of_mem hm).resolve_right fun hvu ↦ hLd.isOriented.not_adj_symm huv (hFL hvu)
  refine ⟨hLP, (fulfillsTwoPlusTwoRule_iff_not_isForbiddenTwoPlusTwo hP hLP).mpr ?_,
    (fulfillsThreePlusOneRule_iff_not_isForbiddenThreePlusOne hP hLP).mpr ?_⟩
  · intro x y z w ⟨hxy, hzw, hzy, hxw⟩
    obtain ⟨_, hm1, _, hm2⟩ := mem_edgeSetEo_of_isInducedC4 (isInducedC4_incomparabilityGraph_of_adj
      hP hxy hzw (hLd.adj_of_adj hxw) (hLd.adj_of_adj hzy).symm)
    exact hno22 x y z w ⟨hxy, hzw, hor hzy hm1, hor hxw (Sym2.eq_swap ▸ hm2)⟩
  · intro x y z w ⟨hxy, hyz, hwz, hxw⟩
    obtain ⟨hm1, _, hm2⟩ := mem_edgeSetEo_of_isClawWithCenter
      (isClawWithCenter_incomparabilityGraph_of_adj hP hxy hyz
        (hLd.adj_of_adj hxw) (hLd.adj_of_adj hwz).symm)
    exact hno31 x y z w ⟨hxy, hyz, hor hwz (Sym2.eq_swap ▸ hm2), hor hxw hm1⟩

/-- **Lemma 7 (`lemma:recognition:1`), Part 1**: on finite `V`, `P` is a linear-semiorder iff
`edgeSetEo P` admits an orientation `F` with `P ⊔ F` acyclic and no forbidden `2+2`/`3+1`. -/
theorem isLinearSemiorder_iff_exists_isEdgeSetOrientation_edgeSetEo [Finite V] {P : Digraph V}
    (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ F : Digraph V, IsEdgeSetOrientation F (edgeSetEo P) ∧
      (P ⊔ F).IsAcyclic ∧ (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) := by
  constructor
  · intro h; obtain ⟨F', hF', hacyc, hno22, hno31⟩ :=
      (isLinearSemiorder_iff_exists_isOrientationOf_incomparabilityGraph hP).mp h
    let F : Digraph V := ⟨fun u v ↦ F'.Adj u v ∧ s(u, v) ∈ edgeSetEo P⟩
    have hFle : F ≤ F' := fun _ _ huv ↦ huv.1
    refine ⟨F, ⟨hF'.isOriented.anti hFle, fun u v ↦ ⟨fun hm ↦
      (hF'.adj_or_adj_of_adj (edgeSetEo_subset_incomparabilityGraph P hm)).imp
        (fun h1 ↦ ⟨h1, hm⟩) fun h2 ↦ ⟨h2, Sym2.eq_swap ▸ hm⟩,
      fun hd ↦ hd.elim (fun h1 ↦ h1.2) fun h2 ↦ Sym2.eq_swap ▸ h2.2⟩⟩,
      hacyc.anti (sup_le le_sup_left (hFle.trans le_sup_right)),
      fun x y z w h22 ↦ hno22 x y z w (h22.mono hFle),
      fun x y z w h31 ↦ hno31 x y z w (h31.mono hFle)⟩
  · rintro ⟨F, hF, hacyc, hno22, hno31⟩
    obtain ⟨L, hL⟩ := Digraph.IsAcyclic.exists_isLinearExtension hacyc
    exact (isLinearSemiorder_iff_exists_isLinearExtension_and_rules).mpr
      ⟨L, isLinearExtension_and_rules_of_edgeSetEo hP hF hno22 hno31 hL⟩

end RecognitionReduction

/-! ### 2. Propositions 11 and 12 (`prop:orientation of 2+2`, `prop:orientation of 3+1`) -/

section ForbiddenOrientations
variable {V : Type*} {P F : Digraph V}

private lemma forall_inducedC4_of_diag (F : Digraph V)
    (hd : ∀ {a b c d : V}, IsInducedC4 (incomparabilityGraph P) a b c d →
      P.Adj a c → P.Adj b d → (F.Adj a b ∧ F.Adj c b ∧ F.Adj c d ∧ F.Adj a d) ∨
        (F.Adj b a ∧ F.Adj b c ∧ F.Adj d c ∧ F.Adj d a))
    {a b c d : V} (hc4 : IsInducedC4 (incomparabilityGraph P) a b c d) :
    (F.Adj a b ∧ F.Adj c b ∧ F.Adj c d ∧ F.Adj a d) ∨
      (F.Adj b a ∧ F.Adj b c ∧ F.Adj d c ∧ F.Adj d a) := by
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.1).mp
      hc4.2.2.2.2.2.2.1 with h1 | h1 <;>
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.2.1).mp
      hc4.2.2.2.2.2.2.2 with h2 | h2
  exacts [hd hc4 h1 h2,
    (hd hc4.symm h1 h2).imp (fun ⟨p, q, r, s⟩ ↦ ⟨s, r, q, p⟩) (fun ⟨p, q, r, s⟩ ↦ ⟨s, r, q, p⟩),
    (hd hc4.symm.rotate.rotate h1 h2).imp (fun ⟨p, q, r, s⟩ ↦ ⟨q, p, s, r⟩)
      (fun ⟨p, q, r, s⟩ ↦ ⟨q, p, s, r⟩),
    (hd hc4.rotate.rotate h1 h2).imp (fun ⟨p, q, r, s⟩ ↦ ⟨r, s, p, q⟩)
      fun ⟨p, q, r, s⟩ ↦ ⟨r, s, p, q⟩]

private lemma exists_three_chain_of_isClaw (hP : IsStrictPartialOrder P) {w x y z : V}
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

private lemma forall_claw_of_chain (hP : IsStrictPartialOrder P) (F : Digraph V)
    (hc : ∀ {w a b c : V}, IsClawWithCenter (incomparabilityGraph P) w a b c →
      P.Adj a b → P.Adj b c →
      (F.Adj a w ∧ F.Adj b w ∧ F.Adj c w) ∨ (F.Adj w a ∧ F.Adj w b ∧ F.Adj w c))
    {w x y z : V} (hclaw : IsClawWithCenter (incomparabilityGraph P) w x y z) :
    (F.Adj x w ∧ F.Adj y w ∧ F.Adj z w) ∨ (F.Adj w x ∧ F.Adj w y ∧ F.Adj w z) := by
  rcases exists_three_chain_of_isClaw hP hclaw with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [hc hclaw h1 h2,
    (hc hclaw.swap_xy.rotate_leaves h1 h2).imp (fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩)
      (fun ⟨a, b, c⟩ ↦ ⟨a, c, b⟩),
    (hc hclaw.swap_xy h1 h2).imp (fun ⟨a, b, c⟩ ↦ ⟨b, a, c⟩) (fun ⟨a, b, c⟩ ↦ ⟨b, a, c⟩),
    (hc hclaw.rotate_leaves h1 h2).imp (fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩) (fun ⟨a, b, c⟩ ↦ ⟨c, a, b⟩),
    (hc hclaw.rotate_leaves.rotate_leaves h1 h2).imp (fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩)
      (fun ⟨a, b, c⟩ ↦ ⟨b, c, a⟩),
    (hc hclaw.rotate_leaves.swap_xy h1 h2).imp (fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩)
      fun ⟨a, b, c⟩ ↦ ⟨c, b, a⟩]

/-- **Proposition 11 (`prop:orientation of 2+2`)**: under no forbidden $\mathbf{2+1}$, `(P, F)`
avoids forbidden $\mathbf{2+2}$ iff every induced $C_4$ of `incomparabilityGraph P` is oriented
consistently. -/
theorem not_isForbiddenTwoPlusTwo_iff_inducedC4 (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ↔
      ∀ x y z w : V, IsInducedC4 (incomparabilityGraph P) x y z w →
        (F.Adj x y ∧ F.Adj z y ∧ F.Adj z w ∧ F.Adj x w) ∨
          (F.Adj y x ∧ F.Adj y z ∧ F.Adj w z ∧ F.Adj w x) := by
  constructor
  · intro hno22 x y z w hc4
    refine forall_inducedC4_of_diag F (fun {a b c d} hc hac hbd ↦ ?_) hc4
    obtain ⟨hab, hbc, hcd, hda⟩ := mem_edgeSetEo_of_isInducedC4 hc
    have hor : ∀ {u v}, s(u, v) ∈ edgeSetEo P → ¬ F.Adj u v → F.Adj v u :=
      fun hm hn ↦ (hF.adj_or_adj_of_mem hm).resolve_left hn
    rcases hF.adj_or_adj_of_mem hab with fab | fba
    · have fad := hor (Sym2.eq_swap ▸ hda) fun fda ↦ hno21 b d a ⟨hbd, fda, fab⟩
      have fcb := hor (Sym2.eq_swap ▸ hbc) fun fbc ↦ hno22 a c b d ⟨hac, hbd, fbc, fad⟩
      exact .inl ⟨fab, fcb, hor (Sym2.eq_swap ▸ hcd) fun fdc ↦ hno21 b d c ⟨hbd, fdc, fcb⟩, fad⟩
    · have fbc := hor (Sym2.eq_swap ▸ hbc) fun fcb ↦ hno21 a c b ⟨hac, fcb, fba⟩
      have fda := hor (Sym2.eq_swap ▸ hda) fun fad ↦ hno22 b d a c ⟨hbd, hac, fad, fbc⟩
      exact .inr ⟨fba, fbc, hor hcd fun fcd ↦ hno21 a c d ⟨hac, fcd, fda⟩, fda⟩
  · intro hall x y z w ⟨hxy, hzw, hzy, hxw⟩
    rcases hall x z y w (isInducedC4_incomparabilityGraph_of_adj hP hxy hzw
        (edgeSetEo_subset_incomparabilityGraph P (hF.mem_of_adj hxw))
        (edgeSetEo_subset_incomparabilityGraph P (hF.mem_of_adj hzy)).symm) with
      ⟨_, hyz, _, _⟩ | ⟨_, _, _, hwx⟩
    exacts [hF.isOriented.not_adj_symm hzy hyz, hF.isOriented.not_adj_symm hxw hwx]

/-- **Proposition 12 (`prop:orientation of 3+1`)**: under no forbidden $\mathbf{2+1}$, `(P, F)`
avoids forbidden $\mathbf{3+1}$ iff every claw $K_{1,3}$ of `incomparabilityGraph P` is oriented
all toward or all away from its center. -/
theorem not_isForbiddenThreePlusOne_iff_isClawWithCenter (hP : IsStrictPartialOrder P)
    (hF : IsEdgeSetOrientation F (edgeSetEo P))
    (hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) :
    (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) ↔
      ∀ w x y z : V, IsClawWithCenter (incomparabilityGraph P) w x y z →
        (F.Adj x w ∧ F.Adj y w ∧ F.Adj z w) ∨ (F.Adj w x ∧ F.Adj w y ∧ F.Adj w z) := by
  constructor
  · intro hno31 w x y z hclaw
    refine forall_claw_of_chain hP F (fun {u a b c} hc hab hbc ↦ ?_) hclaw
    obtain ⟨hau, hbu, hcu⟩ := mem_edgeSetEo_of_isClawWithCenter hc
    have hor : ∀ {s t}, s(s, t) ∈ edgeSetEo P → ¬ F.Adj s t → F.Adj t s :=
      fun hm hn ↦ (hF.adj_or_adj_of_mem hm).resolve_left hn
    rcases hF.adj_or_adj_of_mem hau with fau | fua
    · have fcu := hor (Sym2.eq_swap ▸ hcu) fun fuc ↦ hno31 a b c u ⟨hab, hbc, fuc, fau⟩
      exact .inl ⟨fau, hor (Sym2.eq_swap ▸ hbu) fun fub ↦ hno21 b c u ⟨hbc, fcu, fub⟩, fcu⟩
    · have fub := hor hbu fun fbu ↦ hno21 a b u ⟨hab, fbu, fua⟩
      exact .inr ⟨fua, fub, hor hcu fun fcu ↦ hno21 b c u ⟨hbc, fcu, fub⟩⟩
  · intro hall x y z w ⟨hxy, hyz, hwz, hxw⟩
    rcases hall w x y z (isClawWithCenter_incomparabilityGraph_of_adj hP hxy hyz
        (edgeSetEo_subset_incomparabilityGraph P (hF.mem_of_adj hxw))
        (edgeSetEo_subset_incomparabilityGraph P (hF.mem_of_adj hwz)).symm) with
      ⟨_, _, hzw⟩ | ⟨hwx, _, _⟩
    exacts [hF.isOriented.not_adj_symm hwz hzw, hF.isOriented.not_adj_symm hxw hwx]

end ForbiddenOrientations

/-! ### 3. Neighborhoods, Claims 2-1..2-4, and Algorithm 1 (`algo:E_o`) -/

section NeighborhoodsAndAlgo1
variable {V : Type*} {P : Digraph V}

/-- The upper set $U(v) = \{u \in V \colon (v, u) \in P\}$ of `v` in `P`. -/
def upperSet (P : Digraph V) (v : V) : Set V := {u | P.Adj v u}
lemma upperSet_def (P : Digraph V) (v : V) : upperSet P v = {u | P.Adj v u} := rfl
@[simp, grind =] theorem mem_upperSet_iff {u v : V} : u ∈ upperSet P v ↔ P.Adj v u := .rfl
/-- The lower set $L(v) = \{u \in V \colon (u, v) \in P\}$ of `v` in `P`. -/
def lowerSet (P : Digraph V) (v : V) : Set V := {u | P.Adj u v}
lemma lowerSet_def (P : Digraph V) (v : V) : lowerSet P v = {u | P.Adj u v} := rfl
@[simp, grind =] theorem mem_lowerSet_iff {u v : V} : u ∈ lowerSet P v ↔ P.Adj u v := .rfl
/-- The incomparability neighborhood $N_{\overline{G}}(v)$ of `v` in `incomparabilityGraph P`. -/
def incompNeighbors (P : Digraph V) (v : V) : Set V := {u | (incomparabilityGraph P).Adj u v}
lemma incompNeighbors_def (P : Digraph V) (v : V) :
    incompNeighbors P v = {u | (incomparabilityGraph P).Adj u v} := rfl
@[simp, grind =] theorem mem_incompNeighbors_iff {u v : V} :
    u ∈ incompNeighbors P v ↔ (incomparabilityGraph P).Adj u v := .rfl

/-- **Claim 2-1 (`claim:2-1`), forward**: `w ∈ U(u) ∩ N(v)` and `z ∈ N(u) ∩ U(v)` yield $C_4$. -/
theorem isInducedC4_of_mem_upperSet_inter (hP : IsStrictPartialOrder P) {u v w z : V}
    (hw : w ∈ upperSet P u ∩ incompNeighbors P v) (hz : z ∈ incompNeighbors P u ∩ upperSet P v) :
    IsInducedC4 (incomparabilityGraph P) u v w z :=
  isInducedC4_incomparabilityGraph_of_adj hP hw.1 hz.2 hz.1.symm hw.2
/-- **Claim 2-1 (`claim:2-1`), converse**: every $C_4$ has `uv` with `U(u) ∩ N(v)` and `N(u) ∩ U(v)`
nonempty. -/
theorem exists_mem_upperSet_inter_of_isInducedC4 {a b c d : V}
    (hc4 : IsInducedC4 (incomparabilityGraph P) a b c d) :
    ∃ u v : V, (incomparabilityGraph P).Adj u v ∧
      (upperSet P u ∩ incompNeighbors P v).Nonempty ∧
      (incompNeighbors P u ∩ upperSet P v).Nonempty := by
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.1).mp
      hc4.2.2.2.2.2.2.1 with h1 | h1 <;>
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.2.1).mp
      hc4.2.2.2.2.2.2.2 with h2 | h2
  exacts [⟨a, b, hc4.2.2.1, ⟨c, h1, hc4.2.2.2.1.symm⟩, ⟨d, hc4.2.2.2.2.2.1, h2⟩⟩,
    ⟨a, d, hc4.2.2.2.2.2.1.symm, ⟨c, h1, hc4.2.2.2.2.1⟩, ⟨b, hc4.2.2.1.symm, h2⟩⟩,
    ⟨c, b, hc4.2.2.2.1.symm, ⟨a, h1, hc4.2.2.1⟩, ⟨d, hc4.2.2.2.2.1.symm, h2⟩⟩,
    ⟨c, d, hc4.2.2.2.2.1, ⟨a, h1, hc4.2.2.2.2.2.1.symm⟩, ⟨b, hc4.2.2.2.1, h2⟩⟩]
/-- **Claim 2-2, forward**: `w ∈ L(u) ∩ N(v)` and `z ∈ N(u) ∩ L(v)` yield $C_4$. -/
theorem isInducedC4_of_mem_lowerSet_inter (hP : IsStrictPartialOrder P) {u v w z : V}
    (hw : w ∈ lowerSet P u ∩ incompNeighbors P v) (hz : z ∈ incompNeighbors P u ∩ lowerSet P v) :
    IsInducedC4 (incomparabilityGraph P) u v w z :=
  (isInducedC4_incomparabilityGraph_of_adj hP hw.1 hz.2 hw.2 hz.1.symm).rotate.rotate
/-- **Claim 2-2, converse**: every $C_4$ has `uv` with `L(u) ∩ N(v)` and `N(u) ∩ L(v)` nonempty. -/
theorem exists_mem_lowerSet_inter_of_isInducedC4 {a b c d : V}
    (hc4 : IsInducedC4 (incomparabilityGraph P) a b c d) :
    ∃ u v : V, (incomparabilityGraph P).Adj u v ∧
      (lowerSet P u ∩ incompNeighbors P v).Nonempty ∧
      (incompNeighbors P u ∩ lowerSet P v).Nonempty := by
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.1).mp
      hc4.2.2.2.2.2.2.1 with h1 | h1 <;>
  rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.2.1).mp
      hc4.2.2.2.2.2.2.2 with h2 | h2
  exacts [⟨c, d, hc4.2.2.2.2.1, ⟨a, h1, hc4.2.2.2.2.2.1.symm⟩, ⟨b, hc4.2.2.2.1, h2⟩⟩,
    ⟨c, b, hc4.2.2.2.1.symm, ⟨a, h1, hc4.2.2.1⟩, ⟨d, hc4.2.2.2.2.1.symm, h2⟩⟩,
    ⟨a, d, hc4.2.2.2.2.2.1.symm, ⟨c, h1, hc4.2.2.2.2.1⟩, ⟨b, hc4.2.2.1.symm, h2⟩⟩,
    ⟨a, b, hc4.2.2.1, ⟨c, h1, hc4.2.2.2.1.symm⟩, ⟨d, hc4.2.2.2.2.2.1, h2⟩⟩]
/-- **Claim 2-3, forward**: `w ∈ U(u) ∩ N(v)` and `z ∈ L(u) ∩ N(v)` yield claw `(v; z, u, w)`. -/
theorem isClawWithCenter_of_mem_upper_lower_inter (hP : IsStrictPartialOrder P) {u v w z : V}
    (hw : w ∈ upperSet P u ∩ incompNeighbors P v) (hz : z ∈ lowerSet P u ∩ incompNeighbors P v) :
    IsClawWithCenter (incomparabilityGraph P) v z u w :=
  isClawWithCenter_incomparabilityGraph_of_adj hP hz.1 hw.1 hz.2 hw.2
/-- **Claim 2-3, converse**: every claw has `uv` with `U(u) ∩ N(v)` and `L(u) ∩ N(v)` nonempty. -/
theorem exists_mem_upper_lower_inter_of_isClawWithCenter (hP : IsStrictPartialOrder P)
    {w x y z : V} (hclaw : IsClawWithCenter (incomparabilityGraph P) w x y z) :
    ∃ u v : V, (incomparabilityGraph P).Adj u v ∧
      (upperSet P u ∩ incompNeighbors P v).Nonempty ∧
      (lowerSet P u ∩ incompNeighbors P v).Nonempty := by
  rcases exists_three_chain_of_isClaw hP hclaw with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [⟨y, w, hclaw.2.2.2.2.1, ⟨z, h2, hclaw.2.2.2.2.2.1⟩, ⟨x, h1, hclaw.2.2.2.1⟩⟩,
    ⟨z, w, hclaw.2.2.2.2.2.1, ⟨y, h2, hclaw.2.2.2.2.1⟩, ⟨x, h1, hclaw.2.2.2.1⟩⟩,
    ⟨x, w, hclaw.2.2.2.1, ⟨z, h2, hclaw.2.2.2.2.2.1⟩, ⟨y, h1, hclaw.2.2.2.2.1⟩⟩,
    ⟨z, w, hclaw.2.2.2.2.2.1, ⟨x, h2, hclaw.2.2.2.1⟩, ⟨y, h1, hclaw.2.2.2.2.1⟩⟩,
    ⟨x, w, hclaw.2.2.2.1, ⟨y, h2, hclaw.2.2.2.2.1⟩, ⟨z, h1, hclaw.2.2.2.2.2.1⟩⟩,
    ⟨y, w, hclaw.2.2.2.2.1, ⟨x, h2, hclaw.2.2.2.1⟩, ⟨z, h1, hclaw.2.2.2.2.2.1⟩⟩]
/-- **Claim 2-4, forward**: `u ∥ v` and `w ∈ U(u) ∩ N(v)` yield induced $P_3$ `(u, v, w)`. -/
theorem isInducedP3_of_mem_upperSet_inter (hP : IsStrictPartialOrder P) {u v w : V}
    (huv : (incomparabilityGraph P).Adj u v) (hw : w ∈ upperSet P u ∩ incompNeighbors P v) :
    IsInducedP3 (incomparabilityGraph P) u v w :=
  ⟨hP.ne_of_adj hw.1, huv, hw.2.symm, fun huw ↦ ((incomparabilityGraph_adj P u w).mp huw).2.1 hw.1⟩
/-- **Claim 2-4, converse**: every induced $P_3$ has `uv` with `U(u) ∩ N(v)` nonempty. -/
theorem exists_mem_upperSet_inter_of_isInducedP3 {a b c : V}
    (hp3 : IsInducedP3 (incomparabilityGraph P) a b c) :
    ∃ u v : V, (incomparabilityGraph P).Adj u v ∧
      (upperSet P u ∩ incompNeighbors P v).Nonempty := by
  rcases (not_incomparabilityGraph_adj_iff_areComparable hp3.1).mp hp3.2.2.2 with hac | hca
  exacts [⟨a, b, hp3.2.1, ⟨c, hac, hp3.2.2.1.symm⟩⟩, ⟨c, b, hp3.2.2.1.symm, ⟨a, hca, hp3.2.1⟩⟩]

/-- Conditional edge block emitted by one `if`-branch of Algorithm 1. -/
def algo1Block [DecidableEq V] (A B : Finset V) (u v x y : V) : Finset (Sym2 V) :=
  if A.Nonempty ∧ B.Nonempty then
    insert s(u, v) (A.image (fun w ↦ s(x, w)) ∪ B.image (fun z ↦ s(y, z))) else ∅
private lemma mem_algo1Block [DecidableEq V] {A B : Finset V} {u v x y : V} {e : Sym2 V} :
    e ∈ algo1Block A B u v x y ↔ A.Nonempty ∧ B.Nonempty ∧
      (e = s(u, v) ∨ (∃ w ∈ A, e = s(x, w)) ∨ (∃ z ∈ B, e = s(y, z))) := by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;> simp [algo1Block, hA, hB, eq_comm]
private lemma algo1Block_swap [DecidableEq V] (A B : Finset V) (u v x y : V) :
    algo1Block A B u v x y = algo1Block B A v u y x := by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;>
    simp [algo1Block, hA, hB, Sym2.eq_swap, Finset.union_comm]

section ComputableFinsets
variable [Fintype V]

/-- Computable finite upper set `U(v)` of `v` in `P`. -/
def upperFinset (P : Digraph V) [DecidableRel P.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ P.Adj v u
@[simp] theorem mem_upperFinset {P : Digraph V} [DecidableRel P.Adj] {u v : V} :
    u ∈ upperFinset P v ↔ u ∈ upperSet P v := by simp [upperFinset]
/-- Computable finite lower set `L(v)` of `v` in `P`. -/
def lowerFinset (P : Digraph V) [DecidableRel P.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ P.Adj u v
@[simp] theorem mem_lowerFinset {P : Digraph V} [DecidableRel P.Adj] {u v : V} :
    u ∈ lowerFinset P v ↔ u ∈ lowerSet P v := by simp [lowerFinset]
/-- Computable finite incomparability neighborhood $N_{\overline{G}}(v)$ of `v`. -/
def incompFinset (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V] (v : V) : Finset V :=
  Finset.univ.filter fun u ↦ u ≠ v ∧ ¬ P.Adj u v ∧ ¬ P.Adj v u
@[simp] theorem mem_incompFinset {P : Digraph V} [DecidableRel P.Adj] [DecidableEq V] {u v : V} :
    u ∈ incompFinset P v ↔ u ∈ incompNeighbors P v := by
  simp [incompFinset, incomparabilityGraph_adj]
/-- Computable finset of undirected edges of `incomparabilityGraph P`. -/
def incompEdgeFinset (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V] : Finset (Sym2 V) :=
  ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ ¬ P.Adj p.1 p.2 ∧ ¬ P.Adj p.2 p.1) |>.image fun p ↦ s(p.1, p.2)
@[simp] theorem mem_incompEdgeFinset {P : Digraph V} [DecidableRel P.Adj] [DecidableEq V]
    {e : Sym2 V} : e ∈ incompEdgeFinset P ↔ e ∈ (incomparabilityGraph P).edgeSet := by
  induction e using Sym2.ind with | _ u v =>
  simp only [incompEdgeFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet, incomparabilityGraph_adj, Sym2.eq_iff]
  exact ⟨by rintro ⟨⟨_, _⟩, ⟨hne, h1, h2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; exacts [⟨hne, h1, h2⟩,
    ⟨hne.symm, h2, h1⟩], fun h ↦ ⟨(u, v), h, .inl ⟨rfl, rfl⟩⟩⟩

/-- Edges contributed by one unordered edge `s(u, v)` of `incomparabilityGraph P` in Algorithm 1. -/
def algo1EdgeContrib (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V] (u v : V) :
    Finset (Sym2 V) :=
  let unv := upperFinset P u ∩ incompFinset P v; let nuv := incompFinset P u ∩ upperFinset P v
  let lnv := lowerFinset P u ∩ incompFinset P v; let nlv := incompFinset P u ∩ lowerFinset P v
  algo1Block unv nuv u v v u ∪ algo1Block lnv nlv u v v u ∪
  algo1Block unv lnv u v v v ∪ algo1Block nuv nlv u v u u
/-- `algo1EdgeContrib P u v` is symmetric in `u` and `v`. -/
theorem algo1EdgeContrib_comm (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V] (u v : V) :
    algo1EdgeContrib P u v = algo1EdgeContrib P v u := by
  have hsw : ∀ A B : Finset V, ∀ x, algo1Block A B u v x x = algo1Block A B v u x x :=
    fun A B x ↦ by by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty <;>
      simp [algo1Block, hA, hB, Sym2.eq_swap]
  dsimp only [algo1EdgeContrib]
  rw [Finset.inter_comm (upperFinset P u), Finset.inter_comm (incompFinset P u),
    Finset.inter_comm (lowerFinset P u), Finset.inter_comm (incompFinset P u),
    algo1Block_swap (incompFinset P v ∩ upperFinset P u),
    algo1Block_swap (incompFinset P v ∩ lowerFinset P u),
    Finset.union_assoc _ (algo1Block (incompFinset P v ∩ upperFinset P u) _ _ _ _ _),
    Finset.union_comm (algo1Block (incompFinset P v ∩ upperFinset P u) _ _ _ _ _),
    ← Finset.union_assoc, hsw _ _ u, hsw _ _ v]

/-- **Algorithm 1 (`algo:E_o`)**: computable finset collecting edges in some $C_4$ or $K_{1,3}$. -/
def computeEo (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V] : Finset (Sym2 V) :=
  (incompEdgeFinset P).biUnion <|
    Sym2.lift ⟨algo1EdgeContrib P, fun u v ↦ algo1EdgeContrib_comm P u v⟩

/-- Correctness of Algorithm 1: `(computeEo P : Set (Sym2 V)) = edgeSetEo P`. -/
theorem coe_computeEo (P : Digraph V) [DecidableRel P.Adj] [DecidableEq V]
    (hP : IsStrictPartialOrder P) : (computeEo P : Set (Sym2 V)) = edgeSetEo P := by
  ext e; rw [SetLike.mem_coe]; constructor
  · intro he; simp only [computeEo, Finset.mem_biUnion, mem_incompEdgeFinset] at he
    rcases he with ⟨e', _, he⟩; induction e' using Sym2.ind with | _ u v =>
    rw [Sym2.lift_mk] at he; simp only [algo1EdgeContrib, Finset.mem_union] at he
    have mem_blk : ∀ {A B : Finset V} {x y : V}, (∀ w ∈ A, ∀ z ∈ B,
        s(u, v) ∈ edgeSetEo P ∧ s(x, w) ∈ edgeSetEo P ∧ s(y, z) ∈ edgeSetEo P) →
        e ∈ algo1Block A B u v x y → e ∈ edgeSetEo P := fun hm h ↦ by
      rcases mem_algo1Block.mp h with ⟨⟨w₀, hw₀⟩, ⟨z₀, hz₀⟩, rfl | ⟨w, hw, rfl⟩ | ⟨z, hz, rfl⟩⟩
      exacts [(hm w₀ hw₀ z₀ hz₀).1, (hm w hw z₀ hz₀).2.1, (hm w₀ hw₀ z hz).2.2]
    rcases he with ((h | h) | h) | h <;> refine mem_blk (fun w hw z hz ↦ ?_) h <;>
      simp only [Finset.mem_inter, mem_upperFinset, mem_lowerFinset, mem_incompFinset] at hw hz
    · have hc := mem_edgeSetEo_of_isInducedC4
        (isInducedC4_incomparabilityGraph_of_adj hP hw.1 hz.2 hz.1.symm hw.2)
      exact ⟨hc.1, hc.2.1, Sym2.eq_swap ▸ hc.2.2.2⟩
    · have hc := mem_edgeSetEo_of_isInducedC4
        (isInducedC4_incomparabilityGraph_of_adj hP hw.1 hz.2 hw.2 hz.1.symm).rotate.rotate
      exact ⟨hc.1, hc.2.1, Sym2.eq_swap ▸ hc.2.2.2⟩
    · have hc := mem_edgeSetEo_of_isClawWithCenter
        (isClawWithCenter_incomparabilityGraph_of_adj hP hz.1 hw.1 hz.2 hw.2)
      exact ⟨hc.2.1, Sym2.eq_swap ▸ hc.2.2, Sym2.eq_swap ▸ hc.1⟩
    · have hc := mem_edgeSetEo_of_isClawWithCenter
        (isClawWithCenter_incomparabilityGraph_of_adj hP hz.2 hw.2 hz.1 hw.1)
      exact ⟨Sym2.eq_swap ▸ hc.2.1, Sym2.eq_swap ▸ hc.2.2, Sym2.eq_swap ▸ hc.1⟩
  · have putB : ∀ {A B : Finset V} {u v x y w z}, (incomparabilityGraph P).Adj u v →
        (∀ {e₀}, e₀ ∈ algo1Block A B u v x y → e₀ ∈ algo1EdgeContrib P u v) → w ∈ A → z ∈ B →
        s(u, v) ∈ computeEo P ∧ s(x, w) ∈ computeEo P ∧ s(y, z) ∈ computeEo P :=
      fun {A B u v x y w z} huv hsub hw hz ↦
        have mk : ∀ {e₀}, (e₀ = s(u, v) ∨ e₀ = s(x, w) ∨ e₀ = s(y, z)) → e₀ ∈ computeEo P :=
          fun he ↦ Finset.mem_biUnion.mpr ⟨s(u, v), mem_incompEdgeFinset.mpr huv, by
            rw [Sym2.lift_mk]; exact hsub (mem_algo1Block.mpr ⟨⟨w, hw⟩, ⟨z, hz⟩,
              he.imp id (Or.imp (fun h ↦ ⟨w, hw, h⟩) (fun h ↦ ⟨z, hz, h⟩))⟩)⟩
        ⟨mk (.inl rfl), mk (.inr (.inl rfl)), mk (.inr (.inr rfl))⟩
    have hU : ∀ {u v w z}, (incomparabilityGraph P).Adj u v → P.Adj u w →
        (incomparabilityGraph P).Adj w v → (incomparabilityGraph P).Adj z u → P.Adj v z →
        s(u, v) ∈ computeEo P ∧ s(v, w) ∈ computeEo P ∧ s(u, z) ∈ computeEo P :=
      fun huv huw hwv hzu hvz ↦ putB huv
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        (Finset.mem_inter.mpr ⟨mem_upperFinset.mpr huw, mem_incompFinset.mpr hwv⟩)
        (Finset.mem_inter.mpr ⟨mem_incompFinset.mpr hzu, mem_upperFinset.mpr hvz⟩)
    have hC : ∀ {u v w z}, (incomparabilityGraph P).Adj u v → P.Adj u w →
        (incomparabilityGraph P).Adj w v → P.Adj z u → (incomparabilityGraph P).Adj z v →
        s(u, v) ∈ computeEo P ∧ s(v, w) ∈ computeEo P ∧ s(v, z) ∈ computeEo P :=
      fun huv huw hwv hzu hzv ↦ putB huv
        (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_right _ h))
        (Finset.mem_inter.mpr ⟨mem_upperFinset.mpr huw, mem_incompFinset.mpr hwv⟩)
        (Finset.mem_inter.mpr ⟨mem_lowerFinset.mpr hzu, mem_incompFinset.mpr hzv⟩)
    rintro (⟨a, b, c, d, hc4, rfl⟩ | ⟨w, x, y, z, hclaw, rfl⟩)
    · rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.1).mp hc4.2.2.2.2.2.2.1 with
        hac | hca <;>
      rcases (not_incomparabilityGraph_adj_iff_areComparable hc4.2.1).mp hc4.2.2.2.2.2.2.2 with
        hbd | hdb
      exacts [(hU hc4.2.2.1 hac hc4.2.2.2.1.symm hc4.2.2.2.2.2.1 hbd).1,
        (hU hc4.2.2.2.2.2.1.symm hac hc4.2.2.2.2.1 hc4.2.2.1.symm hdb).2.2,
        Sym2.eq_swap ▸ (hU hc4.2.2.2.1.symm hca hc4.2.2.1 hc4.2.2.2.2.1.symm hbd).2.1,
        (putB hc4.2.2.1
          (fun h ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
          (Finset.mem_inter.mpr ⟨mem_lowerFinset.mpr hca, mem_incompFinset.mpr hc4.2.2.2.1.symm⟩)
          (Finset.mem_inter.mpr
            ⟨mem_incompFinset.mpr hc4.2.2.2.2.2.1, mem_lowerFinset.mpr hdb⟩)).1]
    · rcases exists_three_chain_of_isClaw hP hclaw with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Sym2.eq_swap ▸ (hC hclaw.2.2.2.2.1 h2 hclaw.2.2.2.2.2.1 h1 hclaw.2.2.2.1).2.2,
        Sym2.eq_swap ▸ (hC hclaw.2.2.2.2.2.1 h2 hclaw.2.2.2.2.1 h1 hclaw.2.2.2.1).2.2,
        (hC hclaw.2.2.2.1 h2 hclaw.2.2.2.2.2.1 h1 hclaw.2.2.2.2.1).1,
        Sym2.eq_swap ▸ (hC hclaw.2.2.2.2.2.1 h2 hclaw.2.2.2.1 h1 hclaw.2.2.2.2.1).2.1,
        (hC hclaw.2.2.2.1 h2 hclaw.2.2.2.2.1 h1 hclaw.2.2.2.2.2.1).1,
        Sym2.eq_swap ▸ (hC hclaw.2.2.2.2.1 h2 hclaw.2.2.2.1 h1 hclaw.2.2.2.2.2.1).2.1]

private lemma mem_eo_of_compute {P : Digraph V} [DecidableRel P.Adj] [DecidableEq V]
    (hP : IsStrictPartialOrder P) {e : Sym2 V} (h : e ∈ computeEo P) : e ∈ edgeSetEo P :=
  (coe_computeEo P hP) ▸ Finset.mem_coe.mpr h
private lemma mem_compute_of_eo {P : Digraph V} [DecidableRel P.Adj] [DecidableEq V]
    (hP : IsStrictPartialOrder P) {e : Sym2 V} (h : e ∈ edgeSetEo P) : e ∈ computeEo P :=
  Finset.mem_coe.mp ((coe_computeEo P hP).symm ▸ h)

end ComputableFinsets
end NeighborhoodsAndAlgo1

/-! ### 4. Constructive Verified 2-SAT Solver -/

section TwoSatSolver

/-- Literal on `n` Boolean variables: `(v, true)` is $x_v$, `(v, false)` is $\neg x_v$. -/
abbrev TwoSatLit (n : ℕ) := Fin n × Bool
/-- 2-literal clause `(l₁, l₂)` denoting `l₁ ∨ l₂`. -/
abbrev TwoSatClause (n : ℕ) := TwoSatLit n × TwoSatLit n
/-- Logical negation of a `TwoSatLit n`. -/
def TwoSatLit.neg {n : ℕ} (l : TwoSatLit n) : TwoSatLit n := (l.1, !l.2)
@[simp] theorem TwoSatLit.neg_neg {n : ℕ} (l : TwoSatLit n) : l.neg.neg = l := by
  cases l; simp [TwoSatLit.neg]
/-- Evaluation of `l` under Boolean assignment `τ : Fin n → Bool`. -/
def TwoSatLit.eval {n : ℕ} (τ : Fin n → Bool) (l : TwoSatLit n) : Prop := τ l.1 = l.2
theorem TwoSatLit.eval_neg {n : ℕ} {τ : Fin n → Bool} {l : TwoSatLit n} :
    l.neg.eval τ ↔ ¬ l.eval τ := by
  cases l.2 <;> cases h : τ l.1 <;> simp [TwoSatLit.neg, TwoSatLit.eval, h]

/-- 2-CNF formula on `n` Boolean variables stored as 2-literal clauses. -/
structure TwoSatFormula (n : ℕ) where
  /-- List of 2-literal clauses `(l₁, l₂)` denoting `l₁ ∨ l₂`. -/
  clauses : List (TwoSatClause n)
/-- `τ` satisfies every clause of `φ`. -/
def TwoSatFormula.Satisfies {n : ℕ} (φ : TwoSatFormula n) (τ : Fin n → Bool) : Prop :=
  ∀ c ∈ φ.clauses, c.1.eval τ ∨ c.2.eval τ
/-- Existence of a satisfying Boolean assignment for `φ`. -/
def TwoSatFormula.Satisfiable {n : ℕ} (φ : TwoSatFormula n) : Prop :=
  ∃ τ : Fin n → Bool, φ.Satisfies τ

/-- Single-step implication propagation on a set of literals for `φ`. -/
def impStep {n : ℕ} (φ : TwoSatFormula n) (S : Finset (TwoSatLit n)) : Finset (TwoSatLit n) :=
  S ∪ (φ.clauses.flatMap fun c ↦
    (if c.1.neg ∈ S then [c.2] else []) ++ (if c.2.neg ∈ S then [c.1] else [])).toFinset
private lemma mem_impStep_iff {n : ℕ} {φ : TwoSatFormula n} {S : Finset (TwoSatLit n)}
    {x : TwoSatLit n} : x ∈ impStep φ S ↔
      x ∈ S ∨ ∃ c ∈ φ.clauses, (c.1.neg ∈ S ∧ x = c.2) ∨ (c.2.neg ∈ S ∧ x = c.1) := by
  simp only [impStep, Finset.mem_union, List.mem_toFinset, List.mem_flatMap, List.mem_append]
  refine or_congr_right (exists_congr fun c ↦ and_congr_right fun _ ↦ ?_)
  by_cases h1 : c.1.neg ∈ S <;> by_cases h2 : c.2.neg ∈ S <;> simp [h1, h2]

/-- Implication-graph closure of `S` under `φ` (`2 * n` propagation steps). -/
def reachSet {n : ℕ} (φ : TwoSatFormula n) (S : Finset (TwoSatLit n)) : Finset (TwoSatLit n) :=
  (impStep φ)^[2 * n] S
private lemma subset_reachSet {n : ℕ} (φ : TwoSatFormula n) (S : Finset (TwoSatLit n)) :
    S ⊆ reachSet φ S := by
  suffices ∀ k, S ⊆ (impStep φ)^[k] S from this (2 * n)
  intro k; induction k with | zero => exact Subset.rfl | succ k ih =>
    rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left
private lemma impStep_reachSet {n : ℕ} (φ : TwoSatFormula n) (S : Finset (TwoSatLit n)) :
    impStep φ (reachSet φ S) = reachSet φ S := by
  by_cases hex : ∃ k < 2 * n, impStep φ ((impStep φ)^[k] S) = (impStep φ)^[k] S
  · obtain ⟨k, hk, hfix⟩ := hex
    have hc : ∀ m, (impStep φ)^[m + k] S = (impStep φ)^[k] S := fun m ↦ by
      induction m with | zero => simp | succ m ih =>
        rw [Nat.add_right_comm, Function.iterate_succ_apply', ih, hfix]
    rw [reachSet, ← Nat.sub_add_cancel hk.le, hc, hfix]
  · push Not at hex
    have hcard : ∀ k ≤ 2 * n, k ≤ ((impStep φ)^[k] S).card := fun k hk ↦ by
      induction k with | zero => exact Nat.zero_le _ | succ k ih =>
        have hsub : (impStep φ)^[k] S ⊆ (impStep φ)^[k + 1] S := by
          rw [Function.iterate_succ_apply']; exact Finset.subset_union_left
        exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt <| Finset.card_lt_card <|
          hsub.ssubset_of_ne fun e ↦
            hex k hk (by rw [Function.iterate_succ_apply'] at e; exact e.symm))
    have hu : reachSet φ S = Finset.univ := Finset.eq_univ_of_card _ <| le_antisymm
      (Finset.card_le_univ _) <| (by dsimp [TwoSatLit]; simp [Fintype.card_prod, mul_comm] :
        Fintype.card (TwoSatLit n) = 2 * n) ▸ hcard (2 * n) le_rfl
    rw [hu]; exact Finset.Subset.antisymm (Finset.subset_univ _) Finset.subset_union_left

private def TwoSatClosed {n : ℕ} (φ : TwoSatFormula n) (A : Finset (TwoSatLit n)) : Prop :=
  ∀ c ∈ φ.clauses, (c.1.neg ∈ A → c.2 ∈ A) ∧ (c.2.neg ∈ A → c.1 ∈ A)
private lemma twoSatClosed_reachSet {n : ℕ} (φ : TwoSatFormula n) (S : Finset (TwoSatLit n)) :
    TwoSatClosed φ (reachSet φ S) := fun c hc ↦ ⟨
  fun hm ↦ (impStep_reachSet φ S) ▸ (mem_impStep_iff.mpr (.inr ⟨c, hc, .inl ⟨hm, rfl⟩⟩)),
  fun hm ↦ (impStep_reachSet φ S) ▸ (mem_impStep_iff.mpr (.inr ⟨c, hc, .inr ⟨hm, rfl⟩⟩))⟩
private lemma TwoSatClosed.reachSet_subset {n : ℕ} {φ : TwoSatFormula n}
    {S T : Finset (TwoSatLit n)} (hT : TwoSatClosed φ T) (hST : S ⊆ T) : reachSet φ S ⊆ T := by
  suffices ∀ k, (impStep φ)^[k] S ⊆ T from this (2 * n)
  intro k; induction k with | zero => exact hST | succ k ih =>
    rw [Function.iterate_succ_apply']; intro x hx
    rcases mem_impStep_iff.mp hx with hx | ⟨c, hc, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
    exacts [ih hx, (hT c hc).1 (ih h1), (hT c hc).2 (ih h2)]
private lemma TwoSatClosed.union {n : ℕ} {φ : TwoSatFormula n} {A B : Finset (TwoSatLit n)}
    (hA : TwoSatClosed φ A) (hB : TwoSatClosed φ B) : TwoSatClosed φ (A ∪ B) := fun c hc ↦
  ⟨fun hm ↦ Finset.mem_union.mpr ((Finset.mem_union.mp hm).imp (hA c hc).1 (hB c hc).1),
   fun hm ↦ Finset.mem_union.mpr ((Finset.mem_union.mp hm).imp (hA c hc).2 (hB c hc).2)⟩

private lemma mem_reachSet_contrapositive {n : ℕ} {φ : TwoSatFormula n} {a b : TwoSatLit n}
    (hb : b ∈ reachSet φ {a}) : a.neg ∈ reachSet φ {b.neg} := by
  let U : Finset (TwoSatLit n) := Finset.univ.filter fun x ↦ a.neg ∈ reachSet φ {x.neg}
  have hUcl : TwoSatClosed φ U := fun c hc ↦ by
    constructor <;> intro hm <;> simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    · exact (twoSatClosed_reachSet φ _).reachSet_subset (Finset.singleton_subset_iff.mpr <|
        (twoSatClosed_reachSet φ {c.2.neg} c hc).2 (subset_reachSet φ _ (by simp)))
        (by rwa [TwoSatLit.neg_neg] at hm)
    · exact (twoSatClosed_reachSet φ _).reachSet_subset (Finset.singleton_subset_iff.mpr <|
        (twoSatClosed_reachSet φ {c.1.neg} c hc).1 (subset_reachSet φ _ (by simp)))
        (by rwa [TwoSatLit.neg_neg] at hm)
  exact (Finset.mem_filter.mp <| hUcl.reachSet_subset (Finset.singleton_subset_iff.mpr <|
    by simpa [U] using subset_reachSet φ _ (Finset.mem_singleton_self _)) hb).2

private lemma eval_of_mem_reachSet {n : ℕ} {φ : TwoSatFormula n} {τ : Fin n → Bool}
    (hτ : φ.Satisfies τ) {l₀ l : TwoSatLit n} (hl₀ : l₀.eval τ) (hl : l ∈ reachSet φ {l₀}) :
    l.eval τ := by
  suffices ∀ k x, x ∈ (impStep φ)^[k] {l₀} → x.eval τ from this (2 * n) l hl
  intro k; induction k with
  | zero => intro x hx; rw [Function.iterate_zero_apply, Finset.mem_singleton] at hx; rwa [hx]
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply'] at hx
    rcases mem_impStep_iff.mp hx with hx | ⟨c, hc, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
    exacts [ih x hx, (hτ c hc).resolve_left (TwoSatLit.eval_neg.mp (ih _ h1)),
      (hτ c hc).resolve_right (TwoSatLit.eval_neg.mp (ih _ h2))]

/-- Single greedy propagation step adding `(v, true)` or `(v, false)` closure when `v` is open. -/
def stepAssign {n : ℕ} (φ : TwoSatFormula n) (A : Finset (TwoSatLit n)) (v : Fin n) :
    Finset (TwoSatLit n) :=
  if (v, true) ∈ A ∨ (v, false) ∈ A then A
  else if (v, false) ∈ reachSet φ {(v, true)} then A ∪ reachSet φ {(v, false)}
  else A ∪ reachSet φ {(v, true)}
/-- Constructive greedy literal closure building a satisfying assignment for consistent `φ`. -/
def buildAssignSet {n : ℕ} (φ : TwoSatFormula n) : Finset (TwoSatLit n) :=
  (List.finRange n).foldl (stepAssign φ) ∅
/-- Computable 2-SAT solver returning a satisfying assignment iff `φ` is satisfiable. -/
def solveTwoSat {n : ℕ} (φ : TwoSatFormula n) : Option (Fin n → Bool) :=
  if (List.finRange n).any (fun v ↦ decide ((v, false) ∈ reachSet φ {(v, true)}) &&
      decide ((v, true) ∈ reachSet φ {(v, false)})) then none
  else let A := buildAssignSet φ; some fun v ↦ decide ((v, true) ∈ A)

private abbrev TwoSatOk {n : ℕ} (φ : TwoSatFormula n) (A : Finset (TwoSatLit n)) : Prop :=
  TwoSatClosed φ A ∧ ∀ l ∈ A, l.neg ∉ A
private lemma stepAssign_inv {n : ℕ} {φ : TwoSatFormula n}
    (hno : ∀ v : Fin n, ¬ ((v, false) ∈ reachSet φ {(v, true)} ∧
      (v, true) ∈ reachSet φ {(v, false)}))
    {A : Finset (TwoSatLit n)} (v : Fin n) (hok : TwoSatOk φ A) :
    TwoSatOk φ (stepAssign φ A v) ∧ A ⊆ stepAssign φ A v ∧
      ((v, true) ∈ stepAssign φ A v ∨ (v, false) ∈ stepAssign φ A v) := by
  have hstep : ∀ b : Bool, (v, !b) ∉ A → (v, !b) ∉ reachSet φ {(v, b)} →
      TwoSatOk φ (A ∪ reachSet φ {(v, b)}) ∧ A ⊆ A ∪ reachSet φ {(v, b)} ∧
        ((v, true) ∈ A ∪ reachSet φ {(v, b)} ∨ (v, false) ∈ A ∪ reachSet φ {(v, b)}) := by
    intro b hnbA hnbR
    refine ⟨⟨hok.1.union (twoSatClosed_reachSet φ _), fun l hl hnl ↦ ?_⟩,
      Finset.subset_union_left, ?_⟩
    · rcases Finset.mem_union.mp hl with hl | hl <;> rcases Finset.mem_union.mp hnl with hnl | hnl
      exacts [hok.2 l hl hnl, hnbA (hok.1.reachSet_subset (Finset.singleton_subset_iff.mpr hl)
          (by simpa [TwoSatLit.neg] using mem_reachSet_contrapositive hnl)),
        hnbA (hok.1.reachSet_subset (Finset.singleton_subset_iff.mpr hnl)
          (mem_reachSet_contrapositive hl)),
        hnbR ((twoSatClosed_reachSet φ _).reachSet_subset (Finset.singleton_subset_iff.mpr hnl)
          (mem_reachSet_contrapositive hl))]
    · have hbR := subset_reachSet φ {(v, b)} (Finset.mem_singleton_self _)
      cases b; exacts [.inr (Finset.mem_union_right _ hbR), .inl (Finset.mem_union_right _ hbR)]
  by_cases hcov : (v, true) ∈ A ∨ (v, false) ∈ A
  · rw [stepAssign, ite_eq_left_of_eq_true _ _ (eq_true hcov)]; exact ⟨hok, Subset.rfl, hcov⟩
  · by_cases hbad : (v, false) ∈ reachSet φ {(v, true)} <;>
      simp only [stepAssign, hcov, hbad, ↓reduceIte]
    exacts [hstep false (fun h ↦ hcov (.inl h)) (fun h ↦ hno v ⟨hbad, h⟩),
      hstep true (fun h ↦ hcov (.inr h)) hbad]
private lemma foldl_stepAssign_inv {n : ℕ} {φ : TwoSatFormula n}
    (hno : ∀ v : Fin n, ¬ ((v, false) ∈ reachSet φ {(v, true)} ∧
      (v, true) ∈ reachSet φ {(v, false)}))
    (L : List (Fin n)) (A : Finset (TwoSatLit n)) (hok : TwoSatOk φ A) :
    let A' := L.foldl (stepAssign φ) A
    TwoSatOk φ A' ∧ A ⊆ A' ∧ ∀ v ∈ L, (v, true) ∈ A' ∨ (v, false) ∈ A' := by
  induction L generalizing A with
  | nil => exact ⟨hok, Subset.rfl, fun _ h ↦ by simp at h⟩
  | cons v vs ih =>
    obtain ⟨hok1, hsub1, hcov1⟩ := stepAssign_inv hno v hok
    obtain ⟨hok2, hsub2, hcov2⟩ := ih (stepAssign φ A v) hok1
    refine ⟨hok2, hsub1.trans hsub2, fun w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hcov1.imp (fun h ↦ hsub2 h) (fun h ↦ hsub2 h), hcov2 w hw]

/-- Soundness of `solveTwoSat`: any returned assignment `τ` satisfies `φ`. -/
theorem solveTwoSat_eq_some_satisfies {n : ℕ} {φ : TwoSatFormula n} {τ : Fin n → Bool}
    (hτ : solveTwoSat φ = some τ) : φ.Satisfies τ := by
  dsimp only [solveTwoSat] at hτ
  by_cases hbad : (List.finRange n).any (fun v ↦ decide ((v, false) ∈ reachSet φ {(v, true)}) &&
      decide ((v, true) ∈ reachSet φ {(v, false)})) = true
  · simp [hbad] at hτ
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hτ
    have hno : ∀ v : Fin n, ¬ ((v, false) ∈ reachSet φ {(v, true)} ∧
        (v, true) ∈ reachSet φ {(v, false)}) := fun v ⟨h1, h2⟩ ↦ hbad <|
      List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [h1, h2]⟩
    obtain ⟨⟨hcl, hcon⟩, -, hcov⟩ := foldl_stepAssign_inv hno (List.finRange n) ∅
      ⟨fun _ _ ↦ by simp, fun _ h ↦ by simp at h⟩
    have hτv : ∀ v, τ v = decide ((v, true) ∈ buildAssignSet φ) := fun v ↦ by
      simpa [buildAssignSet] using (congrFun hτ v).symm
    have heval : ∀ l : TwoSatLit n, l.eval τ ↔ l ∈ buildAssignSet φ := fun ⟨v, b⟩ ↦ by
      cases b <;> simp only [TwoSatLit.eval, hτv, decide_eq_false_iff_not, decide_eq_true_eq]
      exact ⟨fun h ↦ (hcov v (List.mem_finRange v)).resolve_left h, fun h ht ↦ hcon (v, true) ht h⟩
    intro c hc; by_contra hnot; push Not at hnot
    have hc1n : c.1.neg ∈ buildAssignSet φ := by
      rcases c with ⟨⟨v, b⟩, _⟩; cases b
      · exact (hcov v (List.mem_finRange v)).resolve_right fun h ↦ hnot.1 ((heval _).mpr h)
      · exact (hcov v (List.mem_finRange v)).resolve_left fun h ↦ hnot.1 ((heval _).mpr h)
    exact hnot.2 ((heval c.2).mpr ((hcl c hc).1 hc1n))

/-- Soundness and completeness of `solveTwoSat`: `solveTwoSat φ` succeeds iff `φ` is satisfiable.
-/
theorem solveTwoSat_isSome_iff {n : ℕ} (φ : TwoSatFormula n) :
    (solveTwoSat φ).isSome ↔ φ.Satisfiable := by
  constructor
  · intro h; obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
    exact ⟨τ, solveTwoSat_eq_some_satisfies hτ⟩
  · rintro ⟨τ, hτ⟩; dsimp only [solveTwoSat]
    by_cases hbad : (List.finRange n).any (fun v ↦ decide ((v, false) ∈ reachSet φ {(v, true)}) &&
        decide ((v, true) ∈ reachSet φ {(v, false)})) = true
    · exfalso; obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hbad
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; cases hval : τ v
      · have h := eval_of_mem_reachSet hτ (l₀ := (v, false)) hval hv.2
        simp [TwoSatLit.eval, hval] at h
      · have h := eval_of_mem_reachSet hτ (l₀ := (v, true)) hval hv.1
        simp [TwoSatLit.eval, hval] at h
    · simp [hbad]

end TwoSatSolver

/-! ### 5. Algorithm 2 (`algo:lemma2`) and Repaired Lemma 10 (`lemma:recognition:2`) -/

section Algorithm2AndLemma10
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Index of vertex `v` in `Fin (Fintype.card V)` via the linear order on `V`. -/
def vIdx (v : V) : Fin (Fintype.card V) :=
  (Finset.univ.orderIsoOfFin Finset.card_univ).symm ⟨v, Finset.mem_univ v⟩
/-- Literal $x_{(u, v)}$ encoding edge orientation $(u, v) \in F$ for distinct `u, v : V`. -/
def arcLit (u v : V) : TwoSatLit (Fintype.card V * Fintype.card V) :=
  if u ≤ v then (finProdFinEquiv (vIdx u, vIdx v), true)
  else (finProdFinEquiv (vIdx v, vIdx u), false)
private lemma arcLit_neg_of_ne {u v : V} (hne : u ≠ v) : (arcLit u v).neg = arcLit v u := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [arcLit, TwoSatLit.neg, h.le, not_le.mpr h]
/-- Pair of implication clauses `(a, b) ∨ (c, d)` and `(d, c) ∨ (b, a)`. -/
def pairClauses (a b c d : V) : List (TwoSatClause (Fintype.card V * Fintype.card V)) :=
  [(arcLit a b, arcLit c d), (arcLit d c, arcLit b a)]

/-- Definitional unfolding of `pairClauses`. -/
lemma pairClauses_def (a b c d : V) :
    pairClauses a b c d = [(arcLit a b, arcLit c d), (arcLit d c, arcLit b a)] := rfl

/-- Conditional pair-clause block emitted by one `if`-branch of Algorithm 2. -/
def algo2PairBlock (A B : Finset V) (u v x y : V) :
    List (TwoSatClause (Fintype.card V * Fintype.card V)) :=
  if A.Nonempty ∧ B.Nonempty then
    (A.sort (· ≤ ·)).flatMap (fun w ↦ pairClauses u v v w) ++
    (B.sort (· ≤ ·)).flatMap (fun z ↦ pairClauses x y y z) else []

/-- Definitional unfolding of `algo2PairBlock`. -/
lemma algo2PairBlock_def (A B : Finset V) (u v x y : V) :
    algo2PairBlock A B u v x y =
      if A.Nonempty ∧ B.Nonempty then
        (A.sort (· ≤ ·)).flatMap (fun w ↦ pairClauses u v v w) ++
        (B.sort (· ≤ ·)).flatMap (fun z ↦ pairClauses x y y z) else [] := rfl

private lemma mem_algo2PairBlock {A B : Finset V} {u v x y : V}
    {c : TwoSatClause (Fintype.card V * Fintype.card V)} : c ∈ algo2PairBlock A B u v x y ↔
      ((∃ a ∈ A, c ∈ pairClauses u v v a) ∧ B.Nonempty) ∨
      ((∃ b ∈ B, c ∈ pairClauses x y y b) ∧ A.Nonempty) := by
  rw [algo2PairBlock]; split_ifs with h
  · simp [h.1, h.2]
  · simp only [List.not_mem_nil, false_iff, not_or, not_and]
    exact ⟨fun ⟨a, ha, _⟩ hb ↦ h ⟨⟨a, ha⟩, hb⟩, fun ⟨b, hb, _⟩ ha ↦ h ⟨ha, ⟨b, hb⟩⟩⟩
private lemma mem_algo2PairBlock_comm {A B : Finset V} {u v x y : V}
    {c : TwoSatClause (Fintype.card V * Fintype.card V)} :
    c ∈ algo2PairBlock A B u v x y ↔ c ∈ algo2PairBlock B A x y u v := by
  simp only [mem_algo2PairBlock, or_comm]

/-- 2-CNF clauses emitted for one edge `s(u, v) ∈ computeEo P` in Algorithm 2. -/
def algo2EdgeClauses (P : Digraph V) [DecidableRel P.Adj] (u v : V) :
    List (TwoSatClause (Fintype.card V * Fintype.card V)) :=
  let unv := upperFinset P u ∩ incompFinset P v; let nuv := incompFinset P u ∩ upperFinset P v
  let lnv := lowerFinset P u ∩ incompFinset P v; let nlv := incompFinset P u ∩ lowerFinset P v
  let eo := computeEo P
  algo2PairBlock unv nuv u v v u ++ algo2PairBlock lnv nlv u v v u ++
  algo2PairBlock unv lnv u v u v ++ algo2PairBlock nuv nlv v u v u ++
  ((unv.filter fun w ↦ s(v, w) ∈ eo).sort (· ≤ ·)).map (fun w ↦ (arcLit w v, arcLit v u)) ++
  ((nuv.filter fun z ↦ s(u, z) ∈ eo).sort (· ≤ ·)).map (fun z ↦ (arcLit z u, arcLit u v))

/-- Definitional unfolding of `algo2EdgeClauses`. -/
lemma algo2EdgeClauses_def (P : Digraph V) [DecidableRel P.Adj] (u v : V) :
    algo2EdgeClauses P u v =
      let unv := upperFinset P u ∩ incompFinset P v
      let nuv := incompFinset P u ∩ upperFinset P v
      let lnv := lowerFinset P u ∩ incompFinset P v
      let nlv := incompFinset P u ∩ lowerFinset P v
      let eo := computeEo P
      algo2PairBlock unv nuv u v v u ++ algo2PairBlock lnv nlv u v v u ++
      algo2PairBlock unv lnv u v u v ++ algo2PairBlock nuv nlv v u v u ++
      ((unv.filter fun w ↦ s(v, w) ∈ eo).sort (· ≤ ·)).map
        (fun w ↦ (arcLit w v, arcLit v u)) ++
      ((nuv.filter fun z ↦ s(u, z) ∈ eo).sort (· ≤ ·)).map
        (fun z ↦ (arcLit z u, arcLit u v)) := rfl

/-- 2-CNF formula $\varphi$ constructed by Algorithm 2 (`algo:lemma2`). -/
def buildTwoSatFormula (P : Digraph V) [DecidableRel P.Adj] :
    TwoSatFormula (Fintype.card V * Fintype.card V) :=
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  ⟨vs.flatMap fun u ↦ vs.flatMap fun v ↦
    if u < v ∧ s(u, v) ∈ computeEo P then algo2EdgeClauses P u v else []⟩
private lemma mem_buildTwoSatFormula (P : Digraph V) [DecidableRel P.Adj]
    {c : TwoSatClause (Fintype.card V * Fintype.card V)} : c ∈ (buildTwoSatFormula P).clauses ↔
      ∃ u v : V, u < v ∧ s(u, v) ∈ computeEo P ∧ c ∈ algo2EdgeClauses P u v := by
  simp only [buildTwoSatFormula, List.mem_flatMap, Finset.mem_sort, Finset.mem_univ, true_and]
  refine exists_congr fun u ↦ exists_congr fun v ↦ ?_
  by_cases h : u < v ∧ s(u, v) ∈ computeEo P; · simp [h]
  · simp [h]; tauto
private lemma mem_algo2EdgeClauses_swap {P : Digraph V} [DecidableRel P.Adj] {u v : V}
    {c : TwoSatClause (Fintype.card V * Fintype.card V)}
    (hc : c ∈ algo2EdgeClauses P u v) : c ∈ algo2EdgeClauses P v u := by
  simp only [algo2EdgeClauses, List.mem_append] at hc ⊢
  rw [Finset.inter_comm (upperFinset P v), Finset.inter_comm (lowerFinset P v),
    Finset.inter_comm (incompFinset P v) (upperFinset P u),
    Finset.inter_comm (incompFinset P v) (lowerFinset P u),
    mem_algo2PairBlock_comm (A := incompFinset P u ∩ upperFinset P v),
    mem_algo2PairBlock_comm (A := incompFinset P u ∩ lowerFinset P v)]
  rcases hc with ((((h | h) | h) | h) | h) | h
  exacts [.inl (.inl (.inl (.inl (.inl h)))), .inl (.inl (.inl (.inl (.inr h)))),
    .inl (.inl (.inr h)), .inl (.inl (.inl (.inr h))), .inr h, .inl (.inr h)]

/-- Digraph `F` decoded from `τ`: `(u, v) ∈ F` iff `s(u, v) ∈ computeEo P` and `x_{(u,v)} = 0`.
-/
def orientationOfAssign (P : Digraph V) [DecidableRel P.Adj]
    (τ : Fin (Fintype.card V * Fintype.card V) → Bool) : Digraph V where
  Adj u v := s(u, v) ∈ computeEo P ∧ ¬ (arcLit u v).eval τ
@[simp] theorem orientationOfAssign_adj (P : Digraph V) [DecidableRel P.Adj]
    (τ : Fin (Fintype.card V * Fintype.card V) → Bool) (u v : V) :
    (orientationOfAssign P τ).Adj u v ↔ s(u, v) ∈ computeEo P ∧ ¬ (arcLit u v).eval τ := .rfl
/-- **Algorithm 2 (`algo:lemma2`)**: computes an orientation `F` of `edgeSetEo P` avoiding
forbidden $\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$ whenever one exists. -/
def algoTwoOrientation (P : Digraph V) [DecidableRel P.Adj] : Option (Digraph V) :=
  (solveTwoSat (buildTwoSatFormula P)).map (orientationOfAssign P)

private lemma isEdgeSetOrientation_orientationOfAssign {P : Digraph V} [DecidableRel P.Adj]
    (hP : IsStrictPartialOrder P) (τ : Fin (Fintype.card V * Fintype.card V) → Bool) :
    IsEdgeSetOrientation (orientationOfAssign P τ) (edgeSetEo P) := by
  have hne_of : ∀ {u v}, s(u, v) ∈ computeEo P → u ≠ v := fun h ↦
    (incomparabilityGraph P).ne_of_adj
      (edgeSetEo_subset_incomparabilityGraph P (mem_eo_of_compute hP h))
  refine ⟨fun u v ⟨hu, h1⟩ ⟨_, h2⟩ ↦ h2 (by rwa [← arcLit_neg_of_ne (hne_of hu),
    TwoSatLit.eval_neg]), fun u v ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
  · have hmem' := mem_compute_of_eo hP hmem
    by_cases h : (arcLit u v).eval τ
    · exact .inr ⟨Sym2.eq_swap ▸ hmem',
        by rw [← arcLit_neg_of_ne (hne_of hmem'), TwoSatLit.eval_neg]; exact not_not.mpr h⟩
    · exact .inl ⟨hmem', h⟩
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
    exacts [mem_eo_of_compute hP h1, Sym2.eq_swap ▸ mem_eo_of_compute hP h2]

private lemma pairClauses_sat_iff {P : Digraph V} [DecidableRel P.Adj]
    (hP : IsStrictPartialOrder P) {τ : Fin (Fintype.card V * Fintype.card V) → Bool}
    {a b c d : V} (hab : s(a, b) ∈ computeEo P) (hcd : s(c, d) ∈ computeEo P)
    (hpair : ∀ cl ∈ pairClauses a b c d, cl.1.eval τ ∨ cl.2.eval τ) :
    (orientationOfAssign P τ).Adj a b ↔ (orientationOfAssign P τ).Adj d c := by
  have h1 := hpair (arcLit a b, arcLit c d) (by simp [pairClauses])
  have h2 := hpair (arcLit d c, arcLit b a) (by simp [pairClauses])
  have hne1 := (incomparabilityGraph P).ne_of_adj
    (edgeSetEo_subset_incomparabilityGraph P (mem_eo_of_compute hP hab))
  have hne2 := (incomparabilityGraph P).ne_of_adj
    (edgeSetEo_subset_incomparabilityGraph P (mem_eo_of_compute hP hcd))
  rw [← arcLit_neg_of_ne hne2.symm, TwoSatLit.eval_neg] at h1
  rw [← arcLit_neg_of_ne hne1, TwoSatLit.eval_neg] at h2
  simp only [orientationOfAssign_adj, hab, Sym2.eq_swap (a := c) ▸ hcd, true_and]
  exact ⟨h1.resolve_left, h2.resolve_left⟩

/-- **Repaired Lemma 10 (`lemma:recognition:2`), soundness**: whenever `algoTwoOrientation P`
returns `some F`, `F` is an orientation of `edgeSetEo P` avoiding forbidden $\mathbf{2+2}$,
$\mathbf{3+1}$, and $\mathbf{2+1}$. -/
theorem algoTwoOrientation_sound {P : Digraph V} [DecidableRel P.Adj]
    (hP : IsStrictPartialOrder P) {F : Digraph V} (hF : algoTwoOrientation P = some F) :
    IsEdgeSetOrientation F (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) := by
  obtain ⟨τ, hτ, rfl⟩ := Option.map_eq_some_iff.mp hF
  set F' := orientationOfAssign P τ
  have hsat := solveTwoSat_eq_some_satisfies hτ
  have hFor := isEdgeSetOrientation_orientationOfAssign hP τ
  have horient : ∀ {u v : V}, s(u, v) ∈ edgeSetEo P → (¬ F'.Adj u v ↔ F'.Adj v u) := fun h ↦
    ⟨(hFor.adj_or_adj_of_mem h).resolve_left, fun hvu huv ↦ hFor.isOriented.not_adj_symm huv hvu⟩
  have hclause : ∀ {u v : V}, s(u, v) ∈ computeEo P →
      ∀ c ∈ algo2EdgeClauses P u v, c.1.eval τ ∨ c.2.eval τ := fun {u v} heo c hc ↦ by
    rcases lt_or_gt_of_ne ((incomparabilityGraph P).ne_of_adj
      (edgeSetEo_subset_incomparabilityGraph P (mem_eo_of_compute hP heo))) with hlt | hlt
    · exact hsat c ((mem_buildTwoSatFormula P).mpr ⟨u, v, hlt, heo, hc⟩)
    · exact hsat c ((mem_buildTwoSatFormula P).mpr
        ⟨v, u, hlt, Sym2.eq_swap ▸ heo, mem_algo2EdgeClauses_swap hc⟩)
  have pair_sat : ∀ {a b c d : V}, s(a, b) ∈ computeEo P → s(c, d) ∈ computeEo P →
      (∀ cl ∈ pairClauses a b c d, cl ∈ algo2EdgeClauses P a b) → (F'.Adj a b ↔ F'.Adj d c) :=
    fun hab hcd hm ↦ pairClauses_sat_iff hP hab hcd fun cl hcl ↦ hclause hab cl (hm cl hcl)
  have hno21 : ∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F' x y z := by
    rintro x y z ⟨hxy, ⟨hyz, htyz⟩, ⟨hzx, htzx⟩⟩
    refine (hclause (Sym2.eq_swap ▸ hzx) (arcLit y z, arcLit z x) ?_).elim htyz htzx
    simp only [algo2EdgeClauses, List.mem_append, List.mem_map, Finset.mem_sort,
      Finset.mem_filter, Finset.mem_inter, mem_upperFinset, mem_incompFinset]
    exact .inl (.inr ⟨y, ⟨⟨hxy, edgeSetEo_subset_incomparabilityGraph P
      (mem_eo_of_compute hP hyz)⟩, Sym2.eq_swap ▸ hyz⟩, rfl⟩)
  have hc4_diag : ∀ {a b c d : V}, IsInducedC4 (incomparabilityGraph P) a b c d →
      P.Adj a c → P.Adj b d → (F'.Adj a b ∧ F'.Adj c b ∧ F'.Adj c d ∧ F'.Adj a d) ∨
        (F'.Adj b a ∧ F'.Adj b c ∧ F'.Adj d c ∧ F'.Adj d a) := by
    intro a b c d hc4 hac hbd; obtain ⟨eab, ebc, ecd, eda⟩ := mem_edgeSetEo_of_isInducedC4 hc4
    have b1 : ∀ {u v w z}, s(u, v) ∈ computeEo P → s(v, w) ∈ computeEo P → P.Adj u w →
        (incomparabilityGraph P).Adj w v → (incomparabilityGraph P).Adj z u → P.Adj v z →
        (F'.Adj u v ↔ F'.Adj w v) := fun huv hvw huw hwv hzu hvz ↦
      pair_sat huv hvw fun cl hcl ↦ by
        simp only [algo2EdgeClauses, List.mem_append, mem_algo2PairBlock, Finset.Nonempty,
          Finset.mem_inter, mem_upperFinset, mem_incompFinset, mem_upperSet_iff,
          mem_incompNeighbors_iff]
        exact .inl (.inl (.inl (.inl (.inl (.inl ⟨⟨_, ⟨huw, hwv⟩, hcl⟩, ⟨_, hzu, hvz⟩⟩)))))
    have p_ab := b1 (mem_compute_of_eo hP eab) (mem_compute_of_eo hP ebc) hac
      hc4.2.2.2.1.symm hc4.2.2.2.2.2.1 hbd
    have p_ba := b1 (Sym2.eq_swap ▸ mem_compute_of_eo hP eab)
      (Sym2.eq_swap ▸ mem_compute_of_eo hP eda) hbd hc4.2.2.2.2.2.1 hc4.2.2.2.1.symm hac
    have p_cd : F'.Adj c d ↔ F'.Adj a d :=
      pair_sat (mem_compute_of_eo hP ecd) (mem_compute_of_eo hP eda) fun cl hcl ↦ by
        simp only [algo2EdgeClauses, List.mem_append, mem_algo2PairBlock, Finset.Nonempty,
          Finset.mem_inter, mem_lowerFinset, mem_incompFinset, mem_lowerSet_iff,
          mem_incompNeighbors_iff]
        exact .inl (.inl (.inl (.inl (.inr (.inl
          ⟨⟨a, ⟨hac, hc4.2.2.2.2.2.1.symm⟩, hcl⟩, ⟨b, hc4.2.2.2.1, hbd⟩⟩)))))
    by_cases fab : F'.Adj a b
    · have fad := (horient (Sym2.eq_swap ▸ eda)).mp fun fda ↦
        hFor.isOriented.not_adj_symm fab (p_ba.mpr fda)
      exact .inl ⟨fab, p_ab.mp fab, p_cd.mpr fad, fad⟩
    · have fba := (horient eab).mp fab; have fda := p_ba.mp fba
      exact .inr ⟨fba, (horient (Sym2.eq_swap ▸ ebc)).mp fun fcb ↦ fab (p_ab.mpr fcb),
        (horient (Sym2.eq_swap ▸ ecd)).mp fun fcd ↦
          hFor.isOriented.not_adj_symm (p_cd.mp fcd) fda, fda⟩
  have hclaw_chain : ∀ {w a b c : V}, IsClawWithCenter (incomparabilityGraph P) w a b c →
      P.Adj a b → P.Adj b c → (F'.Adj a w ∧ F'.Adj b w ∧ F'.Adj c w) ∨
        (F'.Adj w a ∧ F'.Adj w b ∧ F'.Adj w c) := by
    intro w a b c hclaw hab hbc; obtain ⟨haw, hbw, hcw⟩ := mem_edgeSetEo_of_isClawWithCenter hclaw
    have ha' := Finset.mem_inter.mpr ⟨mem_lowerFinset.mpr hab, mem_incompFinset.mpr hclaw.2.2.2.1⟩
    have hc' := Finset.mem_inter.mpr
      ⟨mem_upperFinset.mpr hbc, mem_incompFinset.mpr hclaw.2.2.2.2.2.1⟩
    have hsub : ∀ {cl}, cl ∈ algo2PairBlock (upperFinset P b ∩ incompFinset P w)
        (lowerFinset P b ∩ incompFinset P w) b w b w → cl ∈ algo2EdgeClauses P b w := fun h ↦ by
      simp only [algo2EdgeClauses, List.mem_append]; exact .inl (.inl (.inl (.inr h)))
    have p_cw := pair_sat (mem_compute_of_eo hP hbw) (Sym2.eq_swap ▸ mem_compute_of_eo hP hcw)
      fun cl hcl ↦ hsub (mem_algo2PairBlock.mpr (.inl ⟨⟨c, hc', hcl⟩, ⟨a, ha'⟩⟩))
    have p_aw := pair_sat (mem_compute_of_eo hP hbw) (Sym2.eq_swap ▸ mem_compute_of_eo hP haw)
      fun cl hcl ↦ hsub (mem_algo2PairBlock.mpr (.inr ⟨⟨a, ha', hcl⟩, ⟨c, hc'⟩⟩))
    by_cases fbw : F'.Adj b w
    · exact .inl ⟨p_aw.mp fbw, fbw, p_cw.mp fbw⟩
    · exact .inr ⟨(horient haw).mp fun faw ↦ fbw (p_aw.mpr faw), (horient hbw).mp fbw,
        (horient hcw).mp fun fcw ↦ fbw (p_cw.mpr fcw)⟩
  exact ⟨hFor, (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hFor hno21).mpr
    (fun _ _ _ _ ↦ forall_inducedC4_of_diag _ hc4_diag),
    (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hFor hno21).mpr
      (fun _ _ _ _ ↦ forall_claw_of_chain hP _ hclaw_chain), hno21⟩

/-- **Repaired Lemma 10 (`lemma:recognition:2`), completeness and characterization**:
`algoTwoOrientation P` returns `some F` iff an orientation `F` of `edgeSetEo P` avoiding
$\mathbf{2+2}$, $\mathbf{3+1}$, and $\mathbf{2+1}$ exists. -/
theorem algoTwoOrientation_isSome_iff {P : Digraph V} [DecidableRel P.Adj]
    (hP : IsStrictPartialOrder P) :
    (algoTwoOrientation P).isSome ↔ ∃ F : Digraph V, IsEdgeSetOrientation F (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) := by
  constructor
  · intro h; obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp h
    exact ⟨F, algoTwoOrientation_sound hP hF⟩
  · rintro ⟨F, hF, hno22, hno31, hno21⟩; classical
    suffices hsat : (buildTwoSatFormula P).Satisfiable by
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp ((solveTwoSat_isSome_iff _).mpr hsat)
      exact Option.isSome_iff_exists.mpr ⟨_, Option.map_eq_some_iff.mpr ⟨τ, hτ, rfl⟩⟩
    let iso := (Finset.univ : Finset V).orderIsoOfFin Finset.card_univ
    let τ : Fin (Fintype.card V * Fintype.card V) → Bool := fun k ↦
      let p := finProdFinEquiv.symm k; decide (¬ F.Adj (iso p.1).1 (iso p.2).1)
    have hτ_at : ∀ x y : V, τ (finProdFinEquiv (vIdx x, vIdx y)) = decide (¬ F.Adj x y) := by
      intro x y; dsimp only [τ, iso, vIdx]; rw [finProdFinEquiv.symm_apply_apply]
      simp only [OrderIso.apply_symm_apply]
    have hτ_eval : ∀ {a b}, s(a, b) ∈ computeEo P → ((arcLit a b).eval τ ↔ ¬ F.Adj a b) := by
      intro a b hab; have hmem := mem_eo_of_compute hP hab
      rcases lt_or_gt_of_ne ((incomparabilityGraph P).ne_of_adj
        (edgeSetEo_subset_incomparabilityGraph P hmem)) with hlt | hlt
      · simp [arcLit, hlt.le, TwoSatLit.eval, hτ_at]
      · simp only [arcLit, not_le.mpr hlt, ↓reduceIte, TwoSatLit.eval, hτ_at,
          decide_eq_false_iff_not, not_not]
        exact ⟨fun hba hab' ↦ hF.isOriented.not_adj_symm hab' hba,
          (hF.adj_or_adj_of_mem hmem).resolve_left⟩
    have hpair_same : ∀ {a b c}, s(a, b) ∈ computeEo P → s(b, c) ∈ computeEo P →
        ((F.Adj a b ∧ F.Adj c b) ∨ (F.Adj b a ∧ F.Adj b c)) →
        ∀ cl ∈ pairClauses a b b c, cl.1.eval τ ∨ cl.2.eval τ := by
      intro a b c hab hbc hor cl hcl
      rcases List.mem_cons.mp hcl with rfl | hcl2
      · rw [hτ_eval hab, hτ_eval hbc]; rcases hor with ⟨_, fcb⟩ | ⟨fba, _⟩
        exacts [.inr (fun fbc ↦ hF.isOriented.not_adj_symm fcb fbc),
          .inl (fun fab ↦ hF.isOriented.not_adj_symm fab fba)]
      · obtain rfl := List.mem_singleton.mp hcl2
        rw [hτ_eval (Sym2.eq_swap ▸ hbc), hτ_eval (Sym2.eq_swap ▸ hab)]
        rcases hor with ⟨fab, _⟩ | ⟨_, fbc⟩
        exacts [.inr (fun fba ↦ hF.isOriented.not_adj_symm fab fba),
          .inl (fun fcb ↦ hF.isOriented.not_adj_symm fcb fbc)]
    have hc4 := (not_isForbiddenTwoPlusTwo_iff_inducedC4 hP hF hno21).mp hno22
    have hclaw := (not_isForbiddenThreePlusOne_iff_isClawWithCenter hP hF hno21).mp hno31
    have hc4_ok : ∀ {a b c d : V}, s(a, b) ∈ computeEo P →
        IsInducedC4 (incomparabilityGraph P) a b c d →
        ∀ cl ∈ pairClauses a b b c, cl.1.eval τ ∨ cl.2.eval τ := fun hab hc ↦
      hpair_same hab (mem_compute_of_eo hP (mem_edgeSetEo_of_isInducedC4 hc).2.1)
        ((hc4 _ _ _ _ hc).imp (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩))
    have hkw_ok : ∀ {a b c d : V}, s(a, b) ∈ computeEo P →
        IsClawWithCenter (incomparabilityGraph P) b c a d →
        ∀ cl ∈ pairClauses a b b d, cl.1.eval τ ∨ cl.2.eval τ := fun hab kw ↦
      hpair_same hab
        (Sym2.eq_swap ▸ mem_compute_of_eo hP (mem_edgeSetEo_of_isClawWithCenter kw).2.2)
        ((hclaw _ _ _ _ kw).imp (fun h ↦ ⟨h.2.1, h.2.2⟩) (fun h ↦ ⟨h.2.1, h.2.2⟩))
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨u, v, _, heo, hcl⟩ := (mem_buildTwoSatFormula P).mp hc
    simp only [algo2EdgeClauses, List.mem_append, mem_algo2PairBlock, List.mem_map,
      Finset.mem_sort, Finset.mem_filter, Finset.Nonempty, Finset.mem_inter,
      mem_upperFinset, mem_lowerFinset, mem_incompFinset] at hcl
    rcases hcl with (((((⟨⟨w, hw, hpc⟩, ⟨z₀, hz₀⟩⟩ | ⟨⟨z, hz, hpc⟩, ⟨w₀, hw₀⟩⟩) |
      (⟨⟨w, hw, hpc⟩, ⟨z₀, hz₀⟩⟩ | ⟨⟨z, hz, hpc⟩, ⟨w₀, hw₀⟩⟩)) |
      (⟨⟨w, hw, hpc⟩, ⟨z₀, hz₀⟩⟩ | ⟨⟨z, hz, hpc⟩, ⟨w₀, hw₀⟩⟩)) |
      (⟨⟨w, hw, hpc⟩, ⟨z₀, hz₀⟩⟩ | ⟨⟨z, hz, hpc⟩, ⟨w₀, hw₀⟩⟩)) |
      ⟨w, ⟨hw, hvw⟩, rfl⟩) | ⟨z, ⟨hz, huz⟩, rfl⟩
    · exact hc4_ok heo (isInducedC4_of_mem_upperSet_inter hP hw hz₀) c hpc
    · exact hc4_ok (Sym2.eq_swap ▸ heo)
        (isInducedC4_of_mem_upperSet_inter hP hw₀ hz).rotate.symm c hpc
    · exact hc4_ok heo (isInducedC4_of_mem_lowerSet_inter hP hw hz₀) c hpc
    · exact hc4_ok (Sym2.eq_swap ▸ heo)
        (isInducedC4_of_mem_lowerSet_inter hP hw₀ hz).rotate.symm c hpc
    · exact hkw_ok heo (isClawWithCenter_of_mem_upper_lower_inter hP hw hz₀) c hpc
    · exact hkw_ok heo
        (isClawWithCenter_of_mem_upper_lower_inter hP hw₀ hz).rotate_leaves.swap_xy c hpc
    · exact hkw_ok (Sym2.eq_swap ▸ heo)
        (isClawWithCenter_of_mem_upper_lower_inter hP hw.symm hz₀.symm) c hpc
    · exact hkw_ok (Sym2.eq_swap ▸ heo)
        (isClawWithCenter_of_mem_upper_lower_inter hP hw₀.symm hz.symm).rotate_leaves.swap_xy c hpc
    · rw [hτ_eval (Sym2.eq_swap ▸ hvw), hτ_eval (Sym2.eq_swap ▸ heo)]
      by_cases h1 : F.Adj w v; exacts [.inr fun h2 ↦ hno21 u w v ⟨hw.1, h1, h2⟩, .inl h1]
    · rw [hτ_eval (Sym2.eq_swap ▸ huz), hτ_eval heo]
      by_cases h1 : F.Adj z u; exacts [.inr fun h2 ↦ hno21 v z u ⟨hz.2, h1, h2⟩, .inl h1]

end Algorithm2AndLemma10
end Papers.arxiv_1907_07845
