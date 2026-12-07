module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardo, Zoran Stanić, Thomas
   Zaslavsky, "Total graph of a signed graph", arXiv:1908.02001,
   https://arxiv.org/abs/1908.02001v3. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Structure
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_1908_02001.SignedLineTotal

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases

/-!
# Line Graph Balance, Frustration Bounds, and Triangle Sign Primitives

This module formalizes Section 2.2 of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms, together with
basic triangle-count and triangle-sign primitives used for Section 3.2:

1. **Balance and antibalance of signed line graphs**:
   - `isBalanced_neg_combLineSign_allNegative`, `isBalanced_specLineSign_allNegative`,
     `isSwitchingEquiv_neg_combLineSign_allNegative`, `isSwitchingEquiv_specLineSign_allNegative`:
     both $-\mathcal{L}_C(-G)$ and $\mathcal{L}_S(-G)$ are balanced and switching equivalent to
     $+\mathcal{L}(G)$.
   - `isBalanced_combLineSign_iff` and `isAntibalanced_specLineSign_iff`: $\mathcal{L}_C(\Sigma)$
     is balanced (equivalently $\mathcal{L}_S(\Sigma)$ is antibalanced) iff every vertex of $G$
     has degree $\le 2$ and $\Sigma$ is balanced.
   - `isBalanced_specLineSign_iff` and `isAntibalanced_combLineSign_iff`: $\mathcal{L}_S(\Sigma)$
     is balanced (equivalently $\mathcal{L}_C(\Sigma)$ is antibalanced) iff $\Sigma$ is
     antibalanced.
2. **Frustration invariants of signed line graphs**:
   - `frustrationNum_specLineSign_eq` and `frustrationIndex_specLineSign_ge_frustrationIndex_neg`:
     $\ell(\mathcal{L}_S(\Sigma)) \ge \nu(\mathcal{L}_S(\Sigma)) = \ell(-\Sigma)$.
   - `frustrationIndex_combLineSign_ge`:
     $\ell(\mathcal{L}_C(\Sigma)) \ge \sum_{v \in V} \lfloor (d(v) - 1)^2 / 4 \rfloor$.
3. **Triangle count and triangle sign primitives**:
   - `triangleCount`, `triangleSign`, `posTriangleCount`, `negTriangleCount`, and
     `posTriangleCount_add_negTriangleCount`.

## Main declarations

* `isBalanced_neg_combLineSign_allNegative`, `isBalanced_specLineSign_allNegative`,
  `isSwitchingEquiv_neg_combLineSign_allNegative`, `isSwitchingEquiv_specLineSign_allNegative`.
* `isBalanced_combLineSign_iff`, `isAntibalanced_specLineSign_iff`,
  `isBalanced_specLineSign_iff`, `isAntibalanced_combLineSign_iff`.
* `frustrationNum_specLineSign_eq`, `frustrationIndex_specLineSign_ge_frustrationIndex_neg`,
  `frustrationIndex_combLineSign_ge`.
* `triangleCount`, `triangleSign`, `posTriangleCount`, `negTriangleCount`,
  `posTriangleCount_add_negTriangleCount`.

## Source correspondence

* **Section 2.2 (`main.tex` lines 230–276, , ,
  , , , )**:
  `isBalanced_neg_combLineSign_allNegative`, `isBalanced_specLineSign_allNegative`,
  `isSwitchingEquiv_neg_combLineSign_allNegative`, `isSwitchingEquiv_specLineSign_allNegative`,
  `isBalanced_combLineSign_iff`, `isAntibalanced_specLineSign_iff`,
  `isBalanced_specLineSign_iff`, `isAntibalanced_combLineSign_iff`,
  `frustrationNum_specLineSign_eq`, `frustrationIndex_specLineSign_ge_frustrationIndex_neg`,
  `frustrationIndex_combLineSign_ge`.

## Formalization Notes

None in Section 2.2.
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Balance, Antibalance, and Frustration of Line Signed Graphs -/

section LineGraphBalance

variable {V : Type*}

private lemma walk_sign_reorient_eq {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) {e₀ : G.edgeSet} (w : G.lineGraph.Walk e₀ e₀) :
    w.sign (combLineSignOf (η.reorient (F : Set G.edgeSet))) = w.sign (combLineSignOf η) := by
  classical
  rw [combLineSignOf_reorient, SimpleGraph.Walk.sign_switchSet]

private lemma walk_sign_combLineSignOf_eq {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) {e₀ : G.edgeSet} (w : G.lineGraph.Walk e₀ e₀) :
    w.sign (combLineSignOf η') = w.sign (combLineSignOf η) := by
  classical
  let F : Finset G.edgeSet :=
    w.support.toFinset.filter fun e ↦ η'.val e.1.out.1 e ≠ η.val e.1.out.1 e
  let η₁ : Orientation σ := η.reorient (F : Set G.edgeSet)
  have hagree : ∀ e ∈ w.support, ∀ v : V, η₁.val v e = η'.val v e := by
    intro e he v
    have hdiff := congrArg (fun ξ : Orientation σ ↦ ξ.val v e) (Orientation.eq_reorient_diff η η')
    rw [Orientation.reorient_val] at hdiff
    rw [hdiff]
    dsimp only [η₁]
    rw [Orientation.reorient_val]
    have he' : e ∈ w.support.toFinset := List.mem_toFinset.mpr he
    by_cases hp : η'.val e.1.out.1 e ≠ η.val e.1.out.1 e
    · have hF : e ∈ F := Finset.mem_filter.mpr ⟨he', hp⟩
      have hS : e ∈ {e : G.edgeSet | η'.val e.1.out.1 e ≠ η.val e.1.out.1 e} := hp
      simp [hF, hS]
    · have hF : e ∉ F := fun h ↦ hp (Finset.mem_filter.mp h).2
      have hS : e ∉ {e : G.edgeSet | η'.val e.1.out.1 e ≠ η.val e.1.out.1 e} := hp
      simp [hF, hS]
  have hwalk : ∀ {a b : G.edgeSet} (q : G.lineGraph.Walk a b),
      (∀ e ∈ q.support, ∀ v : V, η₁.val v e = η'.val v e) →
      q.sign (combLineSignOf η') = q.sign (combLineSignOf η₁) := by
    intro a b q hq
    induction q with
    | nil => rfl
    | @cons x y z hxy q ih =>
      rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons]
      have hx : x ∈ (Walk.cons hxy q).support := by simp
      have hy : y ∈ (Walk.cons hxy q).support := by simp
      have hq' : ∀ e ∈ q.support, ∀ v : V, η₁.val v e = η'.val v e :=
        fun e he ↦ hq e (by simp [he])
      rw [ih hq']
      congr 1
      have hv₁ := lineGraphCommonVert_mem_left hxy
      have hv₂ := lineGraphCommonVert_mem_right hxy
      rw [combLineSignOf_get_of_mem η' hxy hv₁ hv₂, combLineSignOf_get_of_mem η₁ hxy hv₁ hv₂]
      apply Units.ext
      simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit]
      rw [hq x hx (lineGraphCommonVert hxy), hq y hy (lineGraphCommonVert hxy)]
  rw [hwalk w hagree]
  exact walk_sign_reorient_eq η F w

private lemma walk_sign_specLineSignOf_eq {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) {e₀ : G.edgeSet} (w : G.lineGraph.Walk e₀ e₀) :
    w.sign (specLineSignOf η') = w.sign (specLineSignOf η) := by
  rw [specLineSignOf_eq_negSignature_combLineSignOf η',
    specLineSignOf_eq_negSignature_combLineSignOf η, Walk.sign_negSignature, Walk.sign_negSignature,
    walk_sign_combLineSignOf_eq η η' w]

/-- **Balance of $-\mathcal{L}_C(-G)$**: for every simple graph `G`,
`negSignature (combLineSign (allNegativeSignature G))` is balanced. -/
theorem isBalanced_neg_combLineSign_allNegative (G : SimpleGraph V) :
    SimpleGraph.IsBalanced (negSignature (combLineSign (allNegativeSignature G))) := by
  intro e c hc
  rw [combLineSign_def, Walk.sign_negSignature,
    walk_sign_combLineSignOf_eq (allPosOrientationOfNeg G)
      (defaultOrientation (allNegativeSignature G)) c, ← Walk.sign_negSignature,
    combLineSignOf_allPosOrientationOfNeg, negSignature_allNegative]
  exact SimpleGraph.isBalanced_allPositive G.lineGraph c hc

/-- **Balance of $\mathcal{L}_S(-G)$**: for every simple graph `G`,
`specLineSign (allNegativeSignature G)` is balanced. -/
theorem isBalanced_specLineSign_allNegative (G : SimpleGraph V) :
    SimpleGraph.IsBalanced (specLineSign (allNegativeSignature G)) := by
  rw [specLineSign_def, specLineSignOf_eq_negSignature_combLineSignOf, ← combLineSign_def]
  exact isBalanced_neg_combLineSign_allNegative G

/-- On a finite simple graph `G`, $-\mathcal{L}_C(-G)$ is switching equivalent to
$+\mathcal{L}(G)$. -/
theorem isSwitchingEquiv_neg_combLineSign_allNegative [Finite V]
    (G : SimpleGraph V) [DecidableEq G.edgeSet] :
    SimpleGraph.IsSwitchingEquiv (negSignature (combLineSign (allNegativeSignature G)))
      (SimpleGraph.allPositiveSignature G.lineGraph) := by
  have hbal : SimpleGraph.IsBalanced (negSignature (combLineSign (allNegativeSignature G))) :=
    isBalanced_neg_combLineSign_allNegative G
  have : Finite G.edgeSet := Finite.of_injective Subtype.val Subtype.val_injective
  exact isBalanced_iff_isSwitchingEquiv_allPositive.mp hbal

/-- On a finite simple graph `G`, $\mathcal{L}_S(-G)$ is switching equivalent to
$+\mathcal{L}(G)$. -/
theorem isSwitchingEquiv_specLineSign_allNegative [Finite V]
    (G : SimpleGraph V) [DecidableEq G.edgeSet] :
    SimpleGraph.IsSwitchingEquiv (specLineSign (allNegativeSignature G))
      (SimpleGraph.allPositiveSignature G.lineGraph) := by
  rw [specLineSign_def, specLineSignOf_eq_negSignature_combLineSignOf, ← combLineSign_def]
  exact isSwitchingEquiv_neg_combLineSign_allNegative G

/-! #### Star triangles, vertex-clique antibalance, and line cycles -/

private lemma star_triangle_sign_combLineSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {v : V} {e₁ e₂ e₃ : G.edgeSet}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) (hv₃ : v ∈ (e₃ : Sym2 V)) :
    let a₁₂ : G.lineGraph.Adj e₁ e₂ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h₁₂, v, hv₁, hv₂⟩
    let a₂₃ : G.lineGraph.Adj e₂ e₃ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h₂₃, v, hv₂, hv₃⟩
    let a₃₁ : G.lineGraph.Adj e₃ e₁ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨h₃₁, v, hv₃, hv₁⟩
    let c : G.lineGraph.Walk e₁ e₁ := .cons a₁₂ (.cons a₂₃ (.cons a₃₁ .nil))
    c.IsCycle ∧ c.sign (combLineSignOf η) = -1 := by
  intro a₁₂ a₂₃ a₃₁ c
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      simp only [c, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.mem_nil_iff, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
      exact ⟨by tauto, by tauto, not_false⟩
    · simp [c]
    · simp [c, h₂₃, h₁₂.symm, h₃₁]
  refine ⟨hc, ?_⟩
  simp only [c, SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one]
  rw [combLineSignOf_get_of_mem η a₁₂ hv₁ hv₂, combLineSignOf_get_of_mem η a₂₃ hv₂ hv₃,
    combLineSignOf_get_of_mem η a₃₁ hv₃ hv₁]
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit, Units.val_one]
  have s1 := η.val_mul_self_of_mem hv₁
  have s2 := η.val_mul_self_of_mem hv₂
  have s3 := η.val_mul_self_of_mem hv₃
  calc
    -(η.val v e₁ * η.val v e₂) * (-(η.val v e₂ * η.val v e₃) * -(η.val v e₃ * η.val v e₁))
      = -((η.val v e₁ * η.val v e₁) * (η.val v e₂ * η.val v e₂) *
          (η.val v e₃ * η.val v e₃)) := by ring
    _ = -1 := by rw [s1, s2, s3]; norm_num

private lemma lineWalk_of_trail {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) :
    ∀ {u₀ v₀ : V} (p : G.Walk u₀ v₀), p.IsTrail → 0 < p.length →
      ∀ {x : V} (hxu : G.Adj x u₀), s(x, u₀) ∉ p.edges →
      ∃ (e_last : G.edgeSet) (w : G.lineGraph.Walk ⟨s(x, u₀), hxu⟩ e_last)
        (h_last : v₀ ∈ (e_last : Sym2 V)),
        w.length = p.length ∧
        w.support.tail.Nodup ∧
        (∀ e ∈ w.support.tail, (e : Sym2 V) ∈ p.edges) ∧
        w.sign (combLineSignOf η) * η.incUnit h_last =
          η.incUnit (e := ⟨s(x, u₀), hxu⟩) (Sym2.mem_mk_right x u₀) * p.sign σ := by
  intro u₀ v₀ p
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    intro hp_trail hp_pos x hxa hx_disj
    let exa : G.edgeSet := ⟨s(x, a), hxa⟩
    let eab : G.edgeSet := ⟨s(a, b), hab⟩
    have hne : exa ≠ eab := by
      intro heq
      apply hx_disj
      have hs : s(x, a) = s(a, b) := congrArg Subtype.val heq
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inl hs
    have hadj_line : G.lineGraph.Adj exa eab :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne, a, Sym2.mem_mk_right x a, Sym2.mem_mk_left a b⟩
    cases q with
    | nil =>
      refine ⟨eab, .cons hadj_line .nil, Sym2.mem_mk_right a b, rfl, by simp, ?_, ?_⟩
      · intro e he
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at he
        subst he
        simp [eab]
      · simp only [Walk.sign_cons, Walk.sign_nil, mul_one]
        rw [combLineSignOf_get_of_mem η hadj_line (Sym2.mem_mk_right x a) (Sym2.mem_mk_left a b)]
        have hO3 := η.incUnit_mul_incUnit hab
        have hrhs : (η.incUnit (e := exa) (Sym2.mem_mk_right x a)) *
            (-(η.incUnit (e := eab) (Sym2.mem_mk_left a b) *
              η.incUnit (e := eab) (Sym2.mem_mk_right a b))) =
            η.incUnit (e := exa) (Sym2.mem_mk_right x a) * σ.get a b hab := by
          rw [hO3, neg_neg]
        rw [← hrhs]
        apply Units.ext
        simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit]
        ring
    | @cons b' d' e' hbd q' =>
      set q : G.Walk b c := .cons hbd q'
      have hq_trail : q.IsTrail := hp_trail.of_cons
      have hq_pos : 0 < q.length := by simp [q]
      have hq_disj : s(a, b) ∉ q.edges := by
        have hnodup := hp_trail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      obtain ⟨e_last, w', h_last, hlen', hnodup', hmem', hsign'⟩ :=
        ih hq_trail hq_pos hab hq_disj
      let w : G.lineGraph.Walk exa e_last := .cons hadj_line w'
      have heab_not_mem : eab ∉ w'.support.tail := by
        intro hmem
        exact hq_disj (hmem' eab hmem)
      have hw_supp : w.support.tail = eab :: w'.support.tail := by
        cases w' with
        | nil => simp [q] at hlen'
        | cons _ _ => rfl
      have hnodup_w : w.support.tail.Nodup := by
        rw [hw_supp]
        exact List.nodup_cons.mpr ⟨heab_not_mem, hnodup'⟩
      refine ⟨e_last, w, h_last, by simp [w, hlen'], hnodup_w, ?_, ?_⟩
      · intro e he
        rw [hw_supp, List.mem_cons] at he
        rcases he with rfl | he'
        · simp [eab]
        · exact List.mem_cons_of_mem _ (hmem' e he')
      · change (combLineSignOf η).get exa eab hadj_line * w'.sign (combLineSignOf η) *
            η.incUnit h_last =
          η.incUnit (e := exa) (Sym2.mem_mk_right x a) * (σ.get a b hab * q.sign σ)
        rw [mul_assoc, hsign',
          combLineSignOf_get_of_mem η hadj_line (Sym2.mem_mk_right x a) (Sym2.mem_mk_left a b)]
        have hO3 := η.incUnit_mul_incUnit hab
        have hrhs : (η.incUnit (e := exa) (Sym2.mem_mk_right x a)) *
            (-(η.incUnit (e := eab) (Sym2.mem_mk_left a b) *
              η.incUnit (e := eab) (Sym2.mem_mk_right a b))) * q.sign σ =
            η.incUnit (e := exa) (Sym2.mem_mk_right x a) * (σ.get a b hab * q.sign σ) := by
          rw [hO3, neg_neg, mul_assoc]
        rw [← hrhs]
        apply Units.ext
        simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit]
        ring

private lemma walk_lift_lineGraph {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {u₀ : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle) :
    ∃ (e₀ : G.edgeSet) (w : G.lineGraph.Walk e₀ e₀),
      w.IsCycle ∧ w.length = c.length ∧ w.sign (combLineSignOf η) = c.sign σ := by
  classical
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons u₀ v₁ u₁ huv q =>
    have hq_trail : q.IsTrail := hc.isTrail.of_cons
    have hq_pos : 0 < q.length := by
      have h3 := hc.three_le_length
      simp only [Walk.length_cons] at h3
      omega
    have hdisj : s(u₀, v₁) ∉ q.edges := by
      have hnodup := hc.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    obtain ⟨e_last, w', h_last, hlen', hnodup', hmem', hsign'⟩ :=
      lineWalk_of_trail η q hq_trail hq_pos huv hdisj
    let e₀ : G.edgeSet := ⟨s(u₀, v₁), huv⟩
    have hne_end : e_last ≠ e₀ := by
      intro heq
      apply hdisj
      have hmem_e : (e_last : Sym2 V) ∈ q.edges := by
        apply hmem'
        cases w' with
        | nil => simp at hlen'; omega
        | @cons a b c h₁ q₁ =>
          exact Walk.end_mem_tail_support (p := Walk.cons h₁ q₁) (by simp)
      rw [heq] at hmem_e
      exact hmem_e
    have hadj_close : G.lineGraph.Adj e_last e₀ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne_end, u₀, h_last, Sym2.mem_mk_left u₀ v₁⟩
    let w : G.lineGraph.Walk e₀ e₀ := w'.append (.cons hadj_close .nil)
    have hlen_w : w.length = (Walk.cons huv q).length := by
      simp [w, hlen']
    have hw_nodup_tail : w.support.tail.Nodup := by
      have hsupp : w.support.tail = w'.support.tail ++ [e₀] := by
        cases w' with
        | nil => simp at hlen'; omega
        | @cons a b c h₁ q₁ =>
          simp only [w, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons]
          rfl
      rw [hsupp, List.nodup_append]
      refine ⟨hnodup', List.nodup_singleton _, fun x hx₁ y hy hxy ↦ ?_⟩
      rw [List.mem_singleton] at hy
      rw [hxy, hy] at hx₁
      exact hdisj (hmem' e₀ hx₁)
    have hw_isCycle : w.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨?_, ?_, hw_nodup_tail⟩
      · have hw'_supp_nodup : w'.support.Nodup := by
          have hsupp : w'.support = e₀ :: w'.support.tail := by
            cases w' with
            | nil => simp at hlen'; omega
            | cons _ _ => rfl
          rw [hsupp, List.nodup_cons]
          exact ⟨fun hm ↦ hdisj (hmem' e₀ hm), hnodup'⟩
        have hw'_edges_nodup : w'.edges.Nodup := Walk.edges_nodup_of_support_nodup hw'_supp_nodup
        have hw'_len2 : 2 ≤ w'.length := by
          have h3 := hc.three_le_length
          simp only [Walk.length_cons] at h3
          omega
        have hnot_mem_edges : s(e_last, e₀) ∉ w'.edges := by
          intro hmem
          cases w' with
          | nil => simp at hw'_len2
          | @cons _ e₁ _ h₁ q₁ =>
            rw [Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with heq | htail_mem
            · cases q₁ with
              | nil => simp at hw'_len2
              | @cons _ e₂ _ h₂ q₂ =>
                have hnd_tail : (e₁ :: (Walk.cons h₂ q₂).support.tail).Nodup := hnodup'
                have he₁_ne : e₁ ≠ e_last := by
                  intro heq1
                  rw [List.nodup_cons] at hnd_tail
                  apply hnd_tail.1
                  have hmem_end := Walk.end_mem_tail_support (p := Walk.cons h₂ q₂) (by simp)
                  exact heq1 ▸ hmem_end
                rcases Sym2.eq_iff.mp heq with ⟨h_ea, _⟩ | ⟨h_ea, _⟩
                · exact hne_end h_ea
                · exact he₁_ne h_ea.symm
            · have he_in_tail : e₀ ∈ (Walk.cons h₁ q₁).support.tail := by
                have hs := Walk.snd_mem_support_of_mem_edges _ htail_mem
                cases q₁ with
                | nil => simp at htail_mem
                | cons _ _ => exact hs
              exact hdisj (hmem' e₀ he_in_tail)
        rw [Walk.isTrail_def,
          show w.edges = w'.edges ++ [s(e_last, e₀)] by simp [w, Walk.edges_append],
          List.nodup_append]
        refine ⟨hw'_edges_nodup, List.nodup_singleton _, fun x hx₁ y hy hxy ↦ ?_⟩
        rw [List.mem_singleton] at hy
        rw [hxy, hy] at hx₁
        exact hnot_mem_edges hx₁
      · intro hnil
        have hlen0 := hlen_w
        rw [hnil, Walk.length_nil] at hlen0
        simp only [Walk.length_cons] at hlen0
        omega
    have hw_sign : w.sign (combLineSignOf η) = (Walk.cons huv q).sign σ := by
      rw [Walk.sign_append, Walk.sign_cons, Walk.sign_nil, mul_one,
        combLineSignOf_get_of_mem η hadj_close h_last (Sym2.mem_mk_left u₀ v₁),
        Walk.sign_cons]
      have hO3 := η.incUnit_mul_incUnit huv
      have hrhs : (-(w'.sign (combLineSignOf η) * η.incUnit h_last)) *
            η.incUnit (e := e₀) (Sym2.mem_mk_left u₀ v₁) =
          σ.get u₀ v₁ huv * q.sign σ := by
        rw [hsign']
        have hmul : -(η.incUnit (e := e₀) (Sym2.mem_mk_right u₀ v₁) * q.sign σ) *
              η.incUnit (e := e₀) (Sym2.mem_mk_left u₀ v₁) =
            -(η.incUnit (e := e₀) (Sym2.mem_mk_left u₀ v₁) *
              η.incUnit (e := e₀) (Sym2.mem_mk_right u₀ v₁)) * q.sign σ := by
          apply Units.ext; simp; ring
        rw [hmul, hO3, neg_neg]
      rw [← hrhs]
      apply Units.ext
      simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit]
      ring
    exact ⟨e₀, w, hw_isCycle, hlen_w, hw_sign⟩

private lemma walk_lift_specLineGraph {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {u₀ : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle) :
    ∃ (e₀ : G.edgeSet) (w : G.lineGraph.Walk e₀ e₀),
      w.IsCycle ∧ w.length = c.length ∧
      w.sign (specLineSignOf η) = (-(1 : ℤˣ)) ^ c.length * c.sign σ := by
  obtain ⟨e₀, w, hwc, hlen, hsign⟩ := walk_lift_lineGraph η c hc
  refine ⟨e₀, w, hwc, hlen, ?_⟩
  rw [specLineSignOf_eq_negSignature_combLineSignOf, Walk.sign_negSignature, hlen, hsign]

/-! #### Theorem 2.4 (i)–(ii): Balance and antibalance of line signed graphs -/

private lemma combLineSign_isBalanced_implies {G : SimpleGraph V}
    [G.LocallyFinite] {σ : G.EdgeLabeling ℤˣ}
    (hbal : SimpleGraph.IsBalanced (combLineSign σ)) :
    (∀ v : V, G.degree v ≤ 2) ∧ ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.sign σ = 1 := by
  classical
  constructor
  · intro v
    by_contra hlt
    push Not at hlt
    have hcard : 2 < (G.neighborFinset v).card := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ∃ s : Finset V, s ⊆ G.neighborFinset v ∧ s.card = 3 :=
      Finset.exists_subset_card_eq (by omega)
    obtain ⟨s, hs, hsc⟩ := hsub
    obtain ⟨a, b, c, hne1, hne2, hne3, hs_eq⟩ := Finset.card_eq_three.mp hsc
    have ha : a ∈ G.neighborFinset v := hs (hs_eq ▸ by simp)
    have hb : b ∈ G.neighborFinset v := hs (hs_eq ▸ by simp)
    have hc : c ∈ G.neighborFinset v := hs (hs_eq ▸ by simp)
    have hadj_a : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have hadj_b : G.Adj v b := (G.mem_neighborFinset v b).mp hb
    have hadj_c : G.Adj v c := (G.mem_neighborFinset v c).mp hc
    let e₁ : G.edgeSet := ⟨s(v, a), hadj_a⟩
    let e₂ : G.edgeSet := ⟨s(v, b), hadj_b⟩
    let e₃ : G.edgeSet := ⟨s(v, c), hadj_c⟩
    have h₁₂ : e₁ ≠ e₂ := fun h ↦ hne1 <| by
      have := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases this with ⟨_, rfl⟩ | ⟨hvb, hva⟩
      · rfl
      · exact (hadj_a.ne hva.symm).elim
    have h₂₃ : e₂ ≠ e₃ := fun h ↦ hne3 <| by
      have := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases this with ⟨_, rfl⟩ | ⟨hvc, hvb⟩
      · rfl
      · exact (hadj_b.ne hvb.symm).elim
    have h₃₁ : e₃ ≠ e₁ := fun h ↦ hne2.symm <| by
      have := Sym2.eq_iff.mp (congrArg Subtype.val h)
      rcases this with ⟨_, rfl⟩ | ⟨hva, hvc⟩
      · rfl
      · exact (hadj_c.ne hvc.symm).elim
    obtain ⟨hw_cyc, hw_sign⟩ := star_triangle_sign_combLineSignOf (defaultOrientation σ)
      h₁₂ h₂₃ h₃₁ (Sym2.mem_mk_left v a) (Sym2.mem_mk_left v b) (Sym2.mem_mk_left v c)
    have h1 := hbal _ hw_cyc
    rw [combLineSign_def, hw_sign] at h1
    exact absurd h1 (by decide)
  · intro u c hc
    obtain ⟨e₀, w, hwc, _, hsign⟩ := walk_lift_lineGraph (defaultOrientation σ) c hc
    have h1 := hbal w hwc
    rw [combLineSign_def, hsign] at h1
    exact h1

private lemma path_or_cycle_orientation_allPos [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v : V, G.degree v ≤ 2) :
    ∃ η : Orientation (SimpleGraph.allPositiveSignature G),
      ∀ (v : V) (e₁ e₂ : G.edgeSet),
        e₁ ≠ e₂ → v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) →
        η.val v e₁ * η.val v e₂ = -1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : DecidableEq V := Classical.decEq V
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  have hdeg' : ∀ v : V, @SimpleGraph.degree V G v (Subtype.fintype (· ∈ G.neighborSet v)) ≤ 2 := by
    intro v
    convert hdeg v
  have hcomp_dir : ∀ C : G.ConnectedComponent,
      ∃ d : C → C → Bool,
        (∀ x y : C, C.toSimpleGraph.Adj x y → d x y = !d y x) ∧
        (∀ x y z : C, y ≠ z → C.toSimpleGraph.Adj x y → C.toSimpleGraph.Adj x z →
          d x y ≠ d x z) := by
    intro C
    rcases C.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg' with
        ⟨⟨iso_p⟩⟩ | ⟨hm3, ⟨iso_c⟩⟩
    · refine ⟨fun x y ↦ decide ((iso_p x).val < (iso_p y).val), fun x y hadj ↦ ?_,
          fun x y z hyz hxy hxz ↦ ?_⟩
      · have hne : (iso_p x).val ≠ (iso_p y).val :=
          Fin.val_injective.ne (iso_p.injective.ne hadj.ne)
        by_cases hlt : (iso_p x).val < (iso_p y).val
        · have hngt : ¬((iso_p y).val < (iso_p x).val) := by omega
          simp [hlt, hngt]
        · have hgt : (iso_p y).val < (iso_p x).val := by omega
          simp [hlt, hgt]
      · have hxy' := (SimpleGraph.pathGraph_adj).mp (iso_p.map_rel_iff.mpr hxy)
        have hxz' := (SimpleGraph.pathGraph_adj).mp (iso_p.map_rel_iff.mpr hxz)
        have hne : (iso_p y).val ≠ (iso_p z).val :=
          Fin.val_injective.ne (iso_p.injective.ne hyz)
        rcases hxy' with h1 | h1 <;> rcases hxz' with h2 | h2
        · omega
        · simp [show (iso_p x).val < (iso_p y).val by omega,
            show ¬((iso_p x).val < (iso_p z).val) by omega]
        · simp [show ¬((iso_p x).val < (iso_p y).val) by omega,
            show (iso_p x).val < (iso_p z).val by omega]
        · omega
    · have hm0 : NeZero (Nat.card C) := ⟨by omega⟩
      have h1val : (1 : Fin (Nat.card C)).val = 1 :=
        Nat.mod_eq_of_lt (by omega : 1 < Nat.card C)
      have hfin_eq : ∀ a b : Fin (Nat.card C), (a - b).val = 1 → a = b + 1 := fun a b h ↦ by
        have hsub : a - b = 1 := Fin.ext (h.trans h1val.symm)
        exact (sub_eq_iff_eq_add.mp hsub).trans (add_comm 1 b)
      have hne_both : ∀ a b : Fin (Nat.card C), a = b + 1 → b ≠ a + 1 := fun a b hab hba ↦ by
        have hv : (1 + 1 : Fin (Nat.card C)).val = 0 := by
          have h0 : (1 + 1 : Fin (Nat.card C)) = 0 := by
            calc
              (1 + 1 : Fin (Nat.card C)) = (b + 1 + 1) - b := by rw [add_assoc, add_sub_cancel_left]
              _ = (a + 1) - b := by rw [← hab]
              _ = b - b := by rw [← hba]
              _ = 0 := sub_self b
          rw [h0, Fin.val_zero]
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      refine ⟨fun x y ↦ decide ((iso_c x) + 1 = (iso_c y)), fun x y hadj ↦ ?_,
          fun x y z hyz hxy hxz ↦ ?_⟩
      · have hadj_cy := (SimpleGraph.cycleGraph_adj' (n := Nat.card C)).mp
          (iso_c.map_rel_iff.mpr hadj)
        rcases hadj_cy with h | h
        · have hba : iso_c y + 1 = iso_c x := (hfin_eq _ _ h).symm
          have hab : iso_c x + 1 ≠ iso_c y := fun hc ↦ hne_both _ _ hba.symm hc.symm
          simp [hab, hba]
        · have hab : iso_c x + 1 = iso_c y := (hfin_eq _ _ h).symm
          have hba : iso_c y + 1 ≠ iso_c x := fun hc ↦ hne_both _ _ hab.symm hc.symm
          simp [hab, hba]
      · have hxy_cy := (SimpleGraph.cycleGraph_adj' (n := Nat.card C)).mp
          (iso_c.map_rel_iff.mpr hxy)
        have hxz_cy := (SimpleGraph.cycleGraph_adj' (n := Nat.card C)).mp
          (iso_c.map_rel_iff.mpr hxz)
        have hne_g : iso_c y ≠ iso_c z := iso_c.injective.ne hyz
        have h_xor : (iso_c x + 1 = iso_c y ∧ iso_c x + 1 ≠ iso_c z) ∨
            (iso_c x + 1 ≠ iso_c y ∧ iso_c x + 1 = iso_c z) := by
          rcases hxy_cy with h1 | h1 <;> rcases hxz_cy with h2 | h2
          · exfalso; apply hne_g
            have hy1 : iso_c y = iso_c x - 1 := eq_sub_of_add_eq (hfin_eq _ _ h1).symm
            have hz1 : iso_c z = iso_c x - 1 := eq_sub_of_add_eq (hfin_eq _ _ h2).symm
            exact hy1.trans hz1.symm
          · have hz1 : iso_c x + 1 = iso_c z := (hfin_eq _ _ h2).symm
            have hy1 : iso_c x + 1 ≠ iso_c y := fun hc ↦ hne_g (hc.symm.trans hz1)
            exact Or.inr ⟨hy1, hz1⟩
          · have hy1 : iso_c x + 1 = iso_c y := (hfin_eq _ _ h1).symm
            have hz1 : iso_c x + 1 ≠ iso_c z := fun hc ↦ hne_g (hy1.symm.trans hc)
            exact Or.inl ⟨hy1, hz1⟩
          · exfalso; apply hne_g
            have hy1 : iso_c x + 1 = iso_c y := (hfin_eq _ _ h1).symm
            have hz1 : iso_c x + 1 = iso_c z := (hfin_eq _ _ h2).symm
            exact hy1.symm.trans hz1
        rcases h_xor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · dsimp only; rw [decide_eq_true h1, decide_eq_false h2]; simp
        · dsimp only; rw [decide_eq_false h1, decide_eq_true h2]; simp
  let dirC (C : G.ConnectedComponent) := (hcomp_dir C).choose
  have hdirC : ∀ C : G.ConnectedComponent,
      (∀ x y : C, C.toSimpleGraph.Adj x y → dirC C x y = !dirC C y x) ∧
      (∀ x y z : C, y ≠ z → C.toSimpleGraph.Adj x y → C.toSimpleGraph.Adj x z →
        dirC C x y ≠ dirC C x z) := fun C ↦ (hcomp_dir C).choose_spec
  let dir (u v : V) : Bool :=
    if h : G.connectedComponentMk u = G.connectedComponentMk v then
      let C := G.connectedComponentMk u
      dirC C ⟨u, rfl⟩ ⟨v, h.symm⟩
    else false
  have hdir_anti : ∀ {u v : V} (h : G.Adj u v), dir u v = !dir v u := by
    intro u v h
    have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound ⟨h.toWalk⟩
    dsimp only [dir]
    have h1' := (hdirC (G.connectedComponentMk u)).1 ⟨u, rfl⟩ ⟨v, hc.symm⟩ h
    have hcomp_congr : ∀ (C₁ C₂ : G.ConnectedComponent) (hC : C₁ = C₂)
        (a₁ : C₁) (a₂ : C₂) (b₁ : C₁) (b₂ : C₂),
        a₁.1 = a₂.1 → b₁.1 = b₂.1 → dirC C₁ a₁ b₁ = dirC C₂ a₂ b₂ := by
      rintro C₁ C₂ rfl ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ ha hb
      simp only at ha hb
      subst ha; subst hb; rfl
    split_ifs with h1
    · rw [h1']
      congr 1
      exact hcomp_congr _ _ hc _ ⟨v, rfl⟩ _ ⟨u, hc⟩ rfl rfl
    · exact (h1 hc.symm).elim
  have hdir_deg : ∀ {v b₁ b₂ : V}, b₁ ≠ b₂ → G.Adj v b₁ → G.Adj v b₂ → dir v b₁ ≠ dir v b₂ := by
    intro v b₁ b₂ hne h1 h2
    have hc₁ : G.connectedComponentMk v = G.connectedComponentMk b₁ :=
      SimpleGraph.ConnectedComponent.sound ⟨h1.toWalk⟩
    have hc₂ : G.connectedComponentMk v = G.connectedComponentMk b₂ :=
      SimpleGraph.ConnectedComponent.sound ⟨h2.toWalk⟩
    dsimp only [dir]
    split_ifs
    exact (hdirC (G.connectedComponentMk v)).2 ⟨v, rfl⟩ ⟨b₁, hc₁.symm⟩ ⟨b₂, hc₂.symm⟩
      (fun h ↦ hne (congrArg Subtype.val h)) h1 h2
  let otherVert (v : V) (e : G.edgeSet) : V :=
    if v = e.1.out.1 then e.1.out.2 else e.1.out.1
  have hother_adj : ∀ {v : V} {e : G.edgeSet}, v ∈ (e : Sym2 V) →
      G.Adj v (otherVert v e) ∧ (e : Sym2 V) = s(v, otherVert v e) := by
    intro v e hv
    have he_out : s(e.1.out.1, e.1.out.2) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
    have hadj_out : G.Adj e.1.out.1 e.1.out.2 := by
      have hm := e.2
      rw [← he_out] at hm
      exact hm
    have hv' : v = e.1.out.1 ∨ v = e.1.out.2 := by
      rwa [← he_out, Sym2.mem_iff] at hv
    dsimp only [otherVert]
    rcases hv' with rfl | rfl
    · simp only [↓reduceIte]
      exact ⟨hadj_out, he_out.symm⟩
    · simp only [hadj_out.ne.symm, ↓reduceIte]
      exact ⟨hadj_out.symm, (he_out.symm.trans Sym2.eq_swap)⟩
  let η : Orientation (SimpleGraph.allPositiveSignature G) :=
    { val := fun v e ↦ if v ∈ (e : Sym2 V) then (if dir v (otherVert v e) then 1 else -1) else 0
      eq_zero_of_notMem := fun v e hv ↦ by simp [hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ by
        simp only [hv, ↓reduceIte]
        split_ifs <;> simp
      mul_eq_neg_sign := fun u v huv ↦ by
        set e : G.edgeSet := ⟨s(u, v), huv⟩
        have hu : u ∈ (e : Sym2 V) := Sym2.mem_mk_left u v
        have hv : v ∈ (e : Sym2 V) := Sym2.mem_mk_right u v
        have hou : otherVert u e = v := by
          have ⟨_, heq⟩ := hother_adj hu
          have hs : s(u, otherVert u e) = s(u, v) := heq.symm
          rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact (huv.ne h1).elim
        have hov : otherVert v e = u := by
          have ⟨_, heq⟩ := hother_adj hv
          have hs : s(v, otherVert v e) = s(u, v) := heq.symm
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨_, h2⟩
          · exact (huv.ne h1.symm).elim
          · exact h2
        simp only [hu, hv, ↓reduceIte, hou, hov, hdir_anti huv,
          SimpleGraph.allPositiveSignature_get, Units.val_one]
        cases dir v u <;> simp }
  refine ⟨η, fun v e₁ e₂ hne hv₁ hv₂ ↦ ?_⟩
  obtain ⟨hadj₁, hs₁⟩ := hother_adj hv₁
  obtain ⟨hadj₂, hs₂⟩ := hother_adj hv₂
  have hb_ne : otherVert v e₁ ≠ otherVert v e₂ := fun h ↦
    hne (Subtype.ext (hs₁.trans (by rw [h]; exact hs₂.symm)))
  have hdiff := hdir_deg hb_ne hadj₁ hadj₂
  dsimp only [η]
  simp only [hv₁, hv₂, ↓reduceIte]
  cases h1 : dir v (otherVert v e₁) <;> cases h2 : dir v (otherVert v e₂)
  · exact (hdiff (h1.trans h2.symm)).elim
  · norm_num
  · norm_num
  · exact (hdiff (h1.trans h2.symm)).elim

private lemma isBalanced_combLineSign_of_deg_le_two [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {σ : G.EdgeLabeling ℤˣ}
    (hdeg : ∀ v : V, G.degree v ≤ 2)
    (hpos : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.sign σ = 1) :
    SimpleGraph.IsBalanced (combLineSign σ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : DecidableEq V := Classical.decEq V
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  have hGbal : SimpleGraph.IsBalanced σ := hpos
  have hneg_allpos : SimpleGraph.IsSwitchingEquiv σ (SimpleGraph.allPositiveSignature G) :=
    isBalanced_iff_isSwitchingEquiv_allPositive.mp hGbal
  have hsw_comb : SimpleGraph.IsSwitchingEquiv (combLineSign σ)
      (combLineSign (SimpleGraph.allPositiveSignature G)) :=
    IsSwitchingEquiv.combLineSign hneg_allpos
  rw [IsSwitchingEquiv.isBalanced_iff hsw_comb]
  obtain ⟨η, hη⟩ := path_or_cycle_orientation_allPos hdeg
  intro e c hc
  rw [combLineSign_def, walk_sign_combLineSignOf_eq η (defaultOrientation _) c]
  have hallpos : combLineSignOf η = SimpleGraph.allPositiveSignature G.lineGraph := by
    refine EdgeLabeling.ext_get fun e₁ e₂ hadj ↦ ?_
    rw [combLineSignOf_get_of_mem η hadj (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj), SimpleGraph.allPositiveSignature_get]
    apply Units.ext
    simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit, Units.val_one]
    rw [hη (lineGraphCommonVert hadj) e₁ e₂ hadj.1 (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj)]
    norm_num
  rw [hallpos]
  exact SimpleGraph.isBalanced_allPositive G.lineGraph c hc

/-- Balance of the combinatorial line signed graph: for a finite signed graph `(G, σ)`,
`combLineSign σ` is balanced if and only if every vertex of `G` has degree at most `2` and `σ` is
balanced (so every connected component of `(G, σ)` is a path or a positive cycle). -/
theorem isBalanced_combLineSign_iff [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced (combLineSign σ) ↔
      (∀ v : V, G.degree v ≤ 2) ∧ SimpleGraph.IsBalanced σ := by
  classical
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  exact ⟨combLineSign_isBalanced_implies, fun ⟨hdeg, hbal⟩ ↦
    isBalanced_combLineSign_of_deg_le_two hdeg hbal⟩

/-- Equivalent antibalance formulation for `specLineSign σ`: `specLineSign σ` is antibalanced if
and only if every vertex has degree at most `2` and `σ` is balanced. -/
theorem isAntibalanced_specLineSign_iff [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (σ : G.EdgeLabeling ℤˣ) :
    IsAntibalanced (specLineSign σ) ↔
      (∀ v : V, G.degree v ≤ 2) ∧ SimpleGraph.IsBalanced σ := by
  rw [isAntibalanced_def, specLineSign_def, specLineSignOf_eq_negSignature_combLineSignOf,
    negSignature_negSignature, ← combLineSign_def]
  exact isBalanced_combLineSign_iff σ

/-- Balance of the spectral line signed graph: for every finite signed graph `(G, σ)`,
`specLineSign σ` is balanced if and only if `σ` is antibalanced. -/
theorem isBalanced_specLineSign_iff [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    SimpleGraph.IsBalanced (specLineSign σ) ↔ IsAntibalanced σ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : DecidableEq V := Classical.decEq V
  constructor
  · intro hbal u c hc
    rw [Walk.sign_negSignature]
    obtain ⟨e₀, w, hwc, _, hsign⟩ := walk_lift_specLineGraph (defaultOrientation σ) c hc
    have hw := hbal w hwc
    rw [specLineSign_def, hsign] at hw
    exact hw
  · intro hanti
    have hsw : SimpleGraph.IsSwitchingEquiv σ (allNegativeSignature G) :=
      isAntibalanced_iff_isSwitchingEquiv_allNegative.mp hanti
    have hsw_spec : SimpleGraph.IsSwitchingEquiv (specLineSign σ)
        (specLineSign (allNegativeSignature G)) :=
      IsSwitchingEquiv.specLineSign hsw
    rw [IsSwitchingEquiv.isBalanced_iff hsw_spec]
    exact isBalanced_specLineSign_allNegative G

/-- Equivalent antibalance formulation for `combLineSign σ`: `combLineSign σ` is antibalanced if
and only if `σ` is antibalanced. -/
theorem isAntibalanced_combLineSign_iff [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsAntibalanced (combLineSign σ) ↔ IsAntibalanced σ := by
  rw [isAntibalanced_def, combLineSign_def, ← specLineSignOf_eq_negSignature_combLineSignOf,
    ← specLineSign_def]
  exact isBalanced_specLineSign_iff σ

/-! #### Theorem 2.4 (iii)–(iv): Frustration index and frustration number of line signed graphs -/

private noncomputable def specLineSign_restrictDeleteEdges_iso {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) (F : Set (Sym2 V)) :
    SignedIso (specLineSign (restrictDeleteEdges σ F))
      (restrictInduce (specLineSign σ) {e : G.edgeSet | (e : Sym2 V) ∉ F}) := by
  classical
  let A : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∉ F}
  have hmem : ∀ e : (G.deleteEdges F).edgeSet, (e : Sym2 V) ∈ G.edgeSet ∧ (e : Sym2 V) ∉ F := by
    intro e
    obtain ⟨e₀, he₀⟩ := e
    induction e₀ using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at he₀
    exact ⟨he₀.1, he₀.2⟩
  let toE : (G.deleteEdges F).edgeSet → A := fun e ↦
    ⟨⟨(e : Sym2 V), (hmem e).1⟩, (hmem e).2⟩
  let invE : A → (G.deleteEdges F).edgeSet := fun a ↦
    ⟨(a.1 : Sym2 V), by
      rcases a with ⟨⟨e₀, he₀⟩, ha⟩
      induction e₀ using Sym2.ind with | _ u v =>
      change (G.deleteEdges F).Adj u v
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨he₀, ha⟩⟩
  have hleft : LeftInverse invE toE := fun e ↦ Subtype.ext rfl
  have hright : RightInverse invE toE := fun a ↦ Subtype.ext (Subtype.ext rfl)
  let eqv : (G.deleteEdges F).edgeSet ≃ A := ⟨toE, invE, hleft, hright⟩
  have hadj_iff : ∀ e₁ e₂ : (G.deleteEdges F).edgeSet,
      (G.deleteEdges F).lineGraph.Adj e₁ e₂ ↔ ((G.lineGraph.induce A).Adj (eqv e₁) (eqv e₂)) := by
    intro e₁ e₂
    simp only [SimpleGraph.induce_adj, SimpleGraph.lineGraph_adj_iff_exists, ne_eq]
    constructor
    · rintro ⟨hne, v, hv₁, hv₂⟩
      exact ⟨fun h ↦ hne (eqv.injective (Subtype.ext h)), v, hv₁, hv₂⟩
    · rintro ⟨hne, v, hv₁, hv₂⟩
      exact ⟨fun h ↦ hne (congrArg Subtype.val (congrArg eqv h)), v, hv₁, hv₂⟩
  let iso : (G.deleteEdges F).lineGraph ≃g (G.lineGraph.induce A) :=
    { toEquiv := eqv
      map_rel_iff' := fun {e₁ e₂} ↦ (hadj_iff e₁ e₂).symm }
  refine ⟨iso, fun e₁ e₂ hadj ↦ ?_⟩
  rw [restrictInduce_get]
  have hget : ∀ (e₁ e₂ : (G.deleteEdges F).edgeSet) (h : (G.deleteEdges F).lineGraph.Adj e₁ e₂),
      (specLineSign (restrictDeleteEdges σ F)).get e₁ e₂ h =
      (specLineSign σ).get (eqv e₁).1 (eqv e₂).1 ((hadj_iff e₁ e₂).mp h) := by
    intro e₁ e₂ h
    have hv₁ := lineGraphCommonVert_mem_left h
    have hv₂ := lineGraphCommonVert_mem_right h
    set v := lineGraphCommonVert h
    have hadj' : G.lineGraph.Adj (eqv e₁).1 (eqv e₂).1 := (hadj_iff e₁ e₂).mp h
    rw [specLineSign_def, specLineSign_def,
      specLineSignOf_get_of_mem (defaultOrientation (restrictDeleteEdges σ F)) h hv₁ hv₂,
      specLineSignOf_get_of_mem (defaultOrientation σ) hadj' hv₁ hv₂]
    have hunit : ∀ (e : (G.deleteEdges F).edgeSet) (hv : v ∈ (e : Sym2 V)),
        (defaultOrientation (restrictDeleteEdges σ F)).incUnit hv =
        (defaultOrientation σ).incUnit (e := (eqv e).1) hv := by
      intro e hv
      apply Units.ext
      change (if v ∈ (e : Sym2 V) then (if v = e.1.out.1 then (1 : ℤ)
        else -((restrictDeleteEdges σ F e : ℤ))) else 0) =
        (if v ∈ (e : Sym2 V) then (if v = e.1.out.1 then (1 : ℤ)
        else -((σ (eqv e).1 : ℤ))) else 0)
      have heq_σ : restrictDeleteEdges σ F e = σ (eqv e).1 := by
        rcases e with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with | _ a b =>
        rfl
      simp [heq_σ]
    rw [hunit e₁ hv₁, hunit e₂ hv₂]
  exact (hget e₁ e₂ hadj).symm

theorem frustrationNum_specLineSign_eq [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    frustrationNum (specLineSign σ) = frustrationIndex (negSignature σ) := by
  classical
  have hdel_neg : ∀ s : Set (Sym2 V),
      negSignature (restrictDeleteEdges σ s) = restrictDeleteEdges (negSignature σ) s := by
    intro s
    refine EdgeLabeling.ext_get fun u v h ↦ rfl
  rw [frustrationNum_def, frustrationIndex_eq_sInf_edgeSet]
  congr 1
  ext k
  constructor
  · rintro ⟨U, hbal, rfl⟩
    let F : Finset G.edgeSet := U
    refine ⟨F, ?_, rfl⟩
    let A : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∉ (Subtype.val '' (F : Set G.edgeSet))}
    have hA_eq : A = (↑(U : Finset G.edgeSet) : Set G.edgeSet)ᶜ := by
      ext e
      simp [A, F, Subtype.val_injective.mem_set_image]
    have hiso1 := specLineSign_restrictDeleteEdges_iso σ (Subtype.val '' (F : Set G.edgeSet))
    have hbal_ind : SimpleGraph.IsBalanced (restrictInduce (specLineSign σ) A) := by
      rw [hA_eq]
      exact hbal
    have hbal_spec : SimpleGraph.IsBalanced
        (specLineSign (restrictDeleteEdges σ (Subtype.val '' (F : Set G.edgeSet)))) :=
      hiso1.isBalanced_iff.mpr hbal_ind
    have hanti : IsAntibalanced
        (restrictDeleteEdges σ (Subtype.val '' (F : Set G.edgeSet))) :=
      (isBalanced_specLineSign_iff _).mp hbal_spec
    rwa [isAntibalanced_def, hdel_neg] at hanti
  · rintro ⟨F, hbal, rfl⟩
    let U : Finset G.edgeSet := F
    refine ⟨U, ?_, rfl⟩
    rw [← hdel_neg, ← isAntibalanced_def] at hbal
    have hbal_spec : SimpleGraph.IsBalanced
        (specLineSign (restrictDeleteEdges σ (Subtype.val '' (F : Set G.edgeSet)))) :=
      (isBalanced_specLineSign_iff _).mpr hbal
    have hiso1 := specLineSign_restrictDeleteEdges_iso σ (Subtype.val '' (F : Set G.edgeSet))
    have hbal_ind := hiso1.isBalanced_iff.mp hbal_spec
    have hA_eq : ({e : G.edgeSet | (e : Sym2 V) ∉ (Subtype.val '' (F : Set G.edgeSet))} :
        Set G.edgeSet) = (↑(U : Finset G.edgeSet) : Set G.edgeSet)ᶜ := by
      ext e
      simp [U, Subtype.val_injective.mem_set_image]
    rwa [hA_eq] at hbal_ind

/-- Lower bound on the frustration index of the spectral line signed graph:
$\ell(-\Sigma) \le \ell(\mathcal{L}_S(\Sigma))$. -/
theorem frustrationIndex_specLineSign_ge_frustrationIndex_neg [Finite V]
    {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex (negSignature σ) ≤ frustrationIndex (specLineSign σ) := by
  classical
  have : Finite G.edgeSet := Finite.of_injective Subtype.val Subtype.val_injective
  rw [← frustrationNum_specLineSign_eq σ]
  exact frustrationNum_le_frustrationIndex (specLineSign σ)

private lemma frustrationIndex_allNegative_complete_ge (d : ℕ) {K : SimpleGraph (Fin d)}
    [DecidableRel K.Adj] (hK : K = ⊤) (F : Finset (Sym2 (Fin d)))
    (hbal : SimpleGraph.IsBalanced
      (restrictDeleteEdges (allNegativeSignature K) (F : Set (Sym2 (Fin d))))) :
    (d - 1) ^ 2 / 4 ≤ (F ∩ K.edgeFinset).card := by
  classical
  have hsw : SimpleGraph.IsSwitchingEquiv
      (restrictDeleteEdges (allNegativeSignature K) (F : Set (Sym2 (Fin d))))
      (SimpleGraph.allPositiveSignature (K.deleteEdges (F : Set (Sym2 (Fin d))))) :=
    isBalanced_iff_isSwitchingEquiv_allPositive.mp hbal
  obtain ⟨U, hU⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
  have hcross : ∀ u v : Fin d, (K.deleteEdges (F : Set (Sym2 (Fin d)))).Adj u v →
      (u ∈ U ∧ v ∉ U) ∨ (u ∉ U ∧ v ∈ U) := by
    intro u v huv
    have hg := EdgeLabeling.ext_get_iff.mp hU u v huv
    rw [SimpleGraph.allPositiveSignature_get, SimpleGraph.switchSet_get,
      restrictDeleteEdges_get, allNegativeSignature_get] at hg
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv] at hg ⊢
  let E_surv := (K.deleteEdges (F : Set (Sym2 (Fin d)))).edgeFinset
  have hsurv_le : E_surv.card ≤ U.card * (Finset.univ \ U).card := by
    let φ : Sym2 (Fin d) → Fin d × Fin d := fun e ↦
      if e.out.1 ∈ U then (e.out.1, e.out.2) else (e.out.2, e.out.1)
    have hmem_adj : ∀ e ∈ E_surv,
        (K.deleteEdges (F : Set (Sym2 (Fin d)))).Adj e.out.1 e.out.2 := by
      intro e he
      have hm : e ∈ (K.deleteEdges (F : Set (Sym2 (Fin d)))).edgeSet := by
        simpa [E_surv] using he
      rw [← Sym2.mk_fst_out_snd_out e] at hm
      exact hm
    have hinj : Set.InjOn φ (E_surv : Set (Sym2 (Fin d))) := by
      intro e₁ _ e₂ _ heq
      dsimp only [φ] at heq
      split_ifs at heq
      · have h1 : e₁.out.1 = e₂.out.1 := (Prod.ext_iff.mp heq).1
        have h2 : e₁.out.2 = e₂.out.2 := (Prod.ext_iff.mp heq).2
        rw [← Sym2.mk_fst_out_snd_out e₁, ← Sym2.mk_fst_out_snd_out e₂, h1, h2]
      · have h1 : e₁.out.1 = e₂.out.2 := (Prod.ext_iff.mp heq).1
        have h2 : e₁.out.2 = e₂.out.1 := (Prod.ext_iff.mp heq).2
        rw [← Sym2.mk_fst_out_snd_out e₁, ← Sym2.mk_fst_out_snd_out e₂, h1, h2, Sym2.eq_swap]
      · have h1 : e₂.out.1 = e₁.out.2 := ((Prod.ext_iff.mp heq).1).symm
        have h2 : e₂.out.2 = e₁.out.1 := ((Prod.ext_iff.mp heq).2).symm
        rw [← Sym2.mk_fst_out_snd_out e₁, ← Sym2.mk_fst_out_snd_out e₂, ← h1, ← h2, Sym2.eq_swap]
      · have h1 : e₁.out.2 = e₂.out.2 := (Prod.ext_iff.mp heq).1
        have h2 : e₁.out.1 = e₂.out.1 := (Prod.ext_iff.mp heq).2
        rw [← Sym2.mk_fst_out_snd_out e₁, ← Sym2.mk_fst_out_snd_out e₂, h1, h2]
    have himg : E_surv.image φ ⊆ U ×ˢ (Finset.univ \ U) := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      have hadj := hmem_adj e he
      rcases hcross _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [φ, h1, h2]
      · simp [φ, h1, h2]
    calc E_surv.card = (E_surv.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (U ×ˢ (Finset.univ \ U)).card := Finset.card_le_card himg
      _ = U.card * (Finset.univ \ U).card := Finset.card_product _ _
  have hsum_U : U.card + (Finset.univ \ U).card = d := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin d)) U
    simpa [Finset.inter_univ, add_comm] using this
  set a := U.card
  set b := (Finset.univ \ U).card
  have h4ab : 4 * (a * b) ≤ d * d := by
    nlinarith [sq_nonneg ((a : ℤ) - b), show (a : ℤ) + b = d by exact_mod_cast hsum_U]
  have h_prod : E_surv.card ≤ d * d / 4 := by
    have : 4 * E_surv.card ≤ d * d := by omega
    omega
  have hE_K : K.edgeFinset.card = d * (d - 1) / 2 := by
    subst hK
    have hcard_choose : (⊤ : SimpleGraph (Fin d)).edgeFinset.card = d.choose 2 := by
      convert SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin d)
      exact (Fintype.card_fin d).symm
    rw [hcard_choose, Nat.choose_two_right]
  have hE_part : E_surv ∪ (F ∩ K.edgeFinset) = K.edgeFinset ∧
      Disjoint E_surv (F ∩ K.edgeFinset) := by
    constructor
    · ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [E_surv, Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, Finset.mem_coe]
      tauto
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with | _ u v =>
      simp only [E_surv, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.deleteEdges_adj, Finset.mem_coe] at he1
      exact he1.2 (Finset.mem_inter.mp he2).1
  have hcard_sum : E_surv.card + (F ∩ K.edgeFinset).card = K.edgeFinset.card := by
    rw [← Finset.card_union_of_disjoint hE_part.2, hE_part.1]
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp at *
    | succ k =>
      have h1 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) / 2 = (2 * k + 1) * (k + 1) := by
        have hmul : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) = 2 * ((2 * k + 1) * (k + 1)) := by
          have : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]; ring
        omega
      have h2 : (k + 1 + (k + 1)) * (k + 1 + (k + 1)) / 4 = (k + 1) ^ 2 := by
        have : (k + 1 + (k + 1)) * (k + 1 + (k + 1)) = 4 * (k + 1) ^ 2 := by ring
        omega
      have h3 : (k + 1 + (k + 1) - 1) ^ 2 / 4 = k * (k + 1) := by
        have : (k + 1 + (k + 1) - 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by
          have : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]; ring
        omega
      have h4 : (2 * k + 1) * (k + 1) = (k + 1) ^ 2 + k * (k + 1) := by ring
      omega
  · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = k * (2 * k + 1) := by
      have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      omega
    have h2 : (2 * k + 1) * (2 * k + 1) / 4 = k * (k + 1) := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      omega
    have h3 : (2 * k + 1 - 1) ^ 2 / 4 = k ^ 2 := by
      have : (2 * k + 1 - 1) ^ 2 = 4 * k ^ 2 := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      omega
    have h4 : k * (2 * k + 1) = k * (k + 1) + k ^ 2 := by ring
    omega

/-- Lower bound on the frustration index of the combinatorial line signed graph:
$$\ell(\mathcal{L}_C(\Sigma)) \ge
\sum_{v \in V(G)} \left\lfloor \frac{(d(v) - 1)^2}{4} \right\rfloor.$$ -/
theorem frustrationIndex_combLineSign_ge [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    ∑ v : V, (G.degree v - 1) ^ 2 / 4 ≤ frustrationIndex (combLineSign σ) := by
  classical
  let _ : DecidableEq V := Classical.decEq _
  let _ : DecidableEq G.edgeSet := Classical.decEq _
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel _
  obtain ⟨F, _, hFbal, hFcard⟩ := exists_frustrationIndex (combLineSign σ)
  rw [← hFcard]
  let starEdges (v : V) : Finset (Sym2 G.edgeSet) :=
    G.lineGraph.edgeFinset.filter fun e ↦
      e.out.1 ≠ e.out.2 ∧ v ∈ (e.out.1 : Sym2 V) ∧ v ∈ (e.out.2 : Sym2 V)
  have hstar_disj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint starEdges := by
    intro v₁ _ v₂ _ hne
    change Disjoint (starEdges v₁) (starEdges v₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [starEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
    have hadj : G.lineGraph.Adj e.out.1 e.out.2 := by
      have hm := he₁.1
      rwa [← Sym2.mk_fst_out_snd_out e] at hm
    have hv₁ := lineGraphCommonVert_eq_of_mem hadj he₁.2.2.1 he₁.2.2.2
    have hv₂ := lineGraphCommonVert_eq_of_mem hadj he₂.2.2.1 he₂.2.2.2
    exact hne (hv₁.symm.trans hv₂)
  have hF_split : ∑ v : V, (F ∩ starEdges v).card ≤ F.card := by
    rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
      (Finset.disjoint_left.mpr fun e h1 h2 ↦
        Finset.disjoint_left.mp (hstar_disj (Finset.mem_univ v₁) (Finset.mem_univ v₂) hne)
          (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2))]
    refine Finset.card_le_card fun e he ↦ ?_
    rw [Finset.mem_biUnion] at he
    obtain ⟨_, _, he'⟩ := he
    exact (Finset.mem_inter.mp he').1
  refine le_trans ?_ hF_split
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have : Fintype ↑(G.neighborFinset v) := inferInstance
  let eqv_v : G.neighborFinset v ≃ Fin (G.degree v) :=
    (Fintype.equivFin _).trans
      (finCongr (by rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]))
  let edgeOfNb : G.neighborFinset v → G.edgeSet := fun w ↦
    ⟨s(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩
  have hedge_inj : Injective edgeOfNb := by
    intro w₁ w₂ h
    have hs : s(v, w₁.1) = s(v, w₂.1) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exact (((G.mem_neighborFinset v w₂.1).mp w₂.2).ne h1).elim
  let emb : Fin (G.degree v) ↪ G.edgeSet :=
    ⟨fun i ↦ edgeOfNb (eqv_v.symm i), hedge_inj.comp eqv_v.symm.injective⟩
  let fSym : Sym2 (Fin (G.degree v)) → Sym2 G.edgeSet := Sym2.map emb
  have hfSym_inj : Injective fSym := Sym2.map.injective emb.injective
  let F_v : Finset (Sym2 (Fin (G.degree v))) := (F ∩ starEdges v).preimage fSym hfSym_inj.injOn
  have hFv_card : F_v.card ≤ (F ∩ starEdges v).card := by
    rw [Finset.card_preimage]
    exact Finset.card_filter_le _ _
  let U_v : Finset (Fin (G.degree v)) :=
    Finset.univ.filter fun i ↦ (defaultOrientation σ).val v (emb i) = -1
  have hbal_top : SimpleGraph.IsBalanced
      (restrictDeleteEdges (allNegativeSignature (⊤ : SimpleGraph (Fin (G.degree v))))
        (F_v : Set (Sym2 (Fin (G.degree v))))) := by
    rw [← SimpleGraph.isBalanced_switchSet_iff _ U_v]
    intro i₀ c hc
    let hom : ((⊤ : SimpleGraph (Fin (G.degree v))).deleteEdges
        (F_v : Set (Sym2 (Fin (G.degree v))))) →g
        (G.lineGraph.deleteEdges (F : Set (Sym2 G.edgeSet))) :=
      { toFun := emb
        map_rel' := by
          intro i j hij
          simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, Finset.mem_coe, F_v,
            Finset.mem_preimage] at hij ⊢
          refine ⟨?_, fun hmem ↦ hij.2 (Finset.mem_inter.mpr ⟨hmem, ?_⟩)⟩
          · rw [SimpleGraph.lineGraph_adj_iff_exists]
            refine ⟨emb.injective.ne hij.1, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
          · simp only [starEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
              fSym, Sym2.map_mk]
            have hadj : G.lineGraph.Adj (emb i) (emb j) :=
              SimpleGraph.lineGraph_adj_iff_exists.mpr
                ⟨emb.injective.ne hij.1, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
            have hout : s(s(emb i, emb j).out.1, s(emb i, emb j).out.2) = s(emb i, emb j) :=
              Sym2.mk_fst_out_snd_out (s(emb i, emb j))
            have hmem_out : s(emb i, emb j).out.1 ∈ ({emb i, emb j} : Set G.edgeSet) ∧
                s(emb i, emb j).out.2 ∈ ({emb i, emb j} : Set G.edgeSet) := by
              have h1 : s(emb i, emb j).out.1 ∈ s(emb i, emb j) := Sym2.out_fst_mem _
              have h2 : s(emb i, emb j).out.2 ∈ s(emb i, emb j) := Sym2.out_snd_mem _
              simpa [Sym2.mem_iff] using And.intro h1 h2
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact hadj
            · intro heq
              have h1 : s(emb i, emb j).out.1 ∈ s(emb i, emb j) := Sym2.out_fst_mem _
              have h2 : s(emb i, emb j).out.2 ∈ s(emb i, emb j) := Sym2.out_snd_mem _
              rw [heq] at hout
              have h_eq : emb i = emb j := by
                have hi_mem : emb i ∈ s(s(emb i, emb j).out.2, s(emb i, emb j).out.2) := by
                  rw [hout]; exact Sym2.mem_mk_left _ _
                have hj_mem : emb j ∈ s(s(emb i, emb j).out.2, s(emb i, emb j).out.2) := by
                  rw [hout]; exact Sym2.mem_mk_right _ _
                simp only [Sym2.mem_iff, or_self] at hi_mem hj_mem
                exact hi_mem.trans hj_mem.symm
              exact emb.injective.ne hij.1 h_eq
            · rcases hmem_out.1 with h | h <;> rw [h] <;> exact Sym2.mem_mk_left _ _
            · rcases hmem_out.2 with h | h <;> rw [h] <;> exact Sym2.mem_mk_left _ _ }
    have hhom_inj : Injective hom := emb.injective
    have hc' : (c.map hom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective hhom_inj).mpr hc
    have hsign_eq : ∀ {u₀ v₀ : Fin (G.degree v)}
        (q : ((⊤ : SimpleGraph (Fin (G.degree v))).deleteEdges
          (F_v : Set (Sym2 (Fin (G.degree v))))).Walk u₀ v₀),
        (q.map hom).sign (restrictDeleteEdges (combLineSign σ) (F : Set (Sym2 G.edgeSet))) =
        q.sign (SimpleGraph.switchSet
          (restrictDeleteEdges (allNegativeSignature (⊤ : SimpleGraph (Fin (G.degree v))))
            (F_v : Set (Sym2 (Fin (G.degree v))))) U_v) := by
      intro u₀ v₀ q
      induction q with
      | nil => rfl
      | @cons i j k hij q ih =>
        simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons]
        rw [ih]
        congr 1
        have hadj_line : G.lineGraph.Adj (emb i) (emb j) :=
          SimpleGraph.lineGraph_adj_iff_exists.mpr
            ⟨emb.injective.ne hij.1, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        change (restrictDeleteEdges (combLineSign σ) (F : Set (Sym2 G.edgeSet))).get
            (emb i) (emb j) _ =
          (SimpleGraph.switchSet
            (restrictDeleteEdges (allNegativeSignature (⊤ : SimpleGraph (Fin (G.degree v))))
              (F_v : Set (Sym2 (Fin (G.degree v))))) U_v).get i j hij
        rw [restrictDeleteEdges_get, SimpleGraph.switchSet_get, restrictDeleteEdges_get,
          allNegativeSignature_get, combLineSign_def,
          combLineSignOf_get_of_mem (defaultOrientation σ) hadj_line
            (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)]
        apply Units.ext
        simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit]
        have hi_cases := (defaultOrientation σ).eq_one_or_neg_one_of_mem v (emb i)
          (Sym2.mem_mk_left _ _)
        have hj_cases := (defaultOrientation σ).eq_one_or_neg_one_of_mem v (emb j)
          (Sym2.mem_mk_left _ _)
        have hiU : i ∈ U_v ↔ (defaultOrientation σ).val v (emb i) = -1 := by simp [U_v]
        have hjU : j ∈ U_v ↔ (defaultOrientation σ).val v (emb j) = -1 := by simp [U_v]
        rcases hi_cases with hi1 | hi1 <;> rcases hj_cases with hj1 | hj1 <;>
          simp [hi1, hj1, hiU, hjU]
    rw [← hsign_eq c]
    exact hFbal (c.map hom) hc'
  have hge := frustrationIndex_allNegative_complete_ge (G.degree v) rfl F_v hbal_top
  refine hge.trans (le_trans (Finset.card_le_card Finset.inter_subset_left) hFv_card)

end LineGraphBalance

/-! ### 2. Triangles and Signed Triangles of Total Graphs -/

section TotalTriangles

variable {V : Type*}

/-- Number of triangles (`3`-cliques) in a finite simple graph `G`. -/
def triangleCount [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (G.cliqueFinset 3).card

/-- Definitional expansion of `triangleCount`. -/
theorem triangleCount_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    triangleCount G = (G.cliqueFinset 3).card := rfl

lemma exists_triple_of_isNClique3 {G : SimpleGraph V} {t : Finset V}
    (ht : G.IsNClique 3 t) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ a ∈ t ∧ b ∈ t ∧ c ∈ t := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact ⟨a, b, c, hab, hbc, hac.symm, by simp, by simp, by simp⟩

/-- Sign of a `3`-clique `t` in a signed graph `(G, σ)`: the product of the signs of its three
edges (which equals the cycle sign of any traversal of `t`). -/
noncomputable def triangleSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {t : Finset V} (ht : G.IsNClique 3 t) : ℤˣ := by
  classical
  let a := (exists_triple_of_isNClique3 ht).choose
  let b := (exists_triple_of_isNClique3 ht).choose_spec.choose
  let c := (exists_triple_of_isNClique3 ht).choose_spec.choose_spec.choose
  have h := (exists_triple_of_isNClique3 ht).choose_spec.choose_spec.choose_spec
  exact σ.get a b h.1 * σ.get b c h.2.1 * σ.get c a h.2.2.1

/-- Number of positive triangles in `(G, σ)`. -/
noncomputable def posTriangleCount [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : ℕ := by
  classical
  exact ((G.cliqueFinset 3).filter fun t ↦
    if ht : G.IsNClique 3 t then triangleSign σ ht = 1 else False).card

/-- Number of negative triangles in `(G, σ)`. -/
noncomputable def negTriangleCount [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : ℕ := by
  classical
  exact ((G.cliqueFinset 3).filter fun t ↦
    if ht : G.IsNClique 3 t then triangleSign σ ht = -1 else False).card

/-- Every triangle is either positive or negative:
`posTriangleCount σ + negTriangleCount σ = triangleCount G`. -/
theorem posTriangleCount_add_negTriangleCount [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    posTriangleCount σ + negTriangleCount σ = triangleCount G := by
  classical
  unfold posTriangleCount negTriangleCount triangleCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ht
      have htri : triangleSign σ ht = 1 ∨ triangleSign σ ht = -1 :=
        Int.units_eq_one_or (triangleSign σ ht)
      rcases htri with h | h
      · exact Or.inl ⟨ht, by simp [ht, h]⟩
      · exact Or.inr ⟨ht, by simp [ht, h]⟩
  · rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht1 ht2
    have ht : G.IsNClique 3 t := ht1.1
    have h1 : triangleSign σ ht = 1 := by simpa [ht] using ht1.2
    have h2 : triangleSign σ ht = -1 := by simpa [ht] using ht2.2
    have : (1 : ℤˣ) = -1 := h1.symm.trans h2
    exact absurd this (by decide)

private lemma mem_three_of_four_le {w x y z : V} {t : Finset V}
    (ht : t.card = 3) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hw : w ∈ t) (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) :
    w = x ∨ w = y ∨ w = z := by
  classical
  by_contra hnot
  push Not at hnot
  have hcard : ({w, x, y, z} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hyz]
    · simp [hxy, hzx.symm]
    · simp [hnot.1, hnot.2.1, hnot.2.2]
  have hle : ({w, x, y, z} : Finset V).card ≤ t.card :=
    Finset.card_le_card fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
  omega

/-- Product formula for `triangleSign σ ht` in terms of any three distinct vertices `x, y, z ∈ t`
forming a triangle in `G`. -/
theorem triangleSign_eq_mul_of_mem {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) {t : Finset V} (ht : G.IsNClique 3 t) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) :
    triangleSign σ ht = σ.get x y hxy * σ.get y z hyz * σ.get z x hzx := by
  unfold triangleSign
  dsimp only
  set a := (exists_triple_of_isNClique3 ht).choose
  set b := (exists_triple_of_isNClique3 ht).choose_spec.choose
  set c := (exists_triple_of_isNClique3 ht).choose_spec.choose_spec.choose
  have h := (exists_triple_of_isNClique3 ht).choose_spec.choose_spec.choose_spec
  have ha : a = x ∨ a = y ∨ a = z :=
    mem_three_of_four_le ht.card_eq hxy.ne hyz.ne hzx.ne h.2.2.2.1 hx hy hz
  have hb : b = x ∨ b = y ∨ b = z :=
    mem_three_of_four_le ht.card_eq hxy.ne hyz.ne hzx.ne h.2.2.2.2.1 hx hy hz
  have hc : c = x ∨ c = y ∨ c = z :=
    mem_three_of_four_le ht.card_eq hxy.ne hyz.ne hzx.ne h.2.2.2.2.2 hx hy hz
  have hab_ne : a ≠ b := h.1.ne
  have hbc_ne : b ≠ c := h.2.1.ne
  have hca_ne : c ≠ a := h.2.2.1.ne
  have hget_eq : ∀ {u₁ v₁ u₂ v₂ : V} (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂),
      s(u₁, v₁) = s(u₂, v₂) → σ.get u₁ v₁ h1 = σ.get u₂ v₂ h2 := by
    intro u₁ v₁ u₂ v₂ h1 h2 hs
    simp only [SimpleGraph.EdgeLabeling.get_eq]
    congr 1
    exact Subtype.ext hs
  rcases ha with rfl | rfl | rfl <;> rcases hb with hb | hb | hb <;> rcases hc with hc | hc | hc
  all_goals
    try exact absurd hb.symm hab_ne
    try exact absurd (hb.trans hc.symm) hbc_ne
    try exact absurd hc hca_ne
  · subst hb; subst hc
    rw [hget_eq _ hxy rfl, hget_eq _ hyz rfl, hget_eq _ hzx rfl]
  · subst hb; subst hc
    apply Units.ext; simp only [Units.val_mul]
    rw [hget_eq _ hzx Sym2.eq_swap, hget_eq _ hyz Sym2.eq_swap, hget_eq _ hxy Sym2.eq_swap]; ring
  · subst hb; subst hc
    apply Units.ext; simp only [Units.val_mul]
    rw [hget_eq _ hxy Sym2.eq_swap, hget_eq _ hzx Sym2.eq_swap, hget_eq _ hyz Sym2.eq_swap]; ring
  · subst hb; subst hc
    apply Units.ext; simp only [Units.val_mul]
    rw [hget_eq _ hyz rfl, hget_eq _ hzx rfl, hget_eq _ hxy rfl]; ring
  · subst hb; subst hc
    apply Units.ext; simp only [Units.val_mul]
    rw [hget_eq _ hzx rfl, hget_eq _ hxy rfl, hget_eq _ hyz rfl]; ring
  · subst hb; subst hc
    apply Units.ext; simp only [Units.val_mul]
    rw [hget_eq _ hyz Sym2.eq_swap, hget_eq _ hxy Sym2.eq_swap, hget_eq _ hzx Sym2.eq_swap]; ring

end TotalTriangles

end Papers.arxiv_1908_02001
