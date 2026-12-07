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

public import Papers.arxiv_1908_02001.SignedLineTotal

/-!
# Worked Example of Figures 1 and 2

This module formalizes the explicit 5-vertex, 5-edge signed graph, orientation, combinatorial line
graph, and combinatorial and spectral total graphs of Figures 1 and 2 in *"Total graph of a signed
graph"* by Francesco Belardo, Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with
standard axioms.

## Main declarations

* `fig1Graph`: 5-vertex, 5-edge underlying simple graph (`v₁..v₅`, edges `e₁..e₅`).
* `fig1Sign`: root signature assigning `-1` to `e₄ = s(0, 3)` and `e₅ = s(1, 4)` and `+1` to
  `e₁, e₂, e₃`.
* `fig1Orientation`: explicit vertex-edge orientation `η` matching Figure 1.
* `fig1_and_fig2_negEdgeCounts`: kernel-verified proof that `fig1Sign` has `2` negative edges,
  `combLineSignOf fig1Orientation` has `3` negative edges, and both total graphs
  `combTotalSignOf fig1Orientation` and `specTotalSignOf fig1Orientation` have `8` negative edges.

## Source correspondence

* **Section 2.1 Figure 1 (`main.tex`, )**: `fig1Graph`, `fig1Sign`,
  `fig1Orientation`.
* **Section 3.1 Figure 2 (`main.tex`, )**: `fig1_and_fig2_negEdgeCounts`.

## Formalization Notes

None in Figures 1 and 2.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_1908_02001

/-- Computable Boolean adjacency predicate for the 5-vertex graph of Figure 1. -/
def fig1AdjBool (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3) ||
  (u == 1 && v == 4) || (u == 4 && v == 1)

/-- The 5-vertex, 5-edge underlying graph of Figure 1 (`0 = v₁, 1 = v₂, 2 = v₃, 3 = v₄, 4 = v₅`,
with edges `e₁ = s(0, 1)`, `e₂ = s(1, 2)`, `e₃ = s(2, 3)`, `e₄ = s(3, 0)`, `e₅ = s(1, 4)`). -/
def fig1Graph : SimpleGraph (Fin 5) where
  Adj u v := fig1AdjBool u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (fig1AdjBool u v = true))

instance instDecidableRelFig1LineGraphAdj : DecidableRel fig1Graph.lineGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ SimpleGraph.lineGraph_adj_iff_exists

/-- Decidable adjacency relation on `fig1Graph.totalGraph`. -/
def fig1TotalAdjDec (x y : Fin 5 ⊕ fig1Graph.edgeSet) :
    Decidable (fig1Graph.totalGraph.Adj x y) :=
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (fig1Graph.Adj u v))
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 (Fin 5))))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 (Fin 5))))
  | Sum.inr e₁, Sum.inr e₂ =>
      decidable_of_iff' (fig1Graph.lineGraph.Adj e₁ e₂)
        SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph

instance instDecidableRelFig1TotalGraphAdj : DecidableRel fig1Graph.totalGraph.Adj :=
  fig1TotalAdjDec

/-- Computable sign assignment `Fin 5 → Fin 5 → Bool` for Figure 1 (`true` = `-1`). -/
def fig1SignBool (u v : Fin 5) : Bool :=
  (u == 0 && v == 3) || (u == 3 && v == 0) || (u == 1 && v == 4) || (u == 4 && v == 1)

/-- The signature `σ` of Figure 1: positive (`+1`) on `e₁, e₂, e₃` and negative (`-1`) on
`e₄ = s(0, 3)` and `e₅ = s(1, 4)`. -/
def fig1Sign : fig1Graph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun u v _ ↦ if fig1SignBool u v then -1 else 1)
    (by
      have hcomm : ∀ u v : Fin 5, fig1SignBool v u = fig1SignBool u v := by decide
      intro u v _
      rw [hcomm])

/-- Computable orientation table for Figure 1 (`η(v, e)`). -/
def fig1EtaVal (v : Fin 5) (e : Sym2 (Fin 5)) : ℤ :=
  if e = s(0, 1) then (if v = 0 then -1 else if v = 1 then 1 else 0)
  else if e = s(1, 2) then (if v = 2 then -1 else if v = 1 then 1 else 0)
  else if e = s(2, 3) then (if v = 3 then -1 else if v = 2 then 1 else 0)
  else if e = s(3, 0) then (if v = 0 ∨ v = 3 then 1 else 0)
  else if e = s(1, 4) then (if v = 1 ∨ v = 4 then 1 else 0)
  else 0

/-- The explicit vertex-edge orientation `η` depicted in Figure 1:
* `e₁ = s(0, 1)`: `η(v₁, e₁) = -1`, `η(v₂, e₁) = 1`,
* `e₂ = s(1, 2)`: `η(v₃, e₂) = -1`, `η(v₂, e₂) = 1`,
* `e₃ = s(2, 3)`: `η(v₄, e₃) = -1`, `η(v₃, e₃) = 1`,
* `e₄ = s(3, 0)`: `η(v₁, e₄) = 1`, `η(v₄, e₄) = 1`,
* `e₅ = s(1, 4)`: `η(v₂, e₅) = 1`, `η(v₅, e₅) = 1`. -/
def fig1Orientation : Orientation fig1Sign where
  val v e := fig1EtaVal v e.1
  eq_zero_of_notMem := by
    have haux : ∀ (v a b : Fin 5), fig1AdjBool a b = true → v ∉ s(a, b) →
        fig1EtaVal v s(a, b) = 0 := by decide
    intro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    exact haux v a b he hv
  eq_one_or_neg_one_of_mem := by
    have haux : ∀ (v a b : Fin 5), fig1AdjBool a b = true → v ∈ s(a, b) →
        fig1EtaVal v s(a, b) = 1 ∨ fig1EtaVal v s(a, b) = -1 := by decide
    intro v ⟨e, he⟩ hv
    induction e using Sym2.ind with | _ a b =>
    exact haux v a b he hv
  mul_eq_neg_sign := by
    have haux : ∀ (u v : Fin 5), fig1AdjBool u v = true →
        fig1EtaVal u s(u, v) * fig1EtaVal v s(u, v) =
          -(if fig1SignBool u v then (-1 : ℤ) else 1) := by decide
    intro u v h
    have heq := haux u v h
    have hget : fig1Sign.get u v h = if fig1SignBool u v then -1 else 1 := rfl
    rw [hget]
    change fig1EtaVal u s(u, v) * fig1EtaVal v s(u, v) =
      -((if fig1SignBool u v then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ)
    by_cases hb : fig1SignBool u v
    · simp only [hb, ↓reduceIte, Units.val_neg, Units.val_one, neg_neg] at heq ⊢
      exact heq
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Units.val_one] at heq ⊢
      exact heq

private lemma fig1_combLine_neg_iff (e₁ e₂ : fig1Graph.edgeSet)
    (hadj : fig1Graph.lineGraph.Adj e₁ e₂) :
    (combLineSignOf fig1Orientation).get e₁ e₂ hadj = -1 ↔
      ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)) ∧
        fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = 1 := by
  constructor
  · intro hget
    refine ⟨lineGraphCommonVert hadj, lineGraphCommonVert_mem_left hadj,
      lineGraphCommonVert_mem_right hadj, ?_⟩
    rw [combLineSignOf_get_of_mem fig1Orientation hadj (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj)] at hget
    have hval := congrArg (Units.val : ℤˣ → ℤ) hget
    simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit] at hval
    have hval' : -(fig1EtaVal (lineGraphCommonVert hadj) e₁.1 *
        fig1EtaVal (lineGraphCommonVert hadj) e₂.1) = -1 := hval
    omega
  · rintro ⟨v, hv₁, hv₂, hprod⟩
    rw [combLineSignOf_get_of_mem fig1Orientation hadj hv₁ hv₂]
    apply Units.ext
    simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit]
    change -(fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1) = (-1 : ℤ)
    omega

private lemma fig1_specLine_neg_iff (e₁ e₂ : fig1Graph.edgeSet)
    (hadj : fig1Graph.lineGraph.Adj e₁ e₂) :
    (specLineSignOf fig1Orientation).get e₁ e₂ hadj = -1 ↔
      ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)) ∧
        fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = -1 := by
  constructor
  · intro hget
    refine ⟨lineGraphCommonVert hadj, lineGraphCommonVert_mem_left hadj,
      lineGraphCommonVert_mem_right hadj, ?_⟩
    rw [specLineSignOf_get_of_mem fig1Orientation hadj (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj)] at hget
    have hval := congrArg (Units.val : ℤˣ → ℤ) hget
    simp only [Units.val_mul, Orientation.coe_incUnit] at hval
    exact hval
  · rintro ⟨v, hv₁, hv₂, hprod⟩
    rw [specLineSignOf_get_of_mem fig1Orientation hadj hv₁ hv₂]
    apply Units.ext
    simp only [Units.val_mul, Orientation.coe_incUnit]
    exact hprod

private def fig1LineNegPred (target : ℤ) : Sym2 fig1Graph.edgeSet → Prop :=
  Sym2.lift
    ⟨fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)) ∧
        fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = target,
     by
      intro e₁ e₂; simp only [eq_iff_iff, ne_comm]
      refine and_congr_right fun _ ↦ exists_congr fun v ↦ ?_
      rw [mul_comm]; tauto⟩

private instance instDecidablePredFig1LineNegPred (target : ℤ) :
    DecidablePred (fig1LineNegPred target) := fun z ↦
  Quot.recOnSubsingleton (motive := fun z ↦ Decidable (fig1LineNegPred target z)) z
    fun ⟨e₁, e₂⟩ ↦ inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ ∃ v : Fin 5,
      v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)) ∧
      fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = target))

private def fig1TotalNegPred (target : ℤ) :
    Sym2 (Fin 5 ⊕ fig1Graph.edgeSet) → Prop :=
  Sym2.lift
    ⟨fun x y ↦
      match x, y with
      | Sum.inl u, Sum.inl v => fig1SignBool u v = true
      | Sum.inl v, Sum.inr e => fig1EtaVal v e.1 = -1
      | Sum.inr e, Sum.inl v => fig1EtaVal v e.1 = -1
      | Sum.inr e₁, Sum.inr e₂ =>
          e₁ ≠ e₂ ∧ ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)) ∧
            fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = target,
     by
      have hcomm : ∀ u v : Fin 5, fig1SignBool v u = fig1SignBool u v := by decide
      intro x y
      cases x with
      | inl u =>
        cases y with
        | inl v => simp [hcomm]
        | inr e => rfl
      | inr e₁ =>
        cases y with
        | inl v => rfl
        | inr e₂ =>
          simp only [eq_iff_iff, ne_comm]
          refine and_congr_right fun _ ↦ exists_congr fun v ↦ ?_
          rw [mul_comm]; tauto⟩

private instance instDecidablePredFig1TotalNegPred (target : ℤ) :
    DecidablePred (fig1TotalNegPred target) := fun z ↦
  Quot.recOnSubsingleton (motive := fun z ↦ Decidable (fig1TotalNegPred target z)) z fun ⟨x, y⟩ ↦
    match x, y with
    | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (fig1SignBool u v = true))
    | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (fig1EtaVal v e.1 = -1))
    | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (fig1EtaVal v e.1 = -1))
    | Sum.inr e₁, Sum.inr e₂ =>
        inferInstanceAs (Decidable (e₁ ≠ e₂ ∧ ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧
          v ∈ (e₂ : Sym2 (Fin 5)) ∧ fig1EtaVal v e₁.1 * fig1EtaVal v e₂.1 = target))

private lemma fig1_sign_neg_iff {u v : Fin 5} (h : fig1Graph.Adj u v) :
    fig1Sign.get u v h = -1 ↔ fig1SignBool u v = true := by
  have hget : fig1Sign.get u v h = if fig1SignBool u v then -1 else 1 := rfl
  rw [hget]
  by_cases hb : fig1SignBool u v <;> simp [hb]

private def fig1RootNegPred : Sym2 (Fin 5) → Prop :=
  Sym2.lift
    ⟨fun u v ↦ fig1SignBool u v = true,
     by
      have hcomm : ∀ u v : Fin 5, fig1SignBool v u = fig1SignBool u v := by decide
      intro u v; simp [hcomm]⟩

private instance instDecidablePredFig1RootNegPred : DecidablePred fig1RootNegPred := fun z ↦
  Quot.recOnSubsingleton (motive := fun z ↦ Decidable (fig1RootNegPred z)) z fun ⟨u, v⟩ ↦
    inferInstanceAs (Decidable (fig1SignBool u v = true))

private lemma fig1_sym2_sign_neg_iff : ∀ z : Sym2 (Fin 5),
    (∃ h : z ∈ fig1Graph.edgeSet, fig1Sign ⟨z, h⟩ = -1) ↔
      z ∈ fig1Graph.edgeSet ∧ fig1RootNegPred z := by
  intro z
  induction z using Sym2.ind with | _ u v =>
  simp only [SimpleGraph.mem_edgeSet, fig1RootNegPred, Sym2.lift_mk]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mp hs⟩,
    fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mpr hs⟩⟩

/-- Verification of the negative edge counts depicted in Figures 1 and 2 (`fig:G` and `fig:T`):
* `fig1Sign` has `2` negative edges (`e₄, e₅`),
* `combLineSignOf fig1Orientation` has `3` negative edges (`{e₁, e₂}, {e₁, e₅}, {e₂, e₅}`),
* `combTotalSignOf fig1Orientation` has `8` negative edges (`2 + 3 + 3`),
* `specTotalSignOf fig1Orientation` has `8` negative edges (`2 + 3 + 3`). -/
theorem fig1_and_fig2_negEdgeCounts :
    SimpleGraph.negEdgeCount fig1Sign = 2 ∧
      SimpleGraph.negEdgeCount (combLineSignOf fig1Orientation) = 3 ∧
      SimpleGraph.negEdgeCount (combTotalSignOf fig1Orientation) = 8 ∧
      SimpleGraph.negEdgeCount (specTotalSignOf fig1Orientation) = 8 := by
  have hroot : SimpleGraph.negEdgeCount fig1Sign = 2 := by
    rw [SimpleGraph.negEdgeCount_def]
    have heq : SimpleGraph.negEdgeFinset fig1Sign =
        fig1Graph.edgeFinset.filter fig1RootNegPred := by
      ext z
      rw [SimpleGraph.mem_negEdgeFinset_iff, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      simpa only [and_comm] using fig1_sym2_sign_neg_iff z
    rw [heq]
    decide
  have hline : SimpleGraph.negEdgeCount (combLineSignOf fig1Orientation) = 3 := by
    rw [SimpleGraph.negEdgeCount_def]
    have heq : SimpleGraph.negEdgeFinset (combLineSignOf fig1Orientation) =
        fig1Graph.lineGraph.edgeFinset.filter (fig1LineNegPred 1) := by
      ext z
      induction z using Sym2.ind with | _ e₁ e₂ =>
      rw [SimpleGraph.sym2_mem_negEdgeFinset_iff, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, fig1LineNegPred, Sym2.lift_mk]
      exact ⟨fun ⟨hadj, hneg⟩ ↦ ⟨hadj, hadj.1, (fig1_combLine_neg_iff e₁ e₂ hadj).mp hneg⟩,
        fun ⟨hadj, _, hv⟩ ↦ ⟨hadj, (fig1_combLine_neg_iff e₁ e₂ hadj).mpr hv⟩⟩
    rw [heq]
    decide
  have hcombTot : SimpleGraph.negEdgeCount (combTotalSignOf fig1Orientation) = 8 := by
    rw [SimpleGraph.negEdgeCount_def]
    have heq : SimpleGraph.negEdgeFinset (combTotalSignOf fig1Orientation) =
        fig1Graph.totalGraph.edgeFinset.filter (fig1TotalNegPred 1) := by
      ext z
      induction z using Sym2.ind with | _ x y =>
      rw [SimpleGraph.sym2_mem_negEdgeFinset_iff, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          simp only [SimpleGraph.totalGraph_adj_inl_inl, fig1TotalNegPred, Sym2.lift_mk]
          exact ⟨fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mp hs⟩,
            fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mpr hs⟩⟩
        | inr e =>
          simp only [SimpleGraph.totalGraph_adj_inl_inr, fig1TotalNegPred, Sym2.lift_mk]
          refine ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩⟩
          · exact congrArg (Units.val : ℤˣ → ℤ) hs
          · change (combTotalSignOf fig1Orientation).get (Sum.inl u) (Sum.inr e) hv = -1
            rw [combTotalSignOf_get_inl_inr]; apply Units.ext; exact hs
      | inr e₁ =>
        cases y with
        | inl v =>
          simp only [SimpleGraph.totalGraph_adj_inr_inl, fig1TotalNegPred, Sym2.lift_mk]
          refine ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩⟩
          · exact congrArg (Units.val : ℤˣ → ℤ) hs
          · change (combTotalSignOf fig1Orientation).get (Sum.inr e₁) (Sum.inl v) hv = -1
            rw [combTotalSignOf_get_inr_inl]; apply Units.ext; exact hs
        | inr e₂ =>
          simp only [fig1TotalNegPred, Sym2.lift_mk]
          constructor
          · rintro ⟨h, hs⟩
            have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
            rw [combTotalSignOf_get_inr_inr] at hs
            exact ⟨h, hl.1, (fig1_combLine_neg_iff e₁ e₂ hl).mp hs⟩
          · rintro ⟨h, _, hv⟩
            have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
            exact ⟨h, (fig1_combLine_neg_iff e₁ e₂ hl).mpr hv⟩
    rw [heq]
    decide
  have hspecTot : SimpleGraph.negEdgeCount (specTotalSignOf fig1Orientation) = 8 := by
    rw [SimpleGraph.negEdgeCount_def]
    have heq : SimpleGraph.negEdgeFinset (specTotalSignOf fig1Orientation) =
        fig1Graph.totalGraph.edgeFinset.filter (fig1TotalNegPred (-1)) := by
      ext z
      induction z using Sym2.ind with | _ x y =>
      rw [SimpleGraph.sym2_mem_negEdgeFinset_iff, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          simp only [SimpleGraph.totalGraph_adj_inl_inl, fig1TotalNegPred, Sym2.lift_mk]
          exact ⟨fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mp hs⟩,
            fun ⟨h, hs⟩ ↦ ⟨h, (fig1_sign_neg_iff h).mpr hs⟩⟩
        | inr e =>
          simp only [SimpleGraph.totalGraph_adj_inl_inr, fig1TotalNegPred, Sym2.lift_mk]
          refine ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩⟩
          · exact congrArg (Units.val : ℤˣ → ℤ) hs
          · change (specTotalSignOf fig1Orientation).get (Sum.inl u) (Sum.inr e) hv = -1
            rw [specTotalSignOf_get_inl_inr]; apply Units.ext; exact hs
      | inr e₁ =>
        cases y with
        | inl v =>
          simp only [SimpleGraph.totalGraph_adj_inr_inl, fig1TotalNegPred, Sym2.lift_mk]
          refine ⟨fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hs⟩ ↦ ⟨hv, ?_⟩⟩
          · exact congrArg (Units.val : ℤˣ → ℤ) hs
          · change (specTotalSignOf fig1Orientation).get (Sum.inr e₁) (Sum.inl v) hv = -1
            rw [specTotalSignOf_get_inr_inl]; apply Units.ext; exact hs
        | inr e₂ =>
          simp only [fig1TotalNegPred, Sym2.lift_mk]
          constructor
          · rintro ⟨h, hs⟩
            have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
            rw [specTotalSignOf_get_inr_inr] at hs
            exact ⟨h, hl.1, (fig1_specLine_neg_iff e₁ e₂ hl).mp hs⟩
          · rintro ⟨h, _, hv⟩
            have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
            exact ⟨h, (fig1_specLine_neg_iff e₁ e₂ hl).mpr hv⟩
    rw [heq]
    decide
  exact ⟨hroot, hline, hcombTot, hspecTot⟩

end Papers.arxiv_1908_02001
