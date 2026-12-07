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

public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Signed Graphs: Antibalance, Switching, Frustration, and Matrices

This module formalizes Section 1 of *"Total graph of a signed graph"* by Francesco Belardo, Zoran
Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Negation, antibalance, and Harary–Zaslavsky switching**:
   - `negSignature`, `allNegativeSignature`, and `IsAntibalanced` together with its cycle-sign
     parity characterization `isAntibalanced_iff_cycle_sign`.
   - Harary–Zaslavsky switching characterizations of balance
     (`isBalanced_iff_isSwitchingEquiv_allPositive`) and antibalance
     (`isAntibalanced_iff_isSwitchingEquiv_allNegative`).
2. **Subgraph restrictions, signed isomorphisms, and frustration invariants**:
   - Edge-deletion restriction `restrictDeleteEdges`, induced restriction `restrictInduce`, and
     signed graph isomorphisms `SignedIso` (preserving balance, antibalance, switching
     equivalence, frustration index, and frustration number).
   - Frustration index `frustrationIndex` ($\ell$) and frustration number `frustrationNum` ($\nu$),
     the Harary–Zaslavsky minimum-negative-switching formula
     `frustrationIndex_eq_sInf_negEdgeCount_switchSet`, and the inequality
     `frustrationNum_le_frustrationIndex`.
3. **Signed matrices and switching similarity**:
   - Signed adjacency matrix `signedAdjMatrix`, signed Laplacian matrix `signedLapMatrix`, and
     diagonal switching matrices `switchingMatrix`, proving the real matrix-conjugation
     characterization `isSwitchingEquiv_iff_exists_switchingMatrix`.

## Main declarations

* `negSignature`, `allNegativeSignature`, `IsAntibalanced`, `isAntibalanced_iff_cycle_sign`,
  `isBalanced_iff_isSwitchingEquiv_allPositive`,
  `isAntibalanced_iff_isSwitchingEquiv_allNegative`.
* `restrictDeleteEdges`, `restrictInduce`, `SignedIso`, `frustrationIndex`,
  `frustrationIndex_eq_sInf_negEdgeCount_switchSet`, `frustrationNum`,
  `frustrationNum_le_frustrationIndex`.
* `signedAdjMatrix`, `signedLapMatrix`, `switchingMatrix`, `switchSetSign`,
  `signedAdjMatrix_switchSet`, `isSwitchingEquiv_iff_exists_switchingMatrix`.

## Source correspondence

* **Section 1 (`main.tex` lines 98–125)**: all declarations in this module formalize the
  definitions, invariants, Harary–Zaslavsky switching characterizations, frustration index/number
  formulas, and signed matrix identities recalled in the Preliminaries.

## Formalization Notes

None in Section 1.
-/

@[expose] public section

open Finset Function Matrix SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Negation, Antibalance, and Harary–Zaslavsky Switching -/

section NegationAndAntibalance

variable {V : Type*}

/-- Negation `-σ` of a signature `σ` on a simple graph `G`, reversing the sign of every edge. -/
def negSignature {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : G.EdgeLabeling ℤˣ :=
  fun e ↦ -σ e

/-- Definitional expansion of `negSignature`. -/
theorem negSignature_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    negSignature σ = fun e ↦ -σ e := rfl

@[simp, grind =]
theorem negSignature_apply {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (e : G.edgeSet) :
    negSignature σ e = -σ e := rfl

@[simp, grind =]
theorem negSignature_get {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v : V} (h : G.Adj u v) :
    (negSignature σ).get u v h = -σ.get u v h := rfl

/-- Double negation of a signature is the identity. -/
@[simp, grind =]
theorem negSignature_negSignature {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    negSignature (negSignature σ) = σ := by
  funext e; simp

/-- The sign of a walk `w` in `(G, -σ)` equals `(-1) ^ w.length * w.sign σ`. -/
theorem Walk.sign_negSignature {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) {u v : V}
    (w : G.Walk u v) : w.sign (negSignature σ) = (-1 : ℤˣ) ^ w.length * w.sign σ := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, negSignature_get, ih,
      SimpleGraph.Walk.length_cons, pow_succ']
    calc
      -σ.get a b hab * ((-1 : ℤˣ) ^ p.length * p.sign σ)
        = ((-1 : ℤˣ) * σ.get a b hab) * ((-1 : ℤˣ) ^ p.length * p.sign σ) := by simp
      _ = (-1 : ℤˣ) * (-1 : ℤˣ) ^ p.length * (σ.get a b hab * p.sign σ) := by ac_rfl

/-- Vertex switching commutes with signature negation. -/
theorem switchVertex_negSignature {G : SimpleGraph V} [DecidableEq V] (σ : G.EdgeLabeling ℤˣ)
    (v : V) : SimpleGraph.switchVertex (negSignature σ) v =
      negSignature (SimpleGraph.switchVertex σ v) := by
  funext e
  simp only [SimpleGraph.switchVertex_apply, negSignature_apply]
  split_ifs <;> simp

/-- Vertex-set switching commutes with signature negation. -/
theorem switchSet_negSignature {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (U : Finset V) :
    SimpleGraph.switchSet (negSignature σ) U = negSignature (SimpleGraph.switchSet σ U) := by
  classical
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [SimpleGraph.switchSet_get, negSignature_get]
  change (if u ∈ U ∧ v ∉ U ∨ v ∈ U ∧ u ∉ U then -(-σ.get u v h) else -σ.get u v h) =
    -(SimpleGraph.switchSet σ U).get u v h
  rw [SimpleGraph.switchSet_get]
  split_ifs <;> rfl

/-- Switching equivalence is preserved and reflected by signature negation. -/
theorem isSwitchingEquiv_negSignature_iff {G : SimpleGraph V} [DecidableEq V]
    {σ σ' : G.EdgeLabeling ℤˣ} :
    SimpleGraph.IsSwitchingEquiv (negSignature σ) (negSignature σ') ↔
      SimpleGraph.IsSwitchingEquiv σ σ' := by
  rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet,
    SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨U, ?_⟩, fun ⟨U, hU⟩ ↦ ⟨U, ?_⟩⟩
  · rw [switchSet_negSignature] at hU
    calc
      SimpleGraph.switchSet σ U = negSignature (negSignature (SimpleGraph.switchSet σ U)) := by
        simp
      _ = negSignature (negSignature σ') := by rw [hU]
      _ = σ' := by simp
  · rw [switchSet_negSignature, hU]

/-- The all-negative signature on a simple graph `G`, assigning `-1` to every edge. -/
def allNegativeSignature (G : SimpleGraph V) : G.EdgeLabeling ℤˣ :=
  negSignature (SimpleGraph.allPositiveSignature G)

/-- Definitional expansion of `allNegativeSignature`. -/
theorem allNegativeSignature_def (G : SimpleGraph V) :
    allNegativeSignature G = negSignature (SimpleGraph.allPositiveSignature G) := rfl

@[simp, grind =]
theorem allNegativeSignature_apply (G : SimpleGraph V) (e : G.edgeSet) :
    allNegativeSignature G e = -1 := rfl

@[simp, grind =]
theorem allNegativeSignature_get (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (allNegativeSignature G).get u v h = -1 := rfl

/-- Negating the all-negative signature yields the all-positive signature. -/
@[simp, grind =]
theorem negSignature_allNegative (G : SimpleGraph V) :
    negSignature (allNegativeSignature G) = SimpleGraph.allPositiveSignature G :=
  negSignature_negSignature (SimpleGraph.allPositiveSignature G)

/-- A signed graph `(G, σ)` is *antibalanced* if its negation `(G, -σ)` is balanced. -/
def IsAntibalanced {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : Prop :=
  SimpleGraph.IsBalanced (negSignature σ)

/-- Definitional expansion of `IsAntibalanced`. -/
theorem isAntibalanced_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    IsAntibalanced σ ↔ SimpleGraph.IsBalanced (negSignature σ) := Iff.rfl

private lemma int_units_self_mul (x : ℤˣ) : x * x = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

/-- A signed graph `(G, σ)` is antibalanced if and only if every cycle `c` has sign
`(-1) ^ c.length` (positive on even cycles and negative on odd cycles). -/
theorem isAntibalanced_iff_cycle_sign {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} :
    IsAntibalanced σ ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → c.sign σ = (-1 : ℤˣ) ^ c.length := by
  rw [isAntibalanced_def, SimpleGraph.isBalanced_def]
  refine forall_congr' fun u ↦ forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [Walk.sign_negSignature]
  have hsq : ((-1 : ℤˣ) ^ c.length) * ((-1 : ℤˣ) ^ c.length) = 1 :=
    int_units_self_mul ((-1 : ℤˣ) ^ c.length)
  constructor
  · intro h
    calc
      c.sign σ = ((-1 : ℤˣ) ^ c.length * (-1 : ℤˣ) ^ c.length) * c.sign σ := by rw [hsq, one_mul]
      _ = (-1 : ℤˣ) ^ c.length * ((-1 : ℤˣ) ^ c.length * c.sign σ) := by ac_rfl
      _ = (-1 : ℤˣ) ^ c.length := by rw [h, mul_one]
  · intro h
    rw [h, hsq]

/-- The all-negative signed graph `(G, -)` is antibalanced. -/
theorem isAntibalanced_allNegative (G : SimpleGraph V) :
    IsAntibalanced (allNegativeSignature G) := by
  rw [isAntibalanced_def, negSignature_allNegative]
  exact SimpleGraph.isBalanced_allPositive G

/-- Switching-equivalent signatures have the same balance state. -/
theorem IsSwitchingEquiv.isBalanced_iff {G : SimpleGraph V} [DecidableEq V]
    {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    SimpleGraph.IsBalanced σ ↔ SimpleGraph.IsBalanced σ' := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  exact (SimpleGraph.isBalanced_switchSet_iff σ U).symm

/-- Switching-equivalent signatures have the same antibalance state. -/
theorem IsSwitchingEquiv.isAntibalanced_iff {G : SimpleGraph V} [DecidableEq V]
    {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    IsAntibalanced σ ↔ IsAntibalanced σ' :=
  IsSwitchingEquiv.isBalanced_iff (isSwitchingEquiv_negSignature_iff.mpr h)

private lemma closed_walk_sign_eq_one_of_isBalanced_aux {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (hbal : SimpleGraph.IsBalanced σ) :
    ∀ n : ℕ, ∀ {u : V} (w : G.Walk u u), w.length = n → w.sign σ = 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u w hlen
    cases w with
    | nil => rfl
    | @cons _ v _ huv p =>
      cases p with
      | nil => exact (G.ne_of_adj huv rfl).elim
      | @cons _ x _ hvx q =>
        by_cases hux : x = u
        · subst hux
          have hlen_q : q.length < n := by rw [← hlen]; simp
          have hq : q.sign σ = 1 := ih q.length hlen_q q rfl
          rw [SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_cons, hq, mul_one,
            EdgeLabeling.get_comm x v hvx]
          exact int_units_self_mul (σ.get x v hvx.symm)
        · set w₀ : G.Walk u u := .cons huv (.cons hvx q)
          by_cases hnodup : w₀.support.tail.Nodup
          · have hpath : w₀.tail.IsPath := by
              rw [SimpleGraph.Walk.isPath_def]; simpa [w₀] using hnodup
            have h3 : 3 ≤ w₀.length := by
              cases q with
              | nil => exact (hux rfl).elim
              | cons _ _ => simp [w₀]
            exact hbal w₀ (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hpath, h3⟩)
          · have htail_eq : w₀.support.tail = v :: x :: q.support.tail := by
              simp [w₀, SimpleGraph.Walk.support_cons]
            rw [htail_eq, List.nodup_cons] at hnodup
            push Not at hnodup
            by_cases hv_mem : v ∈ x :: q.support.tail
            · have hv_q : v ∈ q.support := by
                simp only [List.mem_cons] at hv_mem
                rcases hv_mem with hvx_eq | hv_tail
                · exact (G.ne_of_adj hvx hvx_eq).elim
                · exact List.mem_of_mem_tail hv_tail
              set q₁ := q.takeUntil v hv_q
              set q₂ := q.dropUntil v hv_q
              have hq_eq : q₁.append q₂ = q := q.take_spec hv_q
              have hq_len : q₁.length + q₂.length = q.length := by
                rw [← SimpleGraph.Walk.length_append, hq_eq]
              have hq_sign : q.sign σ = q₁.sign σ * q₂.sign σ := by
                rw [← hq_eq, SimpleGraph.Walk.sign_append]
              set c₁ : G.Walk v v := .cons hvx q₁
              set c₂ : G.Walk u u := .cons huv q₂
              have hq₂_pos : 0 < q₂.length := by
                cases q₂ with
                | nil => exact (G.ne_of_adj huv rfl).elim
                | cons _ _ => simp
              have hw₀_len : n = q.length + 2 := by
                rw [← hlen]; simp [w₀, Nat.add_assoc]
              have hc₁_len : c₁.length < n := by
                simp only [c₁, SimpleGraph.Walk.length_cons]; omega
              have hc₂_len : c₂.length < n := by
                simp only [c₂, SimpleGraph.Walk.length_cons]; omega
              have hs₁ : c₁.sign σ = 1 := ih c₁.length hc₁_len c₁ rfl
              have hs₂ : c₂.sign σ = 1 := ih c₂.length hc₂_len c₂ rfl
              simp only [c₁, c₂, SimpleGraph.Walk.sign_cons] at hs₁ hs₂
              change σ.get u v huv * (σ.get v x hvx * q.sign σ) = 1
              rw [hq_sign]
              calc
                σ.get u v huv * (σ.get v x hvx * (q₁.sign σ * q₂.sign σ))
                  = (σ.get v x hvx * q₁.sign σ) * (σ.get u v huv * q₂.sign σ) := by ac_rfl
                _ = 1 * 1 := by rw [hs₁, hs₂]
                _ = 1 := mul_one 1
            · have hnodup' := hnodup hv_mem
              set r : G.Walk v u := .cons hvx q
              have hr_sup : r.support = v :: x :: q.support.tail := by cases q <;> rfl
              have hr_not_nodup : ¬ r.support.Nodup := by
                rw [hr_sup, List.nodup_cons]; exact fun h ↦ hnodup' h.2
              have hr_decomp : ∀ {a b : V} (p : G.Walk a b), ¬ p.support.Nodup →
                  ∃ (z : V) (p₁ : G.Walk a z) (c : G.Walk z z) (p₂ : G.Walk z b),
                    0 < c.length ∧ p = p₁.append (c.append p₂) := by
                intro a b p hp
                induction p with
                | nil => simp at hp
                | @cons a₁ a₂ b' ha₁₂ p' ihp =>
                  rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
                  push Not at hp
                  by_cases ha₁ : a₁ ∈ p'.support
                  · refine ⟨a₁, .nil, .cons ha₁₂ (p'.takeUntil a₁ ha₁),
                      p'.dropUntil a₁ ha₁, by simp, ?_⟩
                    simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.cons_append]
                    congr 1; exact (p'.take_spec ha₁).symm
                  · obtain ⟨z, p₁, c, p₂, hc_pos, hp'_eq⟩ := ihp (hp ha₁)
                    exact ⟨z, .cons ha₁₂ p₁, c, p₂, hc_pos, by simp [hp'_eq]⟩
              obtain ⟨z, r₁, c, r₂, hc_pos, hr_eq⟩ := hr_decomp r hr_not_nodup
              have hr_len : r.length = r₁.length + c.length + r₂.length := by
                rw [hr_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
                  Nat.add_assoc]
              have hr_sign : r.sign σ = r₁.sign σ * c.sign σ * r₂.sign σ := by
                rw [hr_eq, SimpleGraph.Walk.sign_append, SimpleGraph.Walk.sign_append, mul_assoc]
              have hw_len : n = r.length + 1 := by
                rw [← hlen]; simp [w₀, r]
              have hc_sign : c.sign σ = 1 := ih c.length (by omega) c rfl
              set w' : G.Walk u u := .cons huv (r₁.append r₂)
              have hw'_sign : w'.sign σ = 1 := by
                refine ih w'.length ?_ w' rfl
                simp only [w', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
                omega
              simp only [w', SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_append] at hw'_sign
              change σ.get u v huv * r.sign σ = 1
              rw [hr_sign, hc_sign, mul_one, ← hw'_sign]

/-- In a balanced signed graph, every closed walk has sign `+1`. -/
theorem IsBalanced.closed_walk_sign_eq_one {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (hbal : SimpleGraph.IsBalanced σ) {u : V} (w : G.Walk u u) : w.sign σ = 1 :=
  closed_walk_sign_eq_one_of_isBalanced_aux hbal w.length w rfl

/-- **Harary–Zaslavsky Switching Characterization of Balance**: a finite signed graph `(G, σ)` is
balanced if and only if `σ` is switching equivalent to the all-positive signature. -/
theorem isBalanced_iff_isSwitchingEquiv_allPositive [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} :
    SimpleGraph.IsBalanced σ ↔
      SimpleGraph.IsSwitchingEquiv σ (SimpleGraph.allPositiveSignature G) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro hbal
    let rep : G.ConnectedComponent → V := fun K ↦ K.exists_rep.choose
    have hrep : ∀ K : G.ConnectedComponent, G.connectedComponentMk (rep K) = K :=
      fun K ↦ K.exists_rep.choose_spec
    have hreach : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := fun v ↦
      SimpleGraph.ConnectedComponent.exact (hrep (G.connectedComponentMk v))
    let walkFromRep : ∀ v : V, G.Walk (rep (G.connectedComponentMk v)) v :=
      fun v ↦ (hreach v).some
    let pot : V → ℤˣ := fun v ↦ (walkFromRep v).sign σ
    have hpot_adj : ∀ {u v : V} (h : G.Adj u v), pot u * σ.get u v h = pot v := by
      intro u v h
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound ⟨h.toWalk⟩
      have hsign_copy : ∀ {a₁ a₂ b : V} (ha : a₁ = a₂) (w : G.Walk a₁ b),
          (w.copy ha rfl).sign σ = w.sign σ := by
        intro a₁ a₂ b ha w; subst ha; rfl
      let wu : G.Walk (rep (G.connectedComponentMk v)) u :=
        (walkFromRep u).copy (congrArg rep hcomp) rfl
      have hwu_sign : wu.sign σ = pot u := hsign_copy (congrArg rep hcomp) (walkFromRep u)
      let closed : G.Walk (rep (G.connectedComponentMk v)) (rep (G.connectedComponentMk v)) :=
        (wu.append h.toWalk).append (walkFromRep v).reverse
      have hcl : closed.sign σ = 1 := IsBalanced.closed_walk_sign_eq_one hbal closed
      simp only [closed, SimpleGraph.Walk.sign_append, SimpleGraph.Walk.sign_reverse,
        SimpleGraph.Walk.sign_cons, SimpleGraph.Walk.sign_nil, mul_one, hwu_sign] at hcl
      calc
        pot u * σ.get u v h
          = (pot u * σ.get u v h) * ((walkFromRep v).sign σ * (walkFromRep v).sign σ) := by
            rw [int_units_self_mul, mul_one]
        _ = ((pot u * σ.get u v h) * (walkFromRep v).sign σ) * pot v := by
            dsimp only [pot]; ac_rfl
        _ = pot v := by rw [hcl, one_mul]
    let U : Finset V := Finset.univ.filter fun v ↦ pot v = -1
    rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
    refine ⟨U, EdgeLabeling.ext_get fun u v h ↦ ?_⟩
    rw [SimpleGraph.switchSet_get, SimpleGraph.allPositiveSignature_get]
    have hrel := hpot_adj h
    rcases Int.units_eq_one_or (pot u) with hu | hu <;>
      rcases Int.units_eq_one_or (pot v) with hv | hv <;>
      rcases Int.units_eq_one_or (σ.get u v h) with hσ | hσ <;>
      simp [U, hu, hv, hσ] at hrel ⊢
  · intro hsw
    exact (IsSwitchingEquiv.isBalanced_iff hsw).mpr (SimpleGraph.isBalanced_allPositive G)

/-- **Harary–Zaslavsky Switching Characterization of Antibalance**: a finite signed graph `(G, σ)`
is antibalanced if and only if `σ` is switching equivalent to the all-negative signature. -/
theorem isAntibalanced_iff_isSwitchingEquiv_allNegative [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} :
    IsAntibalanced σ ↔ SimpleGraph.IsSwitchingEquiv σ (allNegativeSignature G) := by
  rw [isAntibalanced_def, isBalanced_iff_isSwitchingEquiv_allPositive,
    ← negSignature_allNegative G, isSwitchingEquiv_negSignature_iff]

end NegationAndAntibalance

/-! ### 2. Subgraph Restrictions, Signed Isomorphisms, and Frustration Invariants -/

section RestrictionsAndFrustration

variable {V W : Type*}

/-- Restriction of a signature `σ` on `G` to the edge-deleted subgraph `G.deleteEdges s`. -/
def restrictDeleteEdges {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set (Sym2 V)) :
    (G.deleteEdges s).EdgeLabeling ℤˣ :=
  fun e ↦ σ ⟨e.1, SimpleGraph.edgeSet_mono (G.deleteEdges_le s) e.2⟩

/-- Definitional expansion of `restrictDeleteEdges`. -/
theorem restrictDeleteEdges_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set (Sym2 V)) :
    restrictDeleteEdges σ s =
      fun e ↦ σ ⟨e.1, SimpleGraph.edgeSet_mono (G.deleteEdges_le s) e.2⟩ := rfl

@[simp, grind =]
theorem restrictDeleteEdges_get {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set (Sym2 V))
    {u v : V} (h : (G.deleteEdges s).Adj u v) :
    (restrictDeleteEdges σ s).get u v h = σ.get u v (SimpleGraph.deleteEdges_adj.mp h).1 := rfl

/-- Restriction of a signature `σ` on `G` to the induced subgraph `G.induce s`. -/
def restrictInduce {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set V) :
    (G.induce s).EdgeLabeling ℤˣ :=
  σ.pullback (SimpleGraph.Embedding.induce s).toHom

/-- Definitional expansion of `restrictInduce`. -/
theorem restrictInduce_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set V) :
    restrictInduce σ s = σ.pullback (SimpleGraph.Embedding.induce s).toHom := rfl

@[simp, grind =]
theorem restrictInduce_get {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) (s : Set V)
    {u v : s} (h : (G.induce s).Adj u v) :
    (restrictInduce σ s).get u v h = σ.get u.1 v.1 h := rfl

/-- An isomorphism between two signed graphs `(G, σ)` and `(H, τ)`, consisting of a graph
isomorphism `toIso : G ≃g H` that preserves all edge signs. -/
@[ext]
structure SignedIso {G : SimpleGraph V} {H : SimpleGraph W}
    (σ : G.EdgeLabeling ℤˣ) (τ : H.EdgeLabeling ℤˣ) where
  /-- The underlying graph isomorphism `G ≃g H`. -/
  toIso : G ≃g H
  /-- Preservation of edge signs along `toIso`. -/
  map_sign : ∀ ⦃u v : V⦄ (h : G.Adj u v),
    τ.get (toIso u) (toIso v) (toIso.map_rel_iff.mpr h) = σ.get u v h

/-- Identity signed isomorphism on `(G, σ)`. -/
def SignedIso.refl {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : SignedIso σ σ where
  toIso := SimpleGraph.Iso.refl
  map_sign := by intro _ _ _; rfl

/-- Inverse of a signed isomorphism. -/
def SignedIso.symm {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) : SignedIso τ σ where
  toIso := φ.toIso.symm
  map_sign := by
    intro u v h
    have h' : G.Adj (φ.toIso.symm u) (φ.toIso.symm v) := φ.toIso.symm.map_rel_iff.mpr h
    have heq := φ.map_sign h'
    simp only [RelIso.apply_symm_apply] at heq
    exact heq.symm

/-- Composition of signed isomorphisms. -/
def SignedIso.trans {U : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} {υ : K.EdgeLabeling ℤˣ}
    (φ : SignedIso σ τ) (ψ : SignedIso τ υ) : SignedIso σ υ where
  toIso := φ.toIso.trans ψ.toIso
  map_sign := by
    intro u v h
    exact (ψ.map_sign (φ.toIso.map_rel_iff.mpr h)).trans (φ.map_sign h)

private lemma walk_sign_map_signedIso {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ)
    {u v : V} (w : G.Walk u v) : (w.map φ.toIso.toHom).sign τ = w.sign σ := by
  induction w with
  | nil => rfl
  | cons h p ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons, ih]
    congr 1
    exact φ.map_sign h

private lemma isBalanced_of_signedIso {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ)
    (h₂ : SimpleGraph.IsBalanced τ) : SimpleGraph.IsBalanced σ := by
  intro u c hc
  rw [← walk_sign_map_signedIso φ c]
  exact h₂ (c.map φ.toIso.toHom)
    ((SimpleGraph.Walk.isCycle_map_iff_of_injective φ.toIso.injective).mpr hc)

/-- Signed graph isomorphisms preserve and reflect balance. -/
theorem SignedIso.isBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) :
    SimpleGraph.IsBalanced σ ↔ SimpleGraph.IsBalanced τ :=
  ⟨isBalanced_of_signedIso φ.symm, isBalanced_of_signedIso φ⟩

/-- Signed graph isomorphisms preserve and reflect antibalance. -/
theorem SignedIso.isAntibalanced_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) :
    IsAntibalanced σ ↔ IsAntibalanced τ :=
  SignedIso.isBalanced_iff { toIso := φ.toIso, map_sign := fun _ _ h ↦ by simp [φ.map_sign h] }

/-- Signed graph isomorphisms preserve and reflect switching equivalence. -/
theorem SignedIso.isSwitchingEquiv_iff [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ σ' : G.EdgeLabeling ℤˣ} {τ τ' : H.EdgeLabeling ℤˣ}
    (φ : SignedIso σ τ) (φ' : SignedIso σ' τ') (hiso : φ.toIso = φ'.toIso) :
    SimpleGraph.IsSwitchingEquiv σ σ' ↔ SimpleGraph.IsSwitchingEquiv τ τ' := by
  rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet,
    SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨U.map φ.toIso.toEquiv.toEmbedding, EdgeLabeling.ext_get fun x y hxy ↦ ?_⟩
    classical
    obtain ⟨u, rfl⟩ := φ.toIso.surjective x
    obtain ⟨v, rfl⟩ := φ.toIso.surjective y
    have huv : G.Adj u v := φ.toIso.map_rel_iff.mp hxy
    have hget' := φ'.map_sign huv
    simp only [← hiso] at hget'
    rw [hget', SimpleGraph.switchSet_get, SimpleGraph.switchSet_get, φ.map_sign huv]
    have hmem : ∀ z : V, φ.toIso z ∈ U.map φ.toIso.toEquiv.toEmbedding ↔ z ∈ U := by
      intro z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ (φ.toIso.injective hwz) ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso; apply h₂
      rcases h₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hmem u).mp h1, fun h ↦ h2 ((hmem v).mpr h)⟩
      · right; exact ⟨(hmem v).mp h1, fun h ↦ h2 ((hmem u).mpr h)⟩
    · exfalso; apply h₁
      rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hmem u).mpr h1, fun h ↦ h2 ((hmem v).mp h)⟩
      · right; exact ⟨(hmem v).mpr h1, fun h ↦ h2 ((hmem u).mp h)⟩
    · rfl
  · rintro ⟨U, rfl⟩
    refine ⟨U.map φ.toIso.symm.toEquiv.toEmbedding, EdgeLabeling.ext_get fun u v huv ↦ ?_⟩
    classical
    have hget' := (φ'.map_sign huv).symm
    simp only [← hiso] at hget'
    rw [hget', SimpleGraph.switchSet_get, SimpleGraph.switchSet_get, ← φ.map_sign huv]
    have hmem : ∀ z : V, z ∈ U.map φ.toIso.symm.toEquiv.toEmbedding ↔ φ.toIso z ∈ U := by
      intro z
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ by simp [hw],
        fun hz ↦ ⟨φ.toIso z, hz, φ.toIso.symm_apply_apply z⟩⟩
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso; apply h₂
      rcases h₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hmem u).mp h1, fun h ↦ h2 ((hmem v).mpr h)⟩
      · right; exact ⟨(hmem v).mp h1, fun h ↦ h2 ((hmem u).mpr h)⟩
    · exfalso; apply h₁
      rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨(hmem u).mpr h1, fun h ↦ h2 ((hmem v).mp h)⟩
      · right; exact ⟨(hmem v).mpr h1, fun h ↦ h2 ((hmem u).mp h)⟩
    · rfl

/-- The *frustration index* `frustrationIndex σ` ($\ell(\Sigma)$) of a signed graph `(G, σ)`,
defined as the minimum cardinality of a finite edge set `F` whose deletion leaves a balanced signed
graph. -/
noncomputable def frustrationIndex {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 V),
    SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) ∧ F.card = k}

/-- Definitional expansion of `frustrationIndex`. -/
theorem frustrationIndex_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex σ =
      sInf {k : ℕ | ∃ F : Finset (Sym2 V),
        SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) ∧ F.card = k} := rfl

private lemma isBalanced_edgeless {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (hedgeless : G = ⊥) : SimpleGraph.IsBalanced σ := by
  intro u c hc
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | cons h _ => rw [hedgeless] at h; exact False.elim h

private lemma frustrationIndex_set_nonempty [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    {k : ℕ | ∃ F : Finset (Sym2 V),
      SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) ∧ F.card = k}.Nonempty := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, ?_, rfl⟩
  apply isBalanced_edgeless
  simp

/-- Attainability of the frustration index: there exists `F ⊆ G.edgeFinset` of cardinality
`frustrationIndex σ` whose deletion balances `(G, σ)`. -/
theorem exists_frustrationIndex [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) ∧
      F.card = frustrationIndex σ := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨F₀, hbal₀, hcard₀⟩ := Nat.sInf_mem (frustrationIndex_set_nonempty σ)
  let F : Finset (Sym2 V) := F₀ ∩ G.edgeFinset
  have hdel_eq : G.deleteEdges (F : Set (Sym2 V)) = G.deleteEdges (F₀ : Set (Sym2 V)) := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F, Finset.mem_inter,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact and_congr_right fun huv ↦ by simp [huv]
  have hbal : SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) := by
    let φ : SignedIso (restrictDeleteEdges σ (F : Set (Sym2 V)))
        (restrictDeleteEdges σ (F₀ : Set (Sym2 V))) :=
      { toIso := { toEquiv := Equiv.refl V, map_rel_iff' := by intro a b; simp [hdel_eq] }
        map_sign := fun _ _ _ ↦ rfl }
    exact φ.isBalanced_iff.mpr hbal₀
  have hle₁ : F.card ≤ F₀.card := Finset.card_le_card Finset.inter_subset_left
  have hle₂ : frustrationIndex σ ≤ F.card := Nat.sInf_le ⟨F, hbal, rfl⟩
  have hcard_le : F.card ≤ frustrationIndex σ := hle₁.trans (hcard₀ ▸ le_rfl)
  refine ⟨F, ?_, hbal, Nat.le_antisymm hcard_le hle₂⟩
  intro e he
  exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_inter.mp he).2

/-- Upper bound on `frustrationIndex σ` from any balancing edge deletion set `F`. -/
theorem frustrationIndex_le_of_isBalanced {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {F : Finset (Sym2 V)}
    (hbal : SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V)))) :
    frustrationIndex σ ≤ F.card :=
  Nat.sInf_le ⟨F, hbal, rfl⟩

/-- Characterization of `frustrationIndex` restricted to subsets of `G.edgeSet`. -/
theorem frustrationIndex_eq_sInf_edgeSet [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex σ =
      sInf {k : ℕ | ∃ F : Finset G.edgeSet,
        SimpleGraph.IsBalanced (restrictDeleteEdges σ (Subtype.val '' (F : Set G.edgeSet))) ∧
        F.card = k} := by
  classical
  have to_sub_img : ∀ {F : Finset (Sym2 V)}, (F : Set (Sym2 V)) ⊆ G.edgeSet →
      Subtype.val '' ((F.subtype (· ∈ G.edgeSet)) : Set G.edgeSet) = (F : Set (Sym2 V)) := by
    intro F hFsub
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hF, he⟩ ↦ he ▸ hF, fun hF ↦ ⟨e, hFsub hF, hF, rfl⟩⟩
  apply le_antisymm
  · apply le_csInf
    · obtain ⟨F, hFsub, hbal, _⟩ := exists_frustrationIndex σ
      refine ⟨(F.subtype (· ∈ G.edgeSet)).card, F.subtype (· ∈ G.edgeSet), ?_, rfl⟩
      rw [to_sub_img hFsub]
      exact hbal
    · rintro k ⟨F', hbal, rfl⟩
      let F : Finset (Sym2 V) := F'.map ⟨Subtype.val, Subtype.val_injective⟩
      have himg : (F : Set (Sym2 V)) = Subtype.val '' (F' : Set G.edgeSet) := by
        ext e; simp [F]
      rw [← himg] at hbal
      exact (frustrationIndex_le_of_isBalanced σ hbal).trans (by simp [F])
  · obtain ⟨F, hFsub, hbal, hcard⟩ := exists_frustrationIndex σ
    let F' : Finset G.edgeSet := F.subtype (· ∈ G.edgeSet)
    have hcard' : F'.card = F.card :=
      (Finset.card_subtype _ _).trans (by rw [Finset.filter_true_of_mem fun e he ↦ hFsub he])
    have hmem : F'.card ∈ {k : ℕ | ∃ F'' : Finset G.edgeSet,
        SimpleGraph.IsBalanced (restrictDeleteEdges σ (Subtype.val '' (F'' : Set G.edgeSet))) ∧
        F''.card = k} := ⟨F', by rw [to_sub_img hFsub]; exact hbal, rfl⟩
    calc
      sInf {k : ℕ | ∃ F'' : Finset G.edgeSet,
          SimpleGraph.IsBalanced (restrictDeleteEdges σ (Subtype.val '' (F'' : Set G.edgeSet))) ∧
          F''.card = k} ≤ F'.card := Nat.sInf_le hmem
      _ = F.card := hcard'
      _ = frustrationIndex σ := hcard

/-- A finite signed graph has frustration index `0` if and only if it is balanced. -/
theorem frustrationIndex_eq_zero_iff [Finite V] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} :
    frustrationIndex σ = 0 ↔ SimpleGraph.IsBalanced σ := by
  constructor
  · intro h0
    obtain ⟨F, -, hbal, hcard⟩ := exists_frustrationIndex σ
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    let φ : SignedIso σ (restrictDeleteEdges σ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) :=
      { toIso := { toEquiv := Equiv.refl V, map_rel_iff' := by intro a b; simp }
        map_sign := fun _ _ _ ↦ rfl }
    exact φ.isBalanced_iff.mpr hbal
  · intro hbal
    apply Nat.eq_zero_of_le_zero
    have hbal' :
        SimpleGraph.IsBalanced (restrictDeleteEdges σ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) := by
      let φ : SignedIso (restrictDeleteEdges σ ((∅ : Finset (Sym2 V)) : Set (Sym2 V))) σ :=
        { toIso := { toEquiv := Equiv.refl V, map_rel_iff' := by intro a b; simp }
          map_sign := fun _ _ _ ↦ rfl }
      exact φ.isBalanced_iff.mpr hbal
    simpa using frustrationIndex_le_of_isBalanced σ hbal'

private lemma restrictDeleteEdges_switchSet {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (U : Finset V) (s : Set (Sym2 V)) :
    restrictDeleteEdges (SimpleGraph.switchSet σ U) s =
      SimpleGraph.switchSet (restrictDeleteEdges σ s) U := by
  classical
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [restrictDeleteEdges_get, SimpleGraph.switchSet_get, SimpleGraph.switchSet_get,
    restrictDeleteEdges_get]

/-- **Harary–Zaslavsky Frustration Formula**: the frustration index equals the minimum number of
negative edges over all vertex-set switchings of `σ`. -/
theorem frustrationIndex_eq_sInf_negEdgeCount_switchSet [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    frustrationIndex σ =
      sInf {k : ℕ | ∃ U : Finset V, SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U) = k} := by
  classical
  apply le_antisymm
  · apply le_csInf
    · exact ⟨SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ ∅), ∅, rfl⟩
    · rintro k ⟨U, rfl⟩
      set τ := SimpleGraph.switchSet σ U
      let F := SimpleGraph.negEdgeFinset τ
      have hbal_τ : SimpleGraph.IsBalanced (restrictDeleteEdges τ (F : Set (Sym2 V))) := by
        have hallpos : restrictDeleteEdges τ (F : Set (Sym2 V)) =
            SimpleGraph.allPositiveSignature (G.deleteEdges (F : Set (Sym2 V))) := by
          refine EdgeLabeling.ext_get fun u v h ↦ ?_
          rw [restrictDeleteEdges_get, SimpleGraph.allPositiveSignature_get]
          obtain ⟨hadj, hnotmem⟩ := SimpleGraph.deleteEdges_adj.mp h
          rw [Finset.mem_coe, SimpleGraph.sym2_mem_negEdgeFinset_iff] at hnotmem
          rcases Int.units_eq_one_or (τ.get u v hadj) with h1 | hneg
          · exact h1
          · exact (hnotmem ⟨hadj, hneg⟩).elim
        rw [hallpos]
        exact SimpleGraph.isBalanced_allPositive _
      have hbal_σ : SimpleGraph.IsBalanced (restrictDeleteEdges σ (F : Set (Sym2 V))) := by
        rw [restrictDeleteEdges_switchSet σ U (F : Set (Sym2 V))] at hbal_τ
        exact (SimpleGraph.isBalanced_switchSet_iff _ U).mp hbal_τ
      exact frustrationIndex_le_of_isBalanced σ hbal_σ
  · obtain ⟨F, hFsub, hbal, hcard⟩ := exists_frustrationIndex σ
    have hsw := isBalanced_iff_isSwitchingEquiv_allPositive.mp hbal
    obtain ⟨U, hU⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
    have hneg_sub : SimpleGraph.negEdgeFinset (SimpleGraph.switchSet σ U) ⊆ F := by
      intro e he
      rw [SimpleGraph.mem_negEdgeFinset_iff] at he
      obtain ⟨heG, hneg⟩ := he
      by_contra heF
      have he_del : e ∈ (G.deleteEdges (F : Set (Sym2 V))).edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨heG, heF⟩
      have hval : SimpleGraph.switchSet (restrictDeleteEdges σ (F : Set (Sym2 V))) U
          ⟨e, he_del⟩ = 1 := by
        rw [hU, SimpleGraph.allPositiveSignature_apply]
      have hval2 : SimpleGraph.switchSet (restrictDeleteEdges σ (F : Set (Sym2 V))) U ⟨e, he_del⟩ =
          SimpleGraph.switchSet σ U ⟨e, heG⟩ := by
        rw [← restrictDeleteEdges_switchSet]; rfl
      rw [hval2, hneg] at hval
      exact absurd hval (by decide)
    have hle : SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U) ≤ F.card :=
      Finset.card_le_card hneg_sub
    have hmem : SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U) ∈
        {k : ℕ | ∃ U' : Finset V, SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U') = k} :=
      ⟨U, rfl⟩
    exact (Nat.sInf_le hmem).trans (hcard ▸ hle)

/-- Attainability of the Harary–Zaslavsky frustration switching minimum. -/
theorem exists_switchSet_negEdgeCount_eq_frustrationIndex [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    ∃ U : Finset V, SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U) = frustrationIndex σ := by
  have hne : {k : ℕ | ∃ U : Finset V,
      SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ U) = k}.Nonempty :=
    ⟨SimpleGraph.negEdgeCount (SimpleGraph.switchSet σ ∅), ∅, rfl⟩
  rw [frustrationIndex_eq_sInf_negEdgeCount_switchSet]
  exact Nat.sInf_mem hne

/-- Switching-equivalent signatures have equal frustration index. -/
theorem IsSwitchingEquiv.frustrationIndex_eq [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    frustrationIndex σ = frustrationIndex σ' := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  simp only [frustrationIndex_def]
  congr 1
  ext k
  refine exists_congr fun F ↦ and_congr_left fun _ ↦ ?_
  rw [restrictDeleteEdges_switchSet, SimpleGraph.isBalanced_switchSet_iff]

private lemma frustrationIndex_le_of_signedIso [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (ψ : SignedIso σ τ) :
    frustrationIndex σ ≤ frustrationIndex τ := by
  obtain ⟨F₂, -, hbal₂, hcard₂⟩ := exists_frustrationIndex τ
  let emb : Sym2 W ↪ Sym2 V :=
    ⟨Sym2.map ψ.toIso.symm, Sym2.map.injective ψ.toIso.symm.injective⟩
  let F₁ : Finset (Sym2 V) := F₂.map emb
  have hbal₁ : SimpleGraph.IsBalanced (restrictDeleteEdges σ (F₁ : Set (Sym2 V))) := by
    let ψ' : SignedIso (restrictDeleteEdges σ (F₁ : Set (Sym2 V)))
        (restrictDeleteEdges τ (F₂ : Set (Sym2 W))) :=
      { toIso :=
          { toEquiv := ψ.toIso.toEquiv
            map_rel_iff' := by
              intro u v
              simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F₁, Finset.mem_map, emb,
                Function.Embedding.coeFn_mk]
              have hmap_iff : s(ψ.toIso u, ψ.toIso v) ∈ F₂ ↔
                  ∃ e ∈ F₂, Sym2.map ψ.toIso.symm e = s(u, v) := by
                constructor
                · intro hmem
                  refine ⟨s(ψ.toIso u, ψ.toIso v), hmem, ?_⟩
                  simp [RelIso.symm_apply_apply]
                · rintro ⟨e, he, heq⟩
                  have hmap : Sym2.map ψ.toIso (Sym2.map ψ.toIso.symm e) =
                      Sym2.map ψ.toIso s(u, v) := congrArg (Sym2.map ψ.toIso) heq
                  simp only [Sym2.map_map, Sym2.map_mk] at hmap
                  have hid : Sym2.map (ψ.toIso ∘ ψ.toIso.symm) e = e := by
                    rw [show (ψ.toIso ∘ ψ.toIso.symm) = id from funext ψ.toIso.apply_symm_apply,
                      Sym2.map_id]
                    rfl
                  rw [hid] at hmap
                  exact hmap ▸ he
              simp only [RelIso.coe_fn_toEquiv]
              rw [ψ.toIso.map_rel_iff, hmap_iff] }
        map_sign := fun u v h ↦ ψ.map_sign (SimpleGraph.deleteEdges_adj.mp h).1 }
    exact ψ'.isBalanced_iff.mpr hbal₂
  calc
    frustrationIndex σ ≤ F₁.card := frustrationIndex_le_of_isBalanced σ hbal₁
    _ = F₂.card := Finset.card_map emb
    _ = frustrationIndex τ := hcard₂

/-- Isomorphic signed graphs have equal frustration index. -/
theorem SignedIso.frustrationIndex_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) :
    frustrationIndex σ = frustrationIndex τ :=
  le_antisymm (frustrationIndex_le_of_signedIso φ) (frustrationIndex_le_of_signedIso φ.symm)

/-- The *frustration number* `frustrationNum σ` ($\nu(\Sigma)$) of a signed graph `(G, σ)`,
defined as the minimum cardinality of a vertex subset `U` whose removal leaves a balanced induced
subgraph. -/
noncomputable def frustrationNum {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) : ℕ :=
  sInf {k : ℕ | ∃ U : Finset V, SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ) ∧ U.card = k}

/-- Definitional expansion of `frustrationNum`. -/
theorem frustrationNum_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    frustrationNum σ =
      sInf {k : ℕ | ∃ U : Finset V,
        SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ) ∧ U.card = k} := rfl

private lemma frustrationNum_set_nonempty [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) :
    {k : ℕ | ∃ U : Finset V,
      SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ) ∧ U.card = k}.Nonempty := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
  intro u
  exact False.elim (by simpa using u.2)

/-- Attainability of the frustration number: there exists `U : Finset V` of cardinality
`frustrationNum σ` whose removal balances `(G, σ)`. -/
theorem exists_frustrationNum [Finite V] {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    ∃ U : Finset V, SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ) ∧
      U.card = frustrationNum σ :=
  Nat.sInf_mem (frustrationNum_set_nonempty σ)

/-- Upper bound on `frustrationNum σ` from any balancing vertex deletion set `U`. -/
theorem frustrationNum_le_of_isBalanced {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    {U : Finset V} (hbal : SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ)) :
    frustrationNum σ ≤ U.card :=
  Nat.sInf_le ⟨U, hbal, rfl⟩

/-- A finite signed graph has frustration number `0` if and only if it is balanced. -/
theorem frustrationNum_eq_zero_iff [Finite V] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} :
    frustrationNum σ = 0 ↔ SimpleGraph.IsBalanced σ := by
  constructor
  · intro h0
    obtain ⟨U, hbal, hcard⟩ := exists_frustrationNum σ
    rw [h0, Finset.card_eq_zero] at hcard
    subst hcard
    let φ : SignedIso σ (restrictInduce σ ((∅ : Finset V) : Set V)ᶜ) :=
      { toIso :=
          { toEquiv :=
              { toFun := fun v ↦ ⟨v, by simp⟩
                invFun := Subtype.val
                left_inv := fun _ ↦ rfl
                right_inv := fun ⟨_, _⟩ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        map_sign := fun _ _ _ ↦ rfl }
    exact φ.isBalanced_iff.mpr hbal
  · intro hbal
    apply Nat.eq_zero_of_le_zero
    have hbal' : SimpleGraph.IsBalanced (restrictInduce σ ((∅ : Finset V) : Set V)ᶜ) := by
      let φ : SignedIso (restrictInduce σ ((∅ : Finset V) : Set V)ᶜ) σ :=
        { toIso :=
            { toEquiv :=
                { toFun := Subtype.val
                  invFun := fun v ↦ ⟨v, by simp⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              map_rel_iff' := Iff.rfl }
          map_sign := fun _ _ _ ↦ rfl }
      exact φ.isBalanced_iff.mpr hbal
    simpa using frustrationNum_le_of_isBalanced σ hbal'

/-- For every finite signed graph, the frustration number is at most the frustration index
($\nu(\Sigma) \le \ell(\Sigma)$). -/
theorem frustrationNum_le_frustrationIndex [Finite V] {G : SimpleGraph V}
    (σ : G.EdgeLabeling ℤˣ) : frustrationNum σ ≤ frustrationIndex σ := by
  classical
  obtain ⟨F, -, hbal, hcard⟩ := exists_frustrationIndex σ
  let U : Finset V := F.image fun e ↦ e.out.1
  have hle_card : U.card ≤ F.card := Finset.card_image_le
  have hbal_U : SimpleGraph.IsBalanced (restrictInduce σ (U : Set V)ᶜ) := by
    intro u c hc
    let hom : G.induce (U : Set V)ᶜ →g G.deleteEdges (F : Set (Sym2 V)) :=
      { toFun := Subtype.val
        map_rel' := by
          intro x y hxy
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hxy, fun hmem ↦ ?_⟩
          have hout : s(x.1, y.1).out.1 ∈ s(x.1, y.1) := Sym2.out_fst_mem _
          rw [Sym2.mem_iff] at hout
          have houtU : s(x.1, y.1).out.1 ∈ U := Finset.mem_image.mpr ⟨s(x.1, y.1), hmem, rfl⟩
          rcases hout with h1 | h2
          · exact x.2 (h1 ▸ houtU)
          · exact y.2 (h2 ▸ houtU) }
    have hc' : (c.map hom).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hc
    have hsign_eq : ∀ {a b : ((U : Set V)ᶜ : Set V)} (w : (G.induce (U : Set V)ᶜ).Walk a b),
        (w.map hom).sign (restrictDeleteEdges σ (F : Set (Sym2 V))) =
          w.sign (restrictInduce σ (U : Set V)ᶜ) := by
      intro a b w
      induction w with
      | nil => rfl
      | cons h p ih => simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.sign_cons, ih]; rfl
    rw [← hsign_eq c]
    exact hbal (c.map hom) hc'
  calc
    frustrationNum σ ≤ U.card := frustrationNum_le_of_isBalanced σ hbal_U
    _ ≤ F.card := hle_card
    _ = frustrationIndex σ := hcard

private lemma restrictInduce_switchSet {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ)
    (S : Finset V) (s : Set V) [DecidablePred (· ∈ s)] :
    restrictInduce (SimpleGraph.switchSet σ S) s =
      SimpleGraph.switchSet (restrictInduce σ s) (S.subtype (· ∈ s)) := by
  classical
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  have h' : G.Adj u.1 v.1 := h
  rw [restrictInduce_get, SimpleGraph.switchSet_get (G := G.induce s),
    SimpleGraph.switchSet_get (G := G) (h := h'), restrictInduce_get]
  simp

/-- Switching-equivalent signatures have equal frustration number. -/
theorem IsSwitchingEquiv.frustrationNum_eq [DecidableEq V]
    {G : SimpleGraph V} {σ σ' : G.EdgeLabeling ℤˣ} (h : SimpleGraph.IsSwitchingEquiv σ σ') :
    frustrationNum σ = frustrationNum σ' := by
  classical
  obtain ⟨S, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp h
  simp only [frustrationNum_def]
  congr 1
  ext k
  refine exists_congr fun U ↦ and_congr_left fun _ ↦ ?_
  rw [restrictInduce_switchSet, SimpleGraph.isBalanced_switchSet_iff]

private lemma frustrationNum_le_of_signedIso [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (ψ : SignedIso σ τ) :
    frustrationNum σ ≤ frustrationNum τ := by
  obtain ⟨U₂, hbal₂, hcard₂⟩ := exists_frustrationNum τ
  let U₁ : Finset V := U₂.map ψ.toIso.symm.toEquiv.toEmbedding
  have hmem : ∀ v : V, v ∈ (U₁ : Set V)ᶜ ↔ ψ.toIso v ∈ (U₂ : Set W)ᶜ := by
    intro v
    simp only [Set.mem_compl_iff, Finset.mem_coe, U₁, Finset.mem_map, Equiv.toEmbedding_apply,
      RelIso.coe_fn_toEquiv]
    refine not_congr ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ by simp [hw],
      fun hv ↦ ⟨ψ.toIso v, hv, ψ.toIso.symm_apply_apply v⟩⟩
  let ψ' : SignedIso (restrictInduce σ (U₁ : Set V)ᶜ)
      (restrictInduce τ (U₂ : Set W)ᶜ) :=
    { toIso :=
        { toEquiv :=
            { toFun := fun v ↦ ⟨ψ.toIso v.1, (hmem v.1).mp v.2⟩
              invFun := fun w ↦ ⟨ψ.toIso.symm w.1, by
                rw [hmem, ψ.toIso.apply_symm_apply]; exact w.2⟩
              left_inv := fun v ↦ Subtype.ext (ψ.toIso.symm_apply_apply v.1)
              right_inv := fun w ↦ Subtype.ext (ψ.toIso.apply_symm_apply w.1) }
          map_rel_iff' := fun {a b} ↦ ψ.toIso.map_rel_iff }
      map_sign := fun u v h ↦ ψ.map_sign h }
  calc
    frustrationNum σ ≤ U₁.card := frustrationNum_le_of_isBalanced σ (ψ'.isBalanced_iff.mpr hbal₂)
    _ = U₂.card := Finset.card_map _
    _ = frustrationNum τ := hcard₂

/-- Isomorphic signed graphs have equal frustration number. -/
theorem SignedIso.frustrationNum_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {σ : G.EdgeLabeling ℤˣ} {τ : H.EdgeLabeling ℤˣ} (φ : SignedIso σ τ) :
    frustrationNum σ = frustrationNum τ :=
  le_antisymm (frustrationNum_le_of_signedIso φ) (frustrationNum_le_of_signedIso φ.symm)

end RestrictionsAndFrustration

/-! ### 3. Signed Adjacency Matrix, Signed Laplacian Matrix, and Switching Similarity -/

section SignedMatrices

variable {V : Type*}

/-- The *signed adjacency matrix* $A_\Sigma$ of `(G, σ)` over a ring `R`, with `(u, v)`-entry equal
to `σ(uv)` when `G.Adj u v` and `0` otherwise. -/
def signedAdjMatrix (R : Type*) [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : Matrix V V R :=
  Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0

/-- Definitional expansion of `signedAdjMatrix`. -/
theorem signedAdjMatrix_def (R : Type*) [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    signedAdjMatrix R σ =
      Matrix.of fun u v ↦ if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl

@[simp, grind =]
theorem signedAdjMatrix_apply (R : Type*) [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (u v : V) :
    signedAdjMatrix R σ u v = if h : G.Adj u v then ((σ.get u v h : ℤ) : R) else 0 := rfl

/-- On the all-positive signed graph, `signedAdjMatrix` agrees with `G.adjMatrix`. -/
@[simp, grind =]
theorem signedAdjMatrix_allPositive (R : Type*) [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedAdjMatrix R (SimpleGraph.allPositiveSignature G) = G.adjMatrix R := by
  ext u v
  simp only [signedAdjMatrix_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.allPositiveSignature_get, Units.val_one, Int.cast_one]
  split_ifs <;> rfl

/-- Negating the signature negates the signed adjacency matrix. -/
@[simp, grind =]
theorem signedAdjMatrix_negSignature (R : Type*) [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    signedAdjMatrix R (negSignature σ) = -signedAdjMatrix R σ := by
  ext u v
  simp only [signedAdjMatrix_apply, Matrix.neg_apply, negSignature_get, Units.val_neg, Int.cast_neg]
  split_ifs <;> simp

/-- On the all-negative signed graph, `signedAdjMatrix` is `-G.adjMatrix`. -/
@[simp, grind =]
theorem signedAdjMatrix_allNegative (R : Type*) [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signedAdjMatrix R (allNegativeSignature G) = -G.adjMatrix R := by
  rw [allNegativeSignature_def, signedAdjMatrix_negSignature, signedAdjMatrix_allPositive]

/-- Every signed adjacency matrix is symmetric. -/
theorem isSymm_signedAdjMatrix (R : Type*) [Ring R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : (signedAdjMatrix R σ).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, signedAdjMatrix_apply]
  by_cases h : G.Adj v u
  · have h' : G.Adj u v := h.symm
    simp [h, h', EdgeLabeling.get_comm u v h]
  · have h' : ¬ G.Adj u v := fun huv ↦ h huv.symm
    simp [h, h']

/-- Over `ℝ`, every signed adjacency matrix is Hermitian. -/
theorem isHermitian_signedAdjMatrix_real {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : (signedAdjMatrix ℝ σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_signedAdjMatrix ℝ σ

/-- The *signed Laplacian matrix* $L_\Sigma = D_G - A_\Sigma$ of a finite signed graph `(G, σ)`. -/
def signedLapMatrix (R : Type*) [Ring R] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : Matrix V V R :=
  G.degMatrix R - signedAdjMatrix R σ

/-- Definitional expansion of `signedLapMatrix`. -/
theorem signedLapMatrix_def (R : Type*) [Ring R] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    signedLapMatrix R σ = G.degMatrix R - signedAdjMatrix R σ := rfl

/-- On the all-positive signed graph, `signedLapMatrix` agrees with `G.lapMatrix`. -/
@[simp, grind =]
theorem signedLapMatrix_allPositive (R : Type*) [Ring R] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedLapMatrix R (SimpleGraph.allPositiveSignature G) = G.lapMatrix R := by
  rw [signedLapMatrix_def, signedAdjMatrix_allPositive, SimpleGraph.lapMatrix]

/-- Every signed Laplacian matrix is symmetric. -/
theorem isSymm_signedLapMatrix (R : Type*) [Ring R] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) : (signedLapMatrix R σ).IsSymm :=
  (G.isSymm_degMatrix R).sub (isSymm_signedAdjMatrix R σ)

/-- The diagonal *switching matrix* $S = \mathrm{diag}(s(v))$ associated with a sign potential
`s : V → ℤˣ`. -/
def switchingMatrix (R : Type*) [Ring R] [DecidableEq V] (s : V → ℤˣ) : Matrix V V R :=
  Matrix.diagonal fun v ↦ ((s v : ℤ) : R)

/-- Definitional expansion of `switchingMatrix`. -/
theorem switchingMatrix_def (R : Type*) [Ring R] [DecidableEq V] (s : V → ℤˣ) :
    switchingMatrix R s = Matrix.diagonal fun v ↦ ((s v : ℤ) : R) := rfl

@[simp, grind =]
theorem transpose_switchingMatrix (R : Type*) [Ring R] [DecidableEq V] (s : V → ℤˣ) :
    (switchingMatrix R s)ᵀ = switchingMatrix R s :=
  Matrix.diagonal_transpose _

/-- Every switching matrix is involutive: $S^2 = I$. -/
@[simp, grind =]
theorem switchingMatrix_mul_self (R : Type*) [Ring R] [Fintype V] [DecidableEq V] (s : V → ℤˣ) :
    switchingMatrix R s * switchingMatrix R s = 1 := by
  rw [switchingMatrix_def, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun v ↦ ((s v : ℤ) : R) * ((s v : ℤ) : R)) = fun _ ↦ (1 : R) := by
    funext v
    rcases Int.units_eq_one_or (s v) with h | h <;> simp [h]
  rw [hdiag, Matrix.diagonal_one]

/-- Sign potential `V → ℤˣ` corresponding to switching at a finite vertex subset `U` (`-1` on `U`
and `+1` outside `U`). -/
def switchSetSign [DecidableEq V] (U : Finset V) : V → ℤˣ :=
  fun v ↦ if v ∈ U then -1 else 1

@[simp, grind =]
theorem switchSetSign_apply [DecidableEq V] (U : Finset V) (v : V) :
    switchSetSign U v = if v ∈ U then -1 else 1 := rfl

/-- Switching the signature at `U` conjugates `signedAdjMatrix` by `switchingMatrix` of
`switchSetSign U`. -/
theorem signedAdjMatrix_switchSet (R : Type*) [Ring R] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (U : Finset V) :
    signedAdjMatrix R (SimpleGraph.switchSet σ U) =
      switchingMatrix R (switchSetSign U) * signedAdjMatrix R σ *
        switchingMatrix R (switchSetSign U) := by
  ext u v
  rw [switchingMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [signedAdjMatrix_apply, switchSetSign_apply]
  by_cases h : G.Adj u v
  · simp only [h, ↓reduceDIte]
    rw [SimpleGraph.switchSet_get]
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv]
  · simp [h]

/-- Over `ℝ`, two signatures `σ` and `σ'` on a finite graph `G` are switching equivalent if and only
if their signed adjacency matrices are conjugated by a diagonal `±1` switching matrix. -/
theorem isSwitchingEquiv_iff_exists_switchingMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ σ' : G.EdgeLabeling ℤˣ} :
    SimpleGraph.IsSwitchingEquiv σ σ' ↔
      ∃ s : V → ℤˣ,
        signedAdjMatrix ℝ σ' = switchingMatrix ℝ s * signedAdjMatrix ℝ σ * switchingMatrix ℝ s := by
  constructor
  · intro hsw
    obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
    exact ⟨switchSetSign U, signedAdjMatrix_switchSet ℝ σ U⟩
  · rintro ⟨s, hmat⟩
    let U : Finset V := Finset.univ.filter fun v ↦ s v = -1
    have hs_eq : switchSetSign U = s := by
      funext v
      rcases Int.units_eq_one_or (s v) with hv | hv <;> simp [U, hv]
    rw [← hs_eq, ← signedAdjMatrix_switchSet ℝ σ U] at hmat
    rw [SimpleGraph.isSwitchingEquiv_iff_exists_switchSet]
    refine ⟨U, EdgeLabeling.ext_get fun u v h ↦ ?_⟩
    have hentry := congr_fun (congr_fun hmat u) v
    simp only [signedAdjMatrix_apply, h, ↓reduceDIte] at hentry
    exact Units.ext (Int.cast_injective (α := ℝ) hentry.symm)

end SignedMatrices

end Papers.arxiv_1908_02001
