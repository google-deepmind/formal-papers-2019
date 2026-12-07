module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Han, Yoshiharu Kohayakawa, Shoham
   Letzter, Guilherme Oliveira Mota, Olaf Parczyk, "The size-Ramsey number of 3-uniform tight
   paths", arXiv:1907.08086v3 (submitted 2019; published in Advances in Combinatorics, 2021:5),
   https://arxiv.org/abs/1907.08086, DOI: https://doi.org/10.19086/aic.24581. Original paper
   copyright (c) 2019–2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sparse Pseudorandom Graphs and Alternating Long Paths

This module formalizes the sparse pseudorandom graph existence lemma and the alternating long-path
embedding lemma on finite simple graphs under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets`: property requiring every pair of disjoint
  vertex subsets of size at least $\varepsilon n$ to span at least one edge.
- `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets.of_iso`,
  `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets.mono_scale`,
  `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets.induce`,
  `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets.induce_mul`,
  `Papers.arxiv_1907_08086.HasEdgeBetweenLargeSets.induce_finset_mul`: isomorphism invariance
  and upward scale inheritance of `HasEdgeBetweenLargeSets` to induced subgraphs.
- `Papers.arxiv_1907_08086.exists_sparse_pseudorandom_graph`,
  `Papers.arxiv_1907_08086.exists_sparse_pseudorandom_graph'`,
  `Papers.arxiv_1907_08086.exists_sparse_pseudorandom_graph_forall_dec`: existence of bounded
  maximum degree graphs on $a n$ vertices satisfying `HasEdgeBetweenLargeSets`.
- `Papers.arxiv_1907_08086.IsAlternatingPath`,
  `Papers.arxiv_1907_08086.IsAlternatingPath.toPathGraphHom`,
  `Papers.arxiv_1907_08086.IsAlternatingPath.toPathGraphCopy`,
  `Papers.arxiv_1907_08086.IsAlternatingPath.toPathGraphEmbedding`: paths of $m$ vertices cycling
  periodically through $k + 1$ vertex classes and their associated `pathGraph` morphisms.
- `Papers.arxiv_1907_08086.exists_alternating_path_threshold`,
  `Papers.arxiv_1907_08086.exists_alternating_path_scale`: existence of alternating paths of
  length $m$ in graphs satisfying `HasEdgeBetweenLargeSets` across pairwise disjoint large sets.
- `Papers.arxiv_1907_08086.completeGraph_six_hasEdge_and_alternatingPath`: concrete non-vacuity
  witness on `Fin 6`.

## Source correspondence

`tight.tex` (`arXiv:1907.08086v3`, Section 2.2):
- Property `(P1_n)` (line 287): `HasEdgeBetweenLargeSets`,
  `hasEdgeBetweenLargeSets_iff_interedges_pos`, `HasEdgeBetweenLargeSets.induce_mul` (line 665).
- Lemma 3 (lines 281–289): `exists_sparse_pseudorandom_graph`,
  `exists_sparse_pseudorandom_graph'`, `exists_sparse_pseudorandom_graph_forall_dec`.
- Property `(P2_m)` (lines 300–304): `IsAlternatingPath`,
  `IsAlternatingPath.toPathGraphCopy`, `IsAlternatingPath.toPathGraphEmbedding`.
- Lemma 4 (lines 291–305): `exists_alternating_path_threshold`,
  `exists_alternating_path_scale`.

## Formalization notes

None.
-/

public section

open Finset SimpleGraph BigOperators

namespace Papers.arxiv_1907_08086

/-! ### 1. Property `(P1_n)`: Edges Between Large Disjoint Sets -/

/-- A simple graph $H$ satisfies the large-set edge property at density $\varepsilon$ and scale $n$
if every pair of disjoint finite vertex subsets $S, T$ each of cardinality at least $\varepsilon n$
contains an adjacent pair $u \in S$, $v \in T$. -/
@[expose]
def HasEdgeBetweenLargeSets {V : Type*} (H : SimpleGraph V) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ (S T : Finset V), Disjoint (S : Set V) (T : Set V) →
    ε * (n : ℝ) ≤ (#S : ℝ) → ε * (n : ℝ) ≤ (#T : ℝ) → ∃ u ∈ S, ∃ v ∈ T, H.Adj u v

/-- Definitional expansion of `HasEdgeBetweenLargeSets`. -/
theorem hasEdgeBetweenLargeSets_def {V : Type*} (H : SimpleGraph V) (ε : ℝ) (n : ℕ) :
    HasEdgeBetweenLargeSets H ε n =
      (∀ (S T : Finset V), Disjoint (S : Set V) (T : Set V) →
        ε * (n : ℝ) ≤ (#S : ℝ) → ε * (n : ℝ) ≤ (#T : ℝ) → ∃ u ∈ S, ∃ v ∈ T, H.Adj u v) :=
  rfl

/-- Logical characterization of `HasEdgeBetweenLargeSets`. -/
@[simp, grind =]
theorem hasEdgeBetweenLargeSets_iff {V : Type*} (H : SimpleGraph V) (ε : ℝ) (n : ℕ) :
    HasEdgeBetweenLargeSets H ε n ↔
      ∀ (S T : Finset V), Disjoint (S : Set V) (T : Set V) →
        ε * (n : ℝ) ≤ (#S : ℝ) → ε * (n : ℝ) ≤ (#T : ℝ) → ∃ u ∈ S, ∃ v ∈ T, H.Adj u v :=
  Iff.rfl

/-- Equivalence between `HasEdgeBetweenLargeSets` and positivity of `SimpleGraph.interedges`
cardinality on disjoint large subsets. -/
theorem hasEdgeBetweenLargeSets_iff_interedges_pos {V : Type*}
    (H : SimpleGraph V) [DecidableRel H.Adj] (ε : ℝ) (n : ℕ) :
    HasEdgeBetweenLargeSets H ε n ↔
      ∀ (S T : Finset V), Disjoint S T →
        ε * (n : ℝ) ≤ (#S : ℝ) → ε * (n : ℝ) ≤ (#T : ℝ) → 0 < #(H.interedges S T) := by
  classical
  rw [hasEdgeBetweenLargeSets_iff]
  constructor
  · intro h S T hdisj hS hT
    obtain ⟨u, hu, v, hv, hadj⟩ := h S T (Finset.disjoint_coe.mpr hdisj) hS hT
    exact Finset.card_pos.mpr ⟨(u, v), H.mk_mem_interedges_iff.mpr ⟨hu, hv, hadj⟩⟩
  · intro h S T hdisj hS hT
    have hpos := h S T (Finset.disjoint_coe.mp hdisj) hS hT
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_pos.mp hpos
    rcases H.mk_mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
    exact ⟨u, hu, v, hv, hadj⟩

/-- Transport of `HasEdgeBetweenLargeSets` along a graph isomorphism. -/
theorem HasEdgeBetweenLargeSets.of_iso {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {ε : ℝ} {n : ℕ} (hH : HasEdgeBetweenLargeSets H ε n) (e : H ≃g G) :
    HasEdgeBetweenLargeSets G ε n := by
  intro S T hdisj hS hT
  let S' : Finset V := S.map e.toEquiv.symm.toEmbedding
  let T' : Finset V := T.map e.toEquiv.symm.toEmbedding
  have hdisj' : Disjoint (S' : Set V) (T' : Set V) := by
    rw [Set.disjoint_left] at hdisj ⊢
    intro x hxS hxT
    rw [Finset.mem_coe, Finset.mem_map_equiv] at hxS hxT
    exact hdisj hxS hxT
  have hS' : ε * (n : ℝ) ≤ (#S' : ℝ) := by simpa [S'] using hS
  have hT' : ε * (n : ℝ) ≤ (#T' : ℝ) := by simpa [T'] using hT
  obtain ⟨u, hu, v, hv, hadj⟩ := hH S' T' hdisj' hS' hT'
  rw [Finset.mem_map_equiv] at hu hv
  exact ⟨e u, hu, e v, hv, e.map_rel_iff.mpr hadj⟩

/-- Monotonicity of `HasEdgeBetweenLargeSets` under increasing the size threshold when $\varepsilon$
is nonnegative. -/
theorem HasEdgeBetweenLargeSets.mono_scale {V : Type*} {H : SimpleGraph V} {ε : ℝ} {n m : ℕ}
    (hH : HasEdgeBetweenLargeSets H ε n) (hε : 0 ≤ ε) (hnm : n ≤ m) :
    HasEdgeBetweenLargeSets H ε m := by
  intro S T hdisj hS hT
  have hle : ε * (n : ℝ) ≤ ε * (m : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnm) hε
  exact hH S T hdisj (hle.trans hS) (hle.trans hT)

/-- Inheritance of `HasEdgeBetweenLargeSets` by an induced subgraph on `U : Set V`. -/
theorem HasEdgeBetweenLargeSets.induce {V : Type*} {H : SimpleGraph V} {ε : ℝ} {n : ℕ}
    (hH : HasEdgeBetweenLargeSets H ε n) (U : Set V) :
    HasEdgeBetweenLargeSets (H.induce U) ε n := by
  intro S T hdisj hS hT
  let emb : U ↪ V := Function.Embedding.subtype _
  let S' : Finset V := S.map emb
  let T' : Finset V := T.map emb
  have hdisj' : Disjoint (S' : Set V) (T' : Set V) := by
    rw [Set.disjoint_left] at hdisj ⊢
    intro x hxS hxT
    rw [Finset.mem_coe, Finset.mem_map] at hxS hxT
    rcases hxS with ⟨u, huS, rfl⟩
    rcases hxT with ⟨v, hvT, huv⟩
    cases Subtype.ext huv
    exact hdisj huS hvT
  have hS' : ε * (n : ℝ) ≤ (#S' : ℝ) := by simpa [S'] using hS
  have hT' : ε * (n : ℝ) ≤ (#T' : ℝ) := by simpa [T'] using hT
  obtain ⟨u', hu', v', hv', hadj⟩ := hH S' T' hdisj' hS' hT'
  rcases Finset.mem_map.mp hu' with ⟨u, huS, rfl⟩
  rcases Finset.mem_map.mp hv' with ⟨v, hvT, rfl⟩
  exact ⟨u, huS, v, hvT, hadj⟩

/-- Upward scale transfer of `HasEdgeBetweenLargeSets` to an induced subgraph at scale $\ell n$ for
$\ell \ge 1$. -/
theorem HasEdgeBetweenLargeSets.induce_mul {V : Type*} {H : SimpleGraph V} {ε : ℝ} {n l : ℕ}
    (hH : HasEdgeBetweenLargeSets H ε n) (hl : 1 ≤ l) (U : Set V) :
    HasEdgeBetweenLargeSets (H.induce U) ε (l * n) := by
  rcases lt_or_ge ε 0 with hεneg | hεnn
  · by_cases hn : n = 0
    · subst hn; simpa using hH.induce U
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hneg : ε * (n : ℝ) ≤ (#(∅ : Finset V) : ℝ) := by
        simpa using (mul_neg_of_neg_of_pos hεneg hpos).le
      obtain ⟨u, hu, _⟩ := hH ∅ ∅ (by simp) hneg hneg
      exact absurd hu (Finset.notMem_empty u)
  · have hle : n ≤ l * n := Nat.le_mul_of_pos_left n hl
    exact (hH.induce U).mono_scale hεnn hle

/-- Finset variant of upward scale transfer of `HasEdgeBetweenLargeSets` to an induced subgraph. -/
theorem HasEdgeBetweenLargeSets.induce_finset_mul {V : Type*} {H : SimpleGraph V} {ε : ℝ}
    {n l : ℕ} (hH : HasEdgeBetweenLargeSets H ε n) (hl : 1 ≤ l) (U : Finset V) :
    HasEdgeBetweenLargeSets (H.induce (U : Set V)) ε (l * n) :=
  hH.induce_mul hl (U : Set V)

/-! ### 2. Sparse Pseudorandom Graphs of Bounded Maximum Degree -/

section SparsePseudorandom

private abbrev NonDiagPair (V : Type*) : Type _ :=
  {e : Sym2 V // ¬ e.IsDiag}

private noncomputable def bernoulliConfigWeight {E : Type*} [Fintype E] (p : ℝ)
    (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p else 1 - p

private lemma bernoulliConfigWeight_nonneg {E : Type*} [Fintype E] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ω : E → Bool) :
    0 ≤ bernoulliConfigWeight p ω := by
  refine Finset.prod_nonneg fun e _ ↦ ?_
  cases ω e
  · simp [sub_nonneg.mpr hp₁]
  · simp [hp₀]

private lemma sum_bernoulliConfigWeight {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    ∑ ω : E → Bool, bernoulliConfigWeight p ω = 1 := by
  rw [show ∑ ω : E → Bool, bernoulliConfigWeight p ω =
      ∏ _e : E, ∑ b : Bool, (if b then p else 1 - p) from
    (Fintype.prod_sum (fun (_ : E) (b : Bool) ↦ if b then p else 1 - p)).symm]
  exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma sum_bernoulliConfigWeight_filter_false {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (F : Finset E) :
    ∑ ω : E → Bool with ∀ e ∈ F, ω e = false, bernoulliConfigWeight p ω = (1 - p) ^ #F := by
  let g : E → Bool → ℝ := fun e b ↦
    if e ∈ F then (if b then 0 else 1 - p) else (if b then p else 1 - p)
  have hterm : ∀ ω : E → Bool, (∏ e : E, g e (ω e)) =
      if ∀ e ∈ F, ω e = false then bernoulliConfigWeight p ω else 0 := fun ω ↦ by
    split_ifs with hω
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ F <;> simp [g, he, hω]
    · push Not at hω
      rcases hω with ⟨e₀, he₀, htrue⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e₀)
        (by simp [g, he₀, Bool.eq_true_of_not_eq_false htrue])
  have hsum : ∑ ω : E → Bool with ∀ e ∈ F, ω e = false, bernoulliConfigWeight p ω =
      ∏ e : E, ∑ b : Bool, g e b := by
    rw [Fintype.prod_sum g]; simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsum]
  have hfactor : ∀ e : E, (∑ b : Bool, g e b) = if e ∈ F then 1 - p else 1 := fun e ↦ by
    by_cases he : e ∈ F <;> simp [g, he]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const]

private lemma sum_bernoulliConfigWeight_eval_true {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) (e₀ : E) :
    ∑ ω : E → Bool with ω e₀ = true, bernoulliConfigWeight p ω = p := by
  let g : E → Bool → ℝ := fun e b ↦
    if e = e₀ then (if b then p else 0) else (if b then p else 1 - p)
  have hterm : ∀ ω : E → Bool, (∏ e : E, g e (ω e)) =
      if ω e₀ = true then bernoulliConfigWeight p ω else 0 := fun ω ↦ by
    split_ifs with hω
    · refine Finset.prod_congr rfl fun e _ ↦ ?_
      by_cases he : e = e₀
      · subst he; simp [g, hω]
      · simp [g, he]
    · exact Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [g, Bool.eq_false_iff.mpr hω])
  have hsum : ∑ ω : E → Bool with ω e₀ = true, bernoulliConfigWeight p ω =
      ∏ e : E, ∑ b : Bool, g e b := by
    rw [Fintype.prod_sum g]; simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [hsum]
  have hfactor : ∀ e : E, (∑ b : Bool, g e b) = if e = e₀ then p else 1 := fun e ↦ by
    by_cases he : e = e₀ <;> simp [g, he]
  simp_rw [hfactor]; simp

private lemma expected_true_count_bernoulliConfigWeight {E : Type*} [Fintype E] [DecidableEq E]
    (p : ℝ) :
    ∑ ω : E → Bool, bernoulliConfigWeight p ω * (#{e : E | ω e = true} : ℝ) =
      (Fintype.card E : ℝ) * p := by
  have hcard : ∀ ω : E → Bool,
      (#{e : E | ω e = true} : ℝ) = ∑ e : E, if ω e = true then (1 : ℝ) else 0 :=
    fun _ ↦ by simp [Finset.sum_boole]
  simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ e : E,
      (∑ x : E → Bool, bernoulliConfigWeight p x * (if x e = true then (1 : ℝ) else 0)) = p :=
    fun e ↦ by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      exact sum_bernoulliConfigWeight_eval_true p e
  simp_rw [hinner]; simp

private lemma markov_bernoulliConfigWeight {E : Type*} [Fintype E] [DecidableEq E]
    {p B : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hB : 0 < B) :
    ∑ ω : E → Bool with B < (#{e : E | ω e = true} : ℝ), bernoulliConfigWeight p ω ≤
      ((Fintype.card E : ℝ) * p) / B := by
  rw [le_div_iff₀ hB, ← expected_true_count_bernoulliConfigWeight p, Finset.sum_mul]
  refine (Finset.sum_le_sum fun ω hω ↦ ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg fun ω ↦
      mul_nonneg (bernoulliConfigWeight_nonneg hp₀ hp₁ ω) (Nat.cast_nonneg _))
  exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2.le
    (bernoulliConfigWeight_nonneg hp₀ hp₁ ω)

private lemma card_nonDiagPair_le_half_sq (V : Type*) [Fintype V] [DecidableEq V] :
    2 * Fintype.card (NonDiagPair V) ≤ Fintype.card V * Fintype.card V := by
  let P := {p : V × V // p.1 ≠ p.2}
  let f : P → NonDiagPair V := fun p ↦ ⟨s(p.1.1, p.1.2), Sym2.mk_isDiag_iff.not.mpr p.2⟩
  have hfiber : ∀ e : NonDiagPair V, 2 ≤ #(Finset.univ.filter fun p : P ↦ f p = e) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      let p₁ : P := ⟨(u, v), huv⟩
      let p₂ : P := ⟨(v, u), huv.symm⟩
      have hpne : p₁ ≠ p₂ := fun h ↦ huv (congrArg (fun q : P ↦ q.1.1) h)
      have hsub : ({p₁, p₂} : Finset P) ⊆
          Finset.univ.filter (fun p : P ↦ f p = ⟨s(u, v), he⟩) := fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext Sym2.eq_swap⟩
      exact Finset.card_pair hpne ▸ Finset.card_le_card hsub
  have hsum : 2 * Fintype.card (NonDiagPair V) ≤
      ∑ e : NonDiagPair V, #(Finset.univ.filter fun p : P ↦ f p = e) :=
    (by simp [mul_comm] : 2 * Fintype.card (NonDiagPair V) = ∑ _e : NonDiagPair V, 2).trans_le
      (Finset.sum_le_sum fun e _ ↦ hfiber e)
  have hpart : (∑ e : NonDiagPair V, #(Finset.univ.filter fun p : P ↦ f p = e)) =
      Fintype.card P := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)]
    · rfl
    · exact fun _ _ ↦ Finset.mem_univ _
  exact (hsum.trans_eq hpart).trans ((Fintype.card_subtype_le _).trans_eq (Fintype.card_prod V V))

private def crossNonDiagPairs {V : Type*} {S T : Finset V}
    (hdisj : Disjoint S T) : Finset (NonDiagPair V) :=
  (S ×ˢ T).attach.map
    ⟨fun p ↦ ⟨s(p.1.1, p.1.2),
      Sym2.mk_isDiag_iff.not.mpr (hdisj.forall_ne_finset
        (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2)⟩,
     by
       rintro ⟨⟨u₁, v₁⟩, hp₁⟩ ⟨⟨u₂, v₂⟩, hp₂⟩ h
       rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
       · rfl
       · exact absurd rfl (hdisj.forall_ne_finset
           (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).2)⟩

private lemma card_crossNonDiagPairs {V : Type*} {S T : Finset V}
    (hdisj : Disjoint S T) : #(crossNonDiagPairs hdisj) = #S * #T := by
  simp [crossNonDiagPairs, Finset.card_map, Finset.card_attach, Finset.card_product]

private def edgeBoolToGraph (V : Type*) (ω : NonDiagPair V → Bool) : SimpleGraph V where
  Adj u v := ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
  symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

private lemma edgeBoolToGraph_mem_edgeSet (V : Type*) (ω : NonDiagPair V → Bool)
    (e : NonDiagPair V) :
    e.1 ∈ (edgeBoolToGraph V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
    simp [edgeBoolToGraph, huv]

private lemma card_edgeFinset_edgeBoolToGraph (V : Type*) [Fintype V] [DecidableEq V]
    (ω : NonDiagPair V → Bool) [DecidableRel (edgeBoolToGraph V ω).Adj] :
    #(edgeBoolToGraph V ω).edgeFinset = #{e : NonDiagPair V | ω e = true} := by
  let G := edgeBoolToGraph V ω
  refine Finset.card_bij (fun (e : Sym2 V) (he : e ∈ G.edgeFinset) ↦
      (⟨e, G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)⟩ : NonDiagPair V))
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (edgeBoolToGraph_mem_edgeSet V ω _).mp (G.mem_edgeFinset.mp he)⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨e, he⟩ hω ↦ ⟨e, G.mem_edgeFinset.mpr
      ((edgeBoolToGraph_mem_edgeSet V ω ⟨e, he⟩).mpr (Finset.mem_filter.mp hω).2), rfl⟩)

private lemma degree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] (u : U) :
    (G.induce U).degree u ≤ G.degree u.1 := by
  classical
  have hsub : ((G.induce U).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset u.1 := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy
  exact (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)

private lemma maxDegree_congr_decidable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.maxDegree V G _ d₁ = @SimpleGraph.maxDegree V G _ d₂ := by
  convert rfl

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg fun x (_ : x ∈ s ∩ t) ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg (s := t a) (t := s.biUnion t) hf]

private lemma card_low_degree_ge_half {a C n : ℕ}
    (G : SimpleGraph (Fin (2 * a * n))) [DecidableRel G.Adj]
    (hedges : (#G.edgeFinset : ℝ) ≤ 4 * (a : ℝ) ^ 2 * (C : ℝ) * (n : ℝ)) :
    a * n ≤ #(Finset.univ.filter fun v : Fin (2 * a * n) ↦ G.degree v ≤ 8 * a * C) := by
  by_contra hlt; push Not at hlt
  let L := Finset.univ.filter fun v : Fin (2 * a * n) ↦ G.degree v ≤ 8 * a * C
  let Hset := Finset.univ.filter fun v : Fin (2 * a * n) ↦ ¬ G.degree v ≤ 8 * a * C
  have hpart : #L + #Hset = 2 * (a * n) := by
    have h1 := Finset.card_filter_add_card_filter_not
      (fun v : Fin (2 * a * n) ↦ G.degree v ≤ 8 * a * C) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact h1.trans (Nat.mul_assoc 2 a n)
  have hltL : #L < a * n := hlt
  have hHcard : a * n < #Hset := by omega
  have hdeg_sum_nat : (8 * a * C + 1) * #Hset ≤ 2 * #G.edgeFinset := by
    calc
      (8 * a * C + 1) * #Hset = ∑ _v ∈ Hset, (8 * a * C + 1) := by simp [mul_comm]
      _ ≤ ∑ v ∈ Hset, G.degree v := Finset.sum_le_sum fun v hv ↦ by
          have := (Finset.mem_filter.mp hv).2; omega
      _ ≤ ∑ v : Fin (2 * a * n), G.degree v :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hnat_lt : 8 * a * C * (a * n) < 2 * #G.edgeFinset := by
    have h1 : 8 * a * C * (a * n) ≤ 8 * a * C * #Hset := Nat.mul_le_mul_left _ hHcard.le
    have h2 : (8 * a * C + 1) * #Hset = 8 * a * C * #Hset + #Hset := by ring
    omega
  have hcast : ((8 * a * C * (a * n) : ℕ) : ℝ) < ((2 * #G.edgeFinset : ℕ) : ℝ) :=
    Nat.cast_lt.mpr hnat_lt
  push_cast at hcast
  linarith [show (8 : ℝ) * a * C * (a * n) = 8 * (a : ℝ) ^ 2 * C * n by ring]

/-- For every density $\varepsilon > 0$ and vertex multiplier $a > 0$, there exist a degree bound
$b \ge 1$ and threshold $N_0$ such that for all $n \ge N_0$, there is a simple graph $H$ on
$a n$ vertices with maximum degree at most $b$ satisfying `HasEdgeBetweenLargeSets H ε n`. -/
theorem exists_sparse_pseudorandom_graph {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 0 < a) :
    ∃ b N₀ : ℕ, 1 ≤ b ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ (H : SimpleGraph (Fin (a * n))) (_ : DecidableRel H.Adj),
        H.maxDegree ≤ b ∧ HasEdgeBetweenLargeSets H ε n := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let C₀ : ℕ := Nat.ceil ((2 * (a : ℝ) * Real.log 4 + 2) / ε ^ 2)
  let C : ℕ := C₀ + 1
  have hC_pos : 1 ≤ C := Nat.le_add_left 1 C₀
  have hC_pos_real : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hC_bound : 2 * (a : ℝ) * Real.log 4 + 2 ≤ (C : ℝ) * ε ^ 2 :=
    (div_le_iff₀ hε2).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ C₀)))
  let b : ℕ := max 1 (8 * a * C)
  refine ⟨b, max C 2, le_max_left 1 _, fun n hn ↦ ?_⟩
  have hnC : C ≤ n := (le_max_left C 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right C 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ℕ := 2 * a * n
  let E := NonDiagPair (Fin M)
  let p : ℝ := (C : ℝ) / (n : ℝ)
  have hp₀ : 0 ≤ p := div_nonneg hC_pos_real.le hn_pos.le
  have hp₁ : p ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hnC)
  classical
  let B : ℝ := 4 * (a : ℝ) ^ 2 * (C : ℝ) * (n : ℝ)
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hB_pos : 0 < B := by positivity
  let B₁ : Finset (E → Bool) :=
    Finset.univ.filter fun ω : E → Bool ↦ B < (#{e : E | ω e = true} : ℝ)
  let badPairs : Finset (Finset (Fin M) × Finset (Fin M)) :=
    Finset.univ.filter fun ST ↦
      Disjoint ST.1 ST.2 ∧ ε * (n : ℝ) ≤ (#ST.1 : ℝ) ∧ ε * (n : ℝ) ≤ (#ST.2 : ℝ)
  let B₂_pair : (Finset (Fin M) × Finset (Fin M)) → Finset (E → Bool) := fun ST ↦
    if h : Disjoint ST.1 ST.2 then
      Finset.univ.filter fun ω : E → Bool ↦ ∀ e ∈ crossNonDiagPairs h, ω e = false
    else ∅
  let B₂ : Finset (E → Bool) := badPairs.biUnion B₂_pair
  have hB₁_sum : ∑ ω ∈ B₁, bernoulliConfigWeight p ω ≤ 1 / 2 := by
    refine (markov_bernoulliConfigWeight (E := E) hp₀ hp₁ hB_pos).trans ?_
    have hcardE_nat : 2 * Fintype.card E ≤ M * M := by
      have hsq := card_nonDiagPair_le_half_sq (Fin M); rw [Fintype.card_fin] at hsq; exact hsq
    have hcardE : (Fintype.card E : ℝ) ≤ 2 * (a : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have hcast : (2 : ℝ) * (Fintype.card E : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
        exact_mod_cast hcardE_nat
      rw [show (M : ℝ) = 2 * (a : ℝ) * (n : ℝ) by simp [M, mul_assoc]] at hcast
      linarith [show (2 * (a : ℝ) * n) * (2 * a * n) = 4 * (a : ℝ) ^ 2 * (n : ℝ) ^ 2 by ring]
    rw [div_le_iff₀ hB_pos]
    have hexp_le : (Fintype.card E : ℝ) * p ≤ 2 * (a : ℝ) ^ 2 * (C : ℝ) * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hcardE hp₀).trans_eq (by dsimp [p]; field_simp [hn_pos.ne'])
    refine hexp_le.trans ?_
    dsimp [B]
    linarith [mul_pos (sq_pos_of_pos ha_real) (mul_pos hC_pos_real hn_pos)]
  have hB₂_each : ∀ ST ∈ badPairs,
      ∑ ω ∈ B₂_pair ST, bernoulliConfigWeight p ω ≤ Real.exp (-(C : ℝ) * ε ^ 2 * (n : ℝ)) := by
    intro ST hST
    rcases Finset.mem_filter.mp hST with ⟨_, hdisj, hS, hT⟩
    simp only [B₂_pair, hdisj, ↓reduceDIte]
    rw [sum_bernoulliConfigWeight_filter_false, card_crossNonDiagPairs]
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) (#ST.1 * #ST.2)
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hprod_ge : (ε * (n : ℝ)) * (ε * (n : ℝ)) ≤ (#ST.1 : ℝ) * (#ST.2 : ℝ) :=
      mul_le_mul hS hT (by positivity) (Nat.cast_nonneg _)
    have hp_prod : (C : ℝ) * ε ^ 2 * (n : ℝ) ≤ ((#ST.1 * #ST.2 : ℕ) : ℝ) * p := by
      push_cast
      exact (show (C : ℝ) * ε ^ 2 * (n : ℝ) = ((ε * n) * (ε * n)) * (C / n) by
        field_simp [hn_pos.ne']).trans_le (mul_le_mul_of_nonneg_right hprod_ge hp₀)
    linarith
  have hB₂_sum : ∑ ω ∈ B₂, bernoulliConfigWeight p ω < 1 / 2 := by
    have hbi := sum_biUnion_le_of_nonneg badPairs B₂_pair
      fun ω ↦ bernoulliConfigWeight_nonneg hp₀ hp₁ ω
    have hsum_le : ∑ ST ∈ badPairs, ∑ ω ∈ B₂_pair ST, bernoulliConfigWeight p ω ≤
        (#badPairs : ℝ) * Real.exp (-(C : ℝ) * ε ^ 2 * (n : ℝ)) :=
      (Finset.sum_le_sum hB₂_each).trans_eq (by simp)
    have hcard_bad : (#badPairs : ℝ) ≤ (4 : ℝ) ^ M := by
      have h1 : #badPairs ≤ Fintype.card (Finset (Fin M) × Finset (Fin M)) := Finset.card_le_univ _
      have h2 : Fintype.card (Finset (Fin M) × Finset (Fin M)) = 4 ^ M := by
        simp [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← Nat.mul_pow]
      exact_mod_cast h1.trans_eq h2
    have hexp_bound : (4 : ℝ) ^ M * Real.exp (-(C : ℝ) * ε ^ 2 * (n : ℝ)) ≤
        Real.exp (-2 * (n : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [show (M : ℝ) = 2 * (a : ℝ) * (n : ℝ) by simp [M, mul_assoc]]
      linarith [mul_le_mul_of_nonneg_right hC_bound hn_pos.le]
    have hexp_lt_half : Real.exp (-2 * (n : ℝ)) < 1 / 2 := by
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      have hpos_exp : (2 : ℝ) < Real.exp (2 * (n : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (n : ℝ))]
      rw [show -2 * (n : ℝ) = -(2 * (n : ℝ)) by ring, Real.exp_neg]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)).mpr hpos_exp
        |>.trans_eq (by norm_num)
    exact (hbi.trans hsum_le).trans
      ((mul_le_mul_of_nonneg_right hcard_bad (Real.exp_pos _).le).trans hexp_bound)
      |>.trans_lt hexp_lt_half
  have hexists_good : ∃ ω₀ : E → Bool, ω₀ ∉ B₁ ∪ B₂ := by
    by_contra hall; push Not at hall
    have hunion := sum_union_le_of_nonneg (s := B₁) (t := B₂)
      fun ω ↦ bernoulliConfigWeight_nonneg hp₀ hp₁ ω
    rw [Finset.eq_univ_iff_forall.mpr hall, sum_bernoulliConfigWeight] at hunion
    linarith
  obtain ⟨ω₀, hω₀⟩ := hexists_good
  rcases not_or.mp (Finset.mem_union.not.mp hω₀) with ⟨hnotB₁, hnotB₂⟩
  let G₀ : SimpleGraph (Fin M) := edgeBoolToGraph (Fin M) ω₀
  have hedges_le : (#G₀.edgeFinset : ℝ) ≤ 4 * (a : ℝ) ^ 2 * (C : ℝ) * (n : ℝ) := by
    rw [card_edgeFinset_edgeBoolToGraph]
    exact not_lt.mp fun hlt ↦ hnotB₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hP1_G₀ : HasEdgeBetweenLargeSets G₀ ε n := fun S T hdisj hS hT ↦ by
    have hdisj_fin : Disjoint S T := Finset.disjoint_coe.mp hdisj
    have hnot_pair : ω₀ ∉ B₂_pair (S, T) := fun hm ↦ hnotB₂ (Finset.mem_biUnion.mpr
      ⟨(S, T), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_fin, hS, hT⟩, hm⟩)
    simp only [B₂_pair, hdisj_fin, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ,
      true_and] at hnot_pair
    push Not at hnot_pair
    rcases hnot_pair with ⟨e, he_mem, he_true⟩
    rcases Finset.mem_map.mp he_mem with ⟨⟨⟨u, v⟩, huv_mem⟩, _, rfl⟩
    rcases Finset.mem_product.mp huv_mem with ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, hdisj_fin.forall_ne_finset hu hv,
      Bool.eq_true_of_not_eq_false he_true⟩
  let Lset : Finset (Fin M) := Finset.univ.filter fun v : Fin M ↦ G₀.degree v ≤ 8 * a * C
  obtain ⟨U, hUL, hUcard⟩ := Finset.exists_subset_card_eq (card_low_degree_ge_half G₀ hedges_le)
  let eqv : Fin (a * n) ≃ (U : Set (Fin M)) := (Finset.equivFinOfCardEq hUcard).symm
  let H₀ : SimpleGraph (U : Set (Fin M)) := G₀.induce (U : Set (Fin M))
  let H : SimpleGraph (Fin (a * n)) := H₀.comap eqv
  let iso : H ≃g H₀ := RelIso.ofSurjective ⟨eqv.toEmbedding, Iff.rfl⟩ eqv.surjective
  refine ⟨H, inferInstance, ?_, (hP1_G₀.induce (U : Set (Fin M))).of_iso iso.symm⟩
  rw [iso.maxDegree_eq]
  refine SimpleGraph.maxDegree_le_of_forall_degree_le H₀ b fun u ↦ ?_
  have hdegG₀ : G₀.degree u.1 ≤ 8 * a * C := (Finset.mem_filter.mp (hUL (Finset.mem_coe.mp u.2))).2
  exact (degree_induce_le G₀ (U : Set (Fin M)) u).trans (hdegG₀.trans (le_max_right 1 _))

/-- Variant of `exists_sparse_pseudorandom_graph` valid simultaneously for every `DecidableRel`
instance on `H.Adj`. -/
theorem exists_sparse_pseudorandom_graph_forall_dec {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 0 < a) :
    ∃ b N₀ : ℕ, 1 ≤ b ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ H : SimpleGraph (Fin (a * n)),
        (∀ [DecidableRel H.Adj], H.maxDegree ≤ b) ∧ HasEdgeBetweenLargeSets H ε n := by
  obtain ⟨b, N₀, hb, h⟩ := exists_sparse_pseudorandom_graph hε ha
  refine ⟨b, N₀, hb, fun n hn ↦ ?_⟩
  obtain ⟨H, d₀, hdeg, hP1⟩ := h n hn
  refine ⟨H, fun {d} ↦ ?_, hP1⟩
  rw [maxDegree_congr_decidable H d d₀]
  exact hdeg

/-- Stripped existential corollary of `exists_sparse_pseudorandom_graph` omitting `1 ≤ b`. -/
theorem exists_sparse_pseudorandom_graph' {ε : ℝ} (hε : 0 < ε) {a : ℕ} (ha : 0 < a) :
    ∃ b N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ H : SimpleGraph (Fin (a * n)),
        (∀ [DecidableRel H.Adj], H.maxDegree ≤ b) ∧ HasEdgeBetweenLargeSets H ε n := by
  obtain ⟨b, N₀, _, h⟩ := exists_sparse_pseudorandom_graph_forall_dec hε ha
  exact ⟨b, N₀, h⟩

end SparsePseudorandom

/-! ### 3. Alternating Long Paths Across Disjoint Vertex Classes -/

/-- A sequence $x : \mathrm{Fin}\, m \to V$ is an alternating path of length $m$ in $H$ through a
family $A : \mathrm{Fin}\, (k + 1) \to \mathrm{Finset}\, V$ if $x$ is injective, consecutive
vertices are adjacent in $H$, and $x(i) \in A(i \bmod (k + 1))$ for all $i < m$. -/
@[expose]
def IsAlternatingPath {V : Type*} (H : SimpleGraph V) {k m : ℕ}
    (A : Fin (k + 1) → Finset V) (x : Fin m → V) : Prop :=
  Function.Injective x ∧
    (∀ (i : Fin m) (h : i.1 + 1 < m), H.Adj (x i) (x ⟨i.1 + 1, h⟩)) ∧
    (∀ i : Fin m, x i ∈ A ⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)

/-- Definitional expansion of `IsAlternatingPath`. -/
theorem isAlternatingPath_def {V : Type*} (H : SimpleGraph V) {k m : ℕ}
    (A : Fin (k + 1) → Finset V) (x : Fin m → V) :
    IsAlternatingPath H A x =
      (Function.Injective x ∧
        (∀ (i : Fin m) (h : i.1 + 1 < m), H.Adj (x i) (x ⟨i.1 + 1, h⟩)) ∧
        (∀ i : Fin m, x i ∈ A ⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)) :=
  rfl

/-- Logical characterization of `IsAlternatingPath`. -/
@[simp, grind =]
theorem isAlternatingPath_iff {V : Type*} (H : SimpleGraph V) {k m : ℕ}
    (A : Fin (k + 1) → Finset V) (x : Fin m → V) :
    IsAlternatingPath H A x ↔
      Function.Injective x ∧
        (∀ (i : Fin m) (h : i.1 + 1 < m), H.Adj (x i) (x ⟨i.1 + 1, h⟩)) ∧
        (∀ i : Fin m, x i ∈ A ⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) :=
  Iff.rfl

/-- Graph homomorphism `SimpleGraph.pathGraph m →g H` induced by an alternating path. -/
def IsAlternatingPath.toPathGraphHom {V : Type*} {H : SimpleGraph V} {k m : ℕ}
    {A : Fin (k + 1) → Finset V} {x : Fin m → V} (hx : IsAlternatingPath H A x) :
    SimpleGraph.pathGraph m →g H where
  toFun := x
  map_rel' {u v} huv := by
    rcases SimpleGraph.pathGraph_adj.mp huv with h1 | h2
    · have hu : u.1 + 1 < m := h1 ▸ v.2
      have hv_eq : (⟨u.1 + 1, hu⟩ : Fin m) = v := Fin.ext h1
      exact hv_eq ▸ hx.2.1 u hu
    · have hv : v.1 + 1 < m := h2 ▸ u.2
      have hu_eq : (⟨v.1 + 1, hv⟩ : Fin m) = u := Fin.ext h2
      exact (hu_eq ▸ hx.2.1 v hv).symm

/-- Copy of `SimpleGraph.pathGraph m` in $H$ induced by an alternating path. -/
def IsAlternatingPath.toPathGraphCopy {V : Type*} {H : SimpleGraph V} {k m : ℕ}
    {A : Fin (k + 1) → Finset V} {x : Fin m → V} (hx : IsAlternatingPath H A x) :
    SimpleGraph.Copy (SimpleGraph.pathGraph m) H :=
  ⟨hx.toPathGraphHom, hx.1⟩

/-- Graph embedding `SimpleGraph.pathGraph m ↪g H.comap x` witnessed by an alternating path on
its spanning path subgraph, or into `H` when `H` has no chord edges along `x`. -/
def IsAlternatingPath.toPathGraphEmbedding {V : Type*} {H : SimpleGraph V} {k m : ℕ}
    {A : Fin (k + 1) → Finset V} {x : Fin m → V} (hx : IsAlternatingPath H A x)
    (hchord : ∀ i j : Fin m, H.Adj (x i) (x j) → (SimpleGraph.pathGraph m).Adj i j) :
    SimpleGraph.pathGraph m ↪g H where
  toFun := x
  inj' := hx.1
  map_rel_iff' {i j} := ⟨hchord i j, hx.toPathGraphHom.map_rel'⟩

/-- Monotonicity of `IsAlternatingPath` with respect to spanning supergraphs. -/
theorem IsAlternatingPath.mono_graph {V : Type*} {H G : SimpleGraph V} {k m : ℕ}
    {A : Fin (k + 1) → Finset V} {x : Fin m → V}
    (hx : IsAlternatingPath H A x) (hle : H ≤ G) :
    IsAlternatingPath G A x :=
  ⟨hx.1, fun i hi ↦ hle (hx.2.1 i hi), hx.2.2⟩

/-- Lifting an alternating path from an induced subgraph `H.induce U` to the ambient graph `H`. -/
theorem IsAlternatingPath.of_induce {V : Type*} {H : SimpleGraph V} {U : Set V}
    {k m : ℕ} {A' : Fin (k + 1) → Finset U} {A : Fin (k + 1) → Finset V}
    {x : Fin m → U} (hx : IsAlternatingPath (H.induce U) A' x)
    (hA : ∀ j u, u ∈ A' j → u.1 ∈ A j) :
    IsAlternatingPath H A (fun i ↦ (x i).1) :=
  ⟨Subtype.val_injective.comp hx.1, fun i hi ↦ hx.2.1 i hi, fun i ↦ hA _ _ (hx.2.2 i)⟩

section AlternatingPathDFS

private def modClass (k r : ℕ) : Fin (k + 1) :=
  ⟨r % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private lemma modClass_succ_ne {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    modClass k (j.1 + 1) ≠ j := by
  intro h
  have hval : (j.1 + 1) % (k + 1) = j.1 := congrArg Fin.val h
  by_cases hlt : j.1 + 1 < k + 1
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : j.1 + 1 = k + 1 := by omega
    rw [heq, Nat.mod_self] at hval; omega

private lemma modClass_mod_add_one (k r : ℕ) :
    modClass k ((r % (k + 1)) + 1) = modClass k (r + 1) := by
  apply Fin.ext; dsimp [modClass]
  conv_rhs => rw [← Nat.mod_add_mod r (k + 1) 1]

private structure LayeredDFSState {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (A : Fin (k + 1) → Finset V) (m : ℕ) where
  path : Finset V
  pathSeq : Fin m → V
  len : ℕ
  len_le : len ≤ m
  S : Fin (k + 1) → Finset V
  T : Fin (k + 1) → Finset V
  inj_prefix : ∀ ⦃i j : Fin m⦄, i.1 < len → j.1 < len → pathSeq i = pathSeq j → i = j
  adj_prefix : ∀ ⦃i : Fin m⦄ (h : i.1 + 1 < len),
    H.Adj (pathSeq i) (pathSeq ⟨i.1 + 1, h.trans_le len_le⟩)
  mem_prefix : ∀ ⦃i : Fin m⦄, i.1 < len → pathSeq i ∈ A (modClass k i.1)
  path_eq_image : path = (Finset.univ.filter fun i : Fin m ↦ i.1 < len).image pathSeq
  sub_S : ∀ j, S j ⊆ A j
  sub_T : ∀ j, T j ⊆ A j
  disj_ST : ∀ j, Disjoint (S j) (T j)
  disj_SP : ∀ j, Disjoint (S j) path
  disj_TP : ∀ j, Disjoint (T j) path
  cover_A : ∀ j, A j ⊆ S j ∪ T j ∪ path
  no_cross_edge : ∀ j, ∀ u ∈ S j, ∀ v ∈ T (modClass k (j.1 + 1)), ¬ H.Adj u v

private def LayeredDFSState.measure {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m : ℕ} (st : LayeredDFSState H A m) : ℕ :=
  2 * (∑ j : Fin (k + 1), #(st.T j)) + st.len

private lemma card_path_eq_len {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m : ℕ} (st : LayeredDFSState H A m) :
    #st.path = st.len := by
  rw [st.path_eq_image, Finset.card_image_of_injOn]
  · have hbij : #(Finset.univ.filter fun i : Fin m ↦ i.1 < st.len) = Fintype.card (Fin st.len) := by
      refine Finset.card_bij
        (fun (i : Fin m) (hi : i ∈ Finset.univ.filter fun i : Fin m ↦ i.1 < st.len) ↦
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin st.len))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (fun z : Fin st.len ↦ z.1) h))
        (fun j _ ↦ ⟨⟨j.1, j.2.trans_le st.len_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    simpa using hbij
  · intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact st.inj_prefix hi.2 hj.2 hij

private def initLayeredDFSState {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (A : Fin (k + 1) → Finset V) (m : ℕ) (v₀ : V) :
    LayeredDFSState H A m where
  path := ∅
  pathSeq := fun _ ↦ v₀
  len := 0
  len_le := Nat.zero_le m
  S := fun _ ↦ ∅
  T := A
  inj_prefix := fun _ _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _)
  adj_prefix := fun _ h ↦ absurd h (Nat.not_lt_zero _)
  mem_prefix := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  path_eq_image := by simp
  sub_S := fun _ ↦ Finset.empty_subset _
  sub_T := fun _ ↦ Subset.rfl
  disj_ST := fun _ ↦ Finset.disjoint_empty_left _
  disj_SP := fun _ ↦ Finset.disjoint_empty_left _
  disj_TP := fun _ ↦ Finset.disjoint_empty_right _
  cover_A := fun _ _ hx ↦ by simp [hx]
  no_cross_edge := fun _ _ hu _ _ ↦ absurd hu (Finset.notMem_empty _)

private lemma sum_card_update_erase {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (T : ι → Finset α) (j₀ : ι) {v : α} (hv : v ∈ T j₀) :
    ∑ j : ι, #(Function.update T j₀ ((T j₀).erase v) j) + 1 = ∑ j : ι, #(T j) := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun j ↦ #(Function.update T j₀ ((T j₀).erase v) j)) (Finset.mem_univ j₀)
  have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ #(T j)) (Finset.mem_univ j₀)
  have heq : ∑ j ∈ Finset.univ.erase j₀, #(Function.update T j₀ ((T j₀).erase v) j) =
      ∑ j ∈ Finset.univ.erase j₀, #(T j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hc : #(Function.update T j₀ ((T j₀).erase v) j₀) + 1 = #(T j₀) := by
    rw [Function.update_self]
    exact Finset.card_erase_add_one hv
  omega

private lemma push_layeredDFS {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m : ℕ}
    (hdisjA : Pairwise fun i j ↦ Disjoint (A i : Set V) (A j : Set V))
    (st : LayeredDFSState H A m) (hlen_lt_m : st.len < m)
    {v : V} (hvT : v ∈ st.T (modClass k st.len))
    (hadj_prev : ∀ hpos : 1 ≤ st.len,
      H.Adj (st.pathSeq ⟨st.len - 1, by omega⟩) v) :
    ∃ st' : LayeredDFSState H A m,
      st'.measure < st.measure ∧
      (∀ j, #(st'.S j) ≤ #(st.S j) + 1) := by
  let j_next : Fin (k + 1) := modClass k st.len
  have hvA : v ∈ A j_next := st.sub_T j_next hvT
  have hv_not_path : v ∉ st.path := Finset.disjoint_left.mp (st.disj_TP j_next) hvT
  let idx_new : Fin m := ⟨st.len, hlen_lt_m⟩
  let seq' : Fin m → V := Function.update st.pathSeq idx_new v
  let T' : Fin (k + 1) → Finset V := Function.update st.T j_next ((st.T j_next).erase v)
  have hseq'_new : seq' idx_new = v := Function.update_self idx_new v st.pathSeq
  have hseq'_old : ∀ ⦃i : Fin m⦄, i.1 < st.len → seq' i = st.pathSeq i := by
    intro i hi
    have hne : i ≠ idx_new := fun h ↦ by
      have hv_eq := congrArg Fin.val h; dsimp [idx_new] at hv_eq; omega
    exact Function.update_of_ne hne v st.pathSeq
  let st' : LayeredDFSState H A m :=
    { path := insert v st.path
      pathSeq := seq'
      len := st.len + 1
      len_le := hlen_lt_m
      S := st.S
      T := T'
      inj_prefix := by
        intro i j hi hj hij
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
          · rw [hseq'_old hi_lt, hseq'_old hj_lt] at hij
            exact st.inj_prefix hi_lt hj_lt hij
          · have hj_idx : j = idx_new := Fin.ext hj_eq
            rw [hseq'_old hi_lt, hj_idx, hseq'_new] at hij
            have hmem : st.pathSeq i ∈ st.path := by
              rw [st.path_eq_image, Finset.mem_image]
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩
            exact absurd (hij ▸ hmem) hv_not_path
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
          · have hi_idx : i = idx_new := Fin.ext hi_eq
            rw [hi_idx, hseq'_new, hseq'_old hj_lt] at hij
            have hmem : st.pathSeq j ∈ st.path := by
              rw [st.path_eq_image, Finset.mem_image]
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, rfl⟩
            exact absurd (hij.symm ▸ hmem) hv_not_path
          · exact Fin.ext (hi_eq.trans hj_eq.symm)
      adj_prefix := by
        intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
        · rw [hseq'_old (by omega), hseq'_old hi_lt]
          exact st.adj_prefix hi_lt
        · have hpos : 1 ≤ st.len := by omega
          let idx_prev : Fin m := ⟨st.len - 1, by omega⟩
          have hi_last : i = idx_prev := Fin.ext (by dsimp [idx_prev]; omega)
          have hnext_new : (⟨i.1 + 1, hi.trans_le hlen_lt_m⟩ : Fin m) = idx_new :=
            Fin.ext hi_eq
          have hl : seq' i = st.pathSeq idx_prev := by
            rw [hi_last, hseq'_old (by dsimp [idx_prev]; omega)]
          have hr : seq' ⟨i.1 + 1, hi.trans_le hlen_lt_m⟩ = v := by
            rw [hnext_new, hseq'_new]
          rw [hl, hr]
          exact hadj_prev hpos
      mem_prefix := by
        intro i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
        · rw [hseq'_old hi_lt]; exact st.mem_prefix hi_lt
        · have hi_new : i = idx_new := Fin.ext hi_eq
          have hmc : modClass k i.1 = j_next := by rw [hi_eq]
          rw [hmc, hi_new, hseq'_new]; exact hvA
      path_eq_image := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (hxv | hx)
          · rw [hxv]; exact ⟨idx_new, Nat.lt_succ_self _, hseq'_new⟩
          · rw [st.path_eq_image, Finset.mem_image] at hx
            rcases hx with ⟨i, hi, rfl⟩
            have hi_lt : i.1 < st.len := (Finset.mem_filter.mp hi).2
            exact ⟨i, Nat.lt_succ_of_lt hi_lt, hseq'_old hi_lt⟩
        · rintro ⟨i, hi, rfl⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi_lt | hi_eq
          · right
            rw [hseq'_old hi_lt, st.path_eq_image, Finset.mem_image]
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩, rfl⟩
          · left
            have hi_new : i = idx_new := Fin.ext hi_eq
            rw [hi_new, hseq'_new]
      sub_S := st.sub_S
      sub_T := fun j ↦ by
        by_cases hj : j = j_next
        · rw [hj]; simp only [T', Function.update_self]
          exact (Finset.erase_subset v (st.T j_next)).trans (st.sub_T j_next)
        · simp only [T', Function.update_of_ne hj]; exact st.sub_T j
      disj_ST := fun j ↦ by
        by_cases hj : j = j_next
        · rw [hj]; simp only [T', Function.update_self]
          exact (st.disj_ST j_next).mono_right (Finset.erase_subset v (st.T j_next))
        · simp only [T', Function.update_of_ne hj]; exact st.disj_ST j
      disj_SP := fun j ↦ by
        rw [Finset.disjoint_insert_right]
        refine ⟨?_, st.disj_SP j⟩
        by_cases hj : j = j_next
        · rw [hj]; exact Finset.disjoint_right.mp (st.disj_ST j_next) hvT
        · exact fun hvSj ↦ Set.disjoint_left.mp (hdisjA (Ne.symm hj)) hvA (st.sub_S j hvSj)
      disj_TP := fun j ↦ by
        rw [Finset.disjoint_insert_right]
        by_cases hj : j = j_next
        · rw [hj]; simp only [T', Function.update_self]
          exact ⟨Finset.notMem_erase v _,
            (st.disj_TP j_next).mono_left (Finset.erase_subset _ _)⟩
        · simp only [T', Function.update_of_ne hj]
          exact ⟨fun hvTj ↦ Set.disjoint_left.mp (hdisjA (Ne.symm hj)) hvA (st.sub_T j hvTj),
            st.disj_TP j⟩
      cover_A := fun j x hxAj ↦ by
        have hcov := st.cover_A j hxAj
        by_cases hj : j = j_next
        · rw [hj] at hxAj hcov ⊢; simp only [T', Function.update_self]
          by_cases hxv : x = v
          · rw [hxv]; simp
          · rcases Finset.mem_union.mp hcov with hxST | hxP
            · rcases Finset.mem_union.mp hxST with hxS | hxT
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxS)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨hxv, hxT⟩))
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxP)
        · simp only [T', Function.update_of_ne hj]
          rcases Finset.mem_union.mp hcov with hxST | hxP
          · exact Finset.mem_union_left _ hxST
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hxP)
      no_cross_edge := fun j u huS w hwT ↦ by
        by_cases hj : modClass k (j.1 + 1) = j_next
        · have hwT0 : w ∈ st.T (modClass k (j.1 + 1)) := by
            rw [hj] at hwT ⊢
            simp only [T', Function.update_self] at hwT
            exact Finset.erase_subset _ _ hwT
          exact st.no_cross_edge j u huS w hwT0
        · simp only [T', Function.update_of_ne hj] at hwT
          exact st.no_cross_edge j u huS w hwT }
  refine ⟨st', ?_, fun _ ↦ Nat.le_succ _⟩
  dsimp [LayeredDFSState.measure, st']
  have hsumT := sum_card_update_erase st.T j_next hvT
  change ∑ j : Fin (k + 1), #(T' j) + 1 = ∑ j : Fin (k + 1), #(st.T j) at hsumT
  omega

private lemma pop_layeredDFS {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m : ℕ}
    (hdisjA : Pairwise fun i j ↦ Disjoint (A i : Set V) (A j : Set V))
    (st : LayeredDFSState H A m) (hlen_pos : 1 ≤ st.len) (hlen_lt_m : st.len < m)
    (hdead : ∀ v ∈ st.T (modClass k st.len),
      ¬ H.Adj (st.pathSeq ⟨st.len - 1, by omega⟩) v) :
    ∃ st' : LayeredDFSState H A m,
      st'.measure < st.measure ∧
      (∀ j, #(st'.S j) ≤ #(st.S j) + 1) := by
  let idx_last : Fin m := ⟨st.len - 1, by omega⟩
  let u_last : V := st.pathSeq idx_last
  let j_curr : Fin (k + 1) := modClass k (st.len - 1)
  have hj_next_eq : modClass k st.len = modClass k (j_curr.1 + 1) := by
    dsimp [j_curr]
    have hmod := modClass_mod_add_one k (st.len - 1)
    rw [show st.len - 1 + 1 = st.len by omega] at hmod
    exact hmod.symm
  have hu_last_mem_path : u_last ∈ st.path := by
    rw [st.path_eq_image, Finset.mem_image]
    exact ⟨idx_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [idx_last]; omega⟩, rfl⟩
  have hu_last_mem_A : u_last ∈ A j_curr := st.mem_prefix (by dsimp [idx_last]; omega)
  let S' : Fin (k + 1) → Finset V := Function.update st.S j_curr (insert u_last (st.S j_curr))
  have hpath_erase : st.path.erase u_last =
      (Finset.univ.filter fun i : Fin m ↦ i.1 < st.len - 1).image st.pathSeq := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx_ne, hx_mem⟩
      rw [st.path_eq_image, Finset.mem_image] at hx_mem
      rcases hx_mem with ⟨i, hi, rfl⟩
      have hi_lt : i.1 < st.len := (Finset.mem_filter.mp hi).2
      have hi_ne : i.1 ≠ st.len - 1 := fun heq ↦
        hx_ne (congrArg st.pathSeq (Fin.ext heq))
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi_lt, rfl⟩
      refine ⟨fun h_eq ↦ ?_, ?_⟩
      · have h_inj := st.inj_prefix (by omega : i.1 < st.len)
          (by dsimp [idx_last]; omega : idx_last.1 < st.len) h_eq
        have hval := congrArg Fin.val h_inj
        dsimp [idx_last] at hval; omega
      · rw [st.path_eq_image, Finset.mem_image]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  let st' : LayeredDFSState H A m :=
    { path := st.path.erase u_last
      pathSeq := st.pathSeq
      len := st.len - 1
      len_le := by omega
      S := S'
      T := st.T
      inj_prefix := fun _ _ hi hj hij ↦ st.inj_prefix (by omega) (by omega) hij
      adj_prefix := fun _ hi ↦ st.adj_prefix (by omega)
      mem_prefix := fun _ hi ↦ st.mem_prefix (by omega)
      path_eq_image := hpath_erase
      sub_S := fun j ↦ by
        by_cases hj : j = j_curr
        · rw [hj]; simp only [S', Function.update_self]
          exact Finset.insert_subset_iff.mpr ⟨hu_last_mem_A, st.sub_S j_curr⟩
        · simp only [S', Function.update_of_ne hj]; exact st.sub_S j
      sub_T := st.sub_T
      disj_ST := fun j ↦ by
        by_cases hj : j = j_curr
        · rw [hj]; simp only [S', Function.update_self, Finset.disjoint_insert_left]
          exact ⟨Finset.disjoint_right.mp (st.disj_TP j_curr) hu_last_mem_path, st.disj_ST j_curr⟩
        · simp only [S', Function.update_of_ne hj]; exact st.disj_ST j
      disj_SP := fun j ↦ by
        by_cases hj : j = j_curr
        · rw [hj]; simp only [S', Function.update_self, Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase _ _,
            (st.disj_SP j_curr).mono_right (Finset.erase_subset _ _)⟩
        · simp only [S', Function.update_of_ne hj]
          exact (st.disj_SP j).mono_right (Finset.erase_subset _ _)
      disj_TP := fun j ↦ (st.disj_TP j).mono_right (Finset.erase_subset _ _)
      cover_A := fun j x hxAj ↦ by
        have hcov := st.cover_A j hxAj
        by_cases hj : j = j_curr
        · rw [hj] at hxAj hcov ⊢; simp only [S', Function.update_self]
          by_cases hxu : x = u_last
          · rw [hxu]; simp
          · rcases Finset.mem_union.mp hcov with hxST | hxP
            · rcases Finset.mem_union.mp hxST with hxS | hxT
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_insert_of_mem hxS))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxT)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxu, hxP⟩)
        · simp only [S', Function.update_of_ne hj]
          have hxu : x ≠ u_last := fun h ↦ by
            rw [h] at hxAj
            exact Set.disjoint_left.mp (hdisjA hj) hxAj hu_last_mem_A
          rcases Finset.mem_union.mp hcov with hxST | hxP
          · exact Finset.mem_union_left _ hxST
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxu, hxP⟩)
      no_cross_edge := fun j u huS w hwT ↦ by
        by_cases hj : j = j_curr
        · rw [hj] at huS hwT
          simp only [S', Function.update_self, Finset.mem_insert] at huS
          rcases huS with rfl | huS_old
          · rw [← hj_next_eq] at hwT
            exact hdead w hwT
          · exact st.no_cross_edge j_curr u huS_old w hwT
        · simp only [S', Function.update_of_ne hj] at huS
          exact st.no_cross_edge j u huS w hwT }
  refine ⟨st', ?_, ?_⟩
  · dsimp [LayeredDFSState.measure, st']; omega
  · intro j
    by_cases hj : j = j_curr
    · rw [hj]; simp only [st', S', Function.update_self]
      exact Finset.card_insert_le _ _
    · simp only [st', S', Function.update_of_ne hj]
      exact Nat.le_succ _

private lemma step_layeredDFS {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m : ℕ}
    (hdisjA : Pairwise fun i j ↦ Disjoint (A i : Set V) (A j : Set V))
    (hnoPath : ¬ ∃ x : Fin m → V, IsAlternatingPath H A x)
    (st : LayeredDFSState H A m)
    (hnot_term : ¬ (st.len = 0 ∧ st.T 0 = ∅)) :
    ∃ st' : LayeredDFSState H A m,
      st'.measure < st.measure ∧
      (∀ j, #(st'.S j) ≤ #(st.S j) + 1) := by
  have hlen_lt_m : st.len < m := by
    rcases lt_or_eq_of_le st.len_le with hlt | heq
    · exact hlt
    · exfalso; apply hnoPath
      exact ⟨st.pathSeq,
        fun i j hij ↦ st.inj_prefix (heq.symm ▸ i.2) (heq.symm ▸ j.2) hij,
        fun i hi ↦ st.adj_prefix (heq.symm ▸ hi),
        fun i ↦ st.mem_prefix (heq.symm ▸ i.2)⟩
  by_cases hlen0 : st.len = 0
  · have hT0_ne : st.T 0 ≠ ∅ := fun hT0 ↦ hnot_term ⟨hlen0, hT0⟩
    obtain ⟨v, hvT0⟩ := Finset.nonempty_iff_ne_empty.mpr hT0_ne
    have hmc0 : modClass k st.len = 0 := by rw [hlen0]; exact Fin.ext (by simp [modClass])
    exact push_layeredDFS hdisjA st hlen_lt_m (hmc0.symm ▸ hvT0)
      (fun hpos ↦ by omega)
  · have hlen_pos : 1 ≤ st.len := Nat.pos_of_ne_zero hlen0
    by_cases hex : ∃ v ∈ st.T (modClass k st.len),
        H.Adj (st.pathSeq ⟨st.len - 1, by omega⟩) v
    · obtain ⟨v, hvT, hadj⟩ := hex
      exact push_layeredDFS hdisjA st hlen_lt_m hvT (fun _ ↦ hadj)
    · push Not at hex
      exact pop_layeredDFS hdisjA st hlen_pos hlen_lt_m hex

private lemma dfs_reaches_balanced_block {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {k : ℕ} {A : Fin (k + 1) → Finset V} {m s : ℕ}
    (hdisjA : Pairwise fun i j ↦ Disjoint (A i : Set V) (A j : Set V))
    (hnoPath : ¬ ∃ x : Fin m → V, IsAlternatingPath H A x)
    (hA0_ge : s ≤ #(A 0)) :
    ∀ (M : ℕ) (st : LayeredDFSState H A m),
      st.measure = M →
      (∀ j, #(st.S j) ≤ s) →
      ∃ st_end : LayeredDFSState H A m,
        (∃ j₀, #(st_end.S j₀) = s) ∧ (∀ j, #(st_end.S j) ≤ s) := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro st hM hSle
    by_cases hex_eq : ∃ j₀, #(st.S j₀) = s
    · exact ⟨st, hex_eq, hSle⟩
    · push Not at hex_eq
      have hSlt : ∀ j, #(st.S j) < s := fun j ↦ lt_of_le_of_ne (hSle j) (hex_eq j)
      have hnot_term : ¬ (st.len = 0 ∧ st.T 0 = ∅) := by
        rintro ⟨hlen0, hT0⟩
        have hpath0 : st.path = ∅ := by
          have hc := card_path_eq_len st; rw [hlen0] at hc; exact Finset.card_eq_zero.mp hc
        have hcov := st.cover_A 0
        rw [hT0, hpath0, Finset.union_empty, Finset.union_empty] at hcov
        have hcard_eq : #(A 0) ≤ #(st.S 0) := Finset.card_le_card hcov
        exact absurd (hA0_ge.trans hcard_eq) (not_le_of_gt (hSlt 0))
      obtain ⟨st', hmeas_lt, hS_step⟩ := step_layeredDFS hdisjA hnoPath st hnot_term
      have hSle' : ∀ j, #(st'.S j) ≤ s := fun j ↦
        (hS_step j).trans (Nat.succ_le_of_lt (hSlt j))
      exact ih st'.measure (hM ▸ hmeas_lt) st' rfl hSle'

end AlternatingPathDFS

/-- Threshold version of the alternating path lemma: for every integer $k \ge 1$ and
$\varepsilon > 0$, there exists $a_0 \ge 1$ such that for all $a \ge a_0$, every $m$, every finite
graph $H$ on at least $a m$ vertices satisfying `HasEdgeBetweenLargeSets H ε m`, and every family
of $k + 1$ pairwise disjoint subsets $A_j$ each of cardinality at least $\varepsilon a m$, $H$
contains an alternating path of length $m$ through $A$. -/
theorem exists_alternating_path_threshold {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ ⦃a m : ℕ⦄, a₀ ≤ a →
      ∀ {V : Type*} [Fintype V] (H : SimpleGraph V),
        a * m ≤ Fintype.card V →
        HasEdgeBetweenLargeSets H ε m →
        ∀ (A : Fin (k + 1) → Finset V),
          Pairwise (fun i j ↦ Disjoint (A i : Set V) (A j : Set V)) →
          (∀ j : Fin (k + 1), ε * (a : ℝ) * (m : ℝ) ≤ (#(A j) : ℝ)) →
          ∃ x : Fin m → V, IsAlternatingPath H A x := by
  let a₀ : ℕ := Nat.ceil (3 / ε) + 3
  refine ⟨a₀, by omega, fun {a m} ha {V} _ H _ hP1 A hdisjA hAcard ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  classical
  let s : ℕ := Nat.ceil (ε * (m : ℝ))
  have hs_ge_eps : ε * (m : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_lt_add : (s : ℝ) < ε * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hA_size : ∀ j : Fin (k + 1), m + 2 * s ≤ #(A j) := by
    intro j
    have ha_ge : (3 / ε + 3 : ℝ) ≤ (a : ℝ) := by
      have hceil : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
      have ha_nat : (Nat.ceil (3 / ε) + 3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have heps_a : 3 + 2 * ε ≤ ε * (a : ℝ) := by
      have hmul : ε * (3 / ε + 3) ≤ ε * (a : ℝ) := mul_le_mul_of_nonneg_left ha_ge hε.le
      have hdiv : ε * (3 / ε) = 3 := mul_div_cancel₀ 3 hε.ne'
      linarith
    have hlow : (m : ℝ) + 2 * (s : ℝ) < ε * (a : ℝ) * (m : ℝ) := by
      have h1 : (m : ℝ) + 2 * (s : ℝ) < (m : ℝ) + 2 * (ε * (m : ℝ) + 1) := by linarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h2 : (m : ℝ) + 2 * (ε * (m : ℝ) + 1) ≤ (3 + 2 * ε) * (m : ℝ) := by linarith
      have h3 : (3 + 2 * ε) * (m : ℝ) ≤ ε * (a : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right heps_a hm_pos.le
      linarith
    have hlt_Aj : ((m + 2 * s : ℕ) : ℝ) < (#(A j) : ℝ) := by
      push_cast; exact hlow.trans_le (hAcard j)
    exact (Nat.cast_lt.mp hlt_Aj).le
  obtain ⟨v₀, _⟩ : (A 0).Nonempty := Finset.card_pos.mp (by have := hA_size 0; omega)
  by_contra hnoPath
  let st₀ : LayeredDFSState H A m := initLayeredDFSState H A m v₀
  have hA0_ge_s : s ≤ #(A 0) := by have := hA_size 0; omega
  have hS0_le : ∀ j, #(st₀.S j) ≤ s := fun j ↦ by simp [st₀, initLayeredDFSState]
  obtain ⟨st_end, ⟨j₀, hj₀_eq⟩, hSle_all⟩ :=
    dfs_reaches_balanced_block hdisjA hnoPath hA0_ge_s st₀.measure st₀ rfl hS0_le
  let j₁ : Fin (k + 1) := modClass k (j₀.1 + 1)
  have hj_ne : j₁ ≠ j₀ := modClass_succ_ne hk j₀
  have hlen_lt_m : st_end.len < m := by
    rcases lt_or_eq_of_le st_end.len_le with hlt | heq
    · exact hlt
    · exfalso; apply hnoPath
      exact ⟨st_end.pathSeq,
        fun i j hij ↦ st_end.inj_prefix (heq.symm ▸ i.2) (heq.symm ▸ j.2) hij,
        fun i hi ↦ st_end.adj_prefix (heq.symm ▸ hi),
        fun i ↦ st_end.mem_prefix (heq.symm ▸ i.2)⟩
  have hT_card_ge : s ≤ #(st_end.T j₁) := by
    have hcov := Finset.card_le_card (st_end.cover_A j₁)
    have hu1 : #(st_end.S j₁ ∪ st_end.T j₁ ∪ st_end.path) ≤
        #(st_end.S j₁ ∪ st_end.T j₁) + #st_end.path := Finset.card_union_le _ _
    have hu2 : #(st_end.S j₁ ∪ st_end.T j₁) ≤ #(st_end.S j₁) + #(st_end.T j₁) :=
      Finset.card_union_le _ _
    have hp_card : #st_end.path = st_end.len := card_path_eq_len st_end
    have hAj1 := hA_size j₁
    have hSj1 := hSle_all j₁
    omega
  have hdisj_ST_cross : Disjoint (st_end.S j₀ : Set V) (st_end.T j₁ : Set V) :=
    (hdisjA hj_ne.symm).mono (Finset.coe_subset.mpr (st_end.sub_S j₀))
      (Finset.coe_subset.mpr (st_end.sub_T j₁))
  have hS_real : ε * (m : ℝ) ≤ (#(st_end.S j₀) : ℝ) := hj₀_eq ▸ hs_ge_eps
  have hT_real : ε * (m : ℝ) ≤ (#(st_end.T j₁) : ℝ) :=
    hs_ge_eps.trans (Nat.cast_le.mpr hT_card_ge)
  obtain ⟨u, huS, v, hvT, hadj⟩ := hP1 (st_end.S j₀) (st_end.T j₁) hdisj_ST_cross hS_real hT_real
  exact st_end.no_cross_edge j₀ u huS v hvT hadj

/-- For every integer $k \ge 1$ and $\varepsilon > 0$, there exists an integer $a > 0$ such that
for every $m$, every finite graph $H$ on at least $a m$ vertices satisfying
`HasEdgeBetweenLargeSets H ε m`, and every family of $k + 1$ pairwise disjoint subsets $A_j$ each
of cardinality at least $\varepsilon a m$, $H$ contains an alternating path of length $m$ through
$A$. -/
theorem exists_alternating_path_scale {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧ ∀ {m : ℕ} {V : Type*} [Fintype V] (H : SimpleGraph V),
      a * m ≤ Fintype.card V →
      HasEdgeBetweenLargeSets H ε m →
      ∀ (A : Fin (k + 1) → Finset V),
        Pairwise (fun i j ↦ Disjoint (A i : Set V) (A j : Set V)) →
        (∀ j : Fin (k + 1), ε * (a : ℝ) * (m : ℝ) ≤ (#(A j) : ℝ)) →
        ∃ x : Fin m → V, IsAlternatingPath H A x := by
  obtain ⟨a₀, ha₀, hthresh⟩ := exists_alternating_path_threshold hk hε
  exact ⟨a₀, ha₀, fun {m} {V} _ H hcard hP1 A hdisj hA ↦
    hthresh le_rfl H hcard hP1 A hdisj hA⟩

/-! ### 4. Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness on a concrete finite graph: the complete graph on $6$ vertices satisfies
`HasEdgeBetweenLargeSets` at $\varepsilon = 1 / 2$, $n = 2$, and contains an explicit length-$4$
alternating path across two disjoint vertex classes of size $3$. -/
theorem completeGraph_six_hasEdge_and_alternatingPath :
    HasEdgeBetweenLargeSets (⊤ : SimpleGraph (Fin 6)) (1 / 2 : ℝ) 2 ∧
      ∃ (A : Fin 2 → Finset (Fin 6)) (x : Fin 4 → Fin 6),
        Pairwise (fun i j ↦ Disjoint (A i : Set (Fin 6)) (A j : Set (Fin 6))) ∧
        (∀ j : Fin 2, #(A j) = 3) ∧
        IsAlternatingPath (⊤ : SimpleGraph (Fin 6)) A x := by
  constructor
  · intro S T hdisj hS hT
    have hS1 : 1 ≤ #S := by exact_mod_cast (show (1 : ℝ) ≤ (#S : ℝ) by linarith)
    have hT1 : 1 ≤ #T := by exact_mod_cast (show (1 : ℝ) ≤ (#T : ℝ) by linarith)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hS1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hT1
    exact ⟨u, hu, v, hv, (Finset.disjoint_coe.mp hdisj).forall_ne_finset hu hv⟩
  · let A : Fin 2 → Finset (Fin 6) := ![{0, 2, 4}, {1, 3, 5}]
    let x : Fin 4 → Fin 6 := fun i ↦ ⟨i.1, by omega⟩
    refine ⟨A, x, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [A]
      · simp [A]
      · exact absurd rfl hij
    · intro j; fin_cases j <;> decide
    · refine ⟨fun i j hij ↦ Fin.ext (congrArg (fun z : Fin 6 ↦ z.1) hij),
        fun i hi ↦ ?_, fun i ↦ ?_⟩
      · simp only [SimpleGraph.top_adj, x, ne_eq, Fin.ext_iff]
        omega
      · fin_cases i <;> decide

end Papers.arxiv_1907_08086
