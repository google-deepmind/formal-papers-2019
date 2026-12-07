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

public import Papers.arxiv_1907_07845.SkewedRemoval
public import Papers.arxiv_1907_07845.ComparabilityInvariance

import Mathlib.Tactic.FinCases

/-!
# Linear-Semiorders: Main Recognition Theorems and Graph Recognition (Sections 4–5)

Formalization of Theorems 18 and 5 in Section 4 (`sec:recog`) and the recognition corollary in
Section 5 (`sec:compa`) of Asahi Takaoka, *"Linear-semiorders and their incomparability graphs"*
(`arXiv:1907.07845v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Structural characterization (`theorem:recognition:structural result`, Theorem 18)**:
   `isLinearSemiorder_iff_exists_edgeSetEo_orientation_no_forbidden` and
   `isLinearSemiorder_iff_exists_orientation_no_forbidden`.
2. **Main recognition and extension synthesis (`theorem:recognition:main`, Theorem 5)**:
   `isLinearSemiorder_iff_algoTwoOrientation_isSome`, `computeObstructionFreeOrientation`,
   `computeRuleFulfillingLinearExtension`, and complexity/iteration bounds for Algorithms 1–3
   (`length_buildTwoSatFormula_le`, `card_pArcs_eq_comparabilityGraph_edgeFinset`,
   `card_fArcs_le_incompEdgeFinset`).
3. **Comparability and incomparability graph recognition (Section 5 Corollary)**:
   `IsComparabilityGraphOfLinearSemiorder`, `IsIncomparabilityGraphOfLinearSemiorder`,
   and algorithmic characterization via Proposition 1, Theorem 19, and Theorem 5.
4. **Nontrivial witness**: positive verification on `chevronOrder`.

## Formalization Notes
- Lemma 10 and Algorithm 3 (,
  `figs/algo3.tex:21`) are invoked in their repaired forms from `RecognitionSetup` and
  `SkewedRemoval`.
-/

@[expose] public section

namespace Papers.arxiv_1907_07845

open Finset

/-! ### 1. Structural Characterization (Theorem 18, `theorem:recognition:structural result`) -/

section StructuralCharacterization
variable {V : Type*}

/-- **Theorem 18 (`theorem:recognition:structural result`), $E_o$ form**: on a finite vertex type
`V`, a strict partial order `P` is a linear-semiorder iff `edgeSetEo P` admits an orientation `F`
such that `P + F` contains no forbidden configurations for $\mathbf{2+2}$, $\mathbf{3+1}$, or
$\mathbf{2+1}$. -/
theorem isLinearSemiorder_iff_exists_edgeSetEo_orientation_no_forbidden [Finite V]
    {P : Digraph V} (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ F : Digraph V, IsEdgeSetOrientation F (edgeSetEo P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) := by
  constructor
  · intro hlin
    obtain ⟨F, hF, hacyc, hno22, hno31⟩ :=
      (isLinearSemiorder_iff_exists_isEdgeSetOrientation_edgeSetEo hP).mp hlin
    exact ⟨F, hF, hno22, hno31, not_isForbiddenTwoPlusOne_of_isAcyclic hacyc⟩
  · rintro ⟨F, hF, hno22, hno31, hno21⟩
    have := Fintype.ofFinite V
    classical
    obtain ⟨hF', hno22', hno31', hno21', hnoObs'⟩ :=
      algo3RemoveObstructions_spec hP hF hno22 hno31 hno21
    have hacyc' := (isAcyclic_sup_iff_not_hasObstruction hP hF' hno22' hno31' hno21').mpr hnoObs'
    exact (isLinearSemiorder_iff_exists_isEdgeSetOrientation_edgeSetEo hP).mpr
      ⟨_, hF', hacyc', hno22', hno31'⟩

/-- **Theorem 18 (`theorem:recognition:structural result`), incomparability-graph form**: on a
finite vertex type `V`, a strict partial order `P` is a linear-semiorder iff
`incomparabilityGraph P` admits an orientation `F` such that `P + F` contains no forbidden
configurations for $\mathbf{2+2}$, $\mathbf{3+1}$, or $\mathbf{2+1}$. -/
theorem isLinearSemiorder_iff_exists_orientation_no_forbidden [Finite V] {P : Digraph V}
    (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ F : Digraph V, F.IsOrientationOf (incomparabilityGraph P) ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F x y z w) ∧
      (∀ x y z : V, ¬ IsForbiddenTwoPlusOne P F x y z) := by
  constructor
  · intro hlin
    obtain ⟨F, hF, hacyc, hno22, hno31⟩ :=
      (isLinearSemiorder_iff_exists_isOrientationOf_incomparabilityGraph hP).mp hlin
    exact ⟨F, hF, hno22, hno31, not_isForbiddenTwoPlusOne_of_isAcyclic hacyc⟩
  · rintro ⟨F, hF, hno22, hno31, hno21⟩
    let F₀ : Digraph V := ⟨fun u v ↦ F.Adj u v ∧ s(u, v) ∈ edgeSetEo P⟩
    have hF₀le : F₀ ≤ F := fun _ _ h ↦ h.1
    have hF₀ : IsEdgeSetOrientation F₀ (edgeSetEo P) := by
      refine ⟨hF.isOriented.anti hF₀le, fun u v ↦ ⟨fun hm ↦ ?_, ?_⟩⟩
      · exact (hF.adj_or_adj_of_adj (edgeSetEo_subset_incomparabilityGraph P hm)).imp
          (fun h1 ↦ ⟨h1, hm⟩) (fun h2 ↦ ⟨h2, Sym2.eq_swap ▸ hm⟩)
      · rintro (⟨_, hm⟩ | ⟨_, hm⟩)
        exacts [hm, Sym2.eq_swap ▸ hm]
    exact (isLinearSemiorder_iff_exists_edgeSetEo_orientation_no_forbidden hP).mpr
      ⟨F₀, hF₀, fun x y z w h ↦ hno22 x y z w (h.mono hF₀le),
        fun x y z w h ↦ hno31 x y z w (h.mono hF₀le),
        fun x y z ⟨hxy, hyz, hzx⟩ ↦ hno21 x y z ⟨hxy, hyz.1, hzx.1⟩⟩

end StructuralCharacterization

/-! ### 2. Main Recognition Theorem and Complexity Bounds (Theorem 5, `theorem:recognition:main`) -/

section MainRecognitionTheorem
variable {V : Type*}

/-- **Theorem 5 (`theorem:recognition:main`), recognition decision**: on a finite linearly-ordered
ground set `V`, a strict partial order `P` is a linear-semiorder iff `algoTwoOrientation P`
succeeds (`isSome`). -/
theorem isLinearSemiorder_iff_algoTwoOrientation_isSome [Fintype V] [LinearOrder V]
    {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ (algoTwoOrientation P).isSome :=
  (isLinearSemiorder_iff_exists_edgeSetEo_orientation_no_forbidden hP).trans
    (algoTwoOrientation_isSome_iff hP).symm

/-- Existence form of Theorem 5: `IsLinearSemiorder P` iff `algoTwoOrientation P = some F` for some
`F`. -/
theorem isLinearSemiorder_iff_exists_algoTwoOrientation_eq_some [Fintype V] [LinearOrder V]
    {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ F : Digraph V, algoTwoOrientation P = some F :=
  (isLinearSemiorder_iff_algoTwoOrientation_isSome hP).trans Option.isSome_iff_exists

/-- Combined Algorithm 2 + repaired Algorithm 3 pipeline returning an obstruction-free
orientation `F'` of `edgeSetEo P` with `P ⊔ F'` acyclic whenever `P` is a linear-semiorder. -/
noncomputable def computeObstructionFreeOrientation [Fintype V] [LinearOrder V]
    (P : Digraph V) [DecidableRel P.Adj] : Option (Digraph V) :=
  (algoTwoOrientation P).map fun F ↦
    let _ := Classical.decRel F.Adj
    algo3RemoveObstructions P F

/-- Soundness of `computeObstructionFreeOrientation`: any returned orientation `F'` orients
`edgeSetEo P`, makes `P ⊔ F'` acyclic, and avoids forbidden $\mathbf{2+2}$ and $\mathbf{3+1}$
(so every linear extension of `P ⊔ F'` fulfills both rules). -/
theorem computeObstructionFreeOrientation_sound [Fintype V] [LinearOrder V]
    {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P)
    {F' : Digraph V} (hF' : computeObstructionFreeOrientation P = some F') :
    IsEdgeSetOrientation F' (edgeSetEo P) ∧ (P ⊔ F').IsAcyclic ∧
      (∀ x y z w : V, ¬ IsForbiddenTwoPlusTwo P F' x y z w) ∧
      (∀ x y z w : V, ¬ IsForbiddenThreePlusOne P F' x y z w) ∧
      (∀ L : Digraph V, IsLinearExtension L (P ⊔ F') →
        IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P) := by
  classical
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hF'
  obtain ⟨hFo, hno22, hno31, hno21⟩ := algoTwoOrientation_sound hP hF
  obtain ⟨hFo', hno22', hno31', hno21', hnoObs'⟩ :=
    algo3RemoveObstructions_spec hP hFo hno22 hno31 hno21
  have hacyc' := (isAcyclic_sup_iff_not_hasObstruction hP hFo' hno22' hno31' hno21').mpr hnoObs'
  exact ⟨hFo', hacyc', hno22', hno31',
    fun L hL ↦ isLinearExtension_and_rules_of_edgeSetEo hP hFo' hno22' hno31' hL⟩

/-- Completeness of `computeObstructionFreeOrientation`: it succeeds iff `P` is a
linear-semiorder. -/
theorem isLinearSemiorder_iff_computeObstructionFreeOrientation_isSome [Fintype V] [LinearOrder V]
    {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ (computeObstructionFreeOrientation P).isSome := by
  rw [computeObstructionFreeOrientation, Option.isSome_map]
  exact isLinearSemiorder_iff_algoTwoOrientation_isSome hP

/-- **Linear-extension synthesis (Theorem 5)**: runs Algorithm 2 (`algoTwoOrientation`) and
repaired Algorithm 3 (`algo3RemoveObstructions`) to obtain an acyclic orientation `P ⊔ F'`, and
extracts a rule-fulfilling linear extension `L` of `P` via `Classical.choose` on
`Digraph.IsAcyclic.exists_isLinearExtension`. -/
noncomputable def computeRuleFulfillingLinearExtension [Fintype V] [LinearOrder V]
    (P : Digraph V) [DecidableRel P.Adj] : Option (Digraph V) := by
  classical
  exact if hP : IsStrictPartialOrder P then
    Option.pmap
      (fun F' (hF' : computeObstructionFreeOrientation P = some F') ↦
        Classical.choose (Digraph.IsAcyclic.exists_isLinearExtension
          (computeObstructionFreeOrientation_sound hP hF').2.1))
      (computeObstructionFreeOrientation P)
      (fun _ h ↦ h)
  else none

/-- Soundness of `computeRuleFulfillingLinearExtension`: any returned `L` is a linear extension of
`P` fulfilling both the $\mathbf{2+2}$ and $\mathbf{3+1}$ rules. -/
theorem computeRuleFulfillingLinearExtension_sound [Fintype V] [LinearOrder V]
    {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P)
    {L : Digraph V} (hL : computeRuleFulfillingLinearExtension P = some L) :
    IsLinearExtension L P ∧ FulfillsTwoPlusTwoRule L P ∧ FulfillsThreePlusOneRule L P := by
  classical
  dsimp only [computeRuleFulfillingLinearExtension] at hL
  simp only [hP, ↓reduceDIte, Option.pmap_eq_some_iff] at hL
  rcases hL with ⟨F', _, hF', rfl⟩
  have hLspec := Classical.choose_spec (Digraph.IsAcyclic.exists_isLinearExtension
    (computeObstructionFreeOrientation_sound hP hF').2.1)
  exact (computeObstructionFreeOrientation_sound hP hF').2.2.2.2 _ hLspec

/-- **Theorem 5 (`theorem:recognition:main`), synthesis characterization**: `P` is a
linear-semiorder iff `computeRuleFulfillingLinearExtension P` returns `some L`, and every such
`L` fulfills the $\mathbf{2+2}$ and $\mathbf{3+1}$ rules. -/
theorem isLinearSemiorder_iff_exists_computeRuleFulfillingLinearExtension [Fintype V]
    [LinearOrder V] {P : Digraph V} [DecidableRel P.Adj] (hP : IsStrictPartialOrder P) :
    IsLinearSemiorder P ↔ ∃ L : Digraph V, computeRuleFulfillingLinearExtension P = some L := by
  classical
  constructor
  · intro hlin
    obtain ⟨F', hF'⟩ := Option.isSome_iff_exists.mp
      ((isLinearSemiorder_iff_computeObstructionFreeOrientation_isSome hP).mp hlin)
    let L := Classical.choose (Digraph.IsAcyclic.exists_isLinearExtension
      (computeObstructionFreeOrientation_sound hP hF').2.1)
    refine ⟨L, ?_⟩
    dsimp only [computeRuleFulfillingLinearExtension]
    simp only [hP, ↓reduceDIte, Option.pmap_eq_some_iff]
    exact ⟨F', hF', hF', rfl⟩
  · rintro ⟨L, hL⟩
    exact (isLinearSemiorder_iff_exists_isLinearExtension_and_rules).mpr
      ⟨L, computeRuleFulfillingLinearExtension_sound hP hL⟩

private lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (B : α → ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B x) : (l.flatMap f).length ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hB a (.head _)) (ih fun x hx ↦ hB x (.tail _ hx))

private lemma length_flatMap_const_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x, (f x).length = k) : (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons _ t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, hk, Nat.mul_add,
      Nat.mul_one]
    exact (Nat.add_le_add_left ih k).trans_eq (Nat.add_comm _ _)

private lemma list_map_sum_le_finset_sum {α : Type*} (s : Finset α) (l : List α)
    (hnodup : l.Nodup) (hsub : ∀ x ∈ l, x ∈ s) (f : α → ℕ) :
    (l.map f).sum ≤ ∑ x ∈ s, f x := by
  classical
  induction l generalizing s with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    have ha : a ∈ s := hsub a (.head _)
    have ht : ∀ x ∈ t, x ∈ s.erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxa ↦ hnodup.1 (hxa ▸ hx), hsub x (.tail _ hx)⟩
    have hsum : ∑ x ∈ s, f x = f a + ∑ x ∈ s.erase a, f x :=
      (Finset.add_sum_erase s f ha).symm
    simp only [List.map_cons, List.sum_cons, hsum]
    exact Nat.add_le_add_left (ih (s.erase a) hnodup.2 ht) (f a)

private lemma length_algo2PairBlock_le [Fintype V] [LinearOrder V] (A B : Finset V)
    (u v x y : V) : (algo2PairBlock A B u v x y).length ≤ 2 * (A.card + B.card) := by
  rw [algo2PairBlock_def]
  split_ifs
  · rw [List.length_append]
    have h1 := length_flatMap_const_le (A.sort (· ≤ ·)) (fun w ↦ pairClauses u v v w) 2
      (fun _ ↦ by simp [pairClauses_def])
    have h2 := length_flatMap_const_le (B.sort (· ≤ ·)) (fun z ↦ pairClauses x y y z) 2
      (fun _ ↦ by simp [pairClauses_def])
    rw [Finset.length_sort] at h1 h2
    omega
  · simp

private lemma card_algo2EdgeClauses_le [Fintype V] [LinearOrder V] {P : Digraph V}
    (hP : IsStrictPartialOrder P) [DecidableRel P.Adj] (u v : V) :
    (algo2EdgeClauses P u v).length ≤ 9 * Fintype.card V := by
  rw [algo2EdgeClauses_def]
  dsimp only
  set unv := upperFinset P u ∩ incompFinset P v
  set nuv := incompFinset P u ∩ upperFinset P v
  set lnv := lowerFinset P u ∩ incompFinset P v
  set nlv := incompFinset P u ∩ lowerFinset P v
  have hd_unv_nuv : Disjoint unv nuv := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    ((incomparabilityGraph_adj P w u).mp
      (mem_incompFinset.mp (Finset.mem_inter.mp hw2).1)).2.2
      (mem_upperFinset.mp (Finset.mem_inter.mp hw1).1)
  have hd_lnv_nlv : Disjoint lnv nlv := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    ((incomparabilityGraph_adj P w u).mp
      (mem_incompFinset.mp (Finset.mem_inter.mp hw2).1)).2.1
      (mem_lowerFinset.mp (Finset.mem_inter.mp hw1).1)
  have hd_unv_lnv : Disjoint unv lnv := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    hP.not_adj_symm (mem_upperFinset.mp (Finset.mem_inter.mp hw1).1)
      (mem_lowerFinset.mp (Finset.mem_inter.mp hw2).1)
  have hd_nuv_nlv : Disjoint nuv nlv := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    hP.not_adj_symm (mem_upperFinset.mp (Finset.mem_inter.mp hw1).2)
      (mem_lowerFinset.mp (Finset.mem_inter.mp hw2).2)
  have hle_sum : ∀ {A B : Finset V}, Disjoint A B → A.card + B.card ≤ Fintype.card V :=
    fun {A B} hAB ↦ (Finset.card_union_of_disjoint hAB).symm ▸ Finset.card_le_univ (A ∪ B)
  have h1 := length_algo2PairBlock_le unv nuv u v v u
  have h2 := length_algo2PairBlock_le lnv nlv u v v u
  have h3 := length_algo2PairBlock_le unv lnv u v u v
  have h4 := length_algo2PairBlock_le nuv nlv v u v u
  have hs1 := hle_sum hd_unv_nuv
  have hs2 := hle_sum hd_lnv_nlv
  have hs3 := hle_sum hd_unv_lnv
  have hs4 := hle_sum hd_nuv_nlv
  have hf1 : ((unv.filter fun w ↦ s(v, w) ∈ computeEo P).sort (· ≤ ·)).length ≤ unv.card := by
    rw [Finset.length_sort]; exact Finset.card_filter_le _ _
  have hf2 : ((nuv.filter fun z ↦ s(u, z) ∈ computeEo P).sort (· ≤ ·)).length ≤ nuv.card := by
    rw [Finset.length_sort]; exact Finset.card_filter_le _ _
  simp only [List.length_append, List.length_map]
  omega

/-- Number of undirected edges in `incompEdgeFinset P` equals
`(incomparabilityGraph P).edgeFinset.card` ($\bar{m}$). -/
theorem card_incompEdgeFinset [Fintype V] [DecidableEq V] (P : Digraph V) [DecidableRel P.Adj]
    [DecidableRel (incomparabilityGraph P).Adj] :
    (incompEdgeFinset P).card = (incomparabilityGraph P).edgeFinset.card := by
  congr 1; ext e; simp

/-- **Algorithm 2 2-SAT clause count bound ($O(n \bar{m})$)**: for a strict partial order `P` on
`n = Fintype.card V` vertices and $\bar{m} = \lvert E(\overline{G})\rvert$, the 2-CNF formula
`buildTwoSatFormula P` contains at most `9 * n * \bar{m}` clauses (and
`(computeEo P).card ≤ \bar{m}`). -/
theorem length_buildTwoSatFormula_le [Fintype V] [LinearOrder V] {P : Digraph V}
    [DecidableRel P.Adj] (hP : IsStrictPartialOrder P)
    [DecidableRel (incomparabilityGraph P).Adj] :
    (computeEo P).card ≤ (incomparabilityGraph P).edgeFinset.card ∧
      (buildTwoSatFormula P).clauses.length ≤
        9 * Fintype.card V * (incomparabilityGraph P).edgeFinset.card := by
  have heo_sub : computeEo P ⊆ incompEdgeFinset P := fun e he ↦
    mem_incompEdgeFinset.mpr (edgeSetEo_subset_incomparabilityGraph P
      ((coe_computeEo P hP) ▸ Finset.mem_coe.mpr he))
  have heo_card : (computeEo P).card ≤ (incomparabilityGraph P).edgeFinset.card :=
    (Finset.card_le_card heo_sub).trans_eq (card_incompEdgeFinset P)
  refine ⟨heo_card, ?_⟩
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  let B : V → ℕ := fun u ↦
    (vs.map fun v ↦
      if u < v ∧ s(u, v) ∈ computeEo P then 9 * Fintype.card V else 0).sum
  have h1 : (buildTwoSatFormula P).clauses.length ≤ (vs.map B).sum := by
    refine length_flatMap_le vs _ B fun u _ ↦ ?_
    refine length_flatMap_le vs _ _ fun v _ ↦ ?_
    split_ifs
    · exact card_algo2EdgeClauses_le hP u v
    · simp
  have hmap_sum : ∀ f : V → ℕ, (vs.map f).sum ≤ ∑ v ∈ (Finset.univ : Finset V), f v :=
    fun f ↦ list_map_sum_le_finset_sum Finset.univ vs (Finset.sort_nodup _ _)
      (fun _ _ ↦ Finset.mem_univ _) f
  have h2 : (vs.map B).sum ≤
      ∑ u ∈ (Finset.univ : Finset V), ∑ v ∈ (Finset.univ : Finset V),
        if u < v ∧ s(u, v) ∈ computeEo P then 9 * Fintype.card V else 0 :=
    (hmap_sum B).trans (Finset.sum_le_sum fun u _ ↦ hmap_sum _)
  let pairs := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 < p.2 ∧ s(p.1, p.2) ∈ computeEo P
  have h3 : (∑ u ∈ (Finset.univ : Finset V), ∑ v ∈ (Finset.univ : Finset V),
      if u < v ∧ s(u, v) ∈ computeEo P then 9 * Fintype.card V else 0) =
      pairs.card * (9 * Fintype.card V) := by
    rw [← Finset.sum_product']
    have hfp : (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V) =
        (Finset.univ : Finset (V × V)) := Finset.univ_product_univ
    rw [hfp, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hpairs : pairs.card ≤ (computeEo P).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2))
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.2) fun p hp q hq hpq ↦ ?_
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hq' := (Finset.mem_filter.mp hq).2.1
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm hp' (h1 ▸ h2 ▸ hq'))
  calc
    (buildTwoSatFormula P).clauses.length ≤ (vs.map B).sum := h1
    _ ≤ ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ,
        if u < v ∧ s(u, v) ∈ computeEo P then 9 * Fintype.card V else 0 := h2
    _ = pairs.card * (9 * Fintype.card V) := h3
    _ = 9 * Fintype.card V * pairs.card := Nat.mul_comm _ _
    _ ≤ 9 * Fintype.card V * (computeEo P).card := Nat.mul_le_mul_left _ hpairs
    _ ≤ 9 * Fintype.card V * (incomparabilityGraph P).edgeFinset.card :=
      Nat.mul_le_mul_left _ heo_card

/-- **Algorithm 3 outer-loop size**: the number of directed arcs `(u, v) ∈ P` iterated by each
phase of Algorithm 3 equals $m = \lvert E(G)\rvert =
\lvert E(\mathrm{comparabilityGraph}\ P)\rvert$. -/
theorem card_pArcs_eq_comparabilityGraph_edgeFinset [Fintype V] {P : Digraph V}
    [DecidableRel P.Adj] (hP : IsStrictPartialOrder P)
    [DecidableRel (comparabilityGraph P).Adj] :
    ((Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2).card =
      (comparabilityGraph P).edgeFinset.card := by
  classical
  let S := (Finset.univ : Finset (V × V)).filter fun p ↦ P.Adj p.1 p.2
  change S.card = (comparabilityGraph P).edgeFinset.card
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    (fun e he ↦ ?_)
  · have hadj : P.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    simpa [SimpleGraph.mem_edgeFinset] using ⟨hP.ne_of_adj hadj, Or.inl hadj⟩
  · have hp' : P.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hq' : P.Adj q.1 q.2 := (Finset.mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (hP.not_adj_symm hp' (h1 ▸ h2 ▸ hq')).elim
  · induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, comparabilityGraph_adj] at he
    rcases he.2 with huv | hvu
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩, Sym2.eq_swap⟩

/-- **Algorithm 3 inner-loop pair count bound**: for any orientation `F` of `edgeSetEo P`, the
number of arcs of `F` is at most $\bar{m} = \lvert E(\overline{G})\rvert$, so the inner arc-pair
loop `arcs ×ˢ arcs` in Algorithm 3 scans at most $\bar{m}^2$ pairs per `(u, v) ∈ P` (total $O(m
\bar{m}^2)$ across all $m$ arcs of $P$). -/
theorem card_fArcs_le_incompEdgeFinset [Fintype V] {P F : Digraph V}
    [DecidableRel F.Adj] (hF : IsEdgeSetOrientation F (edgeSetEo P))
    [DecidableRel (incomparabilityGraph P).Adj] :
    let arcs := (Finset.univ : Finset (V × V)).filter fun p ↦ F.Adj p.1 p.2
    arcs.card ≤ (incomparabilityGraph P).edgeFinset.card ∧
      (arcs ×ˢ arcs).card ≤ (incomparabilityGraph P).edgeFinset.card ^ 2 := by
  classical
  intro arcs
  have harcs : arcs.card ≤ (incomparabilityGraph P).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) (fun p hp ↦ ?_)
      fun p hp q hq hpq ↦ ?_
    · simpa [SimpleGraph.mem_edgeFinset] using
        edgeSetEo_subset_incomparabilityGraph P (hF.mem_of_adj (Finset.mem_filter.mp hp).2)
    · have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact (hF.isOriented.not_adj_symm hp' (h1 ▸ h2 ▸ hq')).elim
  refine ⟨harcs, ?_⟩
  rw [Finset.card_product, ← sq]
  exact Nat.pow_le_pow_left harcs 2

end MainRecognitionTheorem

/-! ### 3. Comparability and Incomparability Graph Recognition (Section 5 Corollary) -/

section GraphRecognitionCorollary
variable {V : Type*}

/-- `G : SimpleGraph V` is the comparability graph of a linear-semiorder if there exists a
transitive orientation `P` of `G` that is a linear-semiorder. -/
def IsComparabilityGraphOfLinearSemiorder (G : SimpleGraph V) : Prop :=
  ∃ P : Digraph V, P.IsTransitiveOrientationOf G ∧ IsLinearSemiorder P

lemma isComparabilityGraphOfLinearSemiorder_def (G : SimpleGraph V) :
    IsComparabilityGraphOfLinearSemiorder G =
      (∃ P : Digraph V, P.IsTransitiveOrientationOf G ∧ IsLinearSemiorder P) := rfl

@[grind =] theorem isComparabilityGraphOfLinearSemiorder_iff {G : SimpleGraph V} :
    IsComparabilityGraphOfLinearSemiorder G ↔
      ∃ P : Digraph V, P.IsTransitiveOrientationOf G ∧ IsLinearSemiorder P := .rfl

/-- Any comparability graph of a linear-semiorder is a comparability graph. -/
theorem IsComparabilityGraphOfLinearSemiorder.isComparabilityGraph {G : SimpleGraph V}
    (h : IsComparabilityGraphOfLinearSemiorder G) : G.IsComparabilityGraph :=
  let ⟨P, hP, _⟩ := h; SimpleGraph.isComparabilityGraph_iff.mpr ⟨P, hP⟩

/-- `G : SimpleGraph V` is the incomparability graph of a linear-semiorder if there exists a
strict partial order `P` that is a linear-semiorder with `incomparabilityGraph P = G`. -/
def IsIncomparabilityGraphOfLinearSemiorder (G : SimpleGraph V) : Prop :=
  ∃ P : Digraph V, IsStrictPartialOrder P ∧ IsLinearSemiorder P ∧ incomparabilityGraph P = G

lemma isIncomparabilityGraphOfLinearSemiorder_def (G : SimpleGraph V) :
    IsIncomparabilityGraphOfLinearSemiorder G =
      (∃ P : Digraph V, IsStrictPartialOrder P ∧ IsLinearSemiorder P ∧
        incomparabilityGraph P = G) := rfl

@[grind =] theorem isIncomparabilityGraphOfLinearSemiorder_iff {G : SimpleGraph V} :
    IsIncomparabilityGraphOfLinearSemiorder G ↔
      ∃ P : Digraph V, IsStrictPartialOrder P ∧ IsLinearSemiorder P ∧
        incomparabilityGraph P = G := .rfl

/-- `G` is the incomparability graph of a linear-semiorder iff `Gᶜ` is the comparability graph of
a linear-semiorder. -/
theorem isIncomparabilityGraphOfLinearSemiorder_iff_compl {G : SimpleGraph V} :
    IsIncomparabilityGraphOfLinearSemiorder G ↔ IsComparabilityGraphOfLinearSemiorder Gᶜ := by
  constructor
  · rintro ⟨P, hP, hlin, rfl⟩
    refine ⟨P, ?_, hlin⟩
    rw [compl_incomparabilityGraph]
    exact hP.isTransitiveOrientationOf_comparabilityGraph
  · rintro ⟨P, hP, hlin⟩
    obtain ⟨hPs, hcomp⟩ := isStrictPartialOrder_of_isTransitiveOrientationOf hP
    refine ⟨P, hPs, hlin, ?_⟩
    rw [incomparabilityGraph_def, hcomp, compl_compl]

/-- By Theorem 19 (`comparability invariant`), for any transitive orientation `P` of `G` on a
finite type `V`, `G` is the comparability graph of a linear-semiorder iff `P` is a
linear-semiorder. -/
theorem isComparabilityGraphOfLinearSemiorder_iff_of_transitive [Finite V] {G : SimpleGraph V}
    {P : Digraph V} (hP : P.IsTransitiveOrientationOf G) :
    IsComparabilityGraphOfLinearSemiorder G ↔ IsLinearSemiorder P := by
  obtain ⟨hPs, hcomp⟩ := isStrictPartialOrder_of_isTransitiveOrientationOf hP
  refine ⟨?_, fun hlin ↦ ⟨P, hP, hlin⟩⟩
  rintro ⟨P', hP', hlin'⟩
  obtain ⟨hPs', hcomp'⟩ := isStrictPartialOrder_of_isTransitiveOrientationOf hP'
  exact (isLinearSemiorder_iff_of_comparabilityGraph_eq hPs hPs'
    (hcomp.trans hcomp'.symm)).mpr hlin'

/-- **Section 5 Corollary, Part 1**: on a finite linearly-ordered vertex type `V`, `G` is the
comparability graph of a linear-semiorder iff `G.IsComparabilityGraph` holds and
`algoTwoOrientation` succeeds on the transitive orientation `obtainTransitiveOrientation hG`. -/
theorem isComparabilityGraphOfLinearSemiorder_iff_algoTwoOrientation [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    IsComparabilityGraphOfLinearSemiorder G ↔
      ∃ hG : G.IsComparabilityGraph,
        let P := (obtainTransitiveOrientation hG).toDigraph
        let _ := Classical.decRel P.Adj
        (algoTwoOrientation P).isSome := by
  classical
  constructor
  · intro h
    have hG := h.isComparabilityGraph
    refine ⟨hG, ?_⟩
    have hP := isTransitiveOrientationOf_obtainTransitiveOrientation hG
    have hPs := (isStrictPartialOrder_of_isTransitiveOrientationOf hP).1
    exact (isLinearSemiorder_iff_algoTwoOrientation_isSome hPs).mp
      ((isComparabilityGraphOfLinearSemiorder_iff_of_transitive hP).mp h)
  · rintro ⟨hG, hsome⟩
    have hP := isTransitiveOrientationOf_obtainTransitiveOrientation hG
    have hPs := (isStrictPartialOrder_of_isTransitiveOrientationOf hP).1
    exact (isComparabilityGraphOfLinearSemiorder_iff_of_transitive hP).mpr
      ((isLinearSemiorder_iff_algoTwoOrientation_isSome hPs).mpr hsome)

/-- **Section 5 Corollary, Part 2**: on a finite linearly-ordered vertex type `V`, `G` is the
incomparability graph of a linear-semiorder iff `Gᶜ.IsComparabilityGraph` holds and
`algoTwoOrientation` succeeds on `obtainTransitiveOrientation hGc`. -/
theorem isIncomparabilityGraphOfLinearSemiorder_iff_algoTwoOrientation [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) :
    IsIncomparabilityGraphOfLinearSemiorder G ↔
      ∃ hGc : Gᶜ.IsComparabilityGraph,
        let P := (obtainTransitiveOrientation hGc).toDigraph
        let _ := Classical.decRel P.Adj
        (algoTwoOrientation P).isSome :=
  isIncomparabilityGraphOfLinearSemiorder_iff_compl.trans
    (isComparabilityGraphOfLinearSemiorder_iff_algoTwoOrientation Gᶜ)

/-- Complement-graph edge count identity matching the $O(n \bar{m})$-to-$O(n m)$ bound in
Section 5: the number of non-edges of `Gᶜ` equals the number of edges $m$ of `G`. -/
theorem card_compl_compl_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (Gᶜ)ᶜ.Adj] :
    (Gᶜ)ᶜ.edgeFinset.card = G.edgeFinset.card := by
  congr 1; simp

end GraphRecognitionCorollary

/-! ### 4. Nontrivial Witness -/

section Witness

/-- Positive witness for Theorems 5 and 18 and the Section 5 Corollary on `chevronOrder`. -/
theorem recognitionMain_positive_witness :
    let _ := Classical.decRel chevronOrder.Adj
    (algoTwoOrientation chevronOrder).isSome = true ∧
      IsComparabilityGraphOfLinearSemiorder (comparabilityGraph chevronOrder) ∧
      IsIncomparabilityGraphOfLinearSemiorder (incomparabilityGraph chevronOrder) := by
  classical
  have hP : IsStrictPartialOrder chevronOrder := isLinearSemiorder_chevronOrder.isStrictPartialOrder
  refine ⟨(isLinearSemiorder_iff_algoTwoOrientation_isSome hP).mp isLinearSemiorder_chevronOrder,
    ⟨chevronOrder, hP.isTransitiveOrientationOf_comparabilityGraph,
      isLinearSemiorder_chevronOrder⟩,
    ⟨chevronOrder, hP, isLinearSemiorder_chevronOrder, rfl⟩⟩

end Witness

end Papers.arxiv_1907_07845
