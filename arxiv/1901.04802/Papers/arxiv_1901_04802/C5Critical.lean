module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chula J. Jayawardene, "Star-critical Ramsey
   numbers for cycles versus the complete graph on 5 vertices", arXiv:1901.04802,
   https://arxiv.org/abs/1901.04802v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5
public import Papers.arxiv_1901_04802.C5Ramsey
public import Papers.arxiv_1901_04802.C5Classification

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Critical $4K_4$ Decomposition (Lemma 6) and Exact Ramsey Number $r(C_5, K_5) = 17$

This module formalizes the $(C_5, K_5)$ critical structure theorem (`lemma6`) and exact Ramsey
evaluation `edgeRamseyNumber₂_cycleGraph_five_top_five` from Jayawardene (`arXiv:1901.04802`),
together with shared cycle and $I_5$ exclusion helpers reused by higher-cycle sections:

- `mkCycleCopy_of_inj`, `not_indep5_vtx`, `not_c6`, `not_c7`, `not_c8`, `not_c9`: cycle-copy
  constructor and finite vertex-list contradiction helpers.
- `ramsey_k5_upper_of_4K`: general upper-bound reduction $r(C_n, K_5) \le 4n - 3$ ($n \ge 5$)
  from $4K_{n-1}$ containment at order $4(n - 1)$.
- `lemma6`: every $(C_5, I_5)$-free graph of order $16$ contains $4K_4$.
- `edgeRamseyNumber₂_cycleGraph_five_top_five`: exact Ramsey number $r(C_5, K_5) = 17$.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 1. Shared Cycle and Independent-Set Helpers -/

/-- Constructs a `Copy (cycleGraph (m + 3)) G` from an injective cyclic walk `v`. -/
@[expose] def mkCycleCopy_of_inj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (v : Fin (m + 3) → V) (hinj : Function.Injective v)
    (hstep : ∀ i : Fin (m + 3), G.Adj (v i) (v (i + 1))) :
    Copy (cycleGraph (m + 3)) G where
  toHom := ⟨v, fun {a b} hab ↦ by
    rw [cycleGraph_adj] at hab
    rcases hab with h1 | h1
    · have ha : b + 1 = a := ((eq_add_of_sub_eq h1).trans (add_comm 1 b)).symm
      exact ha ▸ (hstep b).symm
    · have hb : a + 1 = b := ((eq_add_of_sub_eq h1).trans (add_comm 1 a)).symm
      exact hb ▸ hstep a⟩
  injective' := hinj

@[simp]
theorem mkCycleCopy_of_inj_apply {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (v : Fin (m + 3) → V) (hinj : Function.Injective v)
    (hstep : ∀ i : Fin (m + 3), G.Adj (v i) (v (i + 1))) (i : Fin (m + 3)) :
    mkCycleCopy_of_inj v hinj hstep i = v i := rfl

private lemma not_indep_of_fn {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hind : G.IndepSetFree k) (v : Fin k → V) (hinj : Function.Injective v)
    (hnadj : ∀ i j : Fin k, i ≠ j → ¬ G.Adj (v i) (v j)) : False := by
  classical
  refine hind (Finset.univ.image v) ⟨fun x hx y hy hxy hadj ↦ ?_, by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  exact hnadj i j (fun h ↦ hxy (congrArg v h)) hadj

/-- No five pairwise distinct, pairwise non-adjacent vertices exist in an `I_5`-free graph. -/
theorem not_indep5_vtx {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 5)
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄)
    (h34 : v₃ ≠ v₄) (n01 : ¬ G.Adj v₀ v₁) (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃)
    (n04 : ¬ G.Adj v₀ v₄) (n12 : ¬ G.Adj v₁ v₂) (n13 : ¬ G.Adj v₁ v₃) (n14 : ¬ G.Adj v₁ v₄)
    (n23 : ¬ G.Adj v₂ v₃) (n24 : ¬ G.Adj v₂ v₄) (n34 : ¬ G.Adj v₃ v₄) : False := by
  let v : Fin 5 → V := ![v₀, v₁, v₂, v₃, v₄]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  refine not_indep_of_fn hind v hinj fun i j hij hadj ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hadj <;>
      (first
        | exact absurd rfl hij
        | exact absurd hadj (by assumption)
        | exact absurd hadj.symm (by assumption))

/-- No six vertices in a `C_6`-free graph form a 6-cycle. -/
theorem not_c6 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 6).Free G)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V} (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h35 : v₃ ≠ v₅) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) : False := by
  have h01n := h01.ne; have h12n := h12.ne; have h23n := h23.ne
  have h34n := h34.ne; have h45n := h45.ne; have h50n := h50.ne
  let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  exact hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by fin_cases i <;> dsimp [v] <;> assumption⟩

/-- No seven vertices in a `C_7`-free graph form a 7-cycle. -/
theorem not_c7 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 7).Free G)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ : V} (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆)
    (h46 : v₄ ≠ v₆) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h60 : G.Adj v₆ v₀) : False := by
  have h01n := h01.ne; have h12n := h12.ne; have h23n := h23.ne; have h34n := h34.ne
  have h45n := h45.ne; have h56n := h56.ne; have h60n := h60.ne
  let v : Fin 7 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  exact hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by fin_cases i <;> dsimp [v] <;> assumption⟩

/-- No eight vertices in a `C_8`-free graph form an 8-cycle. -/
theorem not_c8 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 8).Free G)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆)
    (h27 : v₂ ≠ v₇) (h35 : v₃ ≠ v₅) (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇) (h46 : v₄ ≠ v₆)
    (h47 : v₄ ≠ v₇) (h57 : v₅ ≠ v₇) (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆)
    (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀) : False := by
  have h01n := h01.ne; have h12n := h12.ne; have h23n := h23.ne; have h34n := h34.ne
  have h45n := h45.ne; have h56n := h56.ne; have h67n := h67.ne; have h70n := h70.ne
  let v : Fin 8 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  exact hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by fin_cases i <;> dsimp [v] <;> assumption⟩

/-- No nine vertices in a `C_9`-free graph form a 9-cycle. -/
theorem not_c9 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 9).Free G)
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V} (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h05 : v₀ ≠ v₅) (h06 : v₀ ≠ v₆) (h07 : v₀ ≠ v₇) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆) (h17 : v₁ ≠ v₇) (h18 : v₁ ≠ v₈) (h24 : v₂ ≠ v₄)
    (h25 : v₂ ≠ v₅) (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇) (h28 : v₂ ≠ v₈) (h35 : v₃ ≠ v₅)
    (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇) (h38 : v₃ ≠ v₈) (h46 : v₄ ≠ v₆) (h47 : v₄ ≠ v₇)
    (h48 : v₄ ≠ v₈) (h57 : v₅ ≠ v₇) (h58 : v₅ ≠ v₈) (h68 : v₆ ≠ v₈) (h01 : G.Adj v₀ v₁)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h78 : G.Adj v₇ v₈) (h80 : G.Adj v₈ v₀) : False := by
  have h01n := h01.ne; have h12n := h12.ne; have h23n := h23.ne; have h34n := h34.ne
  have h45n := h45.ne; have h56n := h56.ne; have h67n := h67.ne; have h78n := h78.ne
  have h80n := h80.ne
  let v : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij <;>
      (first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption))
  exact hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by fin_cases i <;> dsimp [v] <;> assumption⟩

/-! ### 2. General $r(C_n, K_5) \le 4n - 3$ Reduction and $R_{16,1}$ Lower Bound -/

private lemma disjoint_ne {V : Type*} {X Y : Finset V} (hd : Disjoint X Y)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) : u ≠ v :=
  fun h ↦ Finset.disjoint_left.mp hd hu (h ▸ hv)

private lemma exists_indep_triple_of_cliques {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 4 ≤ n) (hcyc : (cycleGraph n).Free G) {K₁ K₂ K₃ S₁ S₂ S₃ : Finset V}
    (hK₁ : G.IsNClique (n - 1) K₁) (hK₂ : G.IsNClique (n - 1) K₂) (hK₃ : G.IsNClique (n - 1) K₃)
    (h12 : Disjoint K₁ K₂) (h13 : Disjoint K₁ K₃) (h23 : Disjoint K₂ K₃)
    (hS₁ : S₁ ⊆ K₁) (hS₂ : S₂ ⊆ K₂) (hS₃ : S₃ ⊆ K₃)
    (hc₁ : 2 ≤ #S₁) (hc₂ : 2 ≤ #S₂) (hc₃ : 2 ≤ #S₃) :
    ∃ a ∈ S₁, ∃ b ∈ S₂, ∃ c ∈ S₃, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
  classical
  have avoid_S1 : ∀ {K S : Finset V}, G.IsNClique (n - 1) K → Disjoint K₁ K → S ⊆ K → 2 ≤ #S →
      ∃ x ∈ S, ∀ a ∈ S₁, ¬ G.Adj a x := fun {K S} hK h1K hSK hcS ↦ by
    let B := S.filter fun x ↦ ∃ a ∈ S₁, G.Adj a x
    have hB1 : #B ≤ 1 := Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
      rcases Finset.mem_filter.mp hx₁ with ⟨hx₁S, a₁, ha₁, h₁⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨hx₂S, a₂, ha₂, h₂⟩
      exact (clique_pair_cross_edge_unique hn hcyc hK₁ hK h1K
        (hS₁ ha₁) (hS₁ ha₂) (hSK hx₁S) (hSK hx₂S) h₁ h₂).2
    obtain ⟨x, hxS, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : #B < #S)
    exact ⟨x, hxS, fun a ha hadj ↦ hxB (Finset.mem_filter.mpr ⟨hxS, a, ha, hadj⟩)⟩
  obtain ⟨b, hbS, hb_av⟩ := avoid_S1 hK₂ h12 hS₂ hc₂
  obtain ⟨c, hcS, hc_av⟩ := avoid_S1 hK₃ h13 hS₃ hc₃
  by_cases hbc : G.Adj b c
  · obtain ⟨b', hb'S, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < #S₂) b
    have hb'c : ¬ G.Adj b' c := fun h ↦ hb'ne (clique_pair_cross_edge_unique hn hcyc hK₂ hK₃ h23
      (hS₂ hb'S) (hS₂ hbS) (hS₃ hcS) (hS₃ hcS) h hbc).1
    have hb'1 : b' ∉ K₁ := Finset.disjoint_right.mp h12 (hS₂ hb'S)
    have hle1 : #(K₁.filter fun a ↦ G.Adj b' a) ≤ 1 :=
      clique_single_neighbor_le_one_of_cycleGraph_free hn hcyc hK₁ hb'1
    obtain ⟨a, haS, hab'⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : #(K₁.filter fun a ↦ G.Adj b' a) < #S₁)
    exact ⟨a, haS, b', hb'S, c, hcS, fun h ↦ hab' (Finset.mem_filter.mpr ⟨hS₁ haS, h.symm⟩),
      hc_av a haS, hb'c⟩
  · obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < #S₁)
    exact ⟨a, haS, b, hbS, c, hcS, hb_av a haS, hc_av a haS, hbc⟩

/-- Upper bound `r(C_n, K_5) ≤ 4 * n - 3` (`n ≥ 5`) from `4K_{n-1}` containment on `4 * (n - 1)`
vertices. -/
theorem ramsey_k5_upper_of_4K {n : ℕ} (hn : 5 ≤ n)
    (h4K : ∀ {G : SimpleGraph (Fin (4 * (n - 1)))},
      (cycleGraph n).Free G → G.IndepSetFree 5 → ContainsDisjointCliques G 4 (n - 1)) :
    edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) ≤ 4 * n - 3 := by
  rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
  obtain ⟨G, hcyc, hind⟩ := not_isEdgeRamsey₂_top_iff_exists.mp hnot
  classical
  let v : Fin (4 * n - 3) := ⟨0, by omega⟩
  let S : Finset (Fin (4 * n - 3)) := ({v} : Finset _)ᶜ
  have hScard : Fintype.card (S : Set (Fin (4 * n - 3))) = 4 * (n - 1) :=
    (Fintype.card_coe S).trans (by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega)
  let eS : S ≃ Fin (4 * (n - 1)) := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hScard)
  have hS4K : ContainsDisjointCliques (G.induce (S : Set (Fin (4 * n - 3)))) 4 (n - 1) :=
    (containsDisjointCliques_iff_of_iso (Iso.map eS (G.induce (S : Set _))) 4 (n - 1)).mpr
      (h4K (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (S : Set _)).comp
        ((Iso.map eS _).symm.toEmbedding.toCopy.comp g)⟩)
        (fun T hT ↦ (hind.induce _) (T.map eS.symm.toEmbedding) ⟨fun a ha b hb hab hadj ↦ by
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hT.isIndepSet ha' hb' (fun h ↦ hab (congrArg eS.symm h))
            ((Iso.map eS _).symm.map_adj_iff.mp hadj), by simp [hT.card_eq]⟩))
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp hS4K
  let emb : (S : Set (Fin (4 * n - 3))) ↪ Fin (4 * n - 3) := ⟨Subtype.val, Subtype.val_injective⟩
  let K : Fin 4 → Finset (Fin (4 * n - 3)) := fun i ↦ (f i).map emb
  have hK_clq : ∀ i, G.IsNClique (n - 1) (K i) := fun i ↦ ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact (hf i).isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)),
    by simp [K, (hf i).card_eq]⟩
  have hK_disj : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij ↦
    (Finset.disjoint_map emb).mpr (hdisj i j hij)
  have hv_notK : ∀ i, v ∉ K i := fun i hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨x', _, hx'⟩
    exact Finset.mem_compl.mp x'.2 (Finset.mem_singleton.mpr hx')
  let A : Fin 4 → Finset (Fin (4 * n - 3)) := fun i ↦ (K i).filter (fun x ↦ ¬ G.Adj v x)
  have hA_sub : ∀ i, A i ⊆ K i := fun i ↦ Finset.filter_subset _ _
  have hA_card : ∀ i, 3 ≤ #(A i) := fun i ↦ by
    have hsplit := Finset.card_filter_add_card_filter_not (s := K i) (p := fun a ↦ G.Adj v a)
    have hle1 := clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc
      (hK_clq i) (hv_notK i)
    have hKc := (hK_clq i).card_eq
    change #((K i).filter fun a ↦ G.Adj v a) + #(A i) = #(K i) at hsplit; omega
  let bad0 (j : Fin 4) := (A 0).filter fun a ↦ ∃ x ∈ A j, G.Adj a x
  have hbad_le : ∀ {j : Fin 4}, 0 ≠ j → #(bad0 j) ≤ 1 := fun {j} h0j ↦
    Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
      rcases Finset.mem_filter.mp ha₁ with ⟨ha₁A, x₁, hx₁A, h₁⟩
      rcases Finset.mem_filter.mp ha₂ with ⟨ha₂A, x₂, hx₂A, h₂⟩
      exact (clique_pair_cross_edge_unique (by omega) hcyc (hK_clq 0) (hK_clq j)
        (hK_disj 0 j h0j) (hA_sub 0 ha₁A) (hA_sub 0 ha₂A) (hA_sub j hx₁A) (hA_sub j hx₂A)
        h₁ h₂).1
  obtain ⟨a₀, ha₀A, ha₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := (Finset.card_union_le (bad0 1) (bad0 2)).trans
      (Nat.add_le_add (hbad_le (by decide)) (hbad_le (by decide)))
    have := hA_card 0; omega : #(bad0 1 ∪ bad0 2) < #(A 0))
  simp only [Finset.mem_union, Finset.mem_filter, bad0, ha₀A, true_and, not_or, not_exists,
    not_and] at ha₀_not
  let A3' := (A 3).filter fun d ↦ ¬ G.Adj a₀ d
  have hA3'_c : 2 ≤ #A3' := by
    have hsp := Finset.card_filter_add_card_filter_not (s := A 3) (p := fun d ↦ G.Adj a₀ d)
    have h1 := clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc (hK_clq 3)
      (Finset.disjoint_left.mp (hK_disj 0 3 (by decide)) (hA_sub 0 ha₀A))
    have hsub : (A 3).filter (fun d ↦ G.Adj a₀ d) ⊆ (K 3).filter (fun d ↦ G.Adj a₀ d) :=
      Finset.filter_subset_filter _ (hA_sub 3)
    have hc3 := hA_card 3; have h1' := Finset.card_le_card hsub
    change #((A 3).filter fun d ↦ G.Adj a₀ d) + #A3' = #(A 3) at hsp; omega
  obtain ⟨a₁, ha₁A, a₂, ha₂A, a₃, ha₃A', hn12, hn13, hn23⟩ :=
    exists_indep_triple_of_cliques (by omega) hcyc (hK_clq 1) (hK_clq 2) (hK_clq 3)
      (hK_disj 1 2 (by decide)) (hK_disj 1 3 (by decide)) (hK_disj 2 3 (by decide))
      (hA_sub 1) (hA_sub 2) ((Finset.filter_subset _ _).trans (hA_sub 3))
      (by have := hA_card 1; omega) (by have := hA_card 2; omega) hA3'_c
  have ha₃A := (Finset.mem_filter.mp ha₃A').1
  have hn03 : ¬ G.Adj a₀ a₃ := (Finset.mem_filter.mp ha₃A').2
  have hk0 := hA_sub 0 ha₀A; have hk1 := hA_sub 1 ha₁A
  have hk2 := hA_sub 2 ha₂A; have hk3 := hA_sub 3 ha₃A
  exact not_indep5_vtx hind (v₀ := v) (v₁ := a₀) (v₂ := a₁) (v₃ := a₂) (v₄ := a₃)
    (fun h ↦ hv_notK 0 (h ▸ hk0)) (fun h ↦ hv_notK 1 (h ▸ hk1))
    (fun h ↦ hv_notK 2 (h ▸ hk2)) (fun h ↦ hv_notK 3 (h ▸ hk3))
    (disjoint_ne (hK_disj 0 1 (by decide)) hk0 hk1)
    (disjoint_ne (hK_disj 0 2 (by decide)) hk0 hk2)
    (disjoint_ne (hK_disj 0 3 (by decide)) hk0 hk3)
    (disjoint_ne (hK_disj 1 2 (by decide)) hk1 hk2)
    (disjoint_ne (hK_disj 1 3 (by decide)) hk1 hk3)
    (disjoint_ne (hK_disj 2 3 (by decide)) hk2 hk3)
    (Finset.mem_filter.mp ha₀A).2 (Finset.mem_filter.mp ha₁A).2
    (Finset.mem_filter.mp ha₂A).2 (Finset.mem_filter.mp ha₃A).2
    (ha₀_not.1 a₁ ha₁A) (ha₀_not.2 a₂ ha₂A) hn03 hn12 hn13 hn23

private lemma r4n4_five_zero_free :
    (cycleGraph 5).Free (R4n4 5 0) ∧ (R4n4 5 0).IndepSetFree 5 := by
  have hadj_fst : ∀ u v : Fin 4 × Fin 4, (R4n4 5 0).Adj u v → u.1 = v.1 := fun u v h ↦ by
    have hce0 : crossEdgesR4n4 0 = [] := by decide
    rw [R4n4_adj, hce0] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2 | h2⟩
    exacts [h1, by simp at h2, by simp at h2]
  refine ⟨?_, ?_⟩
  · rintro ⟨f⟩
    have hsame : ∀ d : ℕ, (f ⟨d % 5, Nat.mod_lt _ (by omega)⟩).1 = (f 0).1 := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        let i : Fin 5 := ⟨d % 5, Nat.mod_lt _ (by omega)⟩
        have hadj : (R4n4 5 0).Adj (f i) (f (i + 1)) :=
          f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
        have hsucc : i + 1 = ⟨(d + 1) % 5, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_add_mod])
        rw [← hsucc, ← hadj_fst _ _ hadj, ih]
    have hinj : Function.Injective fun i : Fin 5 ↦ (f i).2 := fun i j hij ↦
      f.injective (Prod.ext (by
        have hi := hsame i.val; have hj := hsame j.val
        simp only [Nat.mod_eq_of_lt i.isLt] at hi; simp only [Nat.mod_eq_of_lt j.isLt] at hj
        exact hi.trans hj.symm) hij)
    have hc := Fintype.card_le_of_injective _ hinj; simp at hc
  · intro S hS
    have hinj : Set.InjOn Prod.fst (S : Set (Fin 4 × Fin 4)) := fun u hu v hv hfst ↦ by
      by_contra huv
      exact hS.isIndepSet hu hv huv (R4n4_adj.mpr (Or.inl ⟨hfst, fun h2 ↦ huv (Prod.ext hfst h2)⟩))
    have hc := (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_univ _).trans (by simp : #(Finset.univ : Finset (Fin 4)) ≤ 4))
    have h5 := hS.card_eq; omega

/-! ### 3. Critical $4K_4$ Structure Theorem (`lemma6`) -/

private lemma induce_compl_closedNbr_indepSetFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hind : G.IndepSetFree (k + 1)) (w : V) :
    (G.induce ((insert w (G.neighborFinset w))ᶜ : Finset V)).IndepSetFree k := by
  intro T hT
  let U : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  have hwU : w ∉ U := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, _, hx⟩
    have hx' : x.1 = w := hx
    exact Finset.mem_compl.mp x.2 (by rw [hx']; exact Finset.mem_insert_self _ _)
  refine hind (Finset.cons w U hwU) ⟨fun a ha b hb hab ↦ ?_, by
    rw [Finset.card_cons, Finset.card_map, hT.card_eq]⟩
  simp only [U, Finset.coe_cons, Set.mem_insert_iff, Finset.coe_map,
    Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe, Subtype.exists] at ha hb
  rcases ha with ha | ⟨a', ha', haT, rfl⟩
  · rcases hb with hb | ⟨b', hb', _, rfl⟩
    · exact absurd (ha.trans hb.symm) hab
    · intro hadj
      exact Finset.mem_compl.mp hb'
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset w b').mpr (ha ▸ hadj)))
  · rcases hb with hb | ⟨b', hb', hbT, rfl⟩
    · intro hadj
      exact Finset.mem_compl.mp ha'
        (Finset.mem_insert_of_mem ((G.mem_neighborFinset w a').mpr (hb ▸ hadj).symm))
    · exact hT.isIndepSet haT hbT (fun h ↦ hab (congrArg Subtype.val h))

private lemma map_isNClique_subtype {V : Type*} {G : SimpleGraph V} {H : Finset V} {m : ℕ}
    {S' : Finset (H : Set V)} (hS' : (G.induce (H : Set V)).IsNClique m S') :
    G.IsNClique m (S'.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact hS'.isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [hS'.card_eq]⟩

private lemma no_distinct_adj_N_clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) {w : V}
    {N H K : Finset V} (hN : N = G.neighborFinset w) (hH : H = (insert w N)ᶜ) (hKH : K ⊆ H)
    (hK : G.IsClique (K : Set V)) {u v a b : V} (hu : u ∈ N) (hv : v ∈ N) (huv : u ≠ v)
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (hua : G.Adj u a) (hvb : G.Adj v b) : False := by
  have hmemH : ∀ x ∈ K, x ≠ w ∧ x ∉ N := fun x hx ↦ by
    have hxc := Finset.mem_compl.mp (hH ▸ hKH hx)
    simp only [Finset.mem_insert, not_or] at hxc; exact hxc
  have haH := hmemH a ha; have hbH := hmemH b hb
  exact not_c5 hcyc haH.1.symm hbH.1.symm (fun h ↦ hbH.2 (h ▸ hu)) huv
    (fun h ↦ haH.2 (h.symm ▸ hv)) ((G.mem_neighborFinset w u).mp (hN ▸ hu)) hua
    (hK ha hb hab) hvb.symm ((G.mem_neighborFinset w v).mp (hN ▸ hv)).symm

private lemma lemma6_case1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 16) (hcyc : (cycleGraph 5).Free G)
    (hind : G.IndepSetFree 5) {w : V} (hdw : G.degree w = 3) :
    ContainsDisjointCliques G 4 4 := by
  classical
  let N := G.neighborFinset w; let H := (insert w N)ᶜ
  have hwN : w ∉ N := G.notMem_neighborFinset_self w
  have hHcard : #H = 12 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hwN,
      G.card_neighborFinset_eq_degree, hdw, hcard]
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp
    (exists_containsDisjointCliques_3K4_of_twelve (by simp [hHcard])
      (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (H : Set V)).comp g⟩)
      (induce_compl_closedNbr_indepSetFree hind w))
  let emb : (H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := (f 0).map emb; let B := (f 1).map emb; let C := (f 2).map emb
  have hA : G.IsNClique 4 A := map_isNClique_subtype (hf 0)
  have hB : G.IsNClique 4 B := map_isNClique_subtype (hf 1)
  have hC : G.IsNClique 4 C := map_isNClique_subtype (hf 2)
  have hAB : Disjoint A B := (Finset.disjoint_map emb).mpr (hdisj 0 1 (by decide))
  have hAC : Disjoint A C := (Finset.disjoint_map emb).mpr (hdisj 0 2 (by decide))
  have hBC : Disjoint B C := (Finset.disjoint_map emb).mpr (hdisj 1 2 (by decide))
  have hdisjW {i : Fin 3} : Disjoint (insert w N) ((f i).map emb) :=
    Finset.disjoint_left.mpr fun _ hzN hzK ↦ by
      rcases Finset.mem_map.mp hzK with ⟨x', _, rfl⟩; exact Finset.mem_compl.mp x'.2 hzN
  have hdisjWA := hdisjW (i := 0); have hdisjWB := hdisjW (i := 1); have hdisjWC := hdisjW (i := 2)
  have hNclq : G.IsClique (N : Set V) := by
    by_contra hnot
    simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe, not_forall] at hnot
    rcases hnot with ⟨x, hxN, y, hyN, hxy, hnxy⟩
    have hx_not {K : Finset V} (hd : Disjoint (insert w N) K) : x ∉ K :=
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hxN)
    have hy_not {K : Finset V} (hd : Disjoint (insert w N) K) : y ∉ K :=
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hyN)
    let f2 (K : Finset V) := K.filter fun z ↦ ¬ G.Adj x z ∧ ¬ G.Adj y z
    have hf2_card {K : Finset V} (hK : G.IsNClique 4 K) (hxK : x ∉ K) (hyK : y ∉ K) :
        2 ≤ #(f2 K) := by
      let U := K.filter (G.Adj x ·) ∪ K.filter (G.Adj y ·)
      have hU : #U ≤ 2 := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (remark1_single hcyc hK hxK) (remark1_single hcyc hK hyK))
      have hp := Finset.card_filter_add_card_filter_not
        (s := K) (p := fun z ↦ G.Adj x z ∨ G.Adj y z)
      have h1 : K.filter (fun z ↦ ¬ (G.Adj x z ∨ G.Adj y z)) = f2 K := by ext z; simp [f2, not_or]
      have h2 : K.filter (fun z ↦ G.Adj x z ∨ G.Adj y z) = U := by ext z; simp [U]; tauto
      rw [h1, h2, hK.card_eq] at hp; omega
    obtain ⟨a, ha', b, hb', c, hc', hnab, hnac, hnbc⟩ :=
      exists_indep_triple_of_cliques (by omega) hcyc hA hB hC hAB hAC hBC
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hf2_card hA (hx_not hdisjWA) (hy_not hdisjWA))
        (hf2_card hB (hx_not hdisjWB) (hy_not hdisjWB))
        (hf2_card hC (hx_not hdisjWC) (hy_not hdisjWC))
    rcases Finset.mem_filter.mp ha' with ⟨haA, hax⟩
    rcases Finset.mem_filter.mp hb' with ⟨hbB, hbx⟩
    rcases Finset.mem_filter.mp hc' with ⟨hcC, hcx⟩
    exact not_indep5_vtx hind (v₀ := x) (v₁ := y) (v₂ := a) (v₃ := b) (v₄ := c) hxy
      (disjoint_ne hdisjWA (Finset.mem_insert_of_mem hxN) haA)
      (disjoint_ne hdisjWB (Finset.mem_insert_of_mem hxN) hbB)
      (disjoint_ne hdisjWC (Finset.mem_insert_of_mem hxN) hcC)
      (disjoint_ne hdisjWA (Finset.mem_insert_of_mem hyN) haA)
      (disjoint_ne hdisjWB (Finset.mem_insert_of_mem hyN) hbB)
      (disjoint_ne hdisjWC (Finset.mem_insert_of_mem hyN) hcC)
      (disjoint_ne hAB haA hbB) (disjoint_ne hAC haA hcC) (disjoint_ne hBC hbB hcC)
      hnxy hax.1 hbx.1 hcx.1 hax.2 hbx.2 hcx.2 hnab hnac hnbc
  have hWN : G.IsNClique 4 (insert w N) := ⟨fun a ha b hb hab ↦ by
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    exacts [absurd (ha.trans hb.symm) hab, ha ▸ (G.mem_neighborFinset w b).mp hb,
      hb ▸ ((G.mem_neighborFinset w a).mp ha).symm, hNclq ha hb hab],
    by rw [Finset.card_insert_of_notMem hwN, G.card_neighborFinset_eq_degree, hdw]⟩
  exact containsDisjointCliques_four_of_finset_partition (insert w N) A B C hWN hA hB hC
    hdisjWA hdisjWB hdisjWC hAB hAC hBC

private lemma lemma6_case2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 16) (hcyc : (cycleGraph 5).Free G)
    (hind : G.IndepSetFree 5) {w : V} (hdw : G.degree w = 4)
    (hmin : ∀ u : V, 4 ≤ G.degree u) : False := by
  classical
  let N := G.neighborFinset w; let H := (insert w N)ᶜ
  have hwN : w ∉ N := G.notMem_neighborFinset_self w
  have hNcard : #N = 4 := by rw [G.card_neighborFinset_eq_degree, hdw]
  have hHcard : #H = 11 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hwN, hNcard, hcard]
  obtain ⟨A', B', C', hA', hB', hC', hAB', hAC', hBC'⟩ :=
    exists_containsDisjointCliques_2K4K3_of_eleven (by simp [hHcard])
      (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (H : Set V)).comp g⟩)
      (induce_compl_closedNbr_indepSetFree hind w)
  let emb : (H : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A := A'.map emb; let B := B'.map emb; let C := C'.map emb
  have hA : G.IsNClique 4 A := map_isNClique_subtype hA'
  have hB : G.IsNClique 4 B := map_isNClique_subtype hB'
  have hC : G.IsNClique 3 C := map_isNClique_subtype hC'
  have hAc : #A = 4 := hA.card_eq; have hBc : #B = 4 := hB.card_eq; have hCc : #C = 3 := hC.card_eq
  have hAB : Disjoint A B := (Finset.disjoint_map emb).mpr hAB'
  have hAC : Disjoint A C := (Finset.disjoint_map emb).mpr hAC'
  have hBC : Disjoint B C := (Finset.disjoint_map emb).mpr hBC'
  have map_sub {S' : Finset (H : Set V)} : S'.map emb ⊆ H := fun _ hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨x', _, rfl⟩; exact x'.2
  have hAH : A ⊆ H := map_sub; have hBH : B ⊆ H := map_sub; have hCH : C ⊆ H := map_sub
  have hABC_eq : A ∪ B ∪ C = H := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (Finset.union_subset hAH hBH) hCH) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.card_union_of_disjoint hAB, hAc, hBc, hCc, hHcard])
  have hdisjNH {K : Finset V} (hKH : K ⊆ H) : ∀ u ∈ N, ∀ x ∈ K, u ≠ x := fun u hu x hx h ↦
    Finset.mem_compl.mp (hKH hx) (Finset.mem_insert_of_mem (h ▸ hu))
  have hN_hit_k4 {K : Finset V} (hKH : K ⊆ H) (hK : G.IsNClique 4 K) :
      #(K.filter fun a ↦ ∃ u ∈ N, G.Adj u a) ≤ 1 := Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
    rcases Finset.mem_filter.mp ha₁ with ⟨ha₁K, u₁, hu₁N, h1⟩
    rcases Finset.mem_filter.mp ha₂ with ⟨ha₂K, u₂, hu₂N, h2⟩
    by_cases hu : u₁ = u₂
    · exact Finset.card_le_one.mp (remark1_single hcyc hK (fun h ↦ hdisjNH hKH u₁ hu₁N u₁ h rfl))
        a₁ (Finset.mem_filter.mpr ⟨ha₁K, h1⟩) a₂ (Finset.mem_filter.mpr ⟨ha₂K, hu ▸ h2⟩)
    · by_contra hab
      exact no_distinct_adj_N_clique hcyc rfl rfl hKH hK.isClique hu₁N hu₂N hu ha₁K ha₂K hab h1 h2
  have hit_C_le_one {u₁ u₂ c₀ : V} (hu₁N : u₁ ∈ N) (hu₂N : u₂ ∈ N) (hu12 : u₁ ≠ u₂)
      (hc₀C : c₀ ∈ C) (h1 : G.Adj u₁ c₀) (h2 : G.Adj u₂ c₀) :
      #(C.filter fun c ↦ ∃ u ∈ N, G.Adj u c) ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    have eq_c0 {c} (hc : c ∈ C.filter fun c ↦ ∃ u ∈ N, G.Adj u c) : c = c₀ := by
      rcases Finset.mem_filter.mp hc with ⟨hcC, u, huN, huc⟩
      by_contra hne
      by_cases hu : u = u₁
      · exact no_distinct_adj_N_clique hcyc rfl rfl hCH hC.isClique huN hu₂N
          (hu ▸ hu12) hcC hc₀C hne huc h2
      · exact no_distinct_adj_N_clique hcyc rfl rfl hCH hC.isClique huN hu₁N hu hcC hc₀C hne huc h1
    exact (eq_c0 ha).trans (eq_c0 hb).symm
  by_cases htri : ∃ x₁ ∈ N, ∃ x₂ ∈ N, ∃ x₃ ∈ N,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ G.Adj x₁ x₂ ∧ G.Adj x₁ x₃ ∧ G.Adj x₂ x₃
  · rcases htri with ⟨x₁, hx₁N, x₂, hx₂N, x₃, hx₃N, h12, h13, h23, a12, a13, a23⟩
    obtain ⟨x₄, hx4_mem⟩ := Finset.card_pos.mp (by
      have hsp := Finset.card_sdiff_add_card_inter N {x₁, x₂, x₃}
      have c2 : #({x₂, x₃} : Finset V) ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      have c1 := Finset.card_insert_le x₁ {x₂, x₃}
      have hi : #(N ∩ {x₁, x₂, x₃}) ≤ #{x₁, x₂, x₃} :=
        Finset.card_le_card Finset.inter_subset_right
      omega : 0 < #(N \ {x₁, x₂, x₃}))
    rcases Finset.mem_sdiff.mp hx4_mem with ⟨hx₄N, hx4_not⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4_not
    have hno4 {u v z : V} (huN : u ∈ N) (hvN : v ∈ N) (hzN : z ∈ N) (h4v : x₄ ≠ v)
        (h4z : x₄ ≠ z) (huz : u ≠ z) (auv : G.Adj u v) (avz : G.Adj v z) : ¬ G.Adj x₄ u :=
      fun h ↦ not_c5 hcyc (v₀ := w) (v₁ := x₄) (v₂ := u) (v₃ := v) (v₄ := z)
        (fun e ↦ hwN (e ▸ huN)) (fun e ↦ hwN (e ▸ hvN)) h4v h4z huz
        ((G.mem_neighborFinset w x₄).mp hx₄N) h auv avz ((G.mem_neighborFinset w z).mp hzN).symm
    have hn41 := hno4 hx₁N hx₂N hx₃N hx4_not.2.1 hx4_not.2.2 h13 a12 a23
    have hn42 := hno4 hx₂N hx₁N hx₃N hx4_not.1 hx4_not.2.2 h23 a12.symm a13
    have hn43 := hno4 hx₃N hx₁N hx₂N hx4_not.1 hx4_not.2.1 h23.symm a13.symm a12
    have hN_eq : N = {x₁, x₂, x₃, x₄} := (Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, Ne.symm hx4_not.1]),
        Finset.card_insert_of_notMem (by simp [h23, Ne.symm hx4_not.2.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hx4_not.2.2]),
        Finset.card_singleton, hNcard])).symm
    obtain ⟨c₄, hc₄C, hx4c4⟩ : ∃ c₄ ∈ C, G.Adj x₄ c₄ := by
      let S4 := (G.neighborFinset x₄).erase w
      have hS4_sub : S4 ⊆ A.filter (G.Adj x₄ ·) ∪
          (B.filter (G.Adj x₄ ·) ∪ C.filter (G.Adj x₄ ·)) := fun z hz ↦ by
        rcases Finset.mem_erase.mp hz with ⟨hzw, hzx⟩
        have hadj := (G.mem_neighborFinset x₄ z).mp hzx
        have hzH : z ∈ H := Finset.mem_compl.mpr fun hm ↦ by
          rcases Finset.mem_insert.mp hm with rfl | hzN
          · exact hzw rfl
          · rw [hN_eq] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
            rcases hzN with rfl | rfl | rfl | rfl
            exacts [hn41 hadj, hn42 hadj, hn43 hadj, hadj.ne rfl]
        rw [← hABC_eq] at hzH; simp only [Finset.mem_union, Finset.mem_filter] at hzH ⊢
        rcases hzH with (h | h) | h
        exacts [Or.inl ⟨h, hadj⟩, Or.inr (Or.inl ⟨h, hadj⟩), Or.inr (Or.inr ⟨h, hadj⟩)]
      have hS4_c : 3 ≤ #S4 := by
        have h1 := Finset.card_erase_add_one
          ((G.mem_neighborFinset x₄ w).mpr ((G.mem_neighborFinset w x₄).mp hx₄N).symm)
        have h2 := hmin x₄; rw [← G.card_neighborFinset_eq_degree] at h2; dsimp only [S4]; omega
      have hle_sum : #S4 ≤ #(A.filter (G.Adj x₄ ·)) + #(B.filter (G.Adj x₄ ·)) +
          #(C.filter (G.Adj x₄ ·)) := by
        have u1 := Finset.card_union_le (A.filter (G.Adj x₄ ·))
          (B.filter (G.Adj x₄ ·) ∪ C.filter (G.Adj x₄ ·))
        have u2 := Finset.card_union_le (B.filter (G.Adj x₄ ·)) (C.filter (G.Adj x₄ ·))
        have hle := Finset.card_le_card hS4_sub; omega
      have ha1 : #(A.filter (G.Adj x₄ ·)) ≤ 1 :=
        remark1_single hcyc hA (fun h ↦ hdisjNH hAH x₄ hx₄N x₄ h rfl)
      have hb1 : #(B.filter (G.Adj x₄ ·)) ≤ 1 :=
        remark1_single hcyc hB (fun h ↦ hdisjNH hBH x₄ hx₄N x₄ h rfl)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < #(C.filter (G.Adj x₄ ·)))
      exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
    have tri_H_nbr {u : V} (hu : u ∈ ({x₁, x₂, x₃} : Finset V)) (h4u : ¬ G.Adj x₄ u) :
        ∃ h ∈ H, G.Adj u h := by
      have hsub : G.neighborFinset u \ H ⊆ ({w, x₁, x₂, x₃} : Finset V).erase u := fun z hz ↦ by
        rcases Finset.mem_sdiff.mp hz with ⟨hzu, hzH⟩
        have hadj := (G.mem_neighborFinset u z).mp hzu; rw [Finset.mem_compl, not_not] at hzH
        refine Finset.mem_erase.mpr ⟨hadj.ne', ?_⟩
        rcases Finset.mem_insert.mp hzH with rfl | hzN
        · exact Finset.mem_insert_self _ _
        · rw [hN_eq] at hzN; simp only [Finset.mem_insert, Finset.mem_singleton] at hzN ⊢
          rcases hzN with rfl | rfl | rfl | rfl
          exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
            Or.inr (Or.inr (Or.inr rfl)), absurd hadj.symm h4u]
      have hle3 : #(G.neighborFinset u \ H) ≤ 3 := by
        have c2 : #({x₂, x₃} : Finset V) ≤ 2 :=
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
        have c1 := Finset.card_insert_le x₁ {x₂, x₃}
        have c0 := Finset.card_insert_le w {x₁, x₂, x₃}
        have hu_mem : u ∈ ({w, x₁, x₂, x₃} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢; exact Or.inr hu
        have he := Finset.card_erase_add_one hu_mem
        exact (Finset.card_le_card hsub).trans (by omega)
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) H
      have hminu := hmin u; rw [← G.card_neighborFinset_eq_degree] at hminu
      obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset u ∩ H))
      rcases Finset.mem_inter.mp hh with ⟨hhu, hhH⟩
      exact ⟨h, hhH, (G.mem_neighborFinset u h).mp hhu⟩
    obtain ⟨h₁, hh₁H, hx1h1⟩ := tri_H_nbr (by simp) hn41
    obtain ⟨h₂, hh₂H, hx2h2⟩ := tri_H_nbr (by simp) hn42
    obtain ⟨h₃, hh₃H, hx3h3⟩ := tri_H_nbr (by simp) hn43
    have tri_disj {u v z h h' : V} (huN : u ∈ N) (hvN : v ∈ N) (hzN : z ∈ N) (huv : u ≠ v)
        (huz : u ≠ z) (hvz : v ≠ z) (azu : G.Adj z u) (auv : G.Adj u v) (hh : h ∈ H)
        (hh' : h' ∈ H) (huh : G.Adj u h) (hvh' : G.Adj v h') : h ≠ h' ∧ ¬ G.Adj h h' := by
      have hwH : ∀ x ∈ H, w ≠ x := fun x hx e ↦
        Finset.mem_compl.mp hx (e ▸ Finset.mem_insert_self _ _)
      refine ⟨fun heq ↦ not_c5 hcyc (v₀ := w) (v₁ := z) (v₂ := u) (v₃ := h) (v₄ := v)
          (fun e ↦ hwN (e ▸ huN)) (hwH h hh) (hdisjNH Finset.Subset.rfl z hzN h hh)
          hvz.symm huv ((G.mem_neighborFinset w z).mp hzN) azu huh (heq ▸ hvh').symm
          ((G.mem_neighborFinset w v).mp hvN).symm,
        fun hadj ↦ not_c5 hcyc (v₀ := w) (v₁ := u) (v₂ := h) (v₃ := h') (v₄ := v)
          (hwH h hh) (hwH h' hh') (hdisjNH Finset.Subset.rfl u huN h' hh') huv
          (hdisjNH Finset.Subset.rfl v hvN h hh).symm ((G.mem_neighborFinset w u).mp huN) huh
          hadj hvh'.symm ((G.mem_neighborFinset w v).mp hvN).symm⟩
    have hd12 := tri_disj hx₁N hx₂N hx₃N h12 h13 h23 a13.symm a12 hh₁H hh₂H hx1h1 hx2h2
    have hd13 := tri_disj hx₁N hx₃N hx₂N h13 h12 h23.symm a12.symm a13 hh₁H hh₃H hx1h1 hx3h3
    have hd23 := tri_disj hx₂N hx₃N hx₁N h23 h12.symm h13.symm a12 a23 hh₂H hh₃H hx2h2 hx3h3
    have hx_r : ∃ x_r ∈ N, ∃ c_r ∈ C, x_r ≠ x₄ ∧ G.Adj x_r c_r := by
      have inAB {h} (hh : h ∈ H) (hnC : h ∉ C) : h ∈ A ∨ h ∈ B := by
        rw [← hABC_eq] at hh; simp only [Finset.mem_union] at hh
        rcases hh with (h | h) | h; exacts [Or.inl h, Or.inr h, absurd h hnC]
      by_cases c1 : h₁ ∈ C
      · exact ⟨x₁, hx₁N, h₁, c1, Ne.symm hx4_not.1, hx1h1⟩
      · by_cases c2 : h₂ ∈ C
        · exact ⟨x₂, hx₂N, h₂, c2, Ne.symm hx4_not.2.1, hx2h2⟩
        · by_cases c3 : h₃ ∈ C
          · exact ⟨x₃, hx₃N, h₃, c3, Ne.symm hx4_not.2.2, hx3h3⟩
          · exfalso
            rcases inAB hh₁H c1 with h1A | h1B <;> rcases inAB hh₂H c2 with h2A | h2B <;>
              rcases inAB hh₃H c3 with h3A | h3B
            exacts [hd12.2 (hA.isClique h1A h2A hd12.1), hd12.2 (hA.isClique h1A h2A hd12.1),
              hd13.2 (hA.isClique h1A h3A hd13.1), hd23.2 (hB.isClique h2B h3B hd23.1),
              hd23.2 (hA.isClique h2A h3A hd23.1), hd13.2 (hB.isClique h1B h3B hd13.1),
              hd12.2 (hB.isClique h1B h2B hd12.1), hd12.2 (hB.isClique h1B h2B hd12.1)]
    rcases hx_r with ⟨x_r, hxrN, c_r, hcrC, hxrx4, hxrcr⟩
    have hcr_eq : c_r = c₄ := by_contra fun hne ↦
      no_distinct_adj_N_clique hcyc rfl rfl hCH hC.isClique hxrN hx₄N hxrx4 hcrC hc₄C hne
        hxrcr hx4c4
    have hN_hit_C := hit_C_le_one hx₄N hxrN hxrx4.symm hc₄C hx4c4 (hcr_eq ▸ hxrcr)
    have hcard0 {K : Finset V} {m : ℕ} (hmK : #K = m)
        (hle1 : #(K.filter fun a ↦ ∃ u ∈ N, G.Adj u a) ≤ 1) :
        m - 1 ≤ #(K.filter fun a ↦ ∀ u ∈ N, ¬ G.Adj u a) := by
      have hp := Finset.card_filter_add_card_filter_not (s := K) (p := fun a ↦ ∃ u ∈ N, G.Adj u a)
      have hnot : K.filter (fun a ↦ ¬ ∃ u ∈ N, G.Adj u a) =
          K.filter (fun a ↦ ∀ u ∈ N, ¬ G.Adj u a) := by ext z; simp
      rw [hnot, hmK] at hp; omega
    let A₀ := A.filter fun a ↦ ∀ u ∈ N, ¬ G.Adj u a
    let B₀ := B.filter fun b ↦ ∀ u ∈ N, ¬ G.Adj u b
    let C₀ := C.filter fun c ↦ ∀ u ∈ N, ¬ G.Adj u c
    have hA0 : 3 ≤ #A₀ := hcard0 hAc (hN_hit_k4 hAH hA)
    have hB0 : 3 ≤ #B₀ := hcard0 hBc (hN_hit_k4 hBH hB)
    have hC0 : 2 ≤ #C₀ := hcard0 hCc hN_hit_C
    obtain ⟨c, hc0⟩ := Finset.card_pos.mp (by omega : 0 < #C₀)
    rcases Finset.mem_filter.mp hc0 with ⟨hcC, hcN⟩
    have hBc1 : #(B.filter (G.Adj c ·)) ≤ 1 :=
      remark1_single hcyc hB (Finset.disjoint_right.mp hBC hcC)
    obtain ⟨b, hb0, hbc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : #(B.filter (G.Adj c ·)) < #B₀)
    rcases Finset.mem_filter.mp hb0 with ⟨hbB, hbN⟩
    have hAc2 : #(A.filter (G.Adj b ·) ∪ A.filter (G.Adj c ·)) ≤ 2 :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add
        (remark1_single hcyc hA (Finset.disjoint_right.mp hAB hbB))
        (remark1_single hcyc hA (Finset.disjoint_right.mp hAC hcC)))
    obtain ⟨a, ha0, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by omega : #(A.filter (G.Adj b ·) ∪ A.filter (G.Adj c ·)) < #A₀)
    rcases Finset.mem_filter.mp ha0 with ⟨haA, haN⟩
    simp only [Finset.mem_union, Finset.mem_filter, haA, true_and, not_or] at ha_not
    exact not_indep5_vtx hind (v₀ := x₁) (v₁ := x₄) (v₂ := a) (v₃ := b) (v₄ := c)
      (Ne.symm hx4_not.1) (hdisjNH hAH x₁ hx₁N a haA) (hdisjNH hBH x₁ hx₁N b hbB)
      (hdisjNH hCH x₁ hx₁N c hcC) (hdisjNH hAH x₄ hx₄N a haA) (hdisjNH hBH x₄ hx₄N b hbB)
      (hdisjNH hCH x₄ hx₄N c hcC) (disjoint_ne hAB haA hbB) (disjoint_ne hAC haA hcC)
      (disjoint_ne hBC hbB hcC) (fun h ↦ hn41 h.symm) (haN x₁ hx₁N) (hbN x₁ hx₁N) (hcN x₁ hx₁N)
      (haN x₄ hx₄N) (hbN x₄ hx₄N) (hcN x₄ hx₄N) (fun h ↦ ha_not.1 h.symm)
      (fun h ↦ ha_not.2 h.symm) (fun h ↦ hbc (Finset.mem_filter.mpr ⟨hbB, h.symm⟩))
  · have non_edge_of_three {S : Finset V} (hSN : S ⊆ N) (hS : 3 ≤ #S) :
        ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ ¬ G.Adj y z := by
      obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq hS
      obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hT3
      by_contra hno; push Not at hno
      have m1 : u₁ ∈ S := hTS (by simp); have m2 : u₂ ∈ S := hTS (by simp)
      have m3 : u₃ ∈ S := hTS (by simp)
      exact htri ⟨u₁, hSN m1, u₂, hSN m2, u₃, hSN m3, hu12, hu13, hu23,
        hno u₁ m1 u₂ m2 hu12, hno u₁ m1 u₃ m3 hu13, hno u₂ m2 u₃ m3 hu23⟩
    let U := N.filter fun u ↦ ∃ c ∈ C, G.Adj u c
    obtain ⟨y, hyN, z, hzN, c, hcC, hyz, hnyz, hnyc, hnzc⟩ :
        ∃ y ∈ N, ∃ z ∈ N, ∃ c ∈ C, y ≠ z ∧ ¬ G.Adj y z ∧ ¬ G.Adj y c ∧ ¬ G.Adj z c := by
      by_cases hU : 2 ≤ #U
      · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < #U)
        rcases Finset.mem_filter.mp hu₁ with ⟨hu₁N, c₁, hc₁C, h1⟩
        rcases Finset.mem_filter.mp hu₂ with ⟨hu₂N, c₂, hc₂C, h2⟩
        have hc_eq : c₁ = c₂ := by_contra fun hne ↦
          no_distinct_adj_N_clique hcyc rfl rfl hCH hC.isClique hu₁N hu₂N hu12 hc₁C hc₂C hne h1 h2
        have hC_le1 := hit_C_le_one hu₁N hu₂N hu12 hc₁C h1 (hc_eq ▸ h2)
        obtain ⟨c, hcC, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : #(C.filter fun c ↦ ∃ u ∈ N, G.Adj u c) < #C)
        simp only [Finset.mem_filter, hcC, true_and, not_exists, not_and] at hc_not
        obtain ⟨y, hyN, z, hzN, hyz, hnyz⟩ := non_edge_of_three Finset.Subset.rfl (by omega)
        exact ⟨y, hyN, z, hzN, c, hcC, hyz, hnyz, hc_not y hyN, hc_not z hzN⟩
      · let N' := N.filter fun u ↦ ∀ c ∈ C, ¬ G.Adj u c
        have hN'_c : 3 ≤ #N' := by
          have hp := Finset.card_filter_add_card_filter_not
            (s := N) (p := fun u ↦ ∃ c ∈ C, G.Adj u c)
          have hn : N.filter (fun u ↦ ¬ ∃ c ∈ C, G.Adj u c) = N' := by ext u; simp [N']
          rw [hn, hNcard] at hp; change #U + #N' = 4 at hp; omega
        obtain ⟨y, hyN', z, hzN', hyz, hnyz⟩ := non_edge_of_three (Finset.filter_subset _ _) hN'_c
        rcases Finset.mem_filter.mp hyN' with ⟨hyN, hyC⟩
        rcases Finset.mem_filter.mp hzN' with ⟨hzN, hzC⟩
        obtain ⟨c, hcC⟩ := Finset.card_pos.mp (by omega : 0 < #C)
        exact ⟨y, hyN, z, hzN, c, hcC, hyz, hnyz, hyC c hcC, hzC c hcC⟩
    have filt_k4 {K : Finset V} (hKH : K ⊆ H) (hK : G.IsNClique 4 K) (hcK : c ∉ K) :
        2 ≤ #(K.filter fun x ↦ ¬ G.Adj y x ∧ ¬ G.Adj z x ∧ ¬ G.Adj c x) := by
      let U1 := K.filter fun x ↦ G.Adj y x ∨ G.Adj z x
      have hU1 : #U1 ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haK, hya | hza⟩ <;>
          rcases Finset.mem_filter.mp hb with ⟨hbK, hyb | hzb⟩
        · exact Finset.card_le_one.mp (remark1_single hcyc hK (fun h ↦ hdisjNH hKH y hyN y h rfl))
            a (Finset.mem_filter.mpr ⟨haK, hya⟩) b (Finset.mem_filter.mpr ⟨hbK, hyb⟩)
        · by_contra hab; exact no_distinct_adj_N_clique hcyc rfl rfl hKH hK.isClique
            hyN hzN hyz haK hbK hab hya hzb
        · by_contra hab; exact no_distinct_adj_N_clique hcyc rfl rfl hKH hK.isClique
            hzN hyN hyz.symm haK hbK hab hza hyb
        · exact Finset.card_le_one.mp (remark1_single hcyc hK (fun h ↦ hdisjNH hKH z hzN z h rfl))
            a (Finset.mem_filter.mpr ⟨haK, hza⟩) b (Finset.mem_filter.mpr ⟨hbK, hzb⟩)
      have hU2 : #(K.filter (G.Adj c ·)) ≤ 1 := remark1_single hcyc hK hcK
      have hsub : K.filter (fun x ↦ G.Adj y x ∨ G.Adj z x ∨ G.Adj c x) ⊆
          U1 ∪ K.filter (G.Adj c ·) := fun x hx ↦ by
        rcases Finset.mem_filter.mp hx with ⟨hxK, h | h | h⟩
        exacts [Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, Or.inl h⟩),
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxK, Or.inr h⟩),
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, h⟩)]
      have hp := Finset.card_filter_add_card_filter_not (s := K)
        (p := fun x ↦ G.Adj y x ∨ G.Adj z x ∨ G.Adj c x)
      have hnot : K.filter (fun x ↦ ¬ (G.Adj y x ∨ G.Adj z x ∨ G.Adj c x)) =
          K.filter (fun x ↦ ¬ G.Adj y x ∧ ¬ G.Adj z x ∧ ¬ G.Adj c x) := by ext x; simp [not_or]
      have hle2 : #(K.filter fun x ↦ G.Adj y x ∨ G.Adj z x ∨ G.Adj c x) ≤ 2 :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      rw [hnot, hK.card_eq] at hp; omega
    let A₀ := A.filter fun x ↦ ¬ G.Adj y x ∧ ¬ G.Adj z x ∧ ¬ G.Adj c x
    let B₀ := B.filter fun x ↦ ¬ G.Adj y x ∧ ¬ G.Adj z x ∧ ¬ G.Adj c x
    have hA0 := filt_k4 hAH hA (Finset.disjoint_right.mp hAC hcC)
    have hB0 := filt_k4 hBH hB (Finset.disjoint_right.mp hBC hcC)
    have hlt : #((A₀ ×ˢ B₀).filter fun p ↦ G.Adj p.1 p.2) < #(A₀ ×ˢ B₀) := by
      have hsub : (A₀ ×ˢ B₀).filter (fun p ↦ G.Adj p.1 p.2) ⊆
          (A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2 := Finset.filter_subset_filter _
        (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hle1 := (Finset.card_le_card hsub).trans
        (clique_pair_cross_edges_le_one (by omega) hcyc hA hB hAB)
      have hprod : #(A₀ ×ˢ B₀) = #A₀ * #B₀ := Finset.card_product A₀ B₀
      have hm : 4 ≤ #A₀ * #B₀ := by simpa using Nat.mul_le_mul hA0 hB0
      omega
    obtain ⟨⟨a, b⟩, habP, hab_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have habP' := Finset.mem_product.mp habP; dsimp only at habP'
    rcases Finset.mem_filter.mp habP'.1 with ⟨haA, ha_not⟩
    rcases Finset.mem_filter.mp habP'.2 with ⟨hbB, hb_not⟩
    exact not_indep5_vtx hind (v₀ := y) (v₁ := z) (v₂ := c) (v₃ := a) (v₄ := b)
      hyz (hdisjNH hCH y hyN c hcC) (hdisjNH hAH y hyN a haA) (hdisjNH hBH y hyN b hbB)
      (hdisjNH hCH z hzN c hcC) (hdisjNH hAH z hzN a haA) (hdisjNH hBH z hzN b hbB)
      (disjoint_ne hAC haA hcC).symm (disjoint_ne hBC hbB hcC).symm (disjoint_ne hAB haA hbB)
      hnyz hnyc ha_not.1 hb_not.1 hnzc ha_not.2.1 hb_not.2.1 ha_not.2.2 hb_not.2.2
      (fun h ↦ hab_not (Finset.mem_filter.mpr ⟨habP, h⟩))

private lemma lemma6_case3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 5)
    {w : V} (hdw : 5 ≤ G.degree w) (hmin : ∀ u : V, 5 ≤ G.degree u) : False := by
  classical
  let N := G.neighborFinset w; let H := (insert w N)ᶜ
  have hwN : w ∉ N := G.notMem_neighborFinset_self w
  have hNcard : 5 ≤ #N := by rw [G.card_neighborFinset_eq_degree]; exact hdw
  let G_N := G.induce (N : Set V)
  have no_p4 {a b c d : N} (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
      (hab : G_N.Adj a b) (hbc : G_N.Adj b c) (hcd : G_N.Adj c d) : False :=
    not_c5 hcyc (v₀ := w) (v₁ := a.1) (v₂ := b.1) (v₃ := c.1) (v₄ := d.1)
      (fun e ↦ hwN (e ▸ b.2)) (fun e ↦ hwN (e ▸ c.2)) (Subtype.val_injective.ne hac)
      (Subtype.val_injective.ne had) (Subtype.val_injective.ne hbd)
      ((G.mem_neighborFinset w a.1).mp a.2) hab hbc hcd ((G.mem_neighborFinset w d.1).mp d.2).symm
  let S : Finset N := Finset.univ.filter fun u : N ↦
    2 ≤ G_N.degree u ∧ ∃ v : N, G_N.Adj u v ∧ G_N.degree v = 1
  let M : Finset N := Sᶜ
  have hM_deg : ∀ u ∈ M, G_N.degree u ≤ 2 := fun u huM ↦ by
    by_contra! h3; rw [← G_N.card_neighborFinset_eq_degree] at h3
    obtain ⟨T, hTN, hT⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
    have hua := (G_N.mem_neighborFinset u a).mp (hTN (by simp))
    have hub := (G_N.mem_neighborFinset u b).mp (hTN (by simp))
    have huc := (G_N.mem_neighborFinset u c).mp (hTN (by simp))
    have hda_ne1 : G_N.degree a ≠ 1 := fun ha1 ↦ (Finset.mem_compl.mp huM) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, by rw [← G_N.card_neighborFinset_eq_degree]; omega, a, hua, ha1⟩)
    have hda2 : 2 ≤ G_N.degree a := by
      have hp := Finset.card_pos.mpr ⟨u, (G_N.mem_neighborFinset a u).mpr hua.symm⟩
      rw [G_N.card_neighborFinset_eq_degree] at hp; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
      have hc := Finset.card_erase_add_one ((G_N.mem_neighborFinset a u).mpr hua.symm)
      rw [G_N.card_neighborFinset_eq_degree] at hc; omega : 0 < #((G_N.neighborFinset a).erase u))
    rcases Finset.mem_erase.mp hx with ⟨hxu, hax⟩
    have hxa := ((G_N.mem_neighborFinset a x).mp hax).symm
    by_cases hxb : x = b
    · exact no_p4 hxu (hxb ▸ hbc) hac hxa hua.symm huc
    · exact no_p4 hxu hxb hab hxa hua.symm hub
  have hS_nbr : ∀ u ∈ S, ∀ v ∈ G_N.neighborFinset u, G_N.degree v = 1 := fun u huS v hv ↦ by
    rcases Finset.mem_filter.mp huS with ⟨_, _, v₁, huv₁, hv₁⟩
    have huv := (G_N.mem_neighborFinset u v).mp hv; by_contra hv_ne1
    have hv2 : 2 ≤ G_N.degree v := by
      have hp := Finset.card_pos.mpr ⟨u, (G_N.mem_neighborFinset v u).mpr huv.symm⟩
      rw [G_N.card_neighborFinset_eq_degree] at hp; omega
    have hvv1 : v ≠ v₁ := fun e ↦ hv_ne1 (e ▸ hv₁)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      have hc := Finset.card_erase_add_one ((G_N.mem_neighborFinset v u).mpr huv.symm)
      rw [G_N.card_neighborFinset_eq_degree] at hc; omega : 0 < #((G_N.neighborFinset v).erase u))
    rcases Finset.mem_erase.mp hz with ⟨hzu, hvz⟩
    have hvz' := (G_N.mem_neighborFinset v z).mp hvz
    have hzv1 : z ≠ v₁ := fun e ↦ huv.ne' (Finset.card_le_one.mp (by
      rw [G_N.card_neighborFinset_eq_degree]; exact hv₁.le) v
      ((G_N.mem_neighborFinset v₁ v).mpr (e ▸ hvz'.symm)) u
      ((G_N.mem_neighborFinset v₁ u).mpr huv₁.symm))
    exact no_p4 hvv1.symm hzv1.symm hzu.symm huv₁.symm huv hvz'
  have hM_card : 4 ≤ #M := by
    have hsub : S.biUnion (fun u ↦ G_N.neighborFinset u) ⊆ M := fun v hv ↦ by
      rcases Finset.mem_biUnion.mp hv with ⟨u, huS, huv⟩
      have hd1 := hS_nbr u huS v huv
      exact Finset.mem_compl.mpr fun hvS ↦ by have := (Finset.mem_filter.mp hvS).2.1; omega
    have hpd : (S : Set N).PairwiseDisjoint (fun u ↦ G_N.neighborFinset u) :=
      fun u₁ hu₁ u₂ hu₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (Finset.card_le_one.mp
        (by rw [G_N.card_neighborFinset_eq_degree]; exact (hS_nbr u₁ hu₁ v hv₁).le) u₁
        ((G_N.mem_neighborFinset v u₁).mpr ((G_N.mem_neighborFinset u₁ v).mp hv₁).symm) u₂
        ((G_N.mem_neighborFinset v u₂).mpr ((G_N.mem_neighborFinset u₂ v).mp hv₂).symm))
    have h2S : 2 * #S ≤ #M := calc
      2 * #S = ∑ _ ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ S, #(G_N.neighborFinset u) := Finset.sum_le_sum fun u huS ↦ by
        rw [G_N.card_neighborFinset_eq_degree]; exact (Finset.mem_filter.mp huS).2.1
      _ = #(S.biUnion (fun u ↦ G_N.neighborFinset u)) := (Finset.card_biUnion hpd).symm
      _ ≤ #M := Finset.card_le_card hsub
    have htot : #S + #M = #N := by
      have hSN : #S ≤ #N := (Finset.card_le_univ S).trans_eq (Fintype.card_coe N)
      rw [Finset.card_compl, Fintype.card_coe]; omega
    omega
  have hH_nbr_bound : ∀ u : N, 4 ≤ G_N.degree u + #(H.filter (G.Adj u.1 ·)) := fun u ↦ by
    let mapN : N ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : G.neighborFinset u.1 \ H ⊆ insert w ((G_N.neighborFinset u).map mapN) :=
      fun z hz ↦ by
      rcases Finset.mem_sdiff.mp hz with ⟨hzu, hzH⟩; rw [Finset.mem_compl, not_not] at hzH
      rcases Finset.mem_insert.mp hzH with rfl | hzN
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨z, hzN⟩,
          (G_N.mem_neighborFinset u ⟨z, hzN⟩).mpr ((G.mem_neighborFinset u.1 z).mp hzu), rfl⟩)
    have hle : #(G.neighborFinset u.1 \ H) ≤ 1 + G_N.degree u := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
      rw [Finset.card_map, G_N.card_neighborFinset_eq_degree]; omega
    have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u.1) H
    have hminu := hmin u.1; rw [← G.card_neighborFinset_eq_degree] at hminu
    have hint : G.neighborFinset u.1 ∩ H = H.filter (G.Adj u.1 ·) := by
      ext z; simp [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset]; tauto
    rw [hint] at hpart; omega
  have pick_H_nbr (u : N) (huM : u ∈ M) (P : Finset (N × V)) (hPc : #P ≤ 3)
      (hPi : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 → p₁ = p₂) (hPu : ∀ p ∈ P, p.1 ≠ u)
      (hPo : ∀ p ∈ P, p.2 ∈ H ∧ G.Adj p.1.1 p.2) :
      ∃ h ∈ H, G.Adj u.1 h ∧ ∀ p ∈ P, h ≠ p.2 := by
    have hdeg_le := hM_deg u huM; have hHb := hH_nbr_bound u
    have hnh {t : N} {p : N × V} (hp : p ∈ P) (htp : t ≠ p.1) (hut : G_N.Adj u t) :
        ¬ G.Adj u.1 p.2 := fun hadj ↦ by
      obtain ⟨hpH, hpa⟩ := hPo p hp
      exact not_c5 hcyc (v₀ := w) (v₁ := t.1) (v₂ := u.1) (v₃ := p.2) (v₄ := p.1.1)
        (fun e ↦ hwN (e ▸ u.2))
        (fun e ↦ Finset.mem_compl.mp hpH (e ▸ Finset.mem_insert_self _ _))
        (fun e ↦ Finset.mem_compl.mp hpH (Finset.mem_insert_of_mem (e ▸ t.2)))
        (Subtype.val_injective.ne htp) (Subtype.val_injective.ne (hPu p hp).symm)
        ((G.mem_neighborFinset w t.1).mp t.2) hut.symm hadj hpa.symm
        ((G.mem_neighborFinset w p.1.1).mp p.1.2).symm
    rcases (by omega : G_N.degree u = 0 ∨ G_N.degree u = 1 ∨ G_N.degree u = 2) with
        hd0 | hd1 | hd2
    · have himg : #(P.image Prod.snd) ≤ 3 := Finset.card_image_le.trans hPc
      obtain ⟨h, hhF, hhP⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : #(P.image Prod.snd) < #(H.filter (G.Adj u.1 ·)))
      rcases Finset.mem_filter.mp hhF with ⟨hhH, huh⟩
      exact ⟨h, hhH, huh, fun p hp e ↦ hhP (Finset.mem_image.mpr ⟨p, hp, e.symm⟩)⟩
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp
        (by rw [G_N.card_neighborFinset_eq_degree]; exact hd1 : #(G_N.neighborFinset u) = 1)
      have hut : G_N.Adj u t := (G_N.mem_neighborFinset u t).mp (by rw [ht]; simp)
      let E := (H.filter (G.Adj u.1 ·)).filter fun h ↦ ∃ p ∈ P, p.2 = h
      have hE1 : #E ≤ 1 := Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ by
        rcases Finset.mem_filter.mp hh₁ with ⟨hh₁F, p₁, hp₁, rfl⟩
        rcases Finset.mem_filter.mp hh₂ with ⟨hh₂F, p₂, hp₂, rfl⟩
        have e1 : p₁.1 = t := by_contra fun hne ↦
          hnh hp₁ (Ne.symm hne) hut (Finset.mem_filter.mp hh₁F).2
        have e2 : p₂.1 = t := by_contra fun hne ↦
          hnh hp₂ (Ne.symm hne) hut (Finset.mem_filter.mp hh₂F).2
        exact congrArg Prod.snd (hPi p₁ hp₁ p₂ hp₂ (e1.trans e2.symm))
      obtain ⟨h, hhF, hhE⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by omega : #E < #(H.filter (G.Adj u.1 ·)))
      rcases Finset.mem_filter.mp hhF with ⟨hhH, huh⟩
      exact ⟨h, hhH, huh, fun p hp e ↦ hhE (Finset.mem_filter.mpr ⟨hhF, p, hp, e.symm⟩)⟩
    · obtain ⟨t₁, t₂, ht12, hnt⟩ := Finset.card_eq_two.mp
        (by rw [G_N.card_neighborFinset_eq_degree]; exact hd2 : #(G_N.neighborFinset u) = 2)
      have hut1 : G_N.Adj u t₁ := (G_N.mem_neighborFinset u t₁).mp (by rw [hnt]; simp)
      have hut2 : G_N.Adj u t₂ := (G_N.mem_neighborFinset u t₂).mp (by rw [hnt]; simp)
      obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < #(H.filter (G.Adj u.1 ·)))
      rcases Finset.mem_filter.mp hh with ⟨hhH, huh⟩
      refine ⟨h, hhH, huh, fun p hp e ↦ ?_⟩
      by_cases hy1 : p.1 = t₁
      · exact hnh hp (hy1 ▸ ht12.symm) hut2 (e ▸ huh)
      · exact hnh hp (Ne.symm hy1) hut1 (e ▸ huh)
  obtain ⟨x₀, hx₀M⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  obtain ⟨T, hTM, hT3⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_erase_of_mem hx₀M]; omega : 3 ≤ #(M.erase x₀))
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hT3
  have hE (x : N) (hx : x ∈ ({x₁, x₂, x₃} : Finset N)) := Finset.mem_erase.mp (hTM hx)
  obtain ⟨h10, hx₁M⟩ := hE x₁ (by simp)
  obtain ⟨h20, hx₂M⟩ := hE x₂ (by simp)
  obtain ⟨h30, hx₃M⟩ := hE x₃ (by simp)
  obtain ⟨h₀, hh₀H, hx0h0, _⟩ := pick_H_nbr x₀ hx₀M ∅ (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h₁, hh₁H, hx1h1, hne1⟩ := pick_H_nbr x₁ hx₁M {(x₀, h₀)} (by simp)
    (by simp only [Finset.mem_singleton]; rintro _ rfl _ rfl _; rfl)
    (by simp [h10.symm]) (by simp [hh₀H, hx0h0])
  obtain ⟨h₂, hh₂H, hx2h2, hne2⟩ := pick_H_nbr x₂ hx₂M {(x₀, h₀), (x₁, h₁)}
    (by have := Finset.card_insert_le (x₀, h₀) {(x₁, h₁)}; simp at this; omega)
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro _ (rfl | rfl) _ (rfl | rfl) h
        exacts [rfl, absurd h h10.symm, absurd h h10, rfl])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro _ (rfl | rfl); exacts [h20.symm, h12])
    (by simp [hh₀H, hx0h0, hh₁H, hx1h1])
  obtain ⟨h₃, hh₃H, hx3h3, hne3⟩ := pick_H_nbr x₃ hx₃M {(x₀, h₀), (x₁, h₁), (x₂, h₂)}
    (by have c1 := Finset.card_insert_le (x₀, h₀) {(x₁, h₁), (x₂, h₂)}
        have c2 := Finset.card_insert_le (x₁, h₁) {(x₂, h₂)}; simp at c2; omega)
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h
        exacts [rfl, absurd h h10.symm, absurd h h20.symm, absurd h h10, rfl, absurd h h12,
          absurd h h20, absurd h h12.symm, rfl])
    (by simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro _ (rfl | rfl | rfl); exacts [h30.symm, h13, h23])
    (by simp [hh₀H, hx0h0, hh₁H, hx1h1, hh₂H, hx2h2])
  have nwH {h : V} (hhH : h ∈ H) : w ≠ h ∧ ¬ G.Adj w h :=
    ⟨fun e ↦ Finset.mem_compl.mp hhH (e ▸ Finset.mem_insert_self _ _),
     fun hadj ↦ Finset.mem_compl.mp hhH
       (Finset.mem_insert_of_mem ((G.mem_neighborFinset w h).mpr hadj))⟩
  have nhH {a b : N} {ha hb : V} (hab : a ≠ b) (haH : ha ∈ H) (hbH : hb ∈ H)
      (h1 : G.Adj a.1 ha) (h2 : G.Adj b.1 hb) : ¬ G.Adj ha hb := fun hadj ↦
    not_c5 hcyc (v₀ := w) (v₁ := a.1) (v₂ := ha) (v₃ := hb) (v₄ := b.1)
      (nwH haH).1 (nwH hbH).1
      (fun e ↦ Finset.mem_compl.mp hbH (Finset.mem_insert_of_mem (e ▸ a.2)))
      (Subtype.val_injective.ne hab)
      (fun e ↦ Finset.mem_compl.mp haH (Finset.mem_insert_of_mem (e.symm ▸ b.2)))
      ((G.mem_neighborFinset w a.1).mp a.2) h1 hadj h2.symm
      ((G.mem_neighborFinset w b.1).mp b.2).symm
  exact not_indep5_vtx hind (nwH hh₀H).1 (nwH hh₁H).1 (nwH hh₂H).1 (nwH hh₃H).1
    (hne1 (x₀, h₀) (by simp)).symm (hne2 (x₀, h₀) (by simp)).symm (hne3 (x₀, h₀) (by simp)).symm
    (hne2 (x₁, h₁) (by simp)).symm (hne3 (x₁, h₁) (by simp)).symm (hne3 (x₂, h₂) (by simp)).symm
    (nwH hh₀H).2 (nwH hh₁H).2 (nwH hh₂H).2 (nwH hh₃H).2
    (nhH h10.symm hh₀H hh₁H hx0h0 hx1h1) (nhH h20.symm hh₀H hh₂H hx0h0 hx2h2)
    (nhH h30.symm hh₀H hh₃H hx0h0 hx3h3) (nhH h12 hh₁H hh₂H hx1h1 hx2h2)
    (nhH h13 hh₁H hh₃H hx1h1 hx3h3) (nhH h23 hh₂H hh₃H hx2h2 hx3h3)

/-- Lemma 6: every `(C_5, I_5)`-free graph on 16 vertices contains four
pairwise vertex-disjoint copies of `K_4`. -/
theorem lemma6 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 16) (hcyc : (cycleGraph 5).Free G) (hind : G.IndepSetFree 5) :
    ContainsDisjointCliques G 4 4 := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin : 3 ≤ G.minDegree := by
    have h1 := lemma1 (by omega : 3 ≤ 5) (by omega : 2 ≤ 5) hcyc hind
    rw [hcard, show 5 - 1 = 4 from rfl, edgeRamseyNumber₂_cycleGraph_five_top_four] at h1; exact h1
  obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
  have hdw_ge : 3 ≤ G.degree w := hw ▸ hmin
  have hle : ∀ u : V, G.degree w ≤ G.degree u := fun u ↦ hw ▸ G.minDegree_le_degree u
  rcases Nat.lt_trichotomy (G.degree w) 4 with hlt4 | h4 | h5
  · exact lemma6_case1 hcard hcyc hind (w := w) (by omega)
  · exact False.elim (lemma6_case2 hcard hcyc hind h4 fun u ↦ by have := hle u; omega)
  · exact False.elim (lemma6_case3 hcyc hind h5 fun u ↦ by have := hle u; omega)

/-- Exact Ramsey number $r(C_5, K_5) = 17$. -/
theorem edgeRamseyNumber₂_cycleGraph_five_top_five :
    edgeRamseyNumber₂ (cycleGraph 5) (⊤ : SimpleGraph (Fin 5)) = 17 := by
  refine le_antisymm ?_ ?_
  · exact ramsey_k5_upper_of_4K (by omega) (fun hcyc hind ↦ lemma6 (by simp) hcyc hind)
  · have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
      r4n4_five_zero_free.1 r4n4_five_zero_free.2
    rw [Nat.card_prod, Nat.card_fin] at hlt; omega

end

end Papers.arxiv_1901_04802
