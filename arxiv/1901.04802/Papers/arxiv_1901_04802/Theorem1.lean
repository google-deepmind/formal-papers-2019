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

public import Papers.arxiv_1901_04802.C4Ramsey
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5
public import Papers.arxiv_1901_04802.Lemma8

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Theorem 1: Star-Critical Ramsey Numbers $r_*(C_n, K_5)$ for All $n \ge 4$

Proves the main theorem (Theorem 1, ) of Jayawardene (`arXiv:1901.04802`):
$$
  r_*(C_n, K_5) = \begin{cases} 13 & \text{if } n = 4, \\ 3n - 1 & \text{if } n \ge 5. \end{cases}
$$
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 1. Exact Value for $n = 4$: $r_*(C_4, K_5) = 13$ -/

/-- Exact star-critical Ramsey number $r_*(C_4, K_5) = 13$ (Theorem 1 at $n = 4$). -/
theorem starCriticalRamseyNumber₂_cycleGraph_four_top_five :
    starCriticalRamseyNumber₂ (cycleGraph 4) (⊤ : SimpleGraph (Fin 5)) = 13 := by
  refine le_antisymm ?_ starCriticalRamseyNumber₂_cycleGraph_four_top_five_ge
  have hle := starCriticalRamseyNumber₂_le_edgeRamseyNumber₂_sub_one
    (cycleGraph 4) (⊤ : SimpleGraph (Fin 5))
  rw [edgeRamseyNumber₂_cycleGraph_four_top_five] at hle
  exact hle

/-! ### 2. Lower Bound for $n \ge 5$: $r_*(C_n, K_5) \ge 3n - 1$ -/

private def coreBlockIdx {n : ℕ} (hn : 5 ≤ n) (x : Fin (4 * n - 4)) : Fin 4 :=
  ⟨x.val / (n - 1), by have := x.isLt; exact Nat.div_lt_of_lt_mul (by omega)⟩

private def coreSlotIdx {n : ℕ} (hn : 5 ≤ n) (x : Fin (4 * n - 4)) : Fin (n - 1) :=
  ⟨x.val % (n - 1), Nat.mod_lt _ (by omega)⟩

private lemma coreBlockSlot_injective {n : ℕ} (hn : 5 ≤ n) {x y : Fin (4 * n - 4)}
    (hb : coreBlockIdx hn x = coreBlockIdx hn y)
    (hs : coreSlotIdx hn x = coreSlotIdx hn y) : x = y := by
  have hb' := congrArg Fin.val hb; dsimp [coreBlockIdx] at hb'
  have hs' := congrArg Fin.val hs; dsimp [coreSlotIdx] at hs'
  ext
  rw [← Nat.div_add_mod x.val (n - 1), ← Nat.div_add_mod y.val (n - 1), hb', hs']

private def lowerCoreGraph {n : ℕ} (hn : 5 ≤ n) : SimpleGraph (Fin (4 * n - 4)) where
  Adj x y := coreBlockIdx hn x = coreBlockIdx hn y ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma not_isEdgeRamsey₂_starCriticalHost_three_mul_sub_two {n : ℕ} (hn : 5 ≤ n) :
    ¬ (starCriticalHost (4 * n - 4) (3 * n - 2)).IsEdgeRamsey₂
      (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) := by
  rw [isEdgeRamsey₂_iff]; push Not
  let xApex : Fin (4 * n - 4) := ⟨3 * (n - 1), by omega⟩
  let redApex : Fin (4 * n - 4) → Prop := fun x ↦ x = xApex
  let C := starCriticalEdgeLabeling (4 * n - 4) (3 * n - 2) (lowerCoreGraph hn) redApex
  refine ⟨C, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
  · have : NeZero n := ⟨by omega⟩
    let blk : Option (Fin (4 * n - 4)) → Fin 4
      | none => 3
      | some x => coreBlockIdx hn x
    have hApex_blk : coreBlockIdx hn xApex = 3 := by
      ext; dsimp [coreBlockIdx, xApex]
      rw [Nat.mul_div_cancel _ (by omega)]
    have hadj_blk : ∀ {u v}, (C.labelGraph 0).Adj u v → blk u = blk v := by
      intro u v huv
      cases u <;> cases v
      · exact False.elim (starCriticalEdgeLabeling_labelGraph_zero_adj_none_none huv)
      · rw [starCriticalEdgeLabeling_labelGraph_zero_adj_none_some] at huv
        dsimp [blk, redApex] at huv ⊢; rw [huv.2, hApex_blk]
      · rw [starCriticalEdgeLabeling_labelGraph_zero_adj_some_none] at huv
        dsimp [blk, redApex] at huv ⊢; rw [huv.2, hApex_blk]
      · rw [starCriticalEdgeLabeling_labelGraph_zero_adj_some_some] at huv
        exact huv.1
    have hsame : ∀ d : ℕ, blk (f ⟨d % n, Nat.mod_lt _ (by omega)⟩) = blk (f 0) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        let i : Fin n := ⟨d % n, Nat.mod_lt _ (by omega)⟩
        have hstep : (C.labelGraph 0).Adj (f i) (f (i + 1)) :=
          f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
        have hsucc : i + 1 = ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_add_mod])
        rw [← hsucc, ← hadj_blk hstep, ih]
    have hblk_eq : ∀ i : Fin n, blk (f i) = blk (f 0) := fun i ↦ by
      simpa [Nat.mod_eq_of_lt i.isLt] using hsame i.val
    by_cases hnone : ∃ i₀ : Fin n, f i₀ = none
    · obtain ⟨i₀, hi₀⟩ := hnone
      have hp : (C.labelGraph 0).Adj none (f (i₀ + 1)) :=
        hi₀ ▸ f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i₀)
      have hm : (C.labelGraph 0).Adj none (f (i₀ - 1)) := by
        have hstep : (C.labelGraph 0).Adj (f (i₀ - 1)) (f (i₀ - 1 + 1)) :=
          f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) (i₀ - 1))
        rw [sub_add_cancel, hi₀] at hstep; exact hstep.symm
      have eq_apex : ∀ {u}, (C.labelGraph 0).Adj none u → u = some xApex := by
        intro u hu; cases u
        · exact False.elim (starCriticalEdgeLabeling_labelGraph_zero_adj_none_none hu)
        · rw [starCriticalEdgeLabeling_labelGraph_zero_adj_none_some] at hu
          exact congrArg some hu.2
      have hpm : i₀ + 1 = i₀ - 1 := f.injective ((eq_apex hp).trans (eq_apex hm).symm)
      have h2zero : (1 : Fin n) + 1 = 0 := by
        have h1 : i₀ + ((1 : Fin n) + 1) = i₀ + 0 := by
          rw [← add_assoc, add_zero]; exact (eq_add_of_sub_eq hpm.symm).symm
        exact add_left_cancel h1
      have hv := congrArg Fin.val h2zero
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt (by omega),
        Fin.val_zero] at hv
      omega
    · push Not at hnone
      let g : Fin n → Fin (4 * n - 4) := fun i ↦ (f i).getD xApex
      have hsome : ∀ i, f i = some (g i) := fun i ↦ by
        cases hfi : f i with
        | none => exact absurd hfi (hnone i)
        | some x => simp [g, hfi]
      have hinj : Function.Injective fun i : Fin n ↦ coreSlotIdx hn (g i) := fun i j hij ↦ by
        have hbi : coreBlockIdx hn (g i) = blk (f 0) := by
          have := hblk_eq i; rwa [hsome i] at this
        have hbj : coreBlockIdx hn (g j) = blk (f 0) := by
          have := hblk_eq j; rwa [hsome j] at this
        have hg_eq := coreBlockSlot_injective hn (hbi.trans hbj.symm) hij
        exact f.injective ((hsome i).trans ((congrArg some hg_eq).trans (hsome j).symm))
      have hcard_le := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard_le; omega
  · have htop : ∀ {a b : Fin 5}, a ≠ b → (C.labelGraph 1).Adj (f a) (f b) :=
      fun hab ↦ f.toHom.map_rel hab
    let g : Fin 5 → Fin (4 * n - 4) := fun a ↦ (f a).getD xApex
    have hsome : ∀ {a}, f a ≠ none → f a = some (g a) := fun {a} ha ↦ by
      cases hfa : f a with
      | none => exact absurd hfa ha
      | some x => simp [g, hfa]
    by_cases hnone : ∃ a₀ : Fin 5, f a₀ = none
    · obtain ⟨a₀, ha₀⟩ := hnone
      let S : Finset (Fin 5) := Finset.univ.erase a₀
      have hS_ne : ∀ a ∈ S, f a ≠ none := fun a ha h ↦
        (Finset.mem_erase.mp ha).1 (f.injective (h.trans ha₀.symm))
      have hlt3 : ∀ a ∈ S, (coreBlockIdx hn (g a)).val < 3 := fun a ha ↦ by
        have hadj := htop (Finset.mem_erase.mp ha).1.symm
        rw [ha₀, hsome (hS_ne a ha), starCriticalEdgeLabeling_labelGraph_one_adj_none_some] at hadj
        dsimp [redApex, xApex] at hadj
        have hne_val : (g a).val ≠ 3 * (n - 1) := fun hv ↦ hadj.2 (Fin.ext hv)
        have hlt_val : (g a).val < 3 * (n - 1) := by omega
        dsimp [coreBlockIdx]
        exact Nat.div_lt_of_lt_mul (by omega)
      let φ : S → Fin 3 := fun a ↦ ⟨(coreBlockIdx hn (g a.1)).val, hlt3 a.1 a.2⟩
      have hφ_inj : Function.Injective φ := fun a b hab ↦ by
        by_contra hne
        have hadj := htop (Subtype.val_injective.ne hne)
        rw [hsome (hS_ne a.1 a.2), hsome (hS_ne b.1 b.2),
          starCriticalEdgeLabeling_labelGraph_one_adj_some_some] at hadj
        have hv : (φ a).val = (φ b).val := congrArg Fin.val hab
        exact hadj.2 ⟨Fin.ext hv, hadj.1⟩
      have hle := Fintype.card_le_of_injective φ hφ_inj
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ a₀),
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle
      omega
    · push Not at hnone
      have hinj : Function.Injective fun a : Fin 5 ↦ coreBlockIdx hn (g a) := fun a b hab ↦ by
        by_contra hne
        have hadj := htop hne
        rw [hsome (hnone a), hsome (hnone b),
          starCriticalEdgeLabeling_labelGraph_one_adj_some_some] at hadj
        exact hadj.2 ⟨hab, hadj.1⟩
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle; omega

/-! ### 3. Upper Bound for $n \ge 5$: $r_*(C_n, K_5) \le 3n - 1$ -/

private lemma exists_indep_triple_of_cliques_fin {V : Type*} {G : SimpleGraph V}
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

private lemma exists_perm_fin4_sorted (key : Fin 4 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 4),
      key (σ 0) ≤ key (σ 1) ∧ key (σ 1) ≤ key (σ 2) ∧ key (σ 2) ≤ key (σ 3) := by
  have hmax : ∃ i₃ : Fin 4, ∀ j : Fin 4, key j ≤ key i₃ := by
    obtain ⟨i₃, _, hi₃⟩ := Finset.exists_max_image Finset.univ key Finset.univ_nonempty
    exact ⟨i₃, fun j ↦ hi₃ j (Finset.mem_univ j)⟩
  obtain ⟨i₃, hi₃⟩ := hmax
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 3 i₃
  let k3 : Fin 3 → ℕ := fun r ↦ key (τ r.castSucc)
  have h3 : ∃ ρ : Equiv.Perm (Fin 3), k3 (ρ 0) ≤ k3 (ρ 1) ∧ k3 (ρ 1) ≤ k3 (ρ 2) := by
    let p012 : Equiv.Perm (Fin 3) := Equiv.refl _
    let p021 : Equiv.Perm (Fin 3) :=
      ⟨![0, 2, 1], ![0, 2, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let p102 : Equiv.Perm (Fin 3) :=
      ⟨![1, 0, 2], ![1, 0, 2], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let p120 : Equiv.Perm (Fin 3) :=
      ⟨![1, 2, 0], ![2, 0, 1], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let p201 : Equiv.Perm (Fin 3) :=
      ⟨![2, 0, 1], ![1, 2, 0], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    let p210 : Equiv.Perm (Fin 3) :=
      ⟨![2, 1, 0], ![2, 1, 0], fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩
    by_cases h01 : k3 0 ≤ k3 1
    · by_cases h12 : k3 1 ≤ k3 2
      · exact ⟨p012, h01, h12⟩
      · by_cases h02 : k3 0 ≤ k3 2
        · exact ⟨p021, by dsimp [p021]; omega, by dsimp [p021]; omega⟩
        · exact ⟨p201, by dsimp [p201]; omega, by dsimp [p201]; omega⟩
    · by_cases h02 : k3 0 ≤ k3 2
      · exact ⟨p102, by dsimp [p102]; omega, by dsimp [p102]; omega⟩
      · by_cases h12 : k3 1 ≤ k3 2
        · exact ⟨p120, by dsimp [p120]; omega, by dsimp [p120]; omega⟩
        · exact ⟨p210, by dsimp [p210]; omega, by dsimp [p210]; omega⟩
  obtain ⟨ρ, h01, h12⟩ := h3
  let liftρ : Equiv.Perm (Fin 4) :=
    { toFun := fun x ↦ if hx : x.val < 3 then (ρ ⟨x.val, hx⟩).castSucc else 3
      invFun := fun x ↦ if hx : x.val < 3 then (ρ.symm ⟨x.val, hx⟩).castSucc else 3
      left_inv := fun x ↦ by
        fin_cases x <;> simp
      right_inv := fun x ↦ by
        fin_cases x <;> simp }
  refine ⟨liftρ.trans τ, h01, h12, ?_⟩
  have hτ3 : τ 3 = i₃ := Equiv.swap_apply_left 3 i₃
  change key (τ (liftρ 2)) ≤ key (τ (liftρ 3))
  have hl3 : liftρ 3 = 3 := by simp [liftρ]
  rw [hl3, hτ3]
  exact hi₃ _

private lemma isEdgeRamsey₂_starCriticalHost_three_mul_sub_one {n : ℕ} (hn : 5 ≤ n) :
    (starCriticalHost (4 * n - 4) (3 * n - 1)).IsEdgeRamsey₂
      (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) := by
  rw [isEdgeRamsey₂_iff]
  intro C
  by_contra hnot
  have h0_free : (cycleGraph n).Free (C.labelGraph 0) := fun ⟨f⟩ ↦ hnot (Or.inl ⟨f⟩)
  have h1_free : (⊤ : SimpleGraph (Fin 5)).Free (C.labelGraph 1) := fun ⟨f⟩ ↦ hnot (Or.inr ⟨f⟩)
  classical
  let N := 4 * n - 4
  let k := 3 * n - 1
  let G₀ : SimpleGraph (Fin N) :=
    { Adj := fun i j ↦ (C.labelGraph 0).Adj (some i) (some j)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ (C.labelGraph 0).loopless.irrefl (some i) h⟩ }
  have hG₀_cyc : (cycleGraph n).Free G₀ := fun ⟨f⟩ ↦
    h0_free ⟨⟨⟨fun i ↦ some (f i), fun hab ↦ f.toHom.map_adj hab⟩,
      fun _ _ h ↦ f.injective (Option.some.inj h)⟩⟩
  have hsome_blue : ∀ {x y : Fin N}, x ≠ y → ¬ G₀.Adj x y →
      (C.labelGraph 1).Adj (some x) (some y) := fun {x y} hxy hn0 ↦
    (C.labelGraph_zero_or_one_adj_of_adj
      (starCriticalHost_adj_some_some.mpr hxy)).resolve_left hn0
  have hG₀_ind : G₀.IndepSetFree 5 := fun S hS ↦ by
    let eS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS.card_eq])).symm
    refine h1_free ⟨⟨⟨fun a ↦ some (eS a).1, fun {a b} hab ↦ ?_⟩,
      fun a b h ↦ eS.injective (Subtype.ext (Option.some.inj h))⟩⟩
    have hne : (eS a).1 ≠ (eS b).1 := fun h ↦ hab (eS.injective (Subtype.ext h))
    exact hsome_blue hne (hS.isIndepSet (eS a).2 (eS b).2 hne)
  obtain ⟨K₀, hK₀, hK₀_disj⟩ := containsDisjointCliques_iff.mp
    (containsDisjointCliques_four_of_cycleGraph_free_indepSetFree_five hn
      (by rw [Fintype.card_fin]; omega) hG₀_cyc hG₀_ind)
  let M₀ : Fin 4 → Finset (Fin N) := fun i ↦ (K₀ i).filter fun x ↦ k ≤ x.val
  obtain ⟨σ, hm01, hm12, hm23⟩ := exists_perm_fin4_sorted fun i ↦ #(M₀ i)
  let K : Fin 4 → Finset (Fin N) := fun r ↦ K₀ (σ r)
  let M : Fin 4 → Finset (Fin N) := fun r ↦ M₀ (σ r)
  let B : Fin 4 → Finset (Fin N) := fun r ↦
    (K r).filter fun x ↦ (C.labelGraph 1).Adj none (some x)
  have hK : ∀ r, G₀.IsNClique (n - 1) (K r) := fun r ↦ hK₀ (σ r)
  have hK_disj : ∀ r s, r ≠ s → Disjoint (K r) (K s) :=
    fun r s hrs ↦ hK₀_disj _ _ (σ.injective.ne hrs)
  have hM_sum : #(M 0) + #(M 1) + #(M 2) + #(M 3) ≤ n - 3 := by
    let Miss : Finset (Fin N) := Finset.univ.filter fun x ↦ k ≤ x.val
    have hMiss_card : #Miss = n - 3 := by
      let φ : Fin (n - 3) ↪ Fin N :=
        ⟨fun j ↦ ⟨k + j.val, by have := j.isLt; omega⟩, fun a b h ↦ by
          have hv : k + a.val = k + b.val := congrArg Fin.val h
          exact Fin.ext (by omega)⟩
      have heq : Miss = Finset.univ.map φ := by
        ext x; simp only [Miss, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun hx ↦ ⟨⟨x.val - k, by have := x.isLt; omega⟩,
            Fin.ext (by change k + (x.val - k) = x.val; omega)⟩,
          fun ⟨j, hj⟩ ↦ by have hv : k + j.val = x.val := congrArg Fin.val hj; omega⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hM_disj : ∀ r s, r ≠ s → Disjoint (M r) (M s) := fun r s hrs ↦
      (hK_disj r s hrs).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbi : #(Finset.univ.biUnion M) ≤ #Miss := Finset.card_le_card fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨r, _, hxr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hxr).2⟩
    rw [Finset.card_biUnion (fun r _ s _ hrs ↦ hM_disj r s hrs), Fin.sum_univ_four,
      hMiss_card] at hbi
    exact hbi
  have hB_lb : ∀ r : Fin 4, n - 2 - #(M r) ≤ #(B r) := fun r ↦ by
    let R : Finset (Fin N) := (K r).filter fun x ↦ (C.labelGraph 0).Adj none (some x)
    have hR_le1 : #R ≤ 1 := by
      let Kopt : Finset (Option (Fin N)) := (K r).map ⟨some, Option.some_injective (Fin N)⟩
      have hKopt : (C.labelGraph 0).IsNClique (n - 1) Kopt := ⟨fun u hu v hv huv ↦ by
        rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
        exact (hK r).isClique hx hy (fun h ↦ huv (congrArg some h)),
        by rw [Finset.card_map, (hK r).card_eq]⟩
      have hnone_not : (none : Option (Fin N)) ∉ Kopt := by simp [Kopt]
      have h1 := clique_single_neighbor_le_one_of_cycleGraph_free (by omega)
        h0_free hKopt hnone_not
      have hReq : #R = #(Kopt.filter fun u ↦ (C.labelGraph 0).Adj none u) :=
        Finset.card_bij (fun x _ ↦ some x)
          (fun x hx ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_map.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩,
              (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ Option.some.inj h) fun u hu ↦ by
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hu).1 with ⟨x, hxK, rfl⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨hxK, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      omega
    have hcov : K r ⊆ B r ∪ R ∪ M r := fun x hxK ↦ by
      by_cases hxk : k ≤ x.val
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxK, hxk⟩)
      · have hhost : (starCriticalHost N k).Adj none (some x) :=
          starCriticalHost_adj_none_some.mpr (by omega)
        rcases C.labelGraph_zero_or_one_adj_of_adj hhost with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hxK, h0⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxK, h1⟩))
    have hc := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [(hK r).card_eq] at hc; omega
  have finish_blue5 : ∀ {b₀ b₁ b₂ b₃ : Fin N},
      b₀ ∈ B 0 → b₁ ∈ B 1 → b₂ ∈ B 2 → b₃ ∈ B 3 →
      ¬ G₀.Adj b₀ b₁ → ¬ G₀.Adj b₀ b₂ → ¬ G₀.Adj b₀ b₃ →
      ¬ G₀.Adj b₁ b₂ → ¬ G₀.Adj b₁ b₃ → ¬ G₀.Adj b₂ b₃ → False := by
    intro b₀ b₁ b₂ b₃ hb₀ hb₁ hb₂ hb₃ n01 n02 n03 n12 n13 n23
    have hb₀K := (Finset.mem_filter.mp hb₀).1; have hb₀B := (Finset.mem_filter.mp hb₀).2
    have hb₁K := (Finset.mem_filter.mp hb₁).1; have hb₁B := (Finset.mem_filter.mp hb₁).2
    have hb₂K := (Finset.mem_filter.mp hb₂).1; have hb₂B := (Finset.mem_filter.mp hb₂).2
    have hb₃K := (Finset.mem_filter.mp hb₃).1; have hb₃B := (Finset.mem_filter.mp hb₃).2
    have ne01 : b₀ ≠ b₁ := fun h ↦ Finset.disjoint_left.mp (hK_disj 0 1 (by decide)) hb₀K (h ▸ hb₁K)
    have ne02 : b₀ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp (hK_disj 0 2 (by decide)) hb₀K (h ▸ hb₂K)
    have ne03 : b₀ ≠ b₃ := fun h ↦ Finset.disjoint_left.mp (hK_disj 0 3 (by decide)) hb₀K (h ▸ hb₃K)
    have ne12 : b₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp (hK_disj 1 2 (by decide)) hb₁K (h ▸ hb₂K)
    have ne13 : b₁ ≠ b₃ := fun h ↦ Finset.disjoint_left.mp (hK_disj 1 3 (by decide)) hb₁K (h ▸ hb₃K)
    have ne23 : b₂ ≠ b₃ := fun h ↦ Finset.disjoint_left.mp (hK_disj 2 3 (by decide)) hb₂K (h ▸ hb₃K)
    let v : Fin 5 → Option (Fin N) := ![none, some b₀, some b₁, some b₂, some b₃]
    have hvinj : Function.Injective v := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [v] at hij
      all_goals first
        | rfl
        | exact False.elim (Option.some_ne_none _ hij)
        | exact False.elim (Option.some_ne_none _ hij.symm)
        | exact absurd (Option.some.inj hij) (by assumption)
        | exact absurd (Option.some.inj hij).symm (by assumption)
    refine h1_free ⟨⟨⟨v, fun {i j} hij ↦ ?_⟩, hvinj⟩⟩
    have a01 := hsome_blue ne01 n01; have a02 := hsome_blue ne02 n02
    have a03 := hsome_blue ne03 n03; have a12 := hsome_blue ne12 n12
    have a13 := hsome_blue ne13 n13; have a23 := hsome_blue ne23 n23
    fin_cases i <;> fin_cases j <;> dsimp [v]
    all_goals first
      | exact absurd rfl hij
      | assumption
      | exact SimpleGraph.adj_symm _ (by assumption)
  have hb0 := hB_lb 0; have hb1 := hB_lb 1; have hb2 := hB_lb 2; have hb3 := hB_lb 3
  change #(M 0) ≤ #(M 1) at hm01
  change #(M 1) ≤ #(M 2) at hm12
  change #(M 2) ≤ #(M 3) at hm23
  by_cases hm3_top : #(M 3) = n - 3
  · have hm0_z : #(M 0) = 0 := by omega
    have hm1_z : #(M 1) = 0 := by omega
    have hm2_z : #(M 2) = 0 := by omega
    obtain ⟨b₃, hb₃⟩ := Finset.card_pos.mp (by omega : 0 < #(B 3))
    have hb₃K := (Finset.mem_filter.mp hb₃).1
    let S (r : Fin 3) : Finset (Fin N) := (B r.castSucc).filter fun x ↦ ¬ G₀.Adj b₃ x
    have hS_ge2 : ∀ r : Fin 3, 2 ≤ #(S r) := fun r ↦ by
      have hb₃_not : b₃ ∉ K r.castSucc :=
        Finset.disjoint_right.mp (hK_disj r.castSucc 3 (by fin_cases r <;> decide)) hb₃K
      have hle1 := clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hG₀_cyc
        (hK r.castSucc) hb₃_not
      have hbad : #((B r.castSucc).filter fun x ↦ G₀.Adj b₃ x) ≤ 1 :=
        (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            (Finset.mem_filter.mp hx).2⟩).trans hle1
      have hsp := Finset.card_filter_add_card_filter_not (s := B r.castSucc)
        (p := fun x ↦ G₀.Adj b₃ x)
      have hBr_ge3 : 3 ≤ #(B r.castSucc) := by fin_cases r <;> dsimp <;> omega
      dsimp only [S]; omega
    obtain ⟨b₀, hb₀S, b₁, hb₁S, b₂, hb₂S, n01, n02, n12⟩ :=
      exists_indep_triple_of_cliques_fin (by omega) hG₀_cyc (hK 0) (hK 1) (hK 2)
        (hK_disj 0 1 (by decide)) (hK_disj 0 2 (by decide)) (hK_disj 1 2 (by decide))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (hS_ge2 0) (hS_ge2 1) (hS_ge2 2)
    rcases Finset.mem_filter.mp hb₀S with ⟨hb₀B, nb₃0⟩
    rcases Finset.mem_filter.mp hb₁S with ⟨hb₁B, nb₃1⟩
    rcases Finset.mem_filter.mp hb₂S with ⟨hb₂B, nb₃2⟩
    exact finish_blue5 hb₀B hb₁B hb₂B hb₃ n01 n02 (fun h ↦ nb₃0 h.symm)
      n12 (fun h ↦ nb₃1 h.symm) (fun h ↦ nb₃2 h.symm)
  · have hm3_lt : #(M 3) ≤ n - 4 := by omega
    have hc0 : 3 ≤ #(B 0) := by omega
    have hc1 : 3 ≤ #(B 1) := by omega
    have hc2 : 2 ≤ #(B 2) := by omega
    have hc3 : 2 ≤ #(B 3) := by omega
    let cross0 (s : Fin 4) : Finset (Fin N) :=
      ((K 0 ×ˢ K s).filter fun p ↦ G₀.Adj p.1 p.2).image Prod.fst
    have hcr2 : #(cross0 2) ≤ 1 := Finset.card_image_le.trans
      (clique_pair_cross_edges_le_one (by omega) hG₀_cyc (hK 0) (hK 2) (hK_disj 0 2 (by decide)))
    have hcr3 : #(cross0 3) ≤ 1 := Finset.card_image_le.trans
      (clique_pair_cross_edges_le_one (by omega) hG₀_cyc (hK 0) (hK 3) (hK_disj 0 3 (by decide)))
    obtain ⟨b₀, hb₀B, hb₀_av⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
      have := (Finset.card_union_le (cross0 2) (cross0 3)).trans (Nat.add_le_add hcr2 hcr3)
      omega : #(cross0 2 ∪ cross0 3) < #(B 0))
    simp only [Finset.mem_union, cross0, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product, Prod.exists, not_or, not_exists, not_and] at hb₀_av
    have hb₀K := (Finset.mem_filter.mp hb₀B).1
    let S₁ : Finset (Fin N) := (B 1).filter fun x ↦ ¬ G₀.Adj b₀ x
    have hS₁_ge2 : 2 ≤ #S₁ := by
      have hb₀_not1 : b₀ ∉ K 1 := Finset.disjoint_left.mp (hK_disj 0 1 (by decide)) hb₀K
      have hle1 := clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hG₀_cyc
        (hK 1) hb₀_not1
      have hbad : #((B 1).filter fun x ↦ G₀.Adj b₀ x) ≤ 1 :=
        (Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1,
            (Finset.mem_filter.mp hx).2⟩).trans hle1
      have hsp := Finset.card_filter_add_card_filter_not (s := B 1) (p := fun x ↦ G₀.Adj b₀ x)
      dsimp only [S₁]; omega
    obtain ⟨b₁, hb₁S, b₂, hb₂B, b₃, hb₃B, n12, n13, n23⟩ :=
      exists_indep_triple_of_cliques_fin (by omega) hG₀_cyc (hK 1) (hK 2) (hK 3)
        (hK_disj 1 2 (by decide)) (hK_disj 1 3 (by decide)) (hK_disj 2 3 (by decide))
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) hS₁_ge2 hc2 hc3
    rcases Finset.mem_filter.mp hb₁S with ⟨hb₁B, n01⟩
    exact finish_blue5 hb₀B hb₁B hb₂B hb₃B n01
      (fun h ↦ hb₀_av.1 b₀ b₂ ⟨⟨hb₀K, (Finset.mem_filter.mp hb₂B).1⟩, h⟩ rfl)
      (fun h ↦ hb₀_av.2 b₀ b₃ ⟨⟨hb₀K, (Finset.mem_filter.mp hb₃B).1⟩, h⟩ rfl)
      n12 n13 n23

/-- Exact star-critical Ramsey number $r_*(C_n, K_5) = 3n - 1$ for all `n ≥ 5` (Theorem 1). -/
theorem starCriticalRamseyNumber₂_cycleGraph_top_five_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    starCriticalRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) = 3 * n - 1 := by
  rw [starCriticalRamseyNumber₂_eq_iff (by omega), edgeRamseyNumber₂_cycleGraph_top_five hn,
    show 4 * n - 3 - 1 = 4 * n - 4 by omega, show 3 * n - 1 - 1 = 3 * n - 2 by omega]
  exact ⟨isEdgeRamsey₂_starCriticalHost_three_mul_sub_one hn,
    not_isEdgeRamsey₂_starCriticalHost_three_mul_sub_two hn⟩

/-- Theorem 1: for every `n ≥ 4`,
$r_*(C_n, K_5) = 13$ if $n = 4$ and $3n - 1$ if $n \ge 5$. -/
theorem theorem1 {n : ℕ} (hn : 4 ≤ n) :
    starCriticalRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) =
      if n = 4 then 13 else 3 * n - 1 := by
  split_ifs with h4
  · subst h4; exact starCriticalRamseyNumber₂_cycleGraph_four_top_five
  · exact starCriticalRamseyNumber₂_cycleGraph_top_five_of_five_le (by omega)

end

end Papers.arxiv_1901_04802
