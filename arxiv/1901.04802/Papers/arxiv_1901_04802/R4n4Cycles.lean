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

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Avoidance, Non-Isomorphism, and Figure 16 Errata for $R_{4n-4, k}$

Analyzes the 30 parametric $(C_n, K_5)$-critical families `R4n4 n k` (`k : Fin 30`) on
$4K_{n-1}$, proving exact cycle-avoidance thresholds, pairwise non-isomorphism (`n ≥ 5`), and
the TikZ errata isomorphisms of Figure 16 (`graph88.tex`, `graph89.tex`) from `arXiv:1901.04802v2`.
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset

public section

/-! ### 0. Basic `R4n4` Ramsey Bounds -/

private lemma fin_add_ofNat_add {n : ℕ} [NeZero n] (x : Fin n) (a b : ℕ) :
    x + Fin.ofNat n a + Fin.ofNat n b = x + Fin.ofNat n (a + b) := by
  ext; simp [Fin.val_add, add_assoc]

private lemma fin_add_ofNat_succ {n : ℕ} [NeZero n] (x : Fin n) (d : ℕ) :
    x + Fin.ofNat n d + 1 = x + Fin.ofNat n (d + 1) := by
  ext; simp [Fin.val_add, add_assoc]

private lemma fin_ofNat_val {n : ℕ} [NeZero n] (v : Fin n) : Fin.ofNat n v.val = v := by
  ext; simp

private lemma fin_ofNat_self {n : ℕ} [NeZero n] : Fin.ofNat n n = 0 := by
  ext; simp

private lemma fin_add_ofNat_sub_one {n : ℕ} [NeZero n] (x : Fin n) :
    x + Fin.ofNat n (n - 1) = x - 1 := by
  apply eq_sub_of_add_eq
  rw [show (1 : Fin n) = Fin.ofNat n 1 from rfl, fin_add_ofNat_add,
    Nat.sub_add_cancel (NeZero.pos n), fin_ofNat_self, add_zero]

private lemma fin_add_ofNat_sub {n : ℕ} [NeZero n] (x y : Fin n) :
    x + Fin.ofNat n (y - x).val = y := by
  rw [fin_ofNat_val, add_sub_cancel]

private lemma not_copy_cycleGraph_constant_block {n m : ℕ} (hm : m < n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (f : Copy (cycleGraph n) (mkFourBlockGraph m cross))
    (b : Fin 4) (hb : ∀ i : Fin n, (f i).1 = b) : False := by
  have hinj : Function.Injective fun i : Fin n ↦ (f i).2 := fun i j hij ↦
    f.injective (Prod.ext ((hb i).trans (hb j).symm) hij)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle; omega

/-- Every graph `R4n4 n k` has no independent set of size 5. -/
theorem R4n4_indepSetFree_five {n : ℕ} (k : Fin 30) : (R4n4 n k).IndepSetFree 5 := by
  intro S hS
  have hinj : Set.InjOn Prod.fst (S : Set (Fin 4 × Fin (n - 1))) := fun u hu v hv hfst ↦ by
    by_contra huv
    exact hS.isIndepSet hu hv huv
      (R4n4_adj.mpr (Or.inl ⟨hfst, fun h2 ↦ huv (Prod.ext hfst h2)⟩))
  have hle : #S ≤ #(Finset.univ : Finset (Fin 4)) := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_univ _
  have h5 := hS.card_eq; simp only [Finset.card_univ, Fintype.card_fin] at hle; omega

/-- The disjoint union of four `(n - 1)`-cliques `R4n4 n 0` avoids `cycleGraph n` for `4 ≤ n`. -/
theorem R4n4_zero_cycleGraph_free {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).Free (R4n4 n 0) := by
  rintro ⟨f⟩; have : NeZero n := ⟨by omega⟩
  have hce0 : crossEdgesR4n4 0 = [] := by decide
  have hsame : ∀ d : ℕ, (f (Fin.ofNat n d)).1 = (f 0).1 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hadj := f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) (Fin.ofNat n d))
      rw [R4n4_adj, hce0] at hadj; rcases hadj with ⟨h1, _⟩ | ⟨_, hc | hc⟩
      · have hsucc : Fin.ofNat n (d + 1) = Fin.ofNat n d + 1 := by ext; simp [Fin.val_add]
        change (f (Fin.ofNat n d)).1 = (f (Fin.ofNat n d + 1)).1 at h1
        rw [hsucc, ← h1, ih]
      · simp at hc
      · simp at hc
  refine not_copy_cycleGraph_constant_block (n := n) (m := n - 1) (by omega) f (f 0).1 fun i ↦ ?_
  rw [← fin_ofNat_val i]; exact hsame i.val

/-- Standard lower bound $r(C_n, K_5) \ge 4n - 3$ for all $n \ge 4$. -/
theorem four_mul_sub_three_le_edgeRamseyNumber₂_cycleGraph_top_five {n : ℕ} (hn : 4 ≤ n) :
    4 * n - 3 ≤ edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 5)) := by
  have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree
    (R4n4_zero_cycleGraph_free hn) (R4n4_indepSetFree_five 0)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hlt; omega

/-! ### 1. Contracted-Cycle Characterization & `R4n4` Cycle-Freeness -/

/-- Checks whether `cross` admits a simple block-cycle `(b₀, ..., b_{m-1})` (`m ∈ {3, 4}`) in
`Fin 4` with at least one split block (`in_r ≠ out_r`) and total contracted length `m + S ≤ bound`.
-/
@[expose] def HasContractedCycleLe (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) (bound : ℕ) : Bool :=
  let pair (a b : Fin 4) : List (ℕ × ℕ) :=
    cross.filterMap fun e ↦
      if e.1.1 = a.val ∧ e.2.1 = b.val then some (e.1.2, e.2.2)
      else if e.1.1 = b.val ∧ e.2.1 = a.val then some (e.2.2, e.1.2)
      else none
  let cyc3 := (List.finRange 4).any fun b₀ ↦ (List.finRange 4).any fun b₁ ↦ b₀ != b₁ &&
    (List.finRange 4).any fun b₂ ↦ b₂ != b₀ && b₂ != b₁ &&
      (pair b₀ b₁).any fun e₀ ↦ (pair b₁ b₂).any fun e₁ ↦ (pair b₂ b₀).any fun e₂ ↦
        let s := (if e₂.2 != e₀.1 then 1 else 0) + (if e₀.2 != e₁.1 then 1 else 0) +
          (if e₁.2 != e₂.1 then 1 else 0)
        1 ≤ s && 3 + s ≤ bound
  let cyc4 := (List.finRange 4).any fun b₀ ↦ (List.finRange 4).any fun b₁ ↦ b₀ != b₁ &&
    (List.finRange 4).any fun b₂ ↦ b₂ != b₀ && b₂ != b₁ &&
      (List.finRange 4).any fun b₃ ↦ b₃ != b₀ && b₃ != b₁ && b₃ != b₂ &&
        (pair b₀ b₁).any fun e₀ ↦ (pair b₁ b₂).any fun e₁ ↦
          (pair b₂ b₃).any fun e₂ ↦ (pair b₃ b₀).any fun e₃ ↦
            let s := (if e₃.2 != e₀.1 then 1 else 0) + (if e₀.2 != e₁.1 then 1 else 0) +
              (if e₁.2 != e₂.1 then 1 else 0) + (if e₂.2 != e₃.1 then 1 else 0)
            1 ≤ s && 4 + s ≤ bound
  cyc3 || cyc4

/-- Predicate stating that `cross` has at most one undirected edge between any two blocks. -/
@[expose] def CrossAtMostOneEdge (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  ∀ ⦃b₁ b₂ : Fin 4⦄, b₁ ≠ b₂ → ∀ ⦃s₁ s₂ s₁' s₂' : ℕ⦄,
    (((b₁.val, s₁), (b₂.val, s₂)) ∈ cross ∨ ((b₂.val, s₂), (b₁.val, s₁)) ∈ cross) →
    (((b₁.val, s₁'), (b₂.val, s₂')) ∈ cross ∨ ((b₂.val, s₂'), (b₁.val, s₁')) ∈ cross) →
    s₁ = s₁' ∧ s₂ = s₂'

/-- Definitional characterization of `CrossAtMostOneEdge`. -/
theorem crossAtMostOneEdge_def (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    CrossAtMostOneEdge cross =
      (∀ ⦃b₁ b₂ : Fin 4⦄, b₁ ≠ b₂ → ∀ ⦃s₁ s₂ s₁' s₂' : ℕ⦄,
        (((b₁.val, s₁), (b₂.val, s₂)) ∈ cross ∨ ((b₂.val, s₂), (b₁.val, s₁)) ∈ cross) →
        (((b₁.val, s₁'), (b₂.val, s₂')) ∈ cross ∨ ((b₂.val, s₂'), (b₁.val, s₁')) ∈ cross) →
        s₁ = s₁' ∧ s₂ = s₂') := rfl

/-- Predicate stating that every endpoint vertex `(b, s)` in `cross` satisfies `s < 3`. -/
@[expose] def CrossEndpointsLtThree (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) : Prop :=
  ∀ e ∈ cross, e.1.2 < 3 ∧ e.2.2 < 3

/-- Definitional characterization of `CrossEndpointsLtThree`. -/
theorem crossEndpointsLtThree_def (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    CrossEndpointsLtThree cross = (∀ e ∈ cross, e.1.2 < 3 ∧ e.2.2 < 3) := rfl

private def pairCross (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : Fin 4) : List (ℕ × ℕ) :=
  cross.filterMap fun e ↦
    if e.1.1 = a.val ∧ e.2.1 = b.val then some (e.1.2, e.2.2)
    else if e.1.1 = b.val ∧ e.2.1 = a.val then some (e.2.2, e.1.2)
    else none

private lemma mem_pairCross_iff {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} {a b : Fin 4}
    (hab : a ≠ b) {s₁ s₂ : ℕ} :
    (s₁, s₂) ∈ pairCross cross a b ↔
      ((a.val, s₁), (b.val, s₂)) ∈ cross ∨ ((b.val, s₂), (a.val, s₁)) ∈ cross := by
  simp only [pairCross, List.mem_filterMap]; constructor
  · rintro ⟨⟨⟨b1, t1⟩, ⟨b2, t2⟩⟩, he, h⟩; dsimp only at h
    split_ifs at h with h1 h2 <;> cases h
    · rw [← h1.1, ← h1.2]; exact Or.inl he
    · rw [← h2.1, ← h2.2]; exact Or.inr he
  · rintro (h | h)
    · exact ⟨((a.val, s₁), (b.val, s₂)), h, by simp⟩
    · exact ⟨((b.val, s₂), (a.val, s₁)), h, by simp [Fin.val_ne_of_ne hab.symm]⟩

private lemma crossAtMostOneEdge_of_bool {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : ((List.finRange 4).all fun a ↦ (List.finRange 4).all fun b ↦
      a == b || (pairCross cross a b).dedup.length ≤ 1) = true) :
    CrossAtMostOneEdge cross := by
  intro b₁ b₂ hne s₁ s₂ s₁' s₂' h1 h2
  have hlen := (List.all_eq_true.mp ((List.all_eq_true.mp h) b₁ (List.mem_finRange b₁)))
    b₂ (List.mem_finRange b₂)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hne, false_or] at hlen
  have hm1 := List.mem_dedup.mpr ((mem_pairCross_iff hne).mpr h1)
  have hm2 := List.mem_dedup.mpr ((mem_pairCross_iff hne).mpr h2)
  cases hd : (pairCross cross b₁ b₂).dedup with
  | nil => simp [hd] at hm1
  | cons x xs =>
    rw [hd] at hlen hm1 hm2; simp only [List.length_cons] at hlen
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst hxs; simp only [List.mem_singleton] at hm1 hm2; exact Prod.ext_iff.mp (hm1.trans hm2.symm)

private def hasSplit (x : Fin 4 × ℕ × ℕ) : Bool := x.2.1 != x.2.2

private def isContractedCycle (cross : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (c : List (Fin 4 × ℕ × ℕ)) : Prop :=
  3 ≤ c.length ∧ (c.map Prod.fst).Nodup ∧
    (∀ i : Fin c.length,
      let j : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ i.pos⟩
      ((c[i].1.val, c[i].2.2), (c[j].1.val, c[j].2.1)) ∈ cross ∨
      ((c[j].1.val, c[j].2.1), (c[i].1.val, c[i].2.2)) ∈ cross)

private lemma nodup_fst_length_le_four {c : List (Fin 4 × ℕ × ℕ)}
    (hnd : (c.map Prod.fst).Nodup) : c.length ≤ 4 := by
  have hle := Fintype.card_le_of_injective (fun i : Fin c.length ↦ c[i].1) fun i j h ↦ by
    have h' : (c.map Prod.fst)[i.val]'(by simp) = (c.map Prod.fst)[j.val]'(by simp) := by
      simpa using h
    exact Fin.ext (hnd.getElem_inj_iff.mp h')
  simp only [Fintype.card_fin] at hle; exact hle

private lemma hasContractedCycleLe_iff (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) (bound : ℕ) :
    HasContractedCycleLe cross bound = true ↔
      ∃ c : List (Fin 4 × ℕ × ℕ), isContractedCycle cross c ∧
        1 ≤ c.countP hasSplit ∧ c.length + c.countP hasSplit ≤ bound := by
  constructor
  · intro h
    simp only [HasContractedCycleLe, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    rcases h with ⟨b₀, b₁, hb01, b₂, ⟨hb20, hb21⟩, e₀, he₀, e₁, he₁, e₂, he₂, hs1, hsb⟩ |
      ⟨b₀, b₁, hb01, b₂, ⟨hb20, hb21⟩, b₃, ⟨⟨hb30, hb31⟩, hb32⟩,
        e₀, he₀, e₁, he₁, e₂, he₂, e₃, he₃, hs1, hsb⟩
    · refine ⟨[(b₀, e₂.2, e₀.1), (b₁, e₀.2, e₁.1), (b₂, e₁.2, e₂.1)], ⟨by simp, ?_, fun i ↦ ?_⟩,
        ?_, ?_⟩
      · simp [List.nodup_cons, hb01, hb20.symm, hb21.symm]
      · fin_cases i <;> dsimp only [List.length_cons, List.length_nil]
        · exact (mem_pairCross_iff hb01).mp he₀
        · exact (mem_pairCross_iff hb21.symm).mp he₁
        · exact (mem_pairCross_iff hb20).mp he₂
      all_goals
        simp only [List.length_cons, List.length_nil, hasSplit, List.countP_cons, List.countP_nil,
          Nat.zero_add, bne_iff_ne] at hs1 hsb ⊢; omega
    · refine ⟨[(b₀, e₃.2, e₀.1), (b₁, e₀.2, e₁.1), (b₂, e₁.2, e₂.1), (b₃, e₂.2, e₃.1)],
        ⟨by simp, ?_, fun i ↦ ?_⟩, ?_, ?_⟩
      · simp [List.nodup_cons, hb01, hb20.symm, hb21.symm, hb30.symm, hb31.symm, hb32.symm]
      · fin_cases i <;> dsimp only [List.length_cons, List.length_nil]
        · exact (mem_pairCross_iff hb01).mp he₀
        · exact (mem_pairCross_iff hb21.symm).mp he₁
        · exact (mem_pairCross_iff hb32.symm).mp he₂
        · exact (mem_pairCross_iff hb30).mp he₃
      all_goals
        simp only [List.length_cons, List.length_nil, hasSplit, List.countP_cons, List.countP_nil,
          Nat.zero_add, bne_iff_ne] at hs1 hsb ⊢; omega
  · rintro ⟨c, ⟨hlen, hnd, hedge⟩, hs1, hsb⟩
    have h4 := nodup_fst_length_le_four hnd
    simp only [HasContractedCycleLe, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    match c with
    | [⟨b₀, i₀, o₀⟩, ⟨b₁, i₁, o₁⟩, ⟨b₂, i₂, o₂⟩] =>
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨hb01, hb02⟩, ⟨hb12, -⟩⟩
      have he0 := (mem_pairCross_iff hb01).mpr (by simpa using hedge 0)
      have he1 := (mem_pairCross_iff hb12).mpr (by simpa using hedge 1)
      have he2 := (mem_pairCross_iff (fun h ↦ hb02 h.symm)).mpr (by simpa using hedge 2)
      refine Or.inl ⟨b₀, b₁, hb01, b₂, ⟨fun h ↦ hb02 h.symm, fun h ↦ hb12 h.symm⟩,
        (o₀, i₁), he0, (o₁, i₂), he1, (o₂, i₀), he2, ?_, ?_⟩
      all_goals
        simp only [List.length_cons, List.length_nil, hasSplit, List.countP_cons, List.countP_nil,
          Nat.zero_add, bne_iff_ne] at hs1 hsb ⊢; omega
    | [⟨b₀, i₀, o₀⟩, ⟨b₁, i₁, o₁⟩, ⟨b₂, i₂, o₂⟩, ⟨b₃, i₃, o₃⟩] =>
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨hb01, hb02, hb03⟩, ⟨hb12, hb13⟩, ⟨hb23, -⟩⟩
      have he0 := (mem_pairCross_iff hb01).mpr (by simpa using hedge 0)
      have he1 := (mem_pairCross_iff hb12).mpr (by simpa using hedge 1)
      have he2 := (mem_pairCross_iff hb23).mpr (by simpa using hedge 2)
      have he3 := (mem_pairCross_iff (fun h ↦ hb03 h.symm)).mpr (by simpa using hedge 3)
      refine Or.inr ⟨b₀, b₁, hb01, b₂, ⟨fun h ↦ hb02 h.symm, fun h ↦ hb12 h.symm⟩,
        b₃, ⟨⟨fun h ↦ hb03 h.symm, fun h ↦ hb13 h.symm⟩, fun h ↦ hb23 h.symm⟩,
        (o₀, i₁), he0, (o₁, i₂), he1, (o₂, i₃), he2, (o₃, i₀), he3, ?_, ?_⟩
      all_goals
        simp only [List.length_cons, List.length_nil, hasSplit, List.countP_cons, List.countP_nil,
          Nat.zero_add, bne_iff_ne] at hs1 hsb ⊢; omega
    | [] | [_] | [_, _] => simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp at h4; omega

private lemma hasContractedCycleLe_eq_min_eight (cross : List ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) :
    HasContractedCycleLe cross n = HasContractedCycleLe cross (min n 8) := by
  apply Bool.eq_iff_iff.mpr; rw [hasContractedCycleLe_iff, hasContractedCycleLe_iff]
  constructor
  · rintro ⟨c, hc, hs1, hsn⟩
    have := nodup_fst_length_le_four hc.2.1; have := List.countP_le_length (p := hasSplit) (l := c)
    exact ⟨c, hc, hs1, le_min hsn (by omega)⟩
  · rintro ⟨c, hc, hs1, hsm⟩; exact ⟨c, hc, hs1, hsm.trans (min_le_left _ _)⟩

/-- Monotonicity of `HasContractedCycleLe` in the contracted-cycle length bound. -/
theorem hasContractedCycleLe_mono {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (h : HasContractedCycleLe cross b₁ = true) :
    HasContractedCycleLe cross b₂ = true := by
  obtain ⟨c, hc, hs1, hsn⟩ := (hasContractedCycleLe_iff cross b₁).mp h
  exact (hasContractedCycleLe_iff cross b₂).mpr ⟨c, hc, hs1, hsn.trans hb⟩

/-! #### Soundness: Contracted-Cycle Avoidance Implies $C_n$-Freeness -/

private lemma boundary_exits_eq_entries {n : ℕ} [NeZero n] (P : Fin n → Bool) :
    #(Finset.univ.filter fun i : Fin n ↦ P i = true ∧ P (i + 1) = false) =
      #(Finset.univ.filter fun j : Fin n ↦ P j = false ∧ P (j + 1) = true) := by
  have h1 : (∑ i : Fin n, if P (i + 1) = true then (1 : ℤ) else 0) =
      ∑ j : Fin n, if P j = true then (1 : ℤ) else 0 :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ ↦ rfl
  have h0 : ∑ i : Fin n, ((if P i = true then 1 else 0 : ℤ) -
      (if P (i + 1) = true then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, h1, sub_self]
  have hpt : ∀ i : Fin n, ((if P i = true then 1 else 0 : ℤ) -
      (if P (i + 1) = true then 1 else 0)) =
      (if P i = true ∧ P (i + 1) = false then (1 : ℤ) else 0) -
      (if P i = false ∧ P (i + 1) = true then (1 : ℤ) else 0) := fun i ↦ by
    cases P i <;> cases P (i + 1) <;> rfl
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole] at h0; omega

private lemma exists_boundary_entry {n : ℕ} [NeZero n] (P : Fin n → Bool)
    (hT : ∃ i, P i = true) (hF : ∃ j, P j = false) :
    ∃ p : Fin n, P p = true ∧ P (p - 1) = false := by
  by_contra! hno; obtain ⟨j, hj⟩ := hF; obtain ⟨i, hi⟩ := hT
  have hall : ∀ d : ℕ, P (j + Fin.ofNat n d) = false := fun d ↦ by
    induction d with
    | zero => simpa using hj
    | succ d ih =>
      rw [← fin_add_ofNat_succ]; apply Bool.eq_false_iff.mpr; intro ht
      exact absurd (hno _ ht) (by simpa [add_sub_cancel_right] using ih)
  have hji := hall (i - j).val; rw [fin_add_ofNat_sub] at hji
  exact absurd (hi.symm.trans hji) (by decide)

private lemma boundary_arc_of_entry {n : ℕ} [NeZero n] (P : Fin n → Bool) (p : Fin n)
    (hp : P p = true) (hpm1 : P (p - 1) = false) (hF : ∃ j, P j = false)
    (hbd : #(Finset.univ.filter fun i : Fin n ↦ P i = true ∧ P (i + 1) = false) +
      #(Finset.univ.filter fun j : Fin n ↦ P j = false ∧ P (j + 1) = true) ≤ 3) :
    ∃ L : ℕ, 1 ≤ L ∧ L < n ∧ (∀ t : ℕ, t < n → (P (p + Fin.ofNat n t) = true ↔ t < L)) := by
  let Entries := Finset.univ.filter fun j : Fin n ↦ P j = false ∧ P (j + 1) = true
  have hm1 : p - 1 ∈ Entries := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm1, by simpa using hp⟩
  have hEnOne : #Entries = 1 := by
    have heq := boundary_exits_eq_entries P
    have hpos : 1 ≤ #Entries := Finset.card_pos.mpr ⟨p - 1, hm1⟩
    dsimp only [Entries] at hpos ⊢; omega
  obtain ⟨s', hs'⟩ := Finset.card_eq_one.mp hEnOne
  have hs'_eq : s' = p - 1 := by rwa [hs', Finset.mem_singleton, eq_comm] at hm1
  subst hs'_eq
  have hexk : ∃ k : ℕ, P (p + Fin.ofNat n k) = false := by
    obtain ⟨j, hj⟩ := hF; exact ⟨(j - p).val, by rwa [fin_add_ofNat_sub]⟩
  classical
  let L := Nat.find hexk
  have hL_spec : P (p + Fin.ofNat n L) = false := Nat.find_spec hexk
  have hL_pos : 1 ≤ L := by
    by_contra! h0; have hL0 : L = 0 := by omega
    rw [hL0] at hL_spec; simp only [Fin.ofNat_zero, add_zero] at hL_spec
    exact absurd (hp.symm.trans hL_spec) (by decide)
  have hL_lt : L < n := by
    obtain ⟨j, hj⟩ := hF
    exact lt_of_le_of_lt
      (Nat.find_min' hexk (m := (j - p).val) (by rwa [fin_add_ofNat_sub])) (j - p).isLt
  have hge_false : ∀ d : ℕ, L + d < n → P (p + Fin.ofNat n (L + d)) = false := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hL_spec
    | succ d ih =>
      intro htn; have ih' := ih (by omega); by_contra hnt
      have htrue : P (p + Fin.ofNat n (L + d) + 1) = true := by
        rw [fin_add_ofNat_succ, Nat.add_assoc]; exact Bool.eq_true_of_not_eq_false hnt
      have hmem : p + Fin.ofNat n (L + d) ∈ Entries :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ih', htrue⟩
      rw [hs', Finset.mem_singleton] at hmem
      have hval := congrArg Fin.val (add_left_cancel ((fin_add_ofNat_sub_one p).symm ▸ hmem))
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : L + d < n),
        Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hval; omega
  refine ⟨L, hL_pos, hL_lt, fun t htn ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
  · by_contra! hLt; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLt
    exact absurd (ht.symm.trans (hge_false d htn)) (by decide)
  · exact Bool.eq_true_of_not_eq_false (Nat.find_min hexk ht)

private lemma block_boundary_card_le_three {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (huniq : CrossAtMostOneEdge cross)
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross)) (b : Fin 4) :
    #(Finset.univ.filter fun i : Fin n ↦
        decide ((f i).1 = b) = true ∧ decide ((f (i + 1)).1 = b) = false) +
      #(Finset.univ.filter fun j : Fin n ↦
        decide ((f j).1 = b) = false ∧ decide ((f (j + 1)).1 = b) = true) ≤ 3 := by
  let Exits := Finset.univ.filter fun i : Fin n ↦
    decide ((f i).1 = b) = true ∧ decide ((f (i + 1)).1 = b) = false
  let Entries := Finset.univ.filter fun j : Fin n ↦
    decide ((f j).1 = b) = false ∧ decide ((f (j + 1)).1 = b) = true
  let Other := Finset.univ.filter fun b' : Fin 4 ↦ b' ≠ b
  have hOther : #Other = 3 := by
    have : Other = Finset.univ.erase b := by ext x; simp [Other, and_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  let ep : Exits ⊕ Entries → Fin n × Fin n :=
    Sum.elim (fun i ↦ (i.1, i.1 + 1)) (fun j ↦ (j.1 + 1, j.1))
  have hep_blk : ∀ x, (f (ep x).1).1 = b ∧ (f (ep x).2).1 ≠ b := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;>
      [simpa [ep, Exits] using hi; simpa [ep, Entries, and_comm] using hj]
  have hep_cross : ∀ x,
      (((b.val, (f (ep x).1).2.val), ((f (ep x).2).1.val, (f (ep x).2).2.val)) ∈ cross ∨
       (((f (ep x).2).1.val, (f (ep x).2).2.val), (b.val, (f (ep x).1).2.val)) ∈ cross) :=
    fun x ↦ by
      have hadj : (mkFourBlockGraph (n - 1) cross).Adj (f (ep x).1) (f (ep x).2) := by
        rcases x with ⟨i, _⟩ | ⟨j, _⟩
        · exact f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
        · exact (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) j)).symm
      rw [mkFourBlockGraph_adj] at hadj; rcases hadj with ⟨h1, _⟩ | ⟨_, hc⟩
      · exact absurd ((hep_blk x).1.symm.trans h1) (Ne.symm (hep_blk x).2)
      · simpa [(hep_blk x).1] using hc
  have hg_inj : Function.Injective fun x ↦ (f (ep x).2).1 := fun x₁ x₂ heq ↦ by
    have hc1 := hep_cross x₁; have hc2 := hep_cross x₂
    change (f (ep x₁).2).1 = (f (ep x₂).2).1 at heq; rw [← heq] at hc2
    obtain ⟨hs1, hs2⟩ := huniq (Ne.symm (hep_blk x₁).2) hc1 hc2
    have h1 := f.injective (Prod.ext ((hep_blk x₁).1.trans (hep_blk x₂).1.symm) (Fin.ext hs1))
    have h2 := f.injective (Prod.ext heq (Fin.ext hs2))
    have h2ne : ∀ i j : Fin n, i = j + 1 → i + 1 = j → False := fun i j hij hji ↦ by
      have hsum : j + Fin.ofNat n 2 = j := by
        rw [show Fin.ofNat n 2 = Fin.ofNat n (1 + 1) from rfl, ← fin_add_ofNat_succ,
          show j + Fin.ofNat n 1 = j + 1 from rfl, ← hij]; exact hji
      have h0 : Fin.ofNat n 2 = 0 := add_left_cancel (a := j) (by rw [add_zero]; exact hsum)
      have hv := congrArg Fin.val h0
      simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv; omega
    cases x₁ with
    | inl i₁ => cases x₂ with
      | inl i₂ => exact congrArg Sum.inl (Subtype.ext h1)
      | inr j₂ => exact absurd h1 (fun hij ↦ h2ne i₁.1 j₂.1 hij h2)
    | inr j₁ => cases x₂ with
      | inl i₂ => exact absurd h2 (fun hji ↦ h2ne i₂.1 j₁.1 h1.symm hji.symm)
      | inr j₂ => exact congrArg Sum.inr (Subtype.ext h2)
  let g' : Exits ⊕ Entries → Other :=
    fun x ↦ ⟨(f (ep x).2).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hep_blk x).2⟩⟩
  have hcard := Fintype.card_le_of_injective g' fun x y h ↦ hg_inj (congrArg Subtype.val h)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hOther] at hcard
  exact hcard

private lemma block_arc_from_entry {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (huniq : CrossAtMostOneEdge cross)
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross))
    (p : Fin n) (hp : (f (p - 1)).1 ≠ (f p).1) :
    ∃ L : ℕ, 1 ≤ L ∧ L < n ∧ (∀ t : ℕ, t < n → ((f (p + Fin.ofNat n t)).1 = (f p).1 ↔ t < L)) := by
  obtain ⟨L, hL1, hLn, hiff⟩ := boundary_arc_of_entry (fun i ↦ decide ((f i).1 = (f p).1)) p
    (decide_eq_true rfl) (decide_eq_false hp) ⟨p - 1, decide_eq_false hp⟩
    (block_boundary_card_le_three hn huniq f (f p).1)
  exact ⟨L, hL1, hLn, fun t ht ↦ by simpa [decide_eq_true_eq] using hiff t ht⟩

private lemma arc_cross_edge {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross))
    (p : Fin n) (L : ℕ) (hL : 1 ≤ L)
    (hne : (f (p + Fin.ofNat n (L - 1))).1 ≠ (f (p + Fin.ofNat n L)).1) :
    (((f (p + Fin.ofNat n (L - 1))).1.val, (f (p + Fin.ofNat n (L - 1))).2.val),
      ((f (p + Fin.ofNat n L)).1.val, (f (p + Fin.ofNat n L)).2.val)) ∈ cross ∨
    (((f (p + Fin.ofNat n L)).1.val, (f (p + Fin.ofNat n L)).2.val),
      ((f (p + Fin.ofNat n (L - 1))).1.val, (f (p + Fin.ofNat n (L - 1))).2.val)) ∈ cross := by
  have hnext : p + Fin.ofNat n L = (p + Fin.ofNat n (L - 1)) + 1 := by
    rw [fin_add_ofNat_succ, Nat.sub_add_cancel hL]
  have hadj := f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) (p + Fin.ofNat n (L - 1)))
  rw [← hnext, mkFourBlockGraph_adj] at hadj; rcases hadj with ⟨h1, _⟩ | ⟨_, hc⟩
  · exact absurd h1 hne
  · exact hc

private lemma arc_sum_le {n : ℕ} [NeZero n] {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross)) {p q : Fin n} {K L : ℕ}
    (hKL : q = p + Fin.ofNat n K) (_hKp : 0 < K) (hKn : K < n) (_hL : 1 ≤ L) (hLn : L < n)
    (hbq : ∀ t : ℕ, t < n → ((f (q + Fin.ofNat n t)).1 = (f q).1 ↔ t < L))
    (hne : (f q).1 ≠ (f p).1) : K + L ≤ n := by
  by_contra! hgt; have heq := (hbq (n - K) (by omega)).mpr (by omega)
  have hp_eq : q + Fin.ofNat n (n - K) = p := by
    rw [hKL, fin_add_ofNat_add, show K + (n - K) = n by omega, fin_ofNat_self, add_zero]
  exact hne (hp_eq ▸ heq).symm

private lemma contractedCycle_contradiction {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross))
    (hno : HasContractedCycleLe cross n = false) (ps : List (Fin n × ℕ)) (hlen : 3 ≤ ps.length)
    (hnd : (ps.map fun x ↦ (f x.1).1).Nodup) (hL : ∀ x ∈ ps, 1 ≤ x.2 ∧ x.2 < n)
    (hend : ∀ x ∈ ps, (f (x.1 + Fin.ofNat n (x.2 - 1))).1 = (f x.1).1)
    (hnext : ∀ i : Fin ps.length,
      ps[i].1 + Fin.ofNat n ps[i].2 = (ps[(i.val + 1) % ps.length]'(Nat.mod_lt _ i.pos)).1)
    (hsum : (ps.map Prod.snd).sum = n) : False := by
  let c : List (Fin 4 × ℕ × ℕ) :=
    ps.map fun x ↦ ((f x.1).1, (f x.1).2.val, (f (x.1 + Fin.ofNat n (x.2 - 1))).2.val)
  have hclen : c.length = ps.length := List.length_map _
  have hc_nd : (c.map Prod.fst).Nodup := by simpa [c, Function.comp_def] using hnd
  have hc_edge : ∀ i : Fin c.length,
      let j : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ i.pos⟩
      ((c[i].1.val, c[i].2.2), (c[j].1.val, c[j].2.1)) ∈ cross ∨
      ((c[j].1.val, c[j].2.1), (c[i].1.val, c[i].2.2)) ∈ cross := fun i ↦ by
    dsimp only
    let i' : Fin ps.length := ⟨i.val, hclen ▸ i.isLt⟩
    let j' : Fin ps.length := ⟨(i.val + 1) % ps.length, Nat.mod_lt _ i'.pos⟩
    have hne_ij : i' ≠ j' := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [i', j'] at hv
      by_cases hi : i.val + 1 < ps.length
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · rw [show i.val + 1 = ps.length by omega, Nat.mod_self] at hv; omega
    have hne_blk : (f ps[i'].1).1 ≠ (f ps[j'].1).1 := fun h ↦ by
      have hm : (ps.map fun x ↦ (f x.1).1)[i'.val]'(by simp) =
          (ps.map fun x ↦ (f x.1).1)[j'.val]'(by simp) := by simpa using h
      exact hne_ij (Fin.ext (hnd.getElem_inj_iff.mp hm))
    have hi'_end : (f (ps[i'].1 + Fin.ofNat n (ps[i'].2 - 1))).1 = (f ps[i'].1).1 :=
      hend ps[i'] (List.getElem_mem i'.isLt)
    have hce := arc_cross_edge hn f ps[i'].1 ps[i'].2 (hL ps[i'] (List.getElem_mem i'.isLt)).1
      (by rw [hi'_end, hnext i']; exact hne_blk)
    rw [hi'_end, hnext i'] at hce
    have hj'_eq : ps[(i'.val + 1) % ps.length]'(Nat.mod_lt _ i'.pos) = ps[j'] := rfl
    rw [hj'_eq] at hce
    have hci : c[i] = ((f ps[i'].1).1, (f ps[i'].1).2.val,
        (f (ps[i'].1 + Fin.ofNat n (ps[i'].2 - 1))).2.val) := by
      change c[i.val]'i.isLt = _; simp [c, i']
    let jc : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ i.pos⟩
    have hcj : c[jc] = ((f ps[j'].1).1, (f ps[j'].1).2.val,
        (f (ps[j'].1 + Fin.ofNat n (ps[j'].2 - 1))).2.val) := by
      change c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos) = _; simp [c, j']
    change ((c[i].1.val, c[i].2.2), (c[jc].1.val, c[jc].2.1)) ∈ cross ∨
      ((c[jc].1.val, c[jc].2.1), (c[i].1.val, c[i].2.2)) ∈ cross
    rw [hci, hcj]; exact hce
  have hsum_le_aux : ∀ l : List (Fin n × ℕ), (∀ x ∈ l, 1 ≤ x.2 ∧ x.2 < n) →
      l.length + (l.map fun x ↦ ((f x.1).1, (f x.1).2.val,
        (f (x.1 + Fin.ofNat n (x.2 - 1))).2.val)).countP hasSplit ≤
        (l.map Prod.snd).sum := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx1 := hl x (by simp); have hxs := ih fun y hy ↦ hl y (by simp [hy])
      by_cases he : (f x.1).2.val = (f (x.1 + Fin.ofNat n (x.2 - 1))).2.val
      · have hsp : hasSplit ((f x.1).1, (f x.1).2.val,
            (f (x.1 + Fin.ofNat n (x.2 - 1))).2.val) = false := bne_eq_false_iff_eq.mpr he
        rw [List.map_cons, List.length_cons, List.countP_cons, hsp, List.map_cons, List.sum_cons]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · have hx2 : x.2 ≠ 1 := fun h1 ↦ by
          rw [h1, Nat.sub_self, Fin.ofNat_zero, add_zero] at he; exact he rfl
        have hsp : hasSplit ((f x.1).1, (f x.1).2.val,
            (f (x.1 + Fin.ofNat n (x.2 - 1))).2.val) = true := bne_iff_ne.mpr he
        rw [List.map_cons, List.length_cons, List.countP_cons, hsp, List.map_cons, List.sum_cons]
        simp only [↓reduceIte]; omega
  have hsum_le : c.length + c.countP hasSplit ≤ n :=
    hclen ▸ (hsum_le_aux ps hL).trans hsum.le
  have hS1 : 1 ≤ c.countP hasSplit := by
    by_contra! h0; have hcz : c.countP hasSplit = 0 := by omega
    rw [List.countP_eq_zero] at hcz
    have hL1 : ∀ x ∈ ps, x.2 = 1 := fun x hx ↦ by
      by_contra! hgt; have hxL := hL x hx
      have hne : x.1 ≠ x.1 + Fin.ofNat n (x.2 - 1) := fun h ↦ by
        have h0' : Fin.ofNat n (x.2 - 1) = 0 :=
          add_left_cancel (a := x.1) (by rw [add_zero]; exact h.symm)
        have hv := congrArg Fin.val h0'
        simp only [Fin.val_zero, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : x.2 - 1 < n)] at hv
        omega
      have hsp := hcz _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
      simp only [hasSplit, bne_iff_ne, ne_eq, not_not] at hsp
      exact hne (f.injective (Prod.ext (hend x hx).symm (Fin.ext hsp)))
    have hsum1 : (ps.map Prod.snd).sum = ps.length := by rw [List.map_congr_left hL1]; simp
    have h4 := nodup_fst_length_le_four hc_nd; rw [hclen] at h4; omega
  have hyes := (hasContractedCycleLe_iff cross n).mpr
    ⟨c, ⟨hclen ▸ hlen, hc_nd, hc_edge⟩, hS1, hsum_le⟩
  exact absurd (hyes.symm.trans hno) (by decide)

private lemma arc_next_step {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (huniq : CrossAtMostOneEdge cross)
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross))
    (p : Fin n) (L : ℕ) (hL1 : 1 ≤ L) (hLn : L < n)
    (hiff : ∀ t : ℕ, t < n → ((f (p + Fin.ofNat n t)).1 = (f p).1 ↔ t < L)) :
    let q := p + Fin.ofNat n L
    (f q).1 ≠ (f p).1 ∧ (f (p + Fin.ofNat n (L - 1))).1 = (f p).1 ∧
    ∃ L', 1 ≤ L' ∧ L' < n ∧ (∀ t : ℕ, t < n → ((f (q + Fin.ofNat n t)).1 = (f q).1 ↔ t < L')) := by
  intro q; have hne : (f q).1 ≠ (f p).1 := mt (hiff L hLn).mp (by omega)
  have hend : (f (p + Fin.ofNat n (L - 1))).1 = (f p).1 := (hiff (L - 1) (by omega)).mpr (by omega)
  have hqm1 : q - 1 = p + Fin.ofNat n (L - 1) :=
    (eq_sub_of_add_eq (by
      rw [show q = p + Fin.ofNat n L from rfl, fin_add_ofNat_succ, Nat.sub_add_cancel hL1])).symm
  obtain ⟨L', hL'1, hL'n, hiff'⟩ :=
    block_arc_from_entry hn huniq f q (by rw [hqm1, hend]; exact hne.symm)
  exact ⟨hne, hend, L', hL'1, hL'n, hiff'⟩

private lemma arc_blk_ne_of_le {n : ℕ} [NeZero n] {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (f : Copy (cycleGraph n) (mkFourBlockGraph (n - 1) cross)) {p : Fin n} {L M : ℕ}
    (hiff : ∀ t : ℕ, t < n → ((f (p + Fin.ofNat n t)).1 = (f p).1 ↔ t < L))
    (hLM : L ≤ M) (hMn : M < n) : (f (p + Fin.ofNat n M)).1 ≠ (f p).1 := fun h ↦ by
  have := (hiff M hMn).mp h; omega

/-- **Soundness**: If `cross` has at most one cross-edge between any two distinct blocks in `Fin 4`
and `HasContractedCycleLe cross n = false` (`5 ≤ n`), then `mkFourBlockGraph (n - 1) cross` avoids
`cycleGraph n`. -/
theorem cycleGraph_free_mkFourBlockGraph_of_hasContractedCycleLe_eq_false {n : ℕ}
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (hn : 5 ≤ n)
    (huniq : CrossAtMostOneEdge cross) (hno : HasContractedCycleLe cross n = false) :
    (cycleGraph n).Free (mkFourBlockGraph (n - 1) cross) := by
  rintro ⟨f⟩; have : NeZero n := ⟨by omega⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, (f j).1 ≠ (f 0).1 := by
    by_contra! hall
    exact not_copy_cycleGraph_constant_block (n := n) (m := n - 1) (by omega) f (f 0).1 hall
  obtain ⟨p₀, hp0, hp0m1⟩ := exists_boundary_entry (fun i ↦ decide ((f i).1 = (f 0).1))
    ⟨0, decide_eq_true rfl⟩ ⟨j₀, decide_eq_false hj₀⟩
  have hfp0 : (f p₀).1 = (f 0).1 := decide_eq_true_eq.mp hp0
  obtain ⟨L₀, hL₀1, hL₀n, hiff₀⟩ := block_arc_from_entry hn huniq f p₀
    (by rw [hfp0]; simpa [decide_eq_false_iff_not] using hp0m1)
  let b₀ := (f p₀).1; let p₁ := p₀ + Fin.ofNat n L₀; let b₁ := (f p₁).1
  obtain ⟨hb₁₀, hp₁_end, L₁, hL₁1, hL₁n, hiff₁⟩ := arc_next_step hn huniq f p₀ L₀ hL₀1 hL₀n hiff₀
  have hL01_le : L₀ + L₁ ≤ n := arc_sum_le f rfl hL₀1 hL₀n hL₁1 hL₁n hiff₁ hb₁₀
  have hL01_lt : L₀ + L₁ < n := by
    by_contra! hge; have hL01_eq : L₀ + L₁ = n := by omega
    have hp₀_eq : p₁ + Fin.ofNat n L₁ = p₀ := by
      rw [show p₁ = p₀ + Fin.ofNat n L₀ from rfl, fin_add_ofNat_add, hL01_eq,
        fin_ofNat_self, add_zero]
    have hp₁m1 : p₁ - 1 = p₀ + Fin.ofNat n (L₀ - 1) :=
      (eq_sub_of_add_eq (by
        rw [show p₁ = p₀ + Fin.ofNat n L₀ from rfl, fin_add_ofNat_succ,
          Nat.sub_add_cancel hL₀1])).symm
    have hp₀m1 : p₀ - 1 = p₁ + Fin.ofNat n (L₁ - 1) :=
      (eq_sub_of_add_eq (by rw [fin_add_ofNat_succ, Nat.sub_add_cancel hL₁1, hp₀_eq])).symm
    have hp₀_end : (f (p₁ + Fin.ofNat n (L₁ - 1))).1 = b₁ :=
      (hiff₁ (L₁ - 1) (by omega)).mpr (by omega)
    have hc1 := arc_cross_edge hn f p₀ L₀ hL₀1 (by rw [hp₁_end]; exact hb₁₀.symm)
    have hc2 := arc_cross_edge hn f p₁ L₁ hL₁1 (by rw [hp₀_eq, hp₀_end]; exact hb₁₀)
    have hc1' : (((f p₀).1.val, (f (p₀ + Fin.ofNat n (L₀ - 1))).2.val),
        ((f p₁).1.val, (f p₁).2.val)) ∈ cross ∨
      (((f p₁).1.val, (f p₁).2.val),
        ((f p₀).1.val, (f (p₀ + Fin.ofNat n (L₀ - 1))).2.val)) ∈ cross := by
      rw [hp₁_end] at hc1; exact hc1
    have hc2' : (((f p₀).1.val, (f p₀).2.val),
        ((f p₁).1.val, (f (p₁ + Fin.ofNat n (L₁ - 1))).2.val)) ∈ cross ∨
      (((f p₁).1.val, (f (p₁ + Fin.ofNat n (L₁ - 1))).2.val),
        ((f p₀).1.val, (f p₀).2.val)) ∈ cross := by
      have htmp := hc2.symm
      rw [hp₀_end, hp₀_eq] at htmp; exact htmp
    obtain ⟨hs1, hs2⟩ := huniq (show (f p₀).1 ≠ (f p₁).1 from hb₁₀.symm) hc1' hc2'
    have heq1 := f.injective (Prod.ext hp₁_end (Fin.ext hs1))
    have heq2 := f.injective (Prod.ext hp₀_end.symm (Fin.ext hs2))
    rw [← hp₁m1] at heq1; rw [← hp₀m1] at heq2
    have hsum : p₀ + Fin.ofNat n 2 = p₀ := by
      have h11 : p₀ + 1 + 1 = p₀ := by
        calc p₀ + 1 + 1 = (p₁ - 1 + 1) + 1 := by rw [heq1]
          _ = p₁ + 1 := by rw [sub_add_cancel]
          _ = p₀ - 1 + 1 := by rw [heq2]
          _ = p₀ := sub_add_cancel p₀ 1
      rw [show Fin.ofNat n 2 = Fin.ofNat n (1 + 1) from rfl, ← fin_add_ofNat_succ,
        show p₀ + Fin.ofNat n 1 = p₀ + 1 from rfl, h11]
    have h0' : Fin.ofNat n 2 = 0 := add_left_cancel (a := p₀) (by rw [add_zero]; exact hsum)
    have hv := congrArg Fin.val h0'
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv; omega
  let p₂ := p₁ + Fin.ofNat n L₁; let b₂ := (f p₂).1
  have hp₂0 : p₂ = p₀ + Fin.ofNat n (L₀ + L₁) := by
    rw [show p₂ = p₁ + Fin.ofNat n L₁ from rfl, show p₁ = p₀ + Fin.ofNat n L₀ from rfl,
      fin_add_ofNat_add]
  obtain ⟨hb₂₁, hp₂_end, L₂, hL₂1, hL₂n, hiff₂⟩ := arc_next_step hn huniq f p₁ L₁ hL₁1 hL₁n hiff₁
  have hb₂₀ : b₂ ≠ b₀ := by
    change (f p₂).1 ≠ (f p₀).1; rw [hp₂0]; exact arc_blk_ne_of_le f hiff₀ (by omega) hL01_lt
  have hL012_le : L₀ + L₁ + L₂ ≤ n :=
    by have := arc_sum_le f hp₂0 (by omega) hL01_lt hL₂1 hL₂n hiff₂ hb₂₀; omega
  by_cases hL012_eq : L₀ + L₁ + L₂ = n
  · have hp₀_eq : p₂ + Fin.ofNat n L₂ = p₀ := by
      rw [hp₂0, fin_add_ofNat_add, hL012_eq, fin_ofNat_self, add_zero]
    have hp₃_end : (f (p₂ + Fin.ofNat n (L₂ - 1))).1 = b₂ :=
      (hiff₂ (L₂ - 1) (by omega)).mpr (by omega)
    refine contractedCycle_contradiction hn f hno [(p₀, L₀), (p₁, L₁), (p₂, L₂)] (by simp)
      (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hb₁₀.symm, hb₂₀.symm⟩, hb₂₁.symm⟩)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          exacts [⟨hL₀1, hL₀n⟩, ⟨hL₁1, hL₁n⟩, ⟨hL₂1, hL₂n⟩])
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          exacts [hp₁_end, hp₂_end, hp₃_end])
      (fun ⟨k, hk⟩ ↦ by
        match k with
        | 0 => rfl
        | 1 => rfl
        | 2 => dsimp; exact hp₀_eq
        | k + 3 => simp at hk)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  · have hL012_lt : L₀ + L₁ + L₂ < n := by omega
    let p₃ := p₂ + Fin.ofNat n L₂; let b₃ := (f p₃).1
    have hp₃0 : p₃ = p₀ + Fin.ofNat n (L₀ + L₁ + L₂) := by
      rw [show p₃ = p₂ + Fin.ofNat n L₂ from rfl, hp₂0, fin_add_ofNat_add]
    have hp₃1 : p₃ = p₁ + Fin.ofNat n (L₁ + L₂) := by
      rw [show p₃ = p₂ + Fin.ofNat n L₂ from rfl, show p₂ = p₁ + Fin.ofNat n L₁ from rfl,
        fin_add_ofNat_add]
    obtain ⟨hb₃₂, hp₃_end, L₃, hL₃1, hL₃n, hiff₃⟩ := arc_next_step hn huniq f p₂ L₂ hL₂1 hL₂n hiff₂
    have hb₃₁ : b₃ ≠ b₁ := by
      change (f p₃).1 ≠ (f p₁).1; rw [hp₃1]; exact arc_blk_ne_of_le f hiff₁ (by omega) (by omega)
    have hb₃₀ : b₃ ≠ b₀ := by
      change (f p₃).1 ≠ (f p₀).1; rw [hp₃0]; exact arc_blk_ne_of_le f hiff₀ (by omega) hL012_lt
    have hL0123_le : L₀ + L₁ + L₂ + L₃ ≤ n :=
      by have := arc_sum_le f hp₃0 (by omega) hL012_lt hL₃1 hL₃n hiff₃ hb₃₀; omega
    have hL0123_eq : L₀ + L₁ + L₂ + L₃ = n := by
      by_contra hne; have hlt4 : L₀ + L₁ + L₂ + L₃ < n := by omega
      let p₄ := p₃ + Fin.ofNat n L₃; let b₄ := (f p₄).1
      have hp₄0 : p₄ = p₀ + Fin.ofNat n (L₀ + L₁ + L₂ + L₃) := by
        rw [show p₄ = p₃ + Fin.ofNat n L₃ from rfl, hp₃0, fin_add_ofNat_add]
      have hp₄1 : p₄ = p₁ + Fin.ofNat n (L₁ + L₂ + L₃) := by
        rw [show p₄ = p₃ + Fin.ofNat n L₃ from rfl, hp₃1, fin_add_ofNat_add]
      have hp₄2 : p₄ = p₂ + Fin.ofNat n (L₂ + L₃) := by
        rw [show p₄ = p₃ + Fin.ofNat n L₃ from rfl, show p₃ = p₂ + Fin.ofNat n L₂ from rfl,
          fin_add_ofNat_add]
      have hb₄₃ : b₄ ≠ b₃ := arc_blk_ne_of_le f hiff₃ le_rfl hL₃n
      have hb₄₂ : b₄ ≠ b₂ := by
        change (f p₄).1 ≠ (f p₂).1; rw [hp₄2]; exact arc_blk_ne_of_le f hiff₂ (by omega) (by omega)
      have hb₄₁ : b₄ ≠ b₁ := by
        change (f p₄).1 ≠ (f p₁).1; rw [hp₄1]; exact arc_blk_ne_of_le f hiff₁ (by omega) (by omega)
      have hb₄₀ : b₄ ≠ b₀ := by
        change (f p₄).1 ≠ (f p₀).1; rw [hp₄0]; exact arc_blk_ne_of_le f hiff₀ (by omega) hlt4
      have h01' : b₁.val ≠ b₀.val := Fin.val_ne_of_ne hb₁₀
      have h20' : b₂.val ≠ b₀.val := Fin.val_ne_of_ne hb₂₀
      have h21' : b₂.val ≠ b₁.val := Fin.val_ne_of_ne hb₂₁
      have h30' : b₃.val ≠ b₀.val := Fin.val_ne_of_ne hb₃₀
      have h31' : b₃.val ≠ b₁.val := Fin.val_ne_of_ne hb₃₁
      have h32' : b₃.val ≠ b₂.val := Fin.val_ne_of_ne hb₃₂
      have h40' : b₄.val ≠ b₀.val := Fin.val_ne_of_ne hb₄₀
      have h41' : b₄.val ≠ b₁.val := Fin.val_ne_of_ne hb₄₁
      have h42' : b₄.val ≠ b₂.val := Fin.val_ne_of_ne hb₄₂
      have h43' : b₄.val ≠ b₃.val := Fin.val_ne_of_ne hb₄₃
      have c0 := b₀.isLt; have c1 := b₁.isLt; have c2 := b₂.isLt
      have c3 := b₃.isLt; have c4 := b₄.isLt
      generalize b₀.val = v₀, b₁.val = v₁, b₂.val = v₂, b₃.val = v₃, b₄.val = v₄ at *
      omega
    have hp₀_eq : p₃ + Fin.ofNat n L₃ = p₀ := by
      rw [hp₃0, fin_add_ofNat_add, hL0123_eq, fin_ofNat_self, add_zero]
    have hp₄_end : (f (p₃ + Fin.ofNat n (L₃ - 1))).1 = b₃ :=
      (hiff₃ (L₃ - 1) (by omega)).mpr (by omega)
    refine contractedCycle_contradiction hn f hno [(p₀, L₀), (p₁, L₁), (p₂, L₂), (p₃, L₃)]
      (by simp)
      (by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
            or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hb₁₀.symm, hb₂₀.symm, hb₃₀.symm⟩, ⟨hb₂₁.symm, hb₃₁.symm⟩, hb₃₂.symm⟩)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [⟨hL₀1, hL₀n⟩, ⟨hL₁1, hL₁n⟩, ⟨hL₂1, hL₂n⟩, ⟨hL₃1, hL₃n⟩])
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [hp₁_end, hp₂_end, hp₃_end, hp₄_end])
      (fun ⟨k, hk⟩ ↦ by
        match k with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => dsimp; exact hp₀_eq
        | k + 4 => simp at hk)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)

/-! #### Completeness: Contracted-Cycle Witness Expands to an $n$-Cycle -/

private lemma isChain_adj_of_nodup_same_block {m : ℕ} {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (b : Fin 4) {l : List (Fin 4 × Fin m)} (hnd : l.Nodup) (hb : ∀ x ∈ l, x.1 = b) :
    l.IsChain (mkFourBlockGraph m cross).Adj := by
  rw [List.isChain_iff_getElem]; intro i hi
  have hne : l[i] ≠ l[i + 1] := fun heq ↦ absurd (hnd.getElem_inj_iff.mp heq) (by omega)
  have h1 := (hb _ (List.getElem_mem (by omega : i < l.length))).trans
    (hb _ (List.getElem_mem hi)).symm
  exact mkFourBlockGraph_adj.mpr (Or.inl ⟨h1, fun h2 ↦ hne (Prod.ext h1 h2)⟩)

private lemma isChain_flatMap_of_mem {α V : Type*} {R : V → V → Prop} (f : α → List V) :
    ∀ l : List α, (∀ a ∈ l, f a ≠ []) → (∀ a ∈ l, (f a).IsChain R) →
      (l.IsChain fun a b ↦ ∀ x ∈ (f a).getLast?, ∀ y ∈ (f b).head?, R x y) →
      (l.flatMap f).IsChain R
  | [], _, _, _ => by simp
  | [a], _, hc, _ => by simpa using hc a (by simp)
  | a :: b :: t, hne, hc, hl => by
    rw [List.flatMap_cons, List.isChain_append]; rw [List.isChain_cons_cons] at hl
    refine ⟨hc a (by simp), isChain_flatMap_of_mem f (b :: t) (fun x hx ↦ hne x (by simp [hx]))
      (fun x hx ↦ hc x (by simp [hx])) hl.2, fun x hx y hy ↦ ?_⟩
    have hhead : ((b :: t).flatMap f).head? = (f b).head? := by
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hne b (by simp))]
    exact hl.1 x hx y (hhead ▸ hy)

private lemma flatMap_head?_eq {α V : Type*} (f : α → List V) :
    ∀ l : List α, (hl : l ≠ []) → (∀ a ∈ l, f a ≠ []) →
      (l.flatMap f).head? = (f (l.head hl)).head?
  | [], h, _ => absurd rfl h
  | a :: _, _, hne => by
    rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hne a (by simp))]; rfl

private lemma flatMap_getLast?_eq {α V : Type*} (f : α → List V) :
    ∀ l : List α, (hl : l ≠ []) → (∀ a ∈ l, f a ≠ []) →
      (l.flatMap f).getLast? = (f (l.getLast hl)).getLast?
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp
  | a :: b :: t, _, hne => by
    rw [List.flatMap_cons, List.getLast?_append]
    have hrest : (b :: t).flatMap f ≠ [] := by
      simp only [ne_eq, List.flatMap_eq_nil_iff, not_forall]; exact ⟨b, by simp, hne b (by simp)⟩
    have h1 := flatMap_getLast?_eq f (b :: t) (by simp) (fun x hx ↦ hne x (by simp [hx]))
    rw [List.getLast?_eq_some_getLast hrest] at h1 ⊢; simpa [List.getLast_cons] using h1

private lemma list_sum_add_split {α : Type*} [DecidableEq α] (x₀ : α) (extra : ℕ) (p : α → Bool) :
    ∀ l : List α, l.Nodup →
      (l.map fun x ↦ (if x = x₀ then extra else 0) + (if p x = true then 2 else 1)).sum =
        (if x₀ ∈ l then extra else 0) + l.length + l.countP p
  | [], _ => by simp
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := list_sum_add_split x₀ extra p t hnd.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons, List.length_cons, List.countP_cons]
    by_cases ha : a = x₀
    · subst ha; simp only [hnd.1, ↓reduceIte] at ih
      cases p a <;> simp [ih] <;> omega
    · by_cases ht : x₀ ∈ t <;> cases p a <;> simp [ha, Ne.symm ha, ht] at ih ⊢ <;> omega

private lemma copy_cycleGraph_of_list {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (l : List V) (hlen : l.length = n) (hnd : l.Nodup) (hchain : l.IsChain G.Adj)
    (hwrap : ∀ hne : l ≠ [], G.Adj (l.getLast hne) (l.head hne)) :
    Nonempty (Copy (cycleGraph n) G) := by
  have hne : l ≠ [] := fun h ↦ by simp [h] at hlen; omega
  have : NeZero n := ⟨by omega⟩
  let fn : Fin n → V := fun i ↦ l[i.val]'(by omega)
  have hstep : ∀ i : Fin n, G.Adj (fn i) (fn (i + 1)) := fun i ↦ by
    by_cases hi : i.val + 1 < n
    · have hval : (i + 1).val = i.val + 1 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt hi]
      change G.Adj l[i.val] l[(i + 1).val]; simp only [hval]
      exact (List.isChain_iff_getElem.mp hchain) i.val (by omega)
    · have h0 : (i + 1).val = 0 := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), show i.val + 1 = n by omega,
          Nat.mod_self]
      have hlast : l[i.val] = l.getLast hne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hhead : l[(i + 1).val] = l.head hne := by rw [List.head_eq_getElem]; congr 1
      change G.Adj l[i.val] l[(i + 1).val]; rw [hlast, hhead]; exact hwrap hne
  refine ⟨⟨⟨fn, fun {i j} hij ↦ ?_⟩, fun {i j} heq ↦ ?_⟩⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
    · exact hstep i
    · exact (hstep j).symm
  · exact Fin.ext (hnd.getElem_inj_iff.mp heq)

/-- **Completeness**: If `5 ≤ n`, every endpoint `(b, s)` in `cross` has `s < 3`, and
`HasContractedCycleLe cross n = true`, then `mkFourBlockGraph (n - 1) cross` contains
`cycleGraph n`. -/
theorem not_cycleGraph_free_mkFourBlockGraph_of_hasContractedCycleLe_eq_true {n : ℕ}
    {cross : List ((ℕ × ℕ) × (ℕ × ℕ))} (hn : 5 ≤ n)
    (hsmall : CrossEndpointsLtThree cross) (hyes : HasContractedCycleLe cross n = true) :
    ¬ (cycleGraph n).Free (mkFourBlockGraph (n - 1) cross) := by
  classical
  intro hfree
  obtain ⟨c, ⟨hclen, hnd, hedge⟩, hSpos, hSle⟩ := (hasContractedCycleLe_iff cross n).mp hyes
  obtain ⟨x₀, hx₀, hx₀_sp⟩ := List.countP_pos_iff.mp hSpos
  have hc_lt3 : ∀ i : Fin c.length, c[i].2.1 < 3 ∧ c[i].2.2 < 3 := fun i ↦ by
    have hout : c[i].2.2 < 3 := by
      rcases hedge i with h | h <;> [exact (hsmall _ h).1; exact (hsmall _ h).2]
    let p : Fin c.length := ⟨(i.val + c.length - 1) % c.length, Nat.mod_lt _ i.pos⟩
    have hp_next : (p.val + 1) % c.length = i.val := by
      dsimp [p]; rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega : 1 ≤ i.val + c.length),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hin : c[i].2.1 < 3 := by
      rcases hedge p with h | h <;> [simpa [hp_next] using (hsmall _ h).2;
        simpa [hp_next] using (hsmall _ h).1]
    exact ⟨hin, hout⟩
  let inF : Fin 4 × ℕ × ℕ → Fin (n - 1) := fun x ↦ ⟨min x.2.1 (n - 2), by omega⟩
  let outF : Fin 4 × ℕ × ℕ → Fin (n - 1) := fun x ↦ ⟨min x.2.2 (n - 2), by omega⟩
  have hx_lt : ∀ x ∈ c, x.2.1 < 3 ∧ x.2.2 < 3 := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact hc_lt3 ⟨i, hi⟩
  have hio_ne : ∀ x ∈ c, hasSplit x = true → inF x ≠ outF x := fun x hx hsp h ↦ by
    have hv := congrArg Fin.val h; dsimp [inF, outF] at hv
    have ⟨h1, h2⟩ := hx_lt x hx
    rw [min_eq_left (by omega), min_eq_left (by omega)] at hv
    exact absurd hv (by simpa [hasSplit] using hsp)
  have hr₀_ne := hio_ne x₀ hx₀ hx₀_sp
  let extra := n - (c.length + c.countP hasSplit)
  let avail : Finset (Fin (n - 1)) := Finset.univ \ {inF x₀, outF x₀}
  have hextra_le : extra ≤ avail.toList.length := by
    rw [Finset.length_toList, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hr₀_ne]; omega
  let extraList := avail.toList.take extra
  have hextra_len : extraList.length = extra := List.length_take_of_le hextra_le
  have hextra_mem : ∀ y ∈ extraList, y ≠ inF x₀ ∧ y ≠ outF x₀ := fun y hy ↦ by
    have hy' := Finset.mem_toList.mp (List.mem_of_mem_take hy)
    simp only [avail, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact hy'.2
  let rawSegs : Fin 4 × ℕ × ℕ → List (Fin (n - 1)) := fun x ↦
    if x = x₀ then inF x :: extraList ++ [outF x]
    else if hasSplit x then [inF x, outF x] else [inF x]
  let segs : Fin 4 × ℕ × ℕ → List (Fin 4 × Fin (n - 1)) := fun x ↦ (rawSegs x).map fun s ↦ (x.1, s)
  have hseg_blk : ∀ x, ∀ v ∈ segs x, v.1 = x.1 := fun x v hv ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
  have hseg_nd : ∀ x ∈ c, (segs x).Nodup := fun x hx ↦ by
    refine List.Nodup.map (fun a b h ↦ (Prod.ext_iff.mp h).2) ?_
    dsimp [rawSegs]; split_ifs with h1 h2
    · subst h1
      refine List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨fun hm ↦ (hextra_mem _ hm).1 rfl,
        avail.nodup_toList.take⟩, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases List.mem_cons.mp ha with rfl | h
      · exact hr₀_ne
      · exact (hextra_mem _ h).2
    · exact List.nodup_cons.mpr ⟨by simp [hio_ne x hx h2], List.nodup_singleton _⟩
    · exact List.nodup_singleton _
  have hseg_ne : ∀ x, segs x ≠ [] := fun x ↦ by dsimp [segs, rawSegs]; split_ifs <;> simp
  have hseg_head : ∀ x, (segs x).head? = some (x.1, inF x) := fun x ↦ by
    dsimp [segs, rawSegs]; split_ifs <;> rfl
  have hseg_last : ∀ x, (segs x).getLast? = some (x.1, outF x) := fun x ↦ by
    have hcons_app : ∀ (a b : Fin 4 × Fin (n - 1)) (l : List (Fin 4 × Fin (n - 1))),
        (a :: (l ++ [b])).getLast? = some b := fun a b l ↦ by
      cases l with
      | nil => rfl
      | cons y ys =>
        change ((y :: ys) ++ [b]).getLast? = some b
        rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
    dsimp [segs, rawSegs]
    by_cases h1 : x = x₀
    · simp only [h1, ↓reduceIte, List.map_cons, List.map_append, List.map_nil]
      exact hcons_app (x₀.1, inF x₀) (x₀.1, outF x₀) (extraList.map fun s ↦ (x₀.1, s))
    · simp only [h1, ↓reduceIte]
      by_cases h2 : hasSplit x = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2]; simp only [Bool.not_eq_true] at h2
        have heq : x.2.1 = x.2.2 := by simpa [hasSplit] using h2
        simp [inF, outF, heq]
  let cycList := c.flatMap segs
  have hcyc_len : cycList.length = n := by
    rw [List.length_flatMap]
    have hlen_eq : ∀ x, (segs x).length =
        (if x = x₀ then extra else 0) + (if hasSplit x = true then 2 else 1) := fun x ↦ by
      dsimp [segs, rawSegs]; rw [List.length_map]
      by_cases h1 : x = x₀
      · subst h1; simp only [↓reduceIte, hx₀_sp, List.length_cons, List.length_append,
          List.length_nil, hextra_len]
      · by_cases h2 : hasSplit x = true <;> simp [h1, h2]
    simp_rw [hlen_eq]; rw [list_sum_add_split x₀ extra hasSplit c (hnd.of_map Prod.fst)]
    simp [hx₀, extra]; omega
  have hcyc_nd : cycList.Nodup :=
    List.nodup_flatMap.mpr ⟨hseg_nd, (List.pairwise_map.mp hnd).imp fun {x y} (hxy : x.1 ≠ y.1)
      v hv1 hv2 ↦ hxy ((hseg_blk x v hv1).symm.trans (hseg_blk y v hv2))⟩
  have hidx_adj : ∀ i : Fin c.length,
      (mkFourBlockGraph (n - 1) cross).Adj (c[i.val]'i.isLt |>.1, outF (c[i.val]'i.isLt))
        ((c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos)).1,
          inF (c[(i.val + 1) % c.length]'(Nat.mod_lt _ i.pos))) := fun i ↦ by
    let j : Fin c.length := ⟨(i.val + 1) % c.length, Nat.mod_lt _ i.pos⟩
    have hij : i ≠ j := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [j] at hv
      by_cases hi : i.val + 1 < c.length
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · rw [show i.val + 1 = c.length by omega, Nat.mod_self] at hv; omega
    have hne_b : c[i].1 ≠ c[j].1 := fun h ↦ by
      have hm : (c.map Prod.fst)[i.val]'(by simp) = (c.map Prod.fst)[j.val]'(by simp) := by
        simpa using h
      exact hij (Fin.ext (hnd.getElem_inj_iff.mp hm))
    change (mkFourBlockGraph (n - 1) cross).Adj (c[i].1, outF c[i]) (c[j].1, inF c[j])
    refine mkFourBlockGraph_adj.mpr (Or.inr ⟨hne_b, ?_⟩)
    rw [show (outF c[i]).val = c[i].2.2 from min_eq_left (by have := (hc_lt3 i).2; omega),
      show (inF c[j]).val = c[j].2.1 from min_eq_left (by have := (hc_lt3 j).1; omega)]
    exact hedge i
  have hcyc_chain : cycList.IsChain (mkFourBlockGraph (n - 1) cross).Adj := by
    refine isChain_flatMap_of_mem segs c (fun x _ ↦ hseg_ne x)
      (fun x hx ↦ isChain_adj_of_nodup_same_block x.1 (hseg_nd x hx) (hseg_blk x)) ?_
    rw [List.isChain_iff_getElem]; intro i hi x hx y hy
    rw [hseg_last] at hx; rw [hseg_head] at hy; cases hx; cases hy
    have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hidx_adj ⟨i, by omega⟩
  have hcyc_wrap : ∀ hne : cycList ≠ [],
      (mkFourBlockGraph (n - 1) cross).Adj (cycList.getLast hne) (cycList.head hne) := fun hne ↦ by
    have hc_ne : c ≠ [] := fun h ↦ by simp [h] at hclen
    have hhead : cycList.head? = (segs c[0]).head? := by
      rw [flatMap_head?_eq segs c hc_ne (fun x _ ↦ hseg_ne x), List.head_eq_getElem]
    have hlast : cycList.getLast? = (segs c[c.length - 1]).getLast? := by
      rw [flatMap_getLast?_eq segs c hc_ne (fun x _ ↦ hseg_ne x), List.getLast_eq_getElem]
    have h1 := Option.some.inj
      ((hseg_head c[0]).symm.trans (hhead.symm.trans (List.head?_eq_some_head hne)))
    have h2 := Option.some.inj ((hseg_last c[c.length - 1]).symm.trans
      (hlast.symm.trans (List.getLast?_eq_some_getLast hne)))
    rw [← h1, ← h2]
    have hmod : (c.length - 1 + 1) % c.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    simpa [hmod] using hidx_adj ⟨c.length - 1, by omega⟩
  obtain ⟨cyc⟩ := copy_cycleGraph_of_list (by omega) cycList hcyc_len hcyc_nd hcyc_chain hcyc_wrap
  exact hfree ⟨cyc⟩

private lemma crossAtMostOneEdge_R4n4 : ∀ k : Fin 30, CrossAtMostOneEdge (crossEdgesR4n4 k) :=
  fun k ↦ crossAtMostOneEdge_of_bool (by
    have h : (List.finRange 30).all (fun k ↦ (List.finRange 4).all fun a ↦ (List.finRange 4).all
      fun b ↦ a == b || (pairCross (crossEdgesR4n4 k) a b).dedup.length ≤ 1) = true := by decide
    exact (List.all_eq_true.mp h) k (List.mem_finRange k))

private lemma crossEndpointsLtThree_of_bool {cross : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (h : (cross.all fun e ↦ e.1.2 < 3 && e.2.2 < 3) = true) : CrossEndpointsLtThree cross :=
  fun e he ↦ by simpa [Bool.and_eq_true, decide_eq_true_eq] using (List.all_eq_true.mp h) e he

private lemma crossEndpointsLtThree_R4n4 : ∀ k : Fin 30, CrossEndpointsLtThree (crossEdgesR4n4 k) :=
  fun k ↦ crossEndpointsLtThree_of_bool (by
    have h : (List.finRange 30).all (fun k ↦
        (crossEdgesR4n4 k).all fun e ↦ e.1.2 < 3 && e.2.2 < 3) = true := by decide
    exact (List.all_eq_true.mp h) k (List.mem_finRange k))

private lemma hasContractedCycleLe_R4n4_false : ∀ k : Fin 30, ∀ m ∈ ([5, 6, 7, 8] : List ℕ),
    ((m = 5) ∨ (m = 6 ∧ k.val < 19) ∨ (m = 7 ∧ k.val < 18) ∨ (m = 8 ∧ k.val < 17)) →
    HasContractedCycleLe (crossEdgesR4n4 k) m = false := by decide

private lemma hasContractedCycleLe_R4n4_true : ∀ k : Fin 30, ∀ m ∈ ([6, 7, 8] : List ℕ),
    ((m = 6 ∧ 19 ≤ k.val) ∨ (m = 7 ∧ 18 ≤ k.val) ∨ (m = 8 ∧ 17 ≤ k.val)) →
    HasContractedCycleLe (crossEdgesR4n4 k) m = true := by decide

/-- Exact $C_n$-freeness characterization for `R4n4 n k` (`n ≥ 5`). -/
theorem R4n4_cycleGraph_free {n : ℕ} {k : Fin 30} (hn : 5 ≤ n)
    (hk : (n = 5) ∨ (n = 6 ∧ k.val < 19) ∨ (n = 7 ∧ k.val < 18) ∨ (8 ≤ n ∧ k.val < 17)) :
    (cycleGraph n).Free (R4n4 n k) := by
  rw [R4n4_def]
  refine cycleGraph_free_mkFourBlockGraph_of_hasContractedCycleLe_eq_false hn
    (crossAtMostOneEdge_R4n4 k) ?_
  rw [hasContractedCycleLe_eq_min_eight]
  rcases hk with rfl | ⟨rfl, h19⟩ | ⟨rfl, h18⟩ | ⟨h8, h17⟩
  · exact hasContractedCycleLe_R4n4_false k 5 (by decide) (Or.inl rfl)
  · exact hasContractedCycleLe_R4n4_false k 6 (by decide) (Or.inr (Or.inl ⟨rfl, h19⟩))
  · exact hasContractedCycleLe_R4n4_false k 7 (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, h18⟩)))
  · rw [min_eq_right h8]
    exact hasContractedCycleLe_R4n4_false k 8 (by decide) (Or.inr (Or.inr (Or.inr ⟨rfl, h17⟩)))

/-- Refutation of $C_n$-freeness for `R4n4 n k` above the cycle-length threshold (`n ≥ 6`). -/
theorem R4n4_not_cycleGraph_free {n : ℕ} {k : Fin 30} (hn : 5 ≤ n)
    (hk : (n = 6 ∧ 19 ≤ k.val) ∨ (n = 7 ∧ 18 ≤ k.val) ∨ (8 ≤ n ∧ 17 ≤ k.val)) :
    ¬ (cycleGraph n).Free (R4n4 n k) := by
  rw [R4n4_def]
  refine not_cycleGraph_free_mkFourBlockGraph_of_hasContractedCycleLe_eq_true hn
    (crossEndpointsLtThree_R4n4 k) ?_
  rw [hasContractedCycleLe_eq_min_eight]
  rcases hk with ⟨rfl, h19⟩ | ⟨rfl, h18⟩ | ⟨h8, h17⟩
  · exact hasContractedCycleLe_R4n4_true k 6 (by decide) (Or.inl ⟨rfl, h19⟩)
  · exact hasContractedCycleLe_R4n4_true k 7 (by decide) (Or.inr (Or.inl ⟨rfl, h18⟩))
  · rw [min_eq_right h8]
    exact hasContractedCycleLe_R4n4_true k 8 (by decide) (Or.inr (Or.inr ⟨rfl, h17⟩))

/-! ### 2. Pairwise Non-Isomorphism of `R4n4 n k` (`n ≥ 5`) -/

private def allFin4x3 : List (Fin 4 × Fin 3) :=
  (List.finRange 4).flatMap fun b ↦ (List.finRange 3).map fun s ↦ (b, s)

private lemma allFin4x3_nodup : allFin4x3.Nodup := by decide
private lemma mem_allFin4x3 : ∀ x : Fin 4 × Fin 3, x ∈ allFin4x3 := by decide

private lemma card_filter_eq_countP {α β : Type*} [Fintype α]
    {l : List β} (hl : l.Nodup) (hmem : ∀ x : β, x ∈ l)
    (P : α → Prop) [DecidablePred P] (Q : β → Bool)
    (ι : β → α) (π : ∀ a, P a → β) (hπ : ∀ a h, ι (π a h) = a) (hι : ∀ b h, π (ι b) h = b)
    (hiff : ∀ b : β, P (ι b) ↔ Q b = true) :
    #(Finset.univ.filter P) = l.countP Q := by
  classical
  have : Fintype β := ⟨l.toFinset, fun x ↦ List.mem_toFinset.mpr (hmem x)⟩
  have h1 : #(Finset.univ.filter fun x : β ↦ Q x = true) = l.countP Q := by
    have hset : (Finset.univ.filter fun x : β ↦ Q x = true) = (l.filter Q).toFinset := by
      ext x; simp [hmem x]
    rw [hset, List.toFinset_card_of_nodup (hl.filter _), List.countP_eq_length_filter]
  rw [← h1]
  refine Finset.card_bij (fun a ha ↦ π a (Finset.mem_filter.mp ha).2)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hiff _).mp (by rw [hπ]; exact (Finset.mem_filter.mp ha).2)⟩)
    (fun a₁ h₁ a₂ h₂ h ↦ by have := congrArg ι h; rwa [hπ a₁ _, hπ a₂ _] at this)
    (fun b hb ↦ ⟨ι b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hiff b).mpr (Finset.mem_filter.mp hb).2⟩, hι b _⟩)

private def adj4 (k : Fin 30) (u v : Fin 4 × Fin 3) : Bool :=
  fourBlockAdjBool (crossEdgesR4n4 k) u v

private def crossDeg3 (k : Fin 30) (u : Fin 4 × Fin 3) : ℕ :=
  allFin4x3.countP fun v ↦ u.1 != v.1 && adj4 k u v

private def pairCount4x3 (k : Fin 30) (a b : ℕ) : ℕ :=
  (allFin4x3.map fun u ↦
    if crossDeg3 k u == a then
      allFin4x3.countP fun v ↦ adj4 k u v && crossDeg3 k v == b
    else 0).sum

private lemma countP_product_eq_pairCount4x3 (k : Fin 30) (a b : ℕ) :
    (allFin4x3 ×ˢ allFin4x3).countP
        (fun p ↦ adj4 k p.1 p.2 && crossDeg3 k p.1 == a && crossDeg3 k p.2 == b) =
      pairCount4x3 k a b := by
  have haux : ∀ l : List (Fin 4 × Fin 3),
      (l ×ˢ allFin4x3).countP
          (fun p ↦ adj4 k p.1 p.2 && crossDeg3 k p.1 == a && crossDeg3 k p.2 == b) =
        (l.map fun u ↦
          if crossDeg3 k u == a then
            allFin4x3.countP fun v ↦ adj4 k u v && crossDeg3 k v == b
          else 0).sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons u us ih =>
      change (allFin4x3.map (fun v ↦ (u, v)) ++ (us ×ˢ allFin4x3)).countP _ = _
      rw [List.countP_append, List.countP_map, ih, List.map_cons, List.sum_cons]
      congr 1
      by_cases h : (crossDeg3 k u == a) = true
      · simp only [h, ↓reduceIte]
        refine List.countP_congr fun v _ ↦ ?_
        simp [h, Bool.and_assoc]
      · simp only [h]; apply List.countP_eq_zero.mpr; intro v _
        simp [Bool.eq_false_iff.mpr h]
  exact haux allFin4x3

private def r4n4CrossSig (k : Fin 30) : List ℕ :=
  let cdeg := crossDeg3 k
  let dc (d : ℕ) := allFin4x3.countP fun u ↦ cdeg u == d
  let hd3 := allFin4x3.countP fun u ↦
    decide (1 ≤ cdeg u) && (allFin4x3.countP fun v ↦ decide (1 ≤ cdeg v) && adj4 k u v) == 3
  [dc 1, dc 2, dc 3, pairCount4x3 k 1 1, pairCount4x3 k 1 2, pairCount4x3 k 2 2, hd3]

private def r4n4CrossSigFastAux (k : Fin 30) (cdegList : List ((Fin 4 × Fin 3) × ℕ)) : List ℕ :=
  let dc (d : ℕ) := cdegList.countP fun p ↦ p.2 == d
  let pc (a b : ℕ) := (cdegList.map fun p ↦
    if p.2 == a then cdegList.countP fun q ↦ adj4 k p.1 q.1 && q.2 == b else 0).sum
  let hd3 := cdegList.countP fun p ↦
    decide (1 ≤ p.2) && (cdegList.countP fun q ↦ decide (1 ≤ q.2) && adj4 k p.1 q.1) == 3
  [dc 1, dc 2, dc 3, pc 1 1, pc 1 2, pc 2 2, hd3]

private def r4n4CrossSigFast (k : Fin 30) : List ℕ :=
  r4n4CrossSigFastAux k (allFin4x3.map fun u ↦ (u, crossDeg3 k u))

private lemma r4n4CrossSigFast_eq (k : Fin 30) : r4n4CrossSigFast k = r4n4CrossSig k := by
  simp only [r4n4CrossSigFast, r4n4CrossSigFastAux, r4n4CrossSig, pairCount4x3,
    List.countP_map, List.map_map, Function.comp_def]

private lemma r4n4CrossSig_nodup : ((List.finRange 30).map r4n4CrossSig).Nodup := by
  have h : ((List.finRange 30).map r4n4CrossSigFast).Nodup := by decide
  rwa [List.map_congr_left (fun k _ ↦ r4n4CrossSigFast_eq k)] at h

private noncomputable def graphDegSig {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : List ℕ :=
  let dc (d : ℕ) := #{v : V | G.degree v = d}
  let pc (a b : ℕ) := #{p : V × V | G.Adj p.1 p.2 ∧ G.degree p.1 = a ∧ G.degree p.2 = b}
  let hd3 := #{u : V | m + 1 ≤ G.degree u ∧ #{v : V | m + 1 ≤ G.degree v ∧ G.Adj u v} = 3}
  [dc (m + 1), dc (m + 2), dc (m + 3), pc (m + 1) (m + 1), pc (m + 1) (m + 2),
    pc (m + 2) (m + 2), hd3]

private lemma card_filter_iso {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    {P : V → Prop} {Q : W → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ v, P v ↔ Q (e v)) : #{v : V | P v} = #{w : W | Q w} :=
  Finset.card_bij (fun v _ ↦ e v)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ v).mp (Finset.mem_filter.mp hv).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hPQ (e.symm w)).mpr (by simpa using (Finset.mem_filter.mp hw).2)⟩, e.apply_symm_apply w⟩)

private lemma graphDegSig_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (m : ℕ) :
    graphDegSig G₁ m = graphDegSig G₂ m := by
  have hdeg : ∀ d : ℕ, #{v : V | G₁.degree v = d} = #{w : W | G₂.degree w = d} := fun d ↦
    card_filter_iso e.toEquiv fun v ↦ by
      change G₁.degree v = d ↔ G₂.degree (e v) = d; rw [e.degree_eq v]
  have hpc : ∀ a b : ℕ, #{p : V × V | G₁.Adj p.1 p.2 ∧ G₁.degree p.1 = a ∧ G₁.degree p.2 = b} =
      #{p : W × W | G₂.Adj p.1 p.2 ∧ G₂.degree p.1 = a ∧ G₂.degree p.2 = b} := fun a b ↦
    card_filter_iso (Equiv.prodCongr e.toEquiv e.toEquiv) fun p ↦ by
      change G₁.Adj p.1 p.2 ∧ G₁.degree p.1 = a ∧ G₁.degree p.2 = b ↔
        G₂.Adj (e p.1) (e p.2) ∧ G₂.degree (e p.1) = a ∧ G₂.degree (e p.2) = b
      rw [e.map_adj_iff, e.degree_eq p.1, e.degree_eq p.2]
  have hhd3 : #{u : V | m + 1 ≤ G₁.degree u ∧ #{v : V | m + 1 ≤ G₁.degree v ∧ G₁.Adj u v} = 3} =
      #{u : W | m + 1 ≤ G₂.degree u ∧ #{v : W | m + 1 ≤ G₂.degree v ∧ G₂.Adj u v} = 3} :=
    card_filter_iso e.toEquiv fun u ↦ by
      have hi := card_filter_iso e.toEquiv (P := fun v ↦ m + 1 ≤ G₁.degree v ∧ G₁.Adj u v)
        (Q := fun v ↦ m + 1 ≤ G₂.degree v ∧ G₂.Adj (e u) v) fun v ↦ by
          change m + 1 ≤ G₁.degree v ∧ G₁.Adj u v ↔ m + 1 ≤ G₂.degree (e v) ∧ G₂.Adj (e u) (e v)
          rw [e.degree_eq v, e.map_adj_iff]
      change m + 1 ≤ G₁.degree u ∧ #{v | m + 1 ≤ G₁.degree v ∧ G₁.Adj u v} = 3 ↔
        m + 1 ≤ G₂.degree (e u) ∧ #{v | m + 1 ≤ G₂.degree v ∧ G₂.Adj (e u) v} = 3
      rw [e.degree_eq u, hi]
  simp only [graphDegSig, hdeg, hpc, hhd3]

private lemma R4n4_degree_eq {n : ℕ} (hn : 5 ≤ n) (k : Fin 30) (u : Fin 4 × Fin (n - 1)) :
    (R4n4 n k).degree u = (n - 2) +
      if hu : u.2.val < 3 then crossDeg3 k (u.1, ⟨u.2.val, hu⟩) else 0 := by
  let S := (R4n4 n k).neighborFinset u |>.filter fun v ↦ v.1 = u.1
  let C := (R4n4 n k).neighborFinset u |>.filter fun v ↦ v.1 ≠ u.1
  have hpart : (R4n4 n k).neighborFinset u = S ∪ C := by
    ext v; simp only [S, C, Finset.mem_union, Finset.mem_filter]
    by_cases hv : v.1 = u.1 <;> simp [hv]
  have hdisj : Disjoint S C := Finset.disjoint_left.mpr fun v h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hS : #S = n - 2 := by
    have hbij : #S = #((Finset.univ : Finset (Fin (n - 1))).erase u.2) :=
      Finset.card_bij (fun v _ ↦ v.2)
        (fun v hv ↦ by
          obtain ⟨hnbr, h1⟩ := Finset.mem_filter.mp hv
          have hadj := (SimpleGraph.mem_neighborFinset (G := R4n4 n k) u v).mp hnbr
          exact Finset.mem_erase.mpr ⟨fun h2 ↦ (R4n4 n k).ne_of_adj hadj (Prod.ext h1.symm h2.symm),
            Finset.mem_univ _⟩)
        (fun v₁ h₁ v₂ h₂ h2 ↦ Prod.ext
          ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h2)
        (fun s hs ↦ ⟨(u.1, s), Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_neighborFinset (G := R4n4 n k) u (u.1, s)).mpr
            (R4n4_adj.mpr (Or.inl ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩)), rfl⟩, rfl⟩)
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcross_lt : ∀ v ∈ C, u.2.val < 3 ∧ v.2.val < 3 := fun v hv ↦ by
    obtain ⟨hnbr, hne⟩ := Finset.mem_filter.mp hv
    rcases R4n4_adj.mp ((SimpleGraph.mem_neighborFinset (G := R4n4 n k) u v).mp hnbr) with
      ⟨h1, _⟩ | ⟨_, hmem | hmem⟩
    · exact absurd h1.symm hne
    · exact crossEndpointsLtThree_R4n4 k _ hmem
    · exact (crossEndpointsLtThree_R4n4 k _ hmem).symm
  have hC : #C = if hu : u.2.val < 3 then crossDeg3 k (u.1, ⟨u.2.val, hu⟩) else 0 := by
    split_ifs with hu
    · have hc : (Finset.univ.filter fun v : Fin 4 × Fin (n - 1) ↦ v ∈ C) = C := by ext; simp
      rw [← hc]
      refine card_filter_eq_countP allFin4x3_nodup mem_allFin4x3
        (fun v : Fin 4 × Fin (n - 1) ↦ v ∈ C)
        (fun v : Fin 4 × Fin 3 ↦ u.1 != v.1 && adj4 k (u.1, ⟨u.2.val, hu⟩) v)
        (fun x ↦ (x.1, ⟨x.2.val, by omega⟩))
        (fun v hv ↦ (v.1, ⟨v.2.val, (hcross_lt v hv).2⟩))
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun v' ↦ ?_
      simp only [C, Finset.mem_filter, SimpleGraph.mem_neighborFinset, R4n4_adj,
        Bool.and_eq_true, bne_iff_ne, adj4, ← R4n4_adj_iff_fourBlockAdjBool (n := 4)]
      constructor
      · rintro ⟨⟨h1, _⟩ | ⟨_, hmem⟩, hne'⟩
        · exact absurd h1.symm hne'
        · exact ⟨hne'.symm, Or.inr ⟨hne'.symm, hmem⟩⟩
      · rintro ⟨hne, ⟨h1, _⟩ | ⟨_, hmem⟩⟩
        · exact absurd h1 hne
        · exact ⟨Or.inr ⟨hne, hmem⟩, hne.symm⟩
    · rw [Finset.eq_empty_of_forall_notMem fun v hv ↦ hu (hcross_lt v hv).1, Finset.card_empty]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj, hS,
    hC]

private lemma graphDegSig_R4n4 {n : ℕ} (hn : 5 ≤ n) (k : Fin 30) :
    graphDegSig (R4n4 n k) (n - 2) = r4n4CrossSig k := by
  let emb : Fin 4 × Fin 3 → Fin 4 × Fin (n - 1) := fun x ↦ (x.1, ⟨x.2.val, by omega⟩)
  have hemb_deg : ∀ x, (R4n4 n k).degree (emb x) = (n - 2) + crossDeg3 k x := fun x ↦ by
    rw [R4n4_degree_eq hn k (emb x)]; simp [emb]
  have hemb_adj : ∀ x y, (R4n4 n k).Adj (emb x) (emb y) ↔ adj4 k x y = true := fun x y ↦ by
    simp only [adj4, ← R4n4_adj_iff_fourBlockAdjBool (n := 4), R4n4_adj, emb, ne_eq, Fin.ext_iff]
  have hlt3 : ∀ u, n - 2 + 1 ≤ (R4n4 n k).degree u → u.2.val < 3 := fun u hu ↦ by
    by_contra hge; have hd := R4n4_degree_eq hn k u; simp only [hge, ↓reduceDIte, add_zero] at hd
    omega
  have hdc : ∀ d : ℕ, 1 ≤ d →
      #{v : Fin 4 × Fin (n - 1) | (R4n4 n k).degree v = n - 2 + d} =
        allFin4x3.countP (fun u ↦ crossDeg3 k u == d) := fun d hd ↦
    card_filter_eq_countP allFin4x3_nodup mem_allFin4x3 _ _ emb
      (fun u hu ↦ (u.1, ⟨u.2.val, hlt3 u (by omega)⟩)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun x ↦ by rw [hemb_deg]; simp only [beq_iff_eq]; constructor <;> omega
  have hpc : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      #{p : (Fin 4 × Fin (n - 1)) × (Fin 4 × Fin (n - 1)) |
        (R4n4 n k).Adj p.1 p.2 ∧ (R4n4 n k).degree p.1 = n - 2 + a ∧
        (R4n4 n k).degree p.2 = n - 2 + b} = pairCount4x3 k a b := fun a b _ _ ↦ by
    rw [← countP_product_eq_pairCount4x3]
    exact card_filter_eq_countP (allFin4x3_nodup.product allFin4x3_nodup)
      (fun p ↦ List.mem_product.mpr ⟨mem_allFin4x3 _, mem_allFin4x3 _⟩) _ _
      (fun p ↦ (emb p.1, emb p.2))
      (fun p hp ↦ ((p.1.1, ⟨p.1.2.val, hlt3 p.1 (by omega)⟩),
        (p.2.1, ⟨p.2.2.val, hlt3 p.2 (by omega)⟩)))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p ↦ by
        change (R4n4 n k).Adj (emb p.1) (emb p.2) ∧ (R4n4 n k).degree (emb p.1) = n - 2 + a ∧
          (R4n4 n k).degree (emb p.2) = n - 2 + b ↔ _
        rw [hemb_adj, hemb_deg, hemb_deg]; simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by omega⟩, by omega⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega, by omega⟩⟩
  have hhd3 : #{u : Fin 4 × Fin (n - 1) | n - 2 + 1 ≤ (R4n4 n k).degree u ∧
      #{v : Fin 4 × Fin (n - 1) | n - 2 + 1 ≤ (R4n4 n k).degree v ∧
        (R4n4 n k).Adj u v} = 3} =
      allFin4x3.countP (fun u ↦ decide (1 ≤ crossDeg3 k u) &&
        (allFin4x3.countP fun v ↦ decide (1 ≤ crossDeg3 k v) && adj4 k u v) == 3) := by
    have hinner : ∀ u' : Fin 4 × Fin 3,
        #{v : Fin 4 × Fin (n - 1) | n - 2 + 1 ≤ (R4n4 n k).degree v ∧
          (R4n4 n k).Adj (emb u') v} =
        allFin4x3.countP fun v' ↦ decide (1 ≤ crossDeg3 k v') && adj4 k u' v' := fun u' ↦
      card_filter_eq_countP allFin4x3_nodup mem_allFin4x3 _ _ emb
        (fun v hv ↦ (v.1, ⟨v.2.val, hlt3 v hv.1⟩)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun v' ↦ by
          rw [hemb_deg, hemb_adj]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    refine card_filter_eq_countP allFin4x3_nodup mem_allFin4x3 _ _ emb
      (fun u hu ↦ (u.1, ⟨u.2.val, hlt3 u hu.1⟩)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun u' ↦ by
        rw [hemb_deg, hinner]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
  simp only [graphDegSig, r4n4CrossSig, hdc 1 le_rfl, hdc 2 (by omega), hdc 3 (by omega),
    hpc 1 1 le_rfl le_rfl, hpc 1 2 le_rfl (by omega), hpc 2 2 (by omega) (by omega), hhd3]

/-- All 30 parametric graphs `R4n4 n k` (`n ≥ 5`, `k : Fin 30`) are pairwise non-isomorphic. -/
theorem R4n4_not_iso_of_ne {n : ℕ} (hn : 5 ≤ n) {k₁ k₂ : Fin 30} (hne : k₁ ≠ k₂) :
    ¬ Nonempty (R4n4 n k₁ ≃g R4n4 n k₂) := by
  rintro ⟨e⟩
  have hsig : r4n4CrossSig k₁ = r4n4CrossSig k₂ := by
    rw [← graphDegSig_R4n4 hn k₁, ← graphDegSig_R4n4 hn k₂]; exact graphDegSig_eq_of_iso e (n - 2)
  have hget : ((List.finRange 30).map r4n4CrossSig)[k₁.val]'(by simp) =
      ((List.finRange 30).map r4n4CrossSig)[k₂.val]'(by simp) := by
    simpa [List.getElem_map, List.getElem_finRange] using hsig
  exact hne (Fin.ext (r4n4CrossSig_nodup.getElem_inj_iff.mp hget))

/-! ### 3. Figure 16 TikZ Errata Isomorphisms -/

private def cycle012Perm (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin (n - 1)) :=
  (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩).trans (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩)

private lemma cycle012Perm_spec {n : ℕ} (hn : 4 ≤ n) (s : Fin (n - 1)) :
    (s.val < 3 → (cycle012Perm n hn s).val = if s.val = 0 then 2 else if s.val = 1 then 0 else 1)
    ∧ (3 ≤ s.val → 3 ≤ (cycle012Perm n hn s).val) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h <;>
      simp [cycle012Perm, Equiv.swap_apply_def, Fin.ext_iff, h]
  · have h0 : s ≠ ⟨0, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h1 : s ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h2 : s ≠ ⟨2, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    simp [cycle012Perm, Equiv.swap_apply_def, h0, h1, h2, hs]

private lemma swap01Perm_spec {n : ℕ} (hn : 4 ≤ n) (s : Fin (n - 1)) :
    (s.val < 3 → (Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ s).val =
      if s.val = 0 then 1 else if s.val = 1 then 0 else 2) ∧
    (3 ≤ s.val → 3 ≤ (Equiv.swap (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ s).val) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h <;>
      simp [Equiv.swap_apply_def, Fin.ext_iff, h]
  · have h0 : s ≠ ⟨0, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have h1 : s ≠ ⟨1, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    simp [Equiv.swap_apply_def, h0, h1, hs]

private def blockPermEquiv {m : ℕ} (σ : Fin 4 → Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin 4 × Fin m) where
  toFun u := (u.1, σ u.1 u.2)
  invFun u := (u.1, (σ u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

private lemma mkFourBlockGraph_iso_of_blockPerm {n : ℕ} (hn : 4 ≤ n)
    {cross₁ cross₂ : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hs1 : CrossEndpointsLtThree cross₁) (hs2 : CrossEndpointsLtThree cross₂)
    (σ : Fin 4 → Equiv.Perm (Fin (n - 1))) (f3 : Fin 4 → Fin 3 → ℕ)
    (hf3 : ∀ b : Fin 4, ∀ s : Fin (n - 1), (hs : s.val < 3) → (σ b s).val = f3 b ⟨s.val, hs⟩)
    (hge : ∀ b : Fin 4, ∀ s : Fin (n - 1), 3 ≤ s.val → 3 ≤ (σ b s).val)
    (hchk : ((List.finRange 4).all fun b₁ ↦ (List.finRange 3).all fun s₁ ↦
      (List.finRange 4).all fun b₂ ↦ (List.finRange 3).all fun s₂ ↦
        b₁ == b₂ ||
        (decide (((b₁.val, s₁.val), (b₂.val, s₂.val)) ∈ cross₁ ∨
          ((b₂.val, s₂.val), (b₁.val, s₁.val)) ∈ cross₁) ==
         decide (((b₁.val, f3 b₁ s₁), (b₂.val, f3 b₂ s₂)) ∈ cross₂ ∨
          ((b₂.val, f3 b₂ s₂), (b₁.val, f3 b₁ s₁)) ∈ cross₂))) = true) :
    Nonempty (mkFourBlockGraph (n - 1) cross₁ ≃g mkFourBlockGraph (n - 1) cross₂) := by
  refine ⟨⟨blockPermEquiv σ, ?_⟩⟩
  intro u v; simp only [mkFourBlockGraph_adj, blockPermEquiv, Equiv.coe_fn_mk]
  by_cases hb : u.1 = v.1
  · simp only [hb, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact (σ v.1).injective.ne_iff
  · simp only [hb, false_and, false_or]
    by_cases huv : u.2.val < 3 ∧ v.2.val < 3
    · have hall := (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hchk u.1 (List.mem_finRange _)) ⟨u.2.val, huv.1⟩
        (List.mem_finRange _)) v.1 (List.mem_finRange _)) ⟨v.2.val, huv.2⟩
        (List.mem_finRange _))
      simp only [Bool.or_eq_true, beq_iff_eq, hb, false_or, decide_eq_decide] at hall
      rw [hf3 u.1 u.2 huv.1, hf3 v.1 v.2 huv.2]; exact and_congr_right fun _ ↦ hall.symm
    · constructor
      · rintro ⟨_, h | h⟩ <;> [have ⟨h1, h2⟩ := hs2 _ h; have ⟨h1, h2⟩ := hs2 _ h] <;>
          dsimp at h1 h2 <;> rcases not_and_or.mp huv with hu | hv
        · have := hge u.1 u.2 (by omega); omega
        · have := hge v.1 v.2 (by omega); omega
        · have := hge u.1 u.2 (by omega); omega
        · have := hge v.1 v.2 (by omega); omega
      · rintro ⟨_, h | h⟩ <;> [have ⟨h1, h2⟩ := hs1 _ h; have ⟨h1, h2⟩ := hs1 _ h] <;>
          dsimp at h1 h2 <;> omega

/-- The Figure 16 TikZ panel labeled $R_{4n-4,25}$ (`graph88.tex`) is isomorphic to `R4n4 n 24`
for all `n ≥ 4`. -/
theorem R4n4Fig16_25_iso_R4n4_24 {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (R4n4Fig16_25 n ≃g R4n4 n 24) := by
  rw [R4n4Fig16_25_def, R4n4_def]
  refine mkFourBlockGraph_iso_of_blockPerm hn
    (crossEndpointsLtThree_of_bool (crossEdgesFig16_25_def ▸ by decide))
    (crossEndpointsLtThree_R4n4 24)
    (fun b ↦ if b = 1 then cycle012Perm n hn else Equiv.refl _)
    (fun b s ↦ if b = 1 then (if s.val = 0 then 2 else if s.val = 1 then 0 else 1) else s.val)
    (fun b s hs ↦ by fin_cases b <;> [rfl; simpa using (cycle012Perm_spec hn s).1 hs; rfl; rfl])
    (fun b s hs ↦ by fin_cases b <;> [exact hs; simpa using (cycle012Perm_spec hn s).2 hs;
      exact hs; exact hs])
    (by decide)

/-- The Figure 16 TikZ panel labeled $R_{4n-4,29}$ (`graph89.tex`) is isomorphic to `R4n4 n 24`
for all `n ≥ 4`. -/
theorem R4n4Fig16_29_iso_R4n4_24 {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (R4n4Fig16_29 n ≃g R4n4 n 24) := by
  rw [R4n4Fig16_29_def, R4n4_def]
  refine mkFourBlockGraph_iso_of_blockPerm hn
    (crossEndpointsLtThree_of_bool (crossEdgesFig16_29_def ▸ by decide))
    (crossEndpointsLtThree_R4n4 24)
    (fun b ↦ if b = 1 then cycle012Perm n hn
      else if b = 3 then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else Equiv.refl _)
    (fun b s ↦ if b = 1 then (if s.val = 0 then 2 else if s.val = 1 then 0 else 1)
      else if b = 3 then (if s.val = 0 then 1 else if s.val = 1 then 0 else 2) else s.val)
    (fun b s hs ↦ by fin_cases b <;> [rfl; simpa using (cycle012Perm_spec hn s).1 hs;
      rfl; simpa using (swap01Perm_spec hn s).1 hs])
    (fun b s hs ↦ by fin_cases b <;> [exact hs; simpa using (cycle012Perm_spec hn s).2 hs;
      exact hs; simpa using (swap01Perm_spec hn s).2 hs])
    (by decide)

/-- The Figure 16 TikZ panels labeled $R_{4n-4,25}$ and $R_{4n-4,29}$ are isomorphic to one
another for all `n ≥ 4`. -/
theorem R4n4Fig16_25_iso_R4n4Fig16_29 {n : ℕ} (hn : 4 ≤ n) :
    Nonempty (R4n4Fig16_25 n ≃g R4n4Fig16_29 n) := by
  obtain ⟨e1⟩ := R4n4Fig16_25_iso_R4n4_24 hn
  obtain ⟨e2⟩ := R4n4Fig16_29_iso_R4n4_24 hn
  exact ⟨e1.trans e2.symm⟩

end

end Papers.arxiv_1901_04802
