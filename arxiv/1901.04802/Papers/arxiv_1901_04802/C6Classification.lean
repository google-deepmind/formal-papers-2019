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
public import Papers.arxiv_1901_04802.C5Ramsey
public import Papers.arxiv_1901_04802.Defs
public import Papers.arxiv_1901_04802.Lemma5

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Classification of $(C_6, K_4)$-Avoiding Graphs on 15 Vertices and $r(C_n, K_4) = 3n - 2$

This module formalizes the $(C_n, K_4)$ Ramsey evaluations and $3K_{n-1}$ structure results used
throughout Sections 3–5 of Jayawardene (`arXiv:1901.04802`):

- `R15_cycleGraph_six_free`, `R15_indepSetFree_four`: $(C_6, I_4)$-freeness of the five critical
  graphs `R15 k` (`k : Fin 5`) on 15 vertices.
- `not_cycle_pred_indep3_of_cycleGraph_free_indepSetFree_four`: in any $(C_n, I_4)$-free graph
  (`n ≥ 6`), the complement of a $C_{n-1}$ is $I_3$-free.
- `containsDisjointCliques_3_of_cycleGraph_free_indepSetFree_four`: every $(C_n, I_4)$-free graph
  on $3(n - 1)$ vertices (`n ≥ 5`) contains $3K_{n-1}$.
- `edgeRamseyNumber₂_cycleGraph_top_four`: exact Ramsey number $r(C_n, K_4) = 3n - 2$ (`n ≥ 4`).
- `lemma4`: every $(C_6, I_4)$-free graph on 15 vertices is isomorphic to `R15 k` (`k : Fin 5`,
  ).
-/

namespace Papers.arxiv_1901_04802

open SimpleGraph
open scoped Finset Papers.arxiv_1901_04802

public section

/-! ### 1. Cycle-Copy Helpers and Properties of `R15` -/

private def mkCycleCopy_of_inj {V : Type*} {G : SimpleGraph V} {m : ℕ}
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

private lemma not_c6 {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 6).Free G)
    {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01n : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12n : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23n : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34n : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45n : v₄ ≠ v₅)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) : False := by
  let v : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  have hinj : Function.Injective v := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> (try rfl) <;> dsimp [v] at hij <;>
      exact False.elim (by first
        | exact h01n hij | exact h01n hij.symm | exact h02 hij | exact h02 hij.symm
        | exact h03 hij | exact h03 hij.symm | exact h04 hij | exact h04 hij.symm
        | exact h05 hij | exact h05 hij.symm | exact h12n hij | exact h12n hij.symm
        | exact h13 hij | exact h13 hij.symm | exact h14 hij | exact h14 hij.symm
        | exact h15 hij | exact h15 hij.symm | exact h23n hij | exact h23n hij.symm
        | exact h24 hij | exact h24 hij.symm | exact h25 hij | exact h25 hij.symm
        | exact h34n hij | exact h34n hij.symm | exact h35 hij | exact h35 hij.symm
        | exact h45n hij | exact h45n hij.symm)
  exact hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by
    fin_cases i <;> dsimp [v] <;> assumption⟩

private lemma not_c7_of_fn {V : Type*} {G : SimpleGraph V} (hcyc : (cycleGraph 7).Free G)
    (v : Fin 7 → V) (hinj : Function.Injective v)
    (h01 : G.Adj (v 0) (v 1)) (h12 : G.Adj (v 1) (v 2)) (h23 : G.Adj (v 2) (v 3))
    (h34 : G.Adj (v 3) (v 4)) (h45 : G.Adj (v 4) (v 5)) (h56 : G.Adj (v 5) (v 6))
    (h60 : G.Adj (v 6) (v 0)) : False :=
  hcyc ⟨mkCycleCopy_of_inj v hinj fun i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin6_transition (g : Fin 6 → Bool) (h1 : ∃ i, g i = true)
    (h0 : ∃ j, g j = false) :
    (∃ p, g p = true ∧ g (p + 1) = false) ∧ (∃ q, g q = false ∧ g (q + 1) = true) := by
  constructor
  · by_contra! hno
    rcases h1 with ⟨i, hi⟩
    rcases h0 with ⟨j, hj⟩
    have hall : ∀ d : ℕ, g (i + ⟨d % 6, Nat.mod_lt _ (by omega)⟩) = true := fun d ↦ by
      induction d with
      | zero => simpa using hi
      | succ d ih =>
        have hstep : (i + ⟨(d + 1) % 6, Nat.mod_lt _ (by omega)⟩) =
            (i + ⟨d % 6, Nat.mod_lt _ (by omega)⟩) + 1 := Fin.ext (by
          simp only [Fin.val_add, Fin.val_one' 6, Nat.mod_add_mod, add_assoc])
        rw [hstep]
        exact Bool.eq_true_of_not_eq_false (fun hf ↦ hno _ ih hf)
    have hjeq : i + ⟨(j - i).val % 6, Nat.mod_lt _ (by omega)⟩ = j := by
      have hsub : (⟨(j - i).val % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = j - i :=
        Fin.ext (Nat.mod_eq_of_lt (j - i).isLt)
      rw [hsub, add_sub_cancel]
    exact Bool.false_ne_true (hj.symm.trans (hjeq ▸ hall (j - i).val))
  · by_contra! hno
    rcases h0 with ⟨i, hi⟩
    rcases h1 with ⟨j, hj⟩
    have hall : ∀ d : ℕ, g (i + ⟨d % 6, Nat.mod_lt _ (by omega)⟩) = false := fun d ↦ by
      induction d with
      | zero => simpa using hi
      | succ d ih =>
        have hstep : (i + ⟨(d + 1) % 6, Nat.mod_lt _ (by omega)⟩) =
            (i + ⟨d % 6, Nat.mod_lt _ (by omega)⟩) + 1 := Fin.ext (by
          simp only [Fin.val_add, Fin.val_one' 6, Nat.mod_add_mod, add_assoc])
        rw [hstep]
        exact Bool.eq_false_of_not_eq_true (fun ht ↦ hno _ ih ht)
    have hjeq : i + ⟨(j - i).val % 6, Nat.mod_lt _ (by omega)⟩ = j := by
      have hsub : (⟨(j - i).val % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = j - i :=
        Fin.ext (Nat.mod_eq_of_lt (j - i).isLt)
      rw [hsub, add_sub_cancel]
    exact Bool.false_ne_true ((hjeq ▸ hall (j - i).val).symm.trans hj)

private lemma not_fin6_inj_fin5 (h : Fin 6 → Fin 5) (hi : Function.Injective h) : False := by
  have := Fintype.card_le_of_injective h hi; simp at this

private lemma r15_one_cyc_free : (cycleGraph 6).Free (R15 1) := by
  rintro ⟨f⟩
  have hadj : ∀ i : Fin 6, (R15 1).Adj (f i) (f (i + 1)) := fun i ↦
    f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
  have hcross : ∀ u v : Fin 15, (R15 1).Adj u v → u.val / 5 ≠ v.val / 5 →
      (u.val = 0 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 0) ∨
        (u.val = 6 ∧ v.val = 10) ∨ (u.val = 10 ∧ v.val = 6) := by decide
  have hlt5 : (∀ i, (f i).val < 5) ∨ (∀ i, 5 ≤ (f i).val) := by
    by_contra! hboth
    rcases hboth with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    obtain ⟨⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩ :=
      exists_fin6_transition (fun r ↦ decide ((f r).val < 5))
        ⟨i, decide_eq_true hi⟩ ⟨j, decide_eq_false (not_lt_of_ge hj)⟩
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hp1 hp2 hq1 hq2
    have hfp := hcross _ _ (hadj p) (by omega)
    have hfq := hcross _ _ (hadj q) (by omega)
    have hpv : (f p).val = 0 ∧ (f (p + 1)).val = 5 := by omega
    have hqv : (f q).val = 5 ∧ (f (q + 1)).val = 0 := by omega
    have hpq1 : p + 1 = q := f.injective (Fin.ext (hpv.2.trans hqv.1.symm))
    have hqp1 : q + 1 = p := f.injective (Fin.ext (hqv.2.trans hpv.1.symm))
    have h2 : p + (1 + 1) = p := by rw [← add_assoc, hpq1, hqp1]
    have h0 : (2 : Fin 6) = 0 := add_left_cancel (a := p) (by rw [add_zero]; exact h2)
    exact absurd h0 (by decide)
  have hge10 : (∀ i, 10 ≤ (f i).val) ∨ (∀ i, (f i).val < 10) := by
    by_contra! hboth
    rcases hboth with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    obtain ⟨⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩ :=
      exists_fin6_transition (fun r ↦ decide (10 ≤ (f r).val))
        ⟨i, decide_eq_true hi⟩ ⟨j, decide_eq_false (not_le_of_gt hj)⟩
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le] at hp1 hp2 hq1 hq2
    have hfp := hcross _ _ (hadj p) (by omega)
    have hfq := hcross _ _ (hadj q) (by omega)
    have hpv : (f p).val = 10 ∧ (f (p + 1)).val = 6 := by omega
    have hqv : (f q).val = 6 ∧ (f (q + 1)).val = 10 := by omega
    have hpq1 : p + 1 = q := f.injective (Fin.ext (hpv.2.trans hqv.1.symm))
    have hqp1 : q + 1 = p := f.injective (Fin.ext (hqv.2.trans hpv.1.symm))
    have h2 : p + (1 + 1) = p := by rw [← add_assoc, hpq1, hqp1]
    have h0 : (2 : Fin 6) = 0 := add_left_cancel (a := p) (by rw [add_zero]; exact h2)
    exact absurd h0 (by decide)
  rcases hlt5 with h0 | h0
  · exact not_fin6_inj_fin5 (fun i ↦ ⟨(f i).val, h0 i⟩) fun i j hij ↦ by
      have hval : (f i).val = (f j).val := congrArg (Fin.val : Fin 5 → ℕ) hij
      exact f.injective (Fin.ext hval)
  · rcases hge10 with h10 | h10
    · exact not_fin6_inj_fin5 (fun i ↦ ⟨(f i).val - 10, by have := (f i).isLt; omega⟩)
        fun i j hij ↦ by
          have h1 := h10 i; have h2 := h10 j
          have h3 : (f i).val - 10 = (f j).val - 10 := congrArg (Fin.val : Fin 5 → ℕ) hij
          have hval : (f i).val = (f j).val := by omega
          exact f.injective (Fin.ext hval)
    · exact not_fin6_inj_fin5 (fun i ↦ ⟨(f i).val - 5, by have := h10 i; omega⟩)
        fun i j hij ↦ by
          have h1 := h0 i; have h2 := h0 j; have h1a := h10 i; have h2a := h10 j
          have h3 : (f i).val - 5 = (f j).val - 5 := congrArg (Fin.val : Fin 5 → ℕ) hij
          have hval : (f i).val = (f j).val := by omega
          exact f.injective (Fin.ext hval)

private lemma r15_ne_one_cyc_free {k : Fin 5} (hk : k ≠ 1) : (cycleGraph 6).Free (R15 k) := by
  rintro ⟨f⟩
  have hadj : ∀ i : Fin 6, (R15 k).Adj (f i) (f (i + 1)) := fun i ↦
    f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
  have hportal : ∀ k : Fin 5, k ≠ 1 → ∀ u v : Fin 15, (R15 k).Adj u v →
      u.val / 5 ≠ v.val / 5 → u.val % 5 = 0 ∧ v.val % 5 = 0 := by decide
  have hnot_same : ∀ i : Fin 6, ∃ j : Fin 6, (f j).val / 5 ≠ (f i).val / 5 := by
    intro i; by_contra! hsame
    exact not_fin6_inj_fin5 (fun p ↦ ⟨(f p).val % 5, Nat.mod_lt _ (by omega)⟩)
      fun p q hpq ↦ by
        have h1 := hsame p; have h2 := hsame q
        have h3 : (f p).val % 5 = (f q).val % 5 := congrArg (Fin.val : Fin 5 → ℕ) hpq
        have hval : (f p).val = (f q).val := by omega
        exact f.injective (Fin.ext hval)
  have hall_mod : ∀ i : Fin 6, (f i).val % 5 = 0 := by
    intro i
    obtain ⟨j, hj⟩ := hnot_same i
    let r : ℕ := (f i).val / 5
    let g : Fin 6 → Bool := fun p ↦ decide ((f p).val / 5 = r)
    let m : ℕ := (j - i).val
    have hm_pos : 1 ≤ m := by
      by_contra! hm0
      exact hj (congrArg (fun x ↦ (f x).val / 5) (sub_eq_zero.mp (Fin.ext (by omega))))
    have hm_lt : m < 6 := (j - i).isLt
    have hgm : g (i + ⟨m, hm_lt⟩) = false := by
      have : i + ⟨m, hm_lt⟩ = j := by simp [m]
      rw [this]; exact decide_eq_false hj
    classical
    let exF : ∃ d : ℕ, g (i + ⟨d % 6, Nat.mod_lt _ (by omega)⟩) = false :=
      ⟨m, by simpa [Nat.mod_eq_of_lt hm_lt] using hgm⟩
    let d₀ := Nat.find exF
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra! hd0
      have h0 := Nat.find_spec exF
      have hd0_eq : Nat.find exF = 0 := by omega
      rw [hd0_eq] at h0; simp [g, r] at h0
    have hd₀_le : d₀ ≤ m := Nat.find_min' exF (by simpa [Nat.mod_eq_of_lt hm_lt] using hgm)
    let d := d₀ - 1
    have hd_true : g (i + ⟨d, by omega⟩) = true := by
      have hm1 := Nat.find_min exF (show d < d₀ by omega)
      simp only [Nat.mod_eq_of_lt (by omega : d < 6), Bool.not_eq_false] at hm1; exact hm1
    have hd1_false : g (i + ⟨d, by omega⟩ + 1) = false := by
      have hspec := Nat.find_spec exF
      have heq : (i + ⟨d, by omega⟩) + 1 = i + ⟨d₀ % 6, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
        simp only [Fin.val_add, Fin.val_one' 6, Nat.mod_add_mod]; congr 1; omega)
      rwa [heq]
    have hsum : j + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩ = i := by
      have hj_eq : j = i + ⟨m, hm_lt⟩ := by simp [m]
      have h0 : (⟨m, hm_lt⟩ + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = 0 :=
        Fin.ext (by simp only [Fin.val_add, Fin.val_zero]; omega)
      calc j + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩
          = (i + ⟨m, hm_lt⟩) + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩ :=
            congrArg (· + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩) hj_eq
        _ = i + (⟨m, hm_lt⟩ + ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩) := add_assoc _ _ _
        _ = i := by rw [h0, add_zero]
    have hsub_j : i - ⟨(6 - m) % 6, Nat.mod_lt _ (by omega)⟩ = j :=
      (eq_sub_of_add_eq hsum).symm
    let exB : ∃ e : ℕ, g (i - ⟨e % 6, Nat.mod_lt _ (by omega)⟩) = false :=
      ⟨6 - m, by simpa [hsub_j] using show g j = false from decide_eq_false hj⟩
    let e₀ := Nat.find exB
    have he₀_pos : 1 ≤ e₀ := by
      by_contra! he0
      have h0 := Nat.find_spec exB
      have he0_eq : Nat.find exB = 0 := by omega
      rw [he0_eq] at h0; simp [g, r] at h0
    have he₀_le : e₀ ≤ 6 - m :=
      Nat.find_min' exB (by simpa [hsub_j] using show g j = false from decide_eq_false hj)
    let e := e₀ - 1
    have he_true : g (i - ⟨e, by omega⟩) = true := by
      have hm1 := Nat.find_min exB (show e < e₀ by omega)
      simp only [Nat.mod_eq_of_lt (by omega : e < 6), Bool.not_eq_false] at hm1; exact hm1
    have he1_false : g (i - ⟨e, by omega⟩ - 1) = false := by
      have hspec := Nat.find_spec exB
      have heq : i - ⟨e, by omega⟩ - 1 = i - ⟨e₀ % 6, Nat.mod_lt _ (by omega)⟩ := by
        rw [sub_sub]; congr 1; exact Fin.ext (by
          simp only [Fin.val_add, Fin.val_one' 6, Nat.mod_eq_of_lt (by omega : e₀ < 6)]
          omega)
      rwa [heq]
    have hp := hportal k hk _ _ (hadj (i + ⟨d, by omega⟩)) (by
      simp only [g, decide_eq_true_eq, decide_eq_false_iff_not] at hd_true hd1_false; omega)
    have hq_adj : (R15 k).Adj (f (i - ⟨e, by omega⟩)) (f (i - ⟨e, by omega⟩ - 1)) := by
      have h := (hadj (i - ⟨e, by omega⟩ - 1)).symm
      rwa [sub_add_cancel] at h
    have hq_ne : (f (i - ⟨e, by omega⟩)).val / 5 ≠ (f (i - ⟨e, by omega⟩ - 1)).val / 5 := by
      simp only [g, decide_eq_true_eq, decide_eq_false_iff_not] at he_true he1_false; omega
    have hq := hportal k hk _ _ hq_adj hq_ne
    have hdiv_d : (f (i + ⟨d, by omega⟩)).val / 5 = r := by simpa [g] using hd_true
    have hdiv_e : (f (i - ⟨e, by omega⟩)).val / 5 = r := by simpa [g] using he_true
    have hval_eq : (f (i + ⟨d, by omega⟩)).val = (f (i - ⟨e, by omega⟩)).val := by
      have hp1 := hp.1; have hq1 := hq.1; omega
    have hieq := f.injective (Fin.ext hval_eq)
    have hde : (⟨d, by omega⟩ + ⟨e, by omega⟩ : Fin 6) = 0 := by
      have h1 := congrArg (· - i) hieq
      rw [add_sub_cancel_left, sub_sub_cancel_left] at h1
      exact eq_neg_iff_add_eq_zero.mp h1
    have hdv := congrArg Fin.val hde
    simp only [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt (by omega : d + e < 6)] at hdv
    have hi_eq : i + ⟨d, by omega⟩ = i := by simp [show d = 0 by omega]
    exact hi_eq ▸ hp.1
  have hinj3 : Function.Injective (fun i : Fin 6 ↦ (⟨(f i).val / 5, by omega⟩ : Fin 3)) :=
    fun p q hpq ↦ by
      have h1 := hall_mod p; have h2 := hall_mod q
      have h3 : (f p).val / 5 = (f q).val / 5 := congrArg (Fin.val : Fin 3 → ℕ) hpq
      have hval : (f p).val = (f q).val := by omega
      exact f.injective (Fin.ext hval)
  have hc := Fintype.card_le_of_injective _ hinj3; simp at hc

/-- Every graph `R15 k` (`k : Fin 5`) avoids `cycleGraph 6`. -/
theorem R15_cycleGraph_six_free : ∀ k : Fin 5, (cycleGraph 6).Free (R15 k) := fun k ↦ by
  by_cases hk : k = 1
  · exact hk ▸ r15_one_cyc_free
  · exact r15_ne_one_cyc_free hk

/-- Every graph `R15 k` (`k : Fin 5`) has no independent set of size 4. -/
theorem R15_indepSetFree_four : ∀ k : Fin 5, (R15 k).IndepSetFree 4 := by
  have hb : ∀ i j : Fin 15, i ≠ j ∧ i.val / 5 = j.val / 5 →
      (i.val, j.val) ∈ baseEdges3K5 ∨ (j.val, i.val) ∈ baseEdges3K5 := by decide
  intro k S hS
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i : Fin 15 ↦ (⟨i.val / 5, by omega⟩ : Fin 3))
    (by rw [Finset.card_univ, Fintype.card_fin, hS.card_eq]; omega) (fun _ _ ↦ Finset.mem_univ _)
  exact hS.isIndepSet hx hy hxy (R15_adj.mpr ⟨hxy,
    (hb x y ⟨hxy, congrArg Fin.val heq⟩).elim
      (Or.inl ∘ List.mem_append_left _) (Or.inr ∘ List.mem_append_left _)⟩)

/-! ### 2. Excluding $C_{n-1} + I_3$ in $(C_n, I_4)$-Free Graphs (`n ≥ 6`) -/

private lemma finAddNat_succ_fin {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) :
    i + ⟨1, by omega⟩ = i + 1 := Fin.ext (by simp [Fin.val_add])

private lemma finAddTwo_fin {k : ℕ} [NeZero k] (hk : 3 ≤ k) (i : Fin k) :
    i + ⟨2, by omega⟩ = i + 1 + 1 := Fin.ext (by
  simp only [Fin.val_add, Fin.val_one_of_two_le (by omega : 2 ≤ k), Nat.mod_add_mod])

private lemma not_indep4_vtx {V : Type*} {G : SimpleGraph V} (hind : G.IndepSetFree 4)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d)
    (nbc : ¬ G.Adj b c) (nbd : ¬ G.Adj b d) (ncd : ¬ G.Adj c d) : False := by
  classical
  refine hind {a, b, c, d} ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [hab, hac, had, hbc, hbd, hcd]⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | exact nab hadj | exact nab hadj.symm
    | exact nac hadj | exact nac hadj.symm
    | exact nad hadj | exact nad hadj.symm
    | exact nbc hadj | exact nbc hadj.symm
    | exact nbd hadj | exact nbd hadj.symm
    | exact ncd hadj | exact ncd hadj.symm

private lemma cycle_pred_indep3_c5 {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 4) (f : Copy (cycleGraph 5) G)
    {y₀ y₁ y₂ : V} (h0 : y₀ ∉ Set.range f) (h1 : y₁ ∉ Set.range f) (h2 : y₂ ∉ Set.range f)
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (n01 : ¬ G.Adj y₀ y₁) (n02 : ¬ G.Adj y₀ y₂) (n12 : ¬ G.Adj y₁ y₂) : False := by
  classical
  have hadj : ∀ i : Fin 5, G.Adj (f i) (f (i + 1)) := fun i ↦
    f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
  have h5a {x : V} (hx : x ∉ Set.range f) (i : Fin 5) :
      ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1))) := by
    have h := lemma5a (n := 6) (by omega) hcyc f hx i
    rwa [finAddNat_succ_fin (by omega)] at h
  have h5b {x : V} (hx : x ∉ Set.range f) {i j : Fin 5}
      (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) : ¬ G.Adj (f (i + 1)) (f (j + 1)) := by
    have h := lemma5b (n := 6) (by omega) hcyc f hx hi hj
    rwa [finAddNat_succ_fin (by omega), finAddNat_succ_fin (by omega)] at h
  let S : Fin 3 → Finset (Fin 5) :=
    ![Finset.univ.filter (G.Adj y₀ ∘ f), Finset.univ.filter (G.Adj y₁ ∘ f),
      Finset.univ.filter (G.Adj y₂ ∘ f)]
  have hS_le : ∀ r : Fin 3, #(S r) ≤ 2 := fun r ↦ by
    fin_cases r
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 6) (m := 4) (by omega) hcyc f hind h0)
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 6) (m := 4) (by omega) hcyc f hind h1)
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 6) (m := 4) (by omega) hcyc f hind h2)
  have hcov : ∀ i : Fin 5, G.Adj y₀ (f i) ∨ G.Adj y₁ (f i) ∨ G.Adj y₂ (f i) := fun i ↦ by
    by_contra! hno
    exact not_indep4_vtx hind h01 h02 (fun h ↦ h0 ⟨i, h.symm⟩) h12 (fun h ↦ h1 ⟨i, h.symm⟩)
      (fun h ↦ h2 ⟨i, h.symm⟩) n01 n02 hno.1 n12 hno.2.1 hno.2.2
  have hex_two : ∃ r : Fin 3, #(S r) = 2 := by
    by_contra! hne2
    have hle1 : ∀ r : Fin 3, #(S r) ≤ 1 := fun r ↦ by have := hS_le r; have := hne2 r; omega
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ S 0 ∪ S 1 ∪ S 2 := fun i _ ↦ by
      rcases hcov i with h | h | h <;> simp [S, h]
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    have := hle1 0; have := hle1 1; have := hle1 2
    rw [Finset.card_univ, Fintype.card_fin] at hcard; omega
  have run_ordered (z₀ z₁ z₂ : V) (hz0 : z₀ ∉ Set.range f) (hz1 : z₁ ∉ Set.range f)
      (hz2 : z₂ ∉ Set.range f) (hz01 : z₀ ≠ z₁) (hz02 : z₀ ≠ z₂) (hz12 : z₁ ≠ z₂)
      (nz01 : ¬ G.Adj z₀ z₁) (nz02 : ¬ G.Adj z₀ z₂) (nz12 : ¬ G.Adj z₁ z₂)
      (hz0_cov : ∀ i : Fin 5, G.Adj z₀ (f i) ∨ G.Adj z₁ (f i) ∨ G.Adj z₂ (f i))
      (h2_card : #(Finset.univ.filter (G.Adj z₀ ∘ f)) = 2) : False := by
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2_card
    have hza : G.Adj z₀ (f a) := (Finset.mem_filter.mp (by rw [hSab]; simp : a ∈ _)).2
    have hzb : G.Adj z₀ (f b) := (Finset.mem_filter.mp (by rw [hSab]; simp : b ∈ _)).2
    have hza_only : ∀ i : Fin 5, G.Adj z₀ (f i) → i = a ∨ i = b := fun i hi ↦ by
      have hi_mem : i ∈ Finset.univ.filter (G.Adj z₀ ∘ f) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hi_mem
      exact hi_mem
    have hb_ne1 : b ≠ a + 1 := fun h ↦ h5a hz0 a ⟨hza, h ▸ hzb⟩
    have ha_ne1 : a ≠ b + 1 := fun h ↦ h5a hz0 b ⟨hzb, h ▸ hza⟩
    have run_gap (s : Fin 5) (hs0 : G.Adj z₀ (f s)) (hs2 : G.Adj z₀ (f (s + 2)))
        (hs_only : ∀ i : Fin 5, G.Adj z₀ (f i) → i = s ∨ i = s + 2) : False := by
      have hns1 : ¬ G.Adj z₀ (f (s + 1)) := fun h ↦ h5a hz0 s ⟨hs0, h⟩
      have hns3 : ¬ G.Adj z₀ (f (s + 3)) := fun h ↦
        h5a hz0 (s + 2) ⟨hs2, by rw [add_assoc, show (2 + 1 : Fin 5) = 3 by decide]; exact h⟩
      have hns13 : ¬ G.Adj (f (s + 1)) (f (s + 3)) := by
        simpa [add_assoc, show (2 + 1 : Fin 5) = 3 by decide] using h5b hz0 hs0 hs2
      have h13_ne : f (s + 1) ≠ f (s + 3) := f.injective.ne fun h ↦ by
        have h' := congrArg (· - s) h; simp only [add_sub_cancel_left] at h'
        exact absurd h' (by decide)
      have hit13 : ∀ z, z ∉ Set.range f → z ≠ z₀ → ¬ G.Adj z z₀ →
          G.Adj z (f (s + 1)) ∨ G.Adj z (f (s + 3)) := fun z hz hzz0 hnz0 ↦ by
        by_contra! hno
        exact not_indep4_vtx hind hzz0 (fun h ↦ hz ⟨_, h.symm⟩) (fun h ↦ hz ⟨_, h.symm⟩)
          (fun h ↦ hz0 ⟨_, h.symm⟩) (fun h ↦ hz0 ⟨_, h.symm⟩) h13_ne
          hnz0 hno.1 hno.2 hns1 hns3 hns13
      have h4 : G.Adj z₁ (f (s + 4)) ∨ G.Adj z₂ (f (s + 4)) := by
        rcases hz0_cov (s + 4) with h | h | h
        · rcases hs_only _ h with h' | h'
          · exact absurd (by simpa using congrArg (· - s) h') (by decide : (4 : Fin 5) ≠ 0)
          · exact absurd (by simpa using congrArg (· - s) h') (by decide : (4 : Fin 5) ≠ 2)
        · exact Or.inl h
        · exact Or.inr h
      have run_w4 (w₁ w₂ : V) (hw1 : w₁ ∉ Set.range f) (hw2 : w₂ ∉ Set.range f)
          (hw12 : w₁ ≠ w₂) (hw1z : w₁ ≠ z₀) (hw2z : w₂ ≠ z₀)
          (nw12 : ¬ G.Adj w₁ w₂) (nw1z : ¬ G.Adj w₁ z₀) (nw2z : ¬ G.Adj w₂ z₀)
          (hw2_4 : G.Adj w₂ (f (s + 4))) : False := by
        have hw2_1 : G.Adj w₂ (f (s + 1)) := (hit13 w₂ hw2 hw2z nw2z).resolve_right fun h ↦
          h5a hw2 (s + 3) ⟨h, by rw [add_assoc, show (3 + 1 : Fin 5) = 4 by decide]; exact hw2_4⟩
        have hw1_13 := hit13 w₁ hw1 hw1z nw1z
        have hn_w1_2 : ¬ G.Adj w₁ (f (s + 2)) := hw1_13.elim
          (fun h1 h2 ↦ h5a hw1 (s + 1)
            ⟨h1, by rw [add_assoc, show (1 + 1 : Fin 5) = 2 by decide]; exact h2⟩)
          (fun h3 h2 ↦ h5a hw1 (s + 2)
            ⟨h2, by rw [add_assoc, show (2 + 1 : Fin 5) = 3 by decide]; exact h3⟩)
        have hn_w2_0 : ¬ G.Adj w₂ (f s) := fun h ↦
          h5a hw2 (s + 4) ⟨hw2_4, by rw [add_assoc, show (4 + 1 : Fin 5) = 0 by decide]; simp [h]⟩
        have hn_w2_2 : ¬ G.Adj w₂ (f (s + 2)) := fun h ↦
          h5a hw2 (s + 1) ⟨hw2_1, by rw [add_assoc, show (1 + 1 : Fin 5) = 2 by decide]; exact h⟩
        have fs_ne : ∀ a b : Fin 5, a ≠ b → f (s + a) ≠ f (s + b) := fun a b hab ↦
          f.injective.ne fun h ↦ hab (add_left_cancel h)
        have fw_ne : ∀ {w} (hw : w ∉ Set.range f) (a : Fin 5), w ≠ f (s + a) :=
          fun hw a h ↦ hw ⟨_, h.symm⟩
        have c6_s02 : G.Adj (f s) (f (s + 2)) → False := fun h02' ↦
          not_c6 hcyc (by simpa using fs_ne 0 2 (by decide))
            (by simpa using fs_ne 0 3 (by decide)) (by simpa using fs_ne 0 4 (by decide))
            (by simpa using (fw_ne hw2 0).symm) (by simpa using fs_ne 0 1 (by decide))
            (fs_ne 2 3 (by decide)) (fs_ne 2 4 (by decide)) (fw_ne hw2 2).symm
            (fs_ne 2 1 (by decide)) (fs_ne 3 4 (by decide)) (fw_ne hw2 3).symm
            (fs_ne 3 1 (by decide)) (fw_ne hw2 4).symm (fs_ne 4 1 (by decide))
            (fw_ne hw2 1)
            h02' (by simpa [add_assoc] using hadj (s + 2))
            (by simpa [add_assoc] using hadj (s + 3))
            hw2_4.symm hw2_1 (by simpa using (hadj s).symm)
        by_cases hw1_0 : G.Adj w₁ (f s)
        · have hw1_3 : G.Adj w₁ (f (s + 3)) := hw1_13.resolve_left
            fun h1 ↦ h5a hw1 s ⟨hw1_0, h1⟩
          exact not_c6 hcyc (by simpa using fs_ne 0 1 (by decide)) (fw_ne hw2 0).symm
            (by simpa using fs_ne 0 4 (by decide)) (by simpa using fs_ne 0 3 (by decide))
            (by simpa using (fw_ne hw1 0).symm) (fw_ne hw2 1).symm (fs_ne 1 4 (by decide))
            (fs_ne 1 3 (by decide)) (fw_ne hw1 1).symm (fw_ne hw2 4) (fw_ne hw2 3) hw12.symm
            (fs_ne 4 3 (by decide)) (fw_ne hw1 4).symm (fw_ne hw1 3).symm
            (by simpa using hadj s) hw2_1.symm hw2_4
            (by simpa [add_assoc] using (hadj (s + 3)).symm) hw1_3.symm (by simpa using hw1_0)
        · exact c6_s02 (by_contra fun h02' ↦ not_indep4_vtx hind hw12
            (by simpa using fw_ne hw1 0) (fw_ne hw1 2)
            (by simpa using fw_ne hw2 0) (fw_ne hw2 2) (by simpa using fs_ne 0 2 (by decide))
            nw12 hw1_0 hn_w1_2 hn_w2_0 hn_w2_2 h02')
      rcases h4 with h14 | h24
      · exact run_w4 z₂ z₁ hz2 hz1 hz12.symm hz02.symm hz01.symm
          (fun h ↦ nz12 h.symm) (fun h ↦ nz02 h.symm) (fun h ↦ nz01 h.symm) h14
      · exact run_w4 z₁ z₂ hz1 hz2 hz12 hz01.symm hz02.symm
          nz12 (fun h ↦ nz01 h.symm) (fun h ↦ nz02 h.symm) h24
    have hd : (b - a).val = 2 ∨ (b - a).val = 3 := by
      have := (b - a).isLt
      have h0' : (b - a).val ≠ 0 := fun h ↦ hab (sub_eq_zero.mp (Fin.ext h)).symm
      have h1' : (b - a).val ≠ 1 := fun h ↦
        hb_ne1 ((eq_add_of_sub_eq (Fin.ext h)).trans (add_comm _ _))
      have h4' : (b - a).val ≠ 4 := fun h ↦ ha_ne1 (Fin.ext (by
        have hba := (b - a).isLt; have := Fin.val_sub b a; omega))
      omega
    rcases hd with hd2 | hd3
    · have hb_eq : a + 2 = b := ((eq_add_of_sub_eq (Fin.ext hd2)).trans (add_comm _ _)).symm
      exact run_gap a hza (hb_eq ▸ hzb) (fun i hi ↦ hb_eq ▸ hza_only i hi)
    · have ha_eq : b + 2 = a := by
        have : a - b = 2 := Fin.ext (by have := (b - a).isLt; simp only [Fin.val_sub]; omega)
        exact ((eq_add_of_sub_eq this).trans (add_comm _ _)).symm
      exact run_gap b hzb (ha_eq ▸ hza) (fun i hi ↦ ha_eq ▸ (hza_only i hi).symm)
  rcases hex_two with ⟨r, hr⟩
  fin_cases r
  · exact run_ordered y₀ y₁ y₂ h0 h1 h2 h01 h02 h12 n01 n02 n12 hcov hr
  · exact run_ordered y₁ y₀ y₂ h1 h0 h2 h01.symm h12 h02 (fun h ↦ n01 h.symm) n12 n02
      (fun i ↦ by
        rcases hcov i with h | h | h; exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]) hr
  · exact run_ordered y₂ y₀ y₁ h2 h0 h1 h02.symm h12.symm h01
      (fun h ↦ n02 h.symm) (fun h ↦ n12 h.symm) n01
      (fun i ↦ by
        rcases hcov i with h | h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]) hr

private lemma cycle_pred_indep3_c6 {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 7).Free G) (hind : G.IndepSetFree 4) (f : Copy (cycleGraph 6) G)
    {y₀ y₁ y₂ : V} (h0 : y₀ ∉ Set.range f) (h1 : y₁ ∉ Set.range f) (h2 : y₂ ∉ Set.range f)
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (n01 : ¬ G.Adj y₀ y₁) (n02 : ¬ G.Adj y₀ y₂) (n12 : ¬ G.Adj y₁ y₂) : False := by
  classical
  have hadj : ∀ i : Fin 6, G.Adj (f i) (f (i + 1)) := fun i ↦
    f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
  have h5a {x : V} (hx : x ∉ Set.range f) (i : Fin 6) :
      ¬ (G.Adj x (f i) ∧ G.Adj x (f (i + 1))) := by
    have h := lemma5a (n := 7) (by omega) hcyc f hx i
    rwa [finAddNat_succ_fin (by omega)] at h
  have h5c {x x' : V} (hx : x ∉ Set.range f) (hx' : x' ∉ Set.range f) {i j : Fin 6}
      (hi : G.Adj x (f i)) (hj : G.Adj x (f j)) :
      ¬ (G.Adj x' (f (i + 1)) ∧ G.Adj x' (f (j + 2))) := by
    have h := lemma5c (n := 7) (by omega) hcyc f hx hx' hi hj
    rwa [finAddNat_succ_fin (by omega), finAddTwo_fin (by omega), add_assoc] at h
  let S : Fin 3 → Finset (Fin 6) :=
    ![Finset.univ.filter (G.Adj y₀ ∘ f), Finset.univ.filter (G.Adj y₁ ∘ f),
      Finset.univ.filter (G.Adj y₂ ∘ f)]
  have hS_le : ∀ r : Fin 3, #(S r) ≤ 2 := fun r ↦ by
    fin_cases r
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 7) (m := 4) (by omega) hcyc f hind h0)
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 7) (m := 4) (by omega) hcyc f hind h1)
    · exact Nat.lt_succ_iff.mp (by
        simpa [S, Function.comp] using lemma5d_repaired (n := 7) (m := 4) (by omega) hcyc f hind h2)
  have hcov : ∀ i : Fin 6, G.Adj y₀ (f i) ∨ G.Adj y₁ (f i) ∨ G.Adj y₂ (f i) := fun i ↦ by
    by_contra! hno
    exact not_indep4_vtx hind h01 h02 (fun h ↦ h0 ⟨i, h.symm⟩) h12 (fun h ↦ h1 ⟨i, h.symm⟩)
      (fun h ↦ h2 ⟨i, h.symm⟩) n01 n02 hno.1 n12 hno.2.1 hno.2.2
  have hsub : (Finset.univ : Finset (Fin 6)) ⊆ S 0 ∪ S 1 ∪ S 2 := fun i _ ↦ by
    rcases hcov i with h | h | h <;> simp [S, h]
  have hsum : 6 ≤ #(S 0) + #(S 1) + #(S 2) := by
    have hcard := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
    rw [Finset.card_univ, Fintype.card_fin] at hcard; exact hcard
  have hS0_c : #(S 0) = 2 := by have := hS_le 0; have := hS_le 1; have := hS_le 2; omega
  have hS1_c : #(S 1) = 2 := by have := hS_le 0; have := hS_le 1; have := hS_le 2; omega
  have hS2_c : #(S 2) = 2 := by have := hS_le 0; have := hS_le 1; have := hS_le 2; omega
  have hmem3 : ∀ i : Fin 6, i ∈ S 0 ∨ i ∈ S 1 ∨ i ∈ S 2 := fun i ↦ by
    rcases hcov i with h | h | h <;> simp [S, h]
  have hdisj : ∀ r s : Fin 3, r ≠ s → Disjoint (S r) (S s) := fun r s hrs ↦ by
    by_contra hnd
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    have hinter : 1 ≤ #(S r ∩ S s) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hunion : #(S r ∪ S s) ≤ 3 := by
      have := Finset.card_union_add_card_inter (S r) (S s)
      have := hS_le r; have := hS_le s; omega
    obtain ⟨t, ht1, ht2⟩ : ∃ t : Fin 3, t ≠ r ∧ t ≠ s := by
      have hne : r.val ≠ s.val := Fin.val_ne_of_ne hrs
      refine ⟨⟨3 - r.val - s.val, by omega⟩, ?_, ?_⟩ <;>
        exact Fin.val_ne_iff.mp (by dsimp; omega)
    have hcov3 : (Finset.univ : Finset (Fin 6)) ⊆ (S r ∪ S s) ∪ S t := fun i _ ↦ by
      have hall (k : Fin 3) : k = r ∨ k = s ∨ k = t := by
        have hk := k.isLt; have hr := r.isLt; have hs := s.isLt; have ht := t.isLt
        have h1 : r.val ≠ s.val := Fin.val_ne_of_ne hrs
        have h2 : t.val ≠ r.val := Fin.val_ne_of_ne ht1
        have h3 : t.val ≠ s.val := Fin.val_ne_of_ne ht2
        simp only [Fin.ext_iff]; omega
      simp only [Finset.mem_union]
      rcases hmem3 i with hi | hi | hi
      · rcases hall 0 with h | h | h <;> rw [h] at hi <;> tauto
      · rcases hall 1 with h | h | h <;> rw [h] at hi <;> tauto
      · rcases hall 2 with h | h | h <;> rw [h] at hi <;> tauto
    have h6 : 6 ≤ #((S r ∪ S s) ∪ S t) := by simpa using Finset.card_le_card hcov3
    have := Finset.card_union_le (S r ∪ S s) (S t)
    have := hS_le t; omega
  have hnot_hit : ∀ (r s : Fin 3), r ≠ s → ∀ i ∈ S r, ¬ G.Adj (![y₀, y₁, y₂] s) (f i) :=
    fun r s hrs i hi h ↦ Finset.disjoint_left.mp (hdisj r s hrs) hi (by
      fin_cases s <;> simpa [S] using h)
  have inj_of_one_outside {w : V} (hw : w ∉ Set.range f) (k : Fin 7) (d : Fin 7 → Fin 6)
      (s : Fin 6) (hd : ∀ i j : Fin 7, i ≠ j → i ≠ k → j ≠ k → d i ≠ d j)
      (v : Fin 7 → V) (hv : ∀ i : Fin 7, v i = if i = k then w else f (s + d i)) :
      Function.Injective v := fun i j hij ↦ by
    rw [hv i, hv j] at hij
    by_cases hik : i = k <;> by_cases hjk : j = k
    · exact hik.trans hjk.symm
    · simp only [hik, ↓reduceIte, hjk] at hij; exact False.elim (hw ⟨_, hij.symm⟩)
    · simp only [hik, ↓reduceIte, hjk] at hij; exact False.elim (hw ⟨_, hij⟩)
    · simp only [hik, ↓reduceIte, hjk] at hij
      by_contra hne
      exact hd i j hne hik hjk (add_left_cancel (f.injective hij))
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS0_c
  have ha0 : a ∈ S 0 := by rw [hSab]; simp
  have hb0 : b ∈ S 0 := by rw [hSab]; simp
  have hza : G.Adj y₀ (f a) := (Finset.mem_filter.mp ha0).2
  have hzb : G.Adj y₀ (f b) := (Finset.mem_filter.mp hb0).2
  have run_c6_d2 (s : Fin 6) (hs0 : G.Adj y₀ (f s)) (hs2 : G.Adj y₀ (f (s + 2)))
      (hs0S : s ∈ S 0) (hs2S : s + 2 ∈ S 0) : False := by
    have h02_adj : G.Adj (f s) (f (s + 2)) := by
      by_contra hno
      exact not_indep4_vtx hind h12 (fun h ↦ h1 ⟨_, h.symm⟩) (fun h ↦ h1 ⟨_, h.symm⟩)
        (fun h ↦ h2 ⟨_, h.symm⟩) (fun h ↦ h2 ⟨_, h.symm⟩)
        (f.injective.ne fun h ↦ by have := congrArg (· - s) h; simp at this)
        n12 (hnot_hit 0 1 (by decide) s hs0S) (hnot_hit 0 1 (by decide) (s + 2) hs2S)
        (hnot_hit 0 2 (by decide) s hs0S) (hnot_hit 0 2 (by decide) (s + 2) hs2S) hno
    have h1_or_2 : G.Adj y₁ (f (s + 1)) ∨ G.Adj y₂ (f (s + 1)) :=
      (hcov (s + 1)).resolve_left fun h ↦ h5a h0 s ⟨hs0, h⟩
    have run_w (w : V) (hw : w ∉ Set.range f) (hw_eq : w = y₁ ∨ w = y₂)
        (hw1 : G.Adj w (f (s + 1))) (hw_card : #(Finset.univ.filter (G.Adj w ∘ f)) = 2) :
        False := by
      let Sw := Finset.univ.filter (G.Adj w ∘ f)
      have hs1_mem : s + 1 ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
      obtain ⟨t, ht_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hs1_mem, hw_card]; omega : 0 < #(Sw.erase (s + 1)))
      have hts1 := (Finset.mem_erase.mp ht_er).1
      have hwt : G.Adj w (f t) := (Finset.mem_filter.mp (Finset.mem_erase.mp ht_er).2).2
      have hnot0 : ∀ z, z ∈ S 0 → ¬ G.Adj w (f z) := fun z hz ↦ by
        rcases hw_eq with rfl | rfl
        exacts [hnot_hit 0 1 (by decide) z hz, hnot_hit 0 2 (by decide) z hz]
      have hne_s : t ≠ s := fun h ↦ hnot0 s hs0S (h ▸ hwt)
      have hne_s2 : t ≠ s + 2 := fun h ↦ hnot0 (s + 2) hs2S (h ▸ hwt)
      have hn_s4 : t ≠ s + 4 := fun h ↦
        h5c h0 hw hs0 hs2
          ⟨hw1, by rw [add_assoc, show (2 + 2 : Fin 6) = 4 by decide]; exact h ▸ hwt⟩
      have hn_s5 : ¬ (t = s + 3 ∨ t = s + 5) → False := fun hno ↦ by
        rcases (by have := (t - s).isLt; omega : (t - s).val = 0 ∨ (t - s).val = 1 ∨
          (t - s).val = 2 ∨ (t - s).val = 3 ∨ (t - s).val = 4 ∨ (t - s).val = 5) with
          hd | hd | hd | hd | hd | hd
        · exact hne_s (sub_eq_zero.mp (Fin.ext hd))
        · exact hts1 ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _))
        · exact hne_s2 ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _))
        · exact hno (Or.inl ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)))
        · exact hn_s4 ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _))
        · exact hno (Or.inr ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)))
      have hstep : ∀ d : Fin 6, G.Adj (f (s + d)) (f (s + (d + 1))) := fun d ↦ by
        simpa [add_assoc] using hadj (s + d)
      have hstep_inv : ∀ d : Fin 6, G.Adj (f (s + (d + 1))) (f (s + d)) := fun d ↦
        (hstep d).symm
      by_cases ht3 : t = s + 3
      · let v : Fin 7 → V := ![f s, f (s + 2), f (s + 1), w, f (s + 3), f (s + 4), f (s + 5)]
        have hinj : Function.Injective v := inj_of_one_outside hw 3 ![0, 2, 1, 0, 3, 4, 5] s
          (by decide) v (fun i ↦ by fin_cases i <;> simp [v])
        exact not_c7_of_fn hcyc v hinj h02_adj (hstep_inv 1) hw1.symm
          (by dsimp [v]; exact ht3 ▸ hwt) (hstep 3) (hstep 4)
          (by simpa [v, add_assoc] using hstep 5)
      · have ht5 : t = s + 5 := by by_contra h5; exact hn_s5 (fun h ↦ h.elim ht3 h5)
        let v : Fin 7 → V := ![f s, f (s + 1), w, f (s + 5), f (s + 4), f (s + 3), f (s + 2)]
        have hinj : Function.Injective v := inj_of_one_outside hw 2 ![0, 1, 0, 5, 4, 3, 2] s
          (by decide) v (fun i ↦ by fin_cases i <;> simp [v])
        exact not_c7_of_fn hcyc v hinj (by simpa [v] using hstep 0) hw1.symm
          (by dsimp [v]; exact ht5 ▸ hwt) (hstep_inv 4) (hstep_inv 3) (hstep_inv 2) h02_adj.symm
    rcases h1_or_2 with h11 | h21
    · exact run_w y₁ h1 (Or.inl rfl) h11 hS1_c
    · exact run_w y₂ h2 (Or.inr rfl) h21 hS2_c
  have run_c6_d3 (s : Fin 6) (hs0 : G.Adj y₀ (f s)) (hs3 : G.Adj y₀ (f (s + 3)))
      (hs0S : s ∈ S 0) (hs3S : s + 3 ∈ S 0) : False := by
    have h03_adj : G.Adj (f s) (f (s + 3)) := by
      by_contra hno
      exact not_indep4_vtx hind h12 (fun h ↦ h1 ⟨_, h.symm⟩) (fun h ↦ h1 ⟨_, h.symm⟩)
        (fun h ↦ h2 ⟨_, h.symm⟩) (fun h ↦ h2 ⟨_, h.symm⟩)
        (f.injective.ne fun h ↦ by have := congrArg (· - s) h; simp at this)
        n12 (hnot_hit 0 1 (by decide) s hs0S) (hnot_hit 0 1 (by decide) (s + 3) hs3S)
        (hnot_hit 0 2 (by decide) s hs0S) (hnot_hit 0 2 (by decide) (s + 3) hs3S) hno
    have h1_or_2 : G.Adj y₁ (f (s + 1)) ∨ G.Adj y₂ (f (s + 1)) :=
      (hcov (s + 1)).resolve_left fun h ↦ h5a h0 s ⟨hs0, h⟩
    have run_w (w : V) (hw : w ∉ Set.range f) (hw_eq : w = y₁ ∨ w = y₂)
        (hw1 : G.Adj w (f (s + 1))) (hw_card : #(Finset.univ.filter (G.Adj w ∘ f)) = 2) :
        False := by
      let Sw := Finset.univ.filter (G.Adj w ∘ f)
      have hs1_mem : s + 1 ∈ Sw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
      obtain ⟨t, ht_er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hs1_mem, hw_card]; omega : 0 < #(Sw.erase (s + 1)))
      have hts1 := (Finset.mem_erase.mp ht_er).1
      have hwt : G.Adj w (f t) := (Finset.mem_filter.mp (Finset.mem_erase.mp ht_er).2).2
      have hnot0 : ∀ z, z ∈ S 0 → ¬ G.Adj w (f z) := fun z hz ↦ by
        rcases hw_eq with rfl | rfl
        exacts [hnot_hit 0 1 (by decide) z hz, hnot_hit 0 2 (by decide) z hz]
      have hne_s : t ≠ s := fun h ↦ hnot0 s hs0S (h ▸ hwt)
      have hne_s3 : t ≠ s + 3 := fun h ↦ hnot0 (s + 3) hs3S (h ▸ hwt)
      have hne_s2 : t ≠ s + 2 := fun h ↦
        h5a hw (s + 1) ⟨hw1, by rw [add_assoc, show (1 + 1 : Fin 6) = 2 by decide]; exact h ▸ hwt⟩
      have hne_s5 : t ≠ s + 5 := fun h ↦
        h5c h0 hw hs0 hs3
          ⟨hw1, by rw [add_assoc, show (3 + 2 : Fin 6) = 5 by decide]; exact h ▸ hwt⟩
      have ht4 : t = s + 4 := by
        rcases (by have := (t - s).isLt; omega : (t - s).val = 0 ∨ (t - s).val = 1 ∨
          (t - s).val = 2 ∨ (t - s).val = 3 ∨ (t - s).val = 4 ∨ (t - s).val = 5) with
          hd | hd | hd | hd | hd | hd
        · exact absurd (sub_eq_zero.mp (Fin.ext hd)) hne_s
        · exact absurd ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)) hts1
        · exact absurd ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)) hne_s2
        · exact absurd ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)) hne_s3
        · exact (eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)
        · exact absurd ((eq_add_of_sub_eq (Fin.ext hd)).trans (add_comm _ _)) hne_s5
      have hstep : ∀ d : Fin 6, G.Adj (f (s + d)) (f (s + (d + 1))) := fun d ↦ by
        simpa [add_assoc] using hadj (s + d)
      have hstep_inv : ∀ d : Fin 6, G.Adj (f (s + (d + 1))) (f (s + d)) := fun d ↦
        (hstep d).symm
      let v : Fin 7 → V := ![f s, f (s + 3), f (s + 2), f (s + 1), w, f (s + 4), f (s + 5)]
      have hinj : Function.Injective v := inj_of_one_outside hw 4 ![0, 3, 2, 1, 0, 4, 5] s
        (by decide) v (fun i ↦ by fin_cases i <;> simp [v])
      exact not_c7_of_fn hcyc v hinj h03_adj (hstep_inv 2) (hstep_inv 1) hw1.symm
        (by dsimp [v]; exact ht4 ▸ hwt) (hstep 4) (by simpa [v, add_assoc] using hstep 5)
    rcases h1_or_2 with h11 | h21
    · exact run_w y₁ h1 (Or.inl rfl) h11 hS1_c
    · exact run_w y₂ h2 (Or.inr rfl) h21 hS2_c
  have hb_ne1 : b ≠ a + 1 := fun h ↦ h5a h0 a ⟨hza, h ▸ hzb⟩
  have ha_ne1 : a ≠ b + 1 := fun h ↦ h5a h0 b ⟨hzb, h ▸ hza⟩
  have hd : (b - a).val = 2 ∨ (b - a).val = 3 ∨ (b - a).val = 4 := by
    have := (b - a).isLt
    have h0' : (b - a).val ≠ 0 := fun h ↦ hab (sub_eq_zero.mp (Fin.ext h)).symm
    have h1' : (b - a).val ≠ 1 := fun h ↦
      hb_ne1 ((eq_add_of_sub_eq (Fin.ext h)).trans (add_comm _ _))
    have h5' : (b - a).val ≠ 5 := fun h ↦ ha_ne1 (Fin.ext (by
      have hba := (b - a).isLt; have := Fin.val_sub b a; omega))
    omega
  rcases hd with hd2 | hd3 | hd4
  · have hb_eq : a + 2 = b := ((eq_add_of_sub_eq (Fin.ext hd2)).trans (add_comm _ _)).symm
    exact run_c6_d2 a hza (hb_eq ▸ hzb) ha0 (hb_eq ▸ hb0)
  · have hb_eq : a + 3 = b := ((eq_add_of_sub_eq (Fin.ext hd3)).trans (add_comm _ _)).symm
    exact run_c6_d3 a hza (hb_eq ▸ hzb) ha0 (hb_eq ▸ hb0)
  · have ha_eq : b + 2 = a := by
      have : a - b = 2 := Fin.ext (by have := (b - a).isLt; simp only [Fin.val_sub]; omega)
      exact ((eq_add_of_sub_eq this).trans (add_comm _ _)).symm
    exact run_c6_d2 b hzb (ha_eq ▸ hza) hb0 (ha_eq ▸ ha0)

private lemma cycle_pred_indep3_ge8 {V : Type*} {G : SimpleGraph V} {n : ℕ} (hn : 8 ≤ n)
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 4) (f : Copy (cycleGraph (n - 1)) G)
    {y₀ y₁ y₂ : V} (h0 : y₀ ∉ Set.range f) (h1 : y₁ ∉ Set.range f) (h2 : y₂ ∉ Set.range f)
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (h12 : y₁ ≠ y₂)
    (n01 : ¬ G.Adj y₀ y₁) (n02 : ¬ G.Adj y₀ y₂) (n12 : ¬ G.Adj y₁ y₂) : False := by
  classical
  let S₀ := Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y₀ (f i)
  let S₁ := Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y₁ (f i)
  let S₂ := Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y₂ (f i)
  have hle : ∀ {y}, y ∉ Set.range f →
      #(Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y (f i)) ≤ 2 := fun {y} hy ↦ by
    have hlt := lemma5d_repaired (n := n) (m := 4) (by omega) hcyc f hind hy
    omega
  have hlt : #(S₀ ∪ S₁ ∪ S₂) < #(Finset.univ : Finset (Fin (n - 1))) := by
    have h1' := (Finset.card_union_le (S₀ ∪ S₁) S₂).trans
      (Nat.add_le_add (Finset.card_union_le S₀ S₁) le_rfl)
    have h0' : #S₀ ≤ 2 := hle h0
    have h1'' : #S₁ ≤ 2 := hle h1
    have h2' : #S₂ ≤ 2 := hle h2
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or] at hi
  exact not_indep4_vtx hind h01 h02 (fun h ↦ h0 ⟨i, h.symm⟩) h12 (fun h ↦ h1 ⟨i, h.symm⟩)
    (fun h ↦ h2 ⟨i, h.symm⟩) n01 n02 hi.1.1 n12 hi.1.2 hi.2

/-- In any `(C_n, I_4)`-free graph (`n ≥ 6`), the induced subgraph outside a copy of `C_{n-1}` is
`I_3`-free. -/
theorem not_cycle_pred_indep3_of_cycleGraph_free_indepSetFree_four {V : Type*} {G : SimpleGraph V}
    {n : ℕ} (hn : 6 ≤ n) (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 4)
    (f : Copy (cycleGraph (n - 1)) G) :
    (G.induce (Set.range f)ᶜ).IndepSetFree 3 := by
  classical
  intro T hT
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.mp hT.card_eq
  have ha := hT.isIndepSet (hTeq ▸ by simp) (hTeq ▸ by simp) hab
  have hb := hT.isIndepSet (hTeq ▸ by simp) (hTeq ▸ by simp) hac
  have hc := hT.isIndepSet (hTeq ▸ by simp) (hTeq ▸ by simp) hbc
  rcases (by omega : n = 6 ∨ n = 7 ∨ 8 ≤ n) with rfl | rfl | hn8
  · exact cycle_pred_indep3_c5 hcyc hind f a.2 b.2 c.2 (Subtype.val_injective.ne hab)
      (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc) ha hb hc
  · exact cycle_pred_indep3_c6 hcyc hind f a.2 b.2 c.2 (Subtype.val_injective.ne hab)
      (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc) ha hb hc
  · exact cycle_pred_indep3_ge8 hn8 hcyc hind f a.2 b.2 c.2 (Subtype.val_injective.ne hab)
      (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc) ha hb hc

/-! ### 3. Spanning $3K_{n-1}$ Decompositions and $r(C_n, K_4) = 3n - 2$ -/

private def threeDisjointCliques (m : ℕ) : SimpleGraph (Fin 3 × Fin m) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

private lemma three_mul_sub_two_le_edgeRamseyNumber₂_cycleGraph_top_four {n : ℕ} (hn : 5 ≤ n) :
    3 * n - 2 ≤ edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 4)) := by
  let G := threeDisjointCliques (n - 1)
  have hcyc : (cycleGraph n).Free G := by
    rintro ⟨f⟩
    have : NeZero n := ⟨by omega⟩
    have hsame : ∀ d : ℕ, (f ⟨d % n, Nat.mod_lt _ (by omega)⟩).1 = (f 0).1 := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        let i : Fin n := ⟨d % n, Nat.mod_lt _ (by omega)⟩
        have hadj : G.Adj (f i) (f (i + 1)) :=
          f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) i)
        have hsucc : i + 1 = ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_add_mod])
        rw [← hsucc, ← hadj.1, ih]
    have hinj : Function.Injective fun i : Fin n ↦ (f i).2 := fun i j hij ↦
      f.injective (Prod.ext (by
        have hi := hsame i.val; have hj := hsame j.val
        simp only [Nat.mod_eq_of_lt i.isLt] at hi
        simp only [Nat.mod_eq_of_lt j.isLt] at hj
        exact hi.trans hj.symm) hij)
    have hc := Fintype.card_le_of_injective _ hinj; simp at hc; omega
  have hind : G.IndepSetFree 4 := by
    intro S hS
    have hinj : Set.InjOn Prod.fst (S : Set (Fin 3 × Fin (n - 1))) := fun u hu v hv hfst ↦ by
      by_contra huv
      exact hS.isIndepSet hu hv huv ⟨hfst, fun h2 ↦ huv (Prod.ext hfst h2)⟩
    have hc := (Finset.card_image_of_injOn hinj).symm.le.trans
      ((Finset.card_le_univ _).trans (by simp : #(Finset.univ : Finset (Fin 3)) ≤ 3))
    have h4 := hS.card_eq; omega
  have hlt := lt_edgeRamseyNumber₂_of_cycleGraph_free_indepSetFree hcyc hind
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hlt
  omega

private lemma exists_containsDisjointCliques_2_of_c_n_i3_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 6 ≤ n) (hcard : Fintype.card V = 2 * (n - 1))
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 3) :
    ∃ A B : Finset V, G.IsNClique (n - 1) A ∧ G.IsNClique (n - 1) B ∧ Disjoint A B := by
  classical
  have hr : edgeRamseyNumber₂ (cycleGraph (n - 1)) (⊤ : SimpleGraph (Fin 3)) ≤
      Nat.card V := by
    rw [edgeRamseyNumber₂_cycleGraph_top_three (by omega), Nat.card_eq_fintype_card, hcard]
    omega
  obtain ⟨g⟩ :=
    (isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := G) hr).resolve_right
      (fun ⟨S, hS⟩ ↦ hind S hS)
  let K₁ : Finset V := Finset.univ.image g
  let K₂ : Finset V := K₁ᶜ
  have hK₁_c : #K₁ = n - 1 := by
    have hginj : Function.Injective fun i ↦ g i := fun a b h ↦ g.injective h
    dsimp [K₁]
    rw [Finset.card_image_of_injective Finset.univ hginj, Finset.card_univ, Fintype.card_fin]
  have hK₂_c : #K₂ = n - 1 := by
    dsimp [K₂]; rw [Finset.card_compl, hK₁_c, hcard]; omega
  have hK₂_clq : G.IsClique (K₂ : Set V) := fun x hx y hy hxy ↦ by
    by_contra hnxy
    have hx_not : x ∉ Set.range g := fun ⟨i, hi⟩ ↦
      (Finset.mem_compl.mp hx) (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hy_not : y ∉ Set.range g := fun ⟨i, hi⟩ ↦
      (Finset.mem_compl.mp hy) (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hle1 : ∀ {z}, z ∉ Set.range g →
        #(Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj z (g i)) ≤ 1 := fun {z} hz ↦ by
      have hlt := lemma5d_repaired (n := n) (m := 3) (by omega) hcyc g hind hz
      omega
    let Ux := Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj x (g i)
    let Uy := Finset.univ.filter fun i : Fin (n - 1) ↦ G.Adj y (g i)
    have hlt : #(Ux ∪ Uy) < #(Finset.univ : Finset (Fin (n - 1))) := by
      have := (Finset.card_union_le Ux Uy).trans (Nat.add_le_add (hle1 hx_not) (hle1 hy_not))
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Ux, Uy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at hi
    have hcard3 : #({x, y, g i} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxy, fun (h : x = g i) ↦ hx_not ⟨i, h.symm⟩⟩),
        Finset.card_pair (fun (h : y = g i) ↦ hy_not ⟨i, h.symm⟩)]
    refine hind {x, y, g i} ⟨fun a ha b hb hab hadj ↦ ?_, hcard3⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab | exact hnxy hadj | exact hnxy hadj.symm
      | exact hi.1 hadj | exact hi.1 hadj.symm
      | exact hi.2 hadj | exact hi.2 hadj.symm
  have hK₂_isN : G.IsNClique (n - 1) K₂ := ⟨hK₂_clq, hK₂_c⟩
  have hK₁_clq : G.IsClique (K₁ : Set V) := fun x hx y hy hxy ↦ by
    by_contra hnxy
    have hx2 : x ∉ K₂ := fun h ↦ (Finset.mem_compl.mp h) hx
    have hy2 : y ∉ K₂ := fun h ↦ (Finset.mem_compl.mp h) hy
    let Ux := K₂.filter (G.Adj x ·)
    let Uy := K₂.filter (G.Adj y ·)
    have hlt : #(Ux ∪ Uy) < #K₂ := by
      have h1 := (Finset.card_union_le Ux Uy).trans (Nat.add_le_add
        (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hK₂_isN hx2)
        (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hK₂_isN hy2))
      rw [hK₂_c]; omega
    obtain ⟨w, hwK₂, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Ux, Uy, Finset.mem_union, Finset.mem_filter, hwK₂, true_and, not_or] at hw_not
    have hcard3 : #({x, y, w} : Finset V) = 3 := by
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxy, fun (h : x = w) ↦ hx2 (h ▸ hwK₂)⟩),
        Finset.card_pair (fun (h : y = w) ↦ hy2 (h ▸ hwK₂))]
    refine hind {x, y, w} ⟨fun a ha b hb hab hadj ↦ ?_, hcard3⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab | exact hnxy hadj | exact hnxy hadj.symm
      | exact hw_not.1 hadj | exact hw_not.1 hadj.symm
      | exact hw_not.2 hadj | exact hw_not.2 hadj.symm
  exact ⟨K₁, K₂, ⟨hK₁_clq, hK₁_c⟩, hK₂_isN, disjoint_compl_right⟩

private lemma exists_3K_step {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ} (hn : 6 ≤ n)
    (hcard : Fintype.card V = 3 * (n - 1)) (hcyc : (cycleGraph n).Free G)
    (hind : G.IndepSetFree 4)
    (hprev : edgeRamseyNumber₂ (cycleGraph (n - 1)) (⊤ : SimpleGraph (Fin 4)) =
      3 * (n - 1) - 2) :
    ContainsDisjointCliques G 3 (n - 1) := by
  classical
  have hr : edgeRamseyNumber₂ (cycleGraph (n - 1)) (⊤ : SimpleGraph (Fin 4)) ≤ Nat.card V := by
    rw [hprev, Nat.card_eq_fintype_card, hcard]; omega
  obtain ⟨f⟩ :=
    (isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := G) hr).resolve_right
      (fun ⟨S, hS⟩ ↦ hind S hS)
  let X : Finset V := Finset.univ.image f
  have hX_c : #X = n - 1 := by
    have hfinj : Function.Injective fun i ↦ f i := fun a b h ↦ f.injective h
    dsimp [X]
    rw [Finset.card_image_of_injective Finset.univ hfinj, Finset.card_univ, Fintype.card_fin]
  let H := G.induce ((Set.range f)ᶜ)
  have hH_c : Fintype.card ((Set.range f)ᶜ : Set V) = 2 * (n - 1) := by
    have hcard_range : Fintype.card (Set.range f) = n - 1 :=
      (Fintype.card_congr (Equiv.ofInjective f f.injective).symm).trans (Fintype.card_fin _)
    rw [Fintype.card_compl_set, hcard_range, hcard]
    omega
  have hH_cyc : (cycleGraph n).Free H := fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G _).comp g⟩
  have hH_ind : H.IndepSetFree 3 :=
    not_cycle_pred_indep3_of_cycleGraph_free_indepSetFree_four hn hcyc hind f
  obtain ⟨A', B', hA', hB', hAB'⟩ :=
    exists_containsDisjointCliques_2_of_c_n_i3_free hn hH_c hH_cyc hH_ind
  let emb : ((Set.range f)ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A : Finset V := A'.map emb
  let B : Finset V := B'.map emb
  have hA : G.IsNClique (n - 1) A := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact hA'.isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [A, hA'.card_eq]⟩
  have hB : G.IsNClique (n - 1) B := ⟨fun _ hx _ hy hxy ↦ by
    rcases Finset.mem_map.mp hx with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b', hb', rfl⟩
    exact hB'.isClique ha' hb' (fun h ↦ hxy (congrArg Subtype.val h)), by simp [B, hB'.card_eq]⟩
  have hAB : Disjoint A B := (Finset.disjoint_map emb).mpr hAB'
  have hAX : Disjoint A X := Finset.disjoint_left.mpr fun _ ha hx ↦ by
    rcases Finset.mem_map.mp ha with ⟨a', _, rfl⟩
    simp only [X, Finset.mem_image] at hx
    rcases hx with ⟨i, _, hi⟩
    exact a'.2 ⟨i, hi⟩
  have hBX : Disjoint B X := Finset.disjoint_left.mpr fun _ hb hx ↦ by
    rcases Finset.mem_map.mp hb with ⟨b', _, rfl⟩
    simp only [X, Finset.mem_image] at hx
    rcases hx with ⟨i, _, hi⟩
    exact b'.2 ⟨i, hi⟩
  have hX_clq : G.IsClique (X : Set V) := fun u hu v hv huv ↦ by
    by_contra hnuv
    have huA : u ∉ A := Finset.disjoint_right.mp hAX hu
    have hvA : v ∉ A := Finset.disjoint_right.mp hAX hv
    have huB : u ∉ B := Finset.disjoint_right.mp hBX hu
    have hvB : v ∉ B := Finset.disjoint_right.mp hBX hv
    let badA := A.filter (G.Adj u ·) ∪ A.filter (G.Adj v ·) ∪
      ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).image (Prod.fst : V × V → V)
    have hltA : #badA < #A := by
      have h1 : #(A.filter (G.Adj u ·) ∪ A.filter (G.Adj v ·) ∪
          ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).image (Prod.fst : V × V → V)) ≤ 1 + 1 + 1 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
          (Nat.add_le_add
            (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hA huA)
            (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hA hvA)))
          (Finset.card_image_le.trans
            (clique_pair_cross_edges_le_one (by omega) hcyc hA hB hAB)))
      dsimp only [badA]; rw [hA.card_eq]; omega
    obtain ⟨a, haA, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hltA
    simp only [badA, Finset.mem_union, Finset.mem_filter, haA, true_and, Finset.mem_image,
      Finset.mem_product, Prod.exists, not_or, not_exists, not_and] at ha_not
    let badB := B.filter (G.Adj u ·) ∪ B.filter (G.Adj v ·)
    have hltB : #badB < #B := by
      have h1 := (Finset.card_union_le (B.filter (G.Adj u ·)) (B.filter (G.Adj v ·))).trans
        (Nat.add_le_add
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hB huB)
          (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc hB hvB))
      dsimp only [badB]; rw [hB.card_eq]; omega
    obtain ⟨b, hbB, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hltB
    simp only [badB, Finset.mem_union, Finset.mem_filter, hbB, true_and, not_or] at hb_not
    exact not_indep4_vtx hind huv (fun h ↦ huA (h ▸ haA)) (fun h ↦ huB (h ▸ hbB))
      (fun h ↦ hvA (h ▸ haA)) (fun h ↦ hvB (h ▸ hbB))
      (fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hbB))
      hnuv ha_not.1.1 hb_not.1 ha_not.1.2 hb_not.2 (fun h ↦ ha_not.2 a b ⟨⟨haA, hbB⟩, h⟩ rfl)
  rw [containsDisjointCliques_iff]
  refine ⟨![A, B, X], fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; exacts [hA, hB, ⟨hX_clq, hX_c⟩]
  · fin_cases i <;> fin_cases j <;> dsimp
    all_goals first
      | exact absurd rfl hij | exact hAB | exact hAX | exact hBX
      | exact hAB.symm | exact hAX.symm | exact hBX.symm

private lemma ramsey_k4_upper_of_3K {n : ℕ} (hn : 6 ≤ n)
    (h3K : ∀ {G : SimpleGraph (Fin (3 * (n - 1)))},
      (cycleGraph n).Free G → G.IndepSetFree 4 → ContainsDisjointCliques G 3 (n - 1)) :
    edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 4)) ≤ 3 * n - 2 := by
  rw [edgeRamseyNumber₂_le_iff]; by_contra hnot
  obtain ⟨G, hcyc, hind⟩ := not_isEdgeRamsey₂_top_iff_exists.mp hnot
  classical
  let v : Fin (3 * n - 2) := ⟨0, by omega⟩
  let S : Finset (Fin (3 * n - 2)) := ({v} : Finset _)ᶜ
  have hScard : Fintype.card (S : Set (Fin (3 * n - 2))) = 3 * (n - 1) :=
    (Fintype.card_coe S).trans (by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega)
  let eS : S ≃ Fin (3 * (n - 1)) := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hScard)
  have hS3K : ContainsDisjointCliques (G.induce (S : Set (Fin (3 * n - 2)))) 3 (n - 1) :=
    (containsDisjointCliques_iff_of_iso (Iso.map eS (G.induce (S : Set _))) 3 (n - 1)).mpr
      (h3K (fun ⟨g⟩ ↦ hcyc ⟨(Copy.induce G (S : Set _)).comp
        ((Iso.map eS _).symm.toEmbedding.toCopy.comp g)⟩)
        (fun T hT ↦ (hind.induce _) (T.map eS.symm.toEmbedding) ⟨fun a ha b hb hab hadj ↦ by
          rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
          rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
          exact hT.isIndepSet ha' hb' (fun h ↦ hab (congrArg eS.symm h))
            ((Iso.map eS _).symm.map_adj_iff.mp hadj), by simp [hT.card_eq]⟩))
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp hS3K
  let emb : (S : Set (Fin (3 * n - 2))) ↪ Fin (3 * n - 2) := ⟨Subtype.val, Subtype.val_injective⟩
  let K : Fin 3 → Finset (Fin (3 * n - 2)) := fun i ↦ (f i).map emb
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
  let badPair (i j : Fin 3) : Finset (Fin (3 * n - 2)) :=
    ((K i ×ˢ K j).filter fun p ↦ G.Adj p.1 p.2).image Prod.fst
  have hbad_le : ∀ {i j}, i ≠ j → #(badPair i j) ≤ 1 := fun {i j} hij ↦
    Finset.card_image_le.trans (clique_pair_cross_edges_le_one (by omega) hcyc
      (hK_clq i) (hK_clq j) (hK_disj i j hij))
  let B₀ := ((K 0).filter (G.Adj v ·)) ∪ badPair 0 1 ∪ badPair 0 2
  obtain ⟨a₀, ha₀, ha₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add
        (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc (hK_clq 0) (hv_notK 0))
        (hbad_le (by decide : (0 : Fin 3) ≠ 1)))) (hbad_le (by decide : (0 : Fin 3) ≠ 2)))
    dsimp only [B₀]; rw [(hK_clq 0).card_eq]; omega : #B₀ < #(K 0))
  simp only [B₀, Finset.mem_union, Finset.mem_filter, ha₀, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at ha₀_not
  let B₁ := ((K 1).filter (G.Adj v ·)) ∪ badPair 1 2
  obtain ⟨a₁, ha₁, ha₁_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := (Finset.card_union_le _ _).trans (Nat.add_le_add
      (clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc (hK_clq 1) (hv_notK 1))
      (hbad_le (by decide : (1 : Fin 3) ≠ 2)))
    dsimp only [B₁]; rw [(hK_clq 1).card_eq]; omega : #B₁ < #(K 1))
  simp only [B₁, Finset.mem_union, Finset.mem_filter, ha₁, true_and, Finset.mem_image,
    Finset.mem_product, Prod.exists, not_or, not_exists, not_and, badPair] at ha₁_not
  obtain ⟨a₂, ha₂, ha₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by
    have := clique_single_neighbor_le_one_of_cycleGraph_free (by omega) hcyc (hK_clq 2) (hv_notK 2)
    rw [(hK_clq 2).card_eq]; omega : #((K 2).filter (G.Adj v ·)) < #(K 2))
  simp only [Finset.mem_filter, ha₂, true_and] at ha₂_not
  exact not_indep4_vtx hind (fun (h : v = a₀) ↦ hv_notK 0 (h ▸ ha₀))
    (fun (h : v = a₁) ↦ hv_notK 1 (h ▸ ha₁)) (fun (h : v = a₂) ↦ hv_notK 2 (h ▸ ha₂))
    (fun (h : a₀ = a₁) ↦ Finset.disjoint_left.mp (hK_disj 0 1 (by decide)) ha₀ (h ▸ ha₁))
    (fun (h : a₀ = a₂) ↦ Finset.disjoint_left.mp (hK_disj 0 2 (by decide)) ha₀ (h ▸ ha₂))
    (fun (h : a₁ = a₂) ↦ Finset.disjoint_left.mp (hK_disj 1 2 (by decide)) ha₁ (h ▸ ha₂))
    ha₀_not.1.1 ha₁_not.1 ha₂_not (fun h ↦ ha₀_not.1.2 a₀ a₁ ⟨⟨ha₀, ha₁⟩, h⟩ rfl)
    (fun h ↦ ha₀_not.2 a₀ a₂ ⟨⟨ha₀, ha₂⟩, h⟩ rfl) (fun h ↦ ha₁_not.2 a₁ a₂ ⟨⟨ha₁, ha₂⟩, h⟩ rfl)

private lemma ramsey_k4_and_3K_ind (m : ℕ) :
    edgeRamseyNumber₂ (cycleGraph (m + 5)) (⊤ : SimpleGraph (Fin 4)) = 3 * (m + 5) - 2 ∧
      (∀ {G : SimpleGraph (Fin (3 * ((m + 5) - 1)))},
        (cycleGraph (m + 5)).Free G → G.IndepSetFree 4 →
        ContainsDisjointCliques G 3 ((m + 5) - 1)) := by
  induction m with
  | zero =>
    refine ⟨by simpa using edgeRamseyNumber₂_cycleGraph_five_top_four, fun hcyc hind ↦ ?_⟩
    exact exists_containsDisjointCliques_3K4_of_twelve (by simp) hcyc hind
  | succ m ih =>
    have h3K : ∀ {G : SimpleGraph (Fin (3 * ((m + 6) - 1)))},
        (cycleGraph (m + 6)).Free G → G.IndepSetFree 4 →
        ContainsDisjointCliques G 3 ((m + 6) - 1) := fun hcyc hind ↦
      exists_3K_step (by omega) (by simp) hcyc hind (by simpa using ih.1)
    have hr := le_antisymm (ramsey_k4_upper_of_3K (by omega) h3K)
      (three_mul_sub_two_le_edgeRamseyNumber₂_cycleGraph_top_four (by omega))
    exact ⟨hr, h3K⟩

/-- Every `(C_n, I_4)`-free graph (`n ≥ 5`) on `3 * (n - 1)` vertices contains `3K_{n-1}`. -/
theorem containsDisjointCliques_3_of_cycleGraph_free_indepSetFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} (hn : 5 ≤ n) (hcard : Fintype.card V = 3 * (n - 1))
    (hcyc : (cycleGraph n).Free G) (hind : G.IndepSetFree 4) :
    ContainsDisjointCliques G 3 (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  let e : V ≃ Fin (3 * ((m + 5) - 1)) := Fintype.equivOfCardEq (by simp [hcard])
  have hcyc' : (cycleGraph (m + 5)).Free (G.map e.toEmbedding) :=
    fun ⟨f⟩ ↦ hcyc ⟨(Iso.map e G).symm.toEmbedding.toCopy.comp f⟩
  have hind' : (G.map e.toEmbedding).IndepSetFree 4 := fun S hS ↦ by
    refine hind (S.map e.symm.toEmbedding) ⟨fun a ha b hb hab hadj ↦ ?_, by simp [hS.card_eq]⟩
    rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
    exact hS.isIndepSet ha' hb' (fun h ↦ hab (congrArg e.symm h))
      ((Iso.map e G).symm.map_adj_iff.mp hadj)
  exact (containsDisjointCliques_iff_of_iso (Iso.map e G) 3 ((m + 5) - 1)).mpr
    ((ramsey_k4_and_3K_ind m).2 hcyc' hind')

/-- Exact Ramsey number $r(C_n, K_4) = 3n - 2$ for all `n ≥ 4`. -/
theorem edgeRamseyNumber₂_cycleGraph_top_four {n : ℕ} (hn : 4 ≤ n) :
    edgeRamseyNumber₂ (cycleGraph n) (⊤ : SimpleGraph (Fin 4)) = 3 * n - 2 := by
  rcases (by omega : n = 4 ∨ 5 ≤ n) with rfl | hn5
  · simpa using edgeRamseyNumber₂_cycleGraph_four_top_four
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact (ramsey_k4_and_3K_ind m).1

/-! ### 4. Classification of 15-Vertex $(C_6, I_4)$-Free Graphs (`lemma4`) -/

private def pack3Blocks5 {V : Type*} (a b c : Fin 5 → V) (i : Fin 15) : V :=
  if h0 : i.val < 5 then a ⟨i.val, h0⟩
  else if h1 : i.val < 10 then b ⟨i.val - 5, by omega⟩ else c ⟨i.val - 10, by omega⟩

private lemma cross_edge_iff_of_adj_5 {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 6).Free G) {A B : Finset V} (hA : G.IsNClique 5 A)
    (hB : G.IsNClique 5 B) (hAB : Disjoint A B) {a b : Fin 5 → V}
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (ha_mem : ∀ i, a i ∈ A) (hb_mem : ∀ i, b i ∈ B) {i₀ j₀ : Fin 5}
    (hadj : G.Adj (a i₀) (b j₀)) (i j : Fin 5) :
    G.Adj (a i) (b j) ↔ true = true ∧ i = i₀ ∧ j = j₀ :=
  ⟨fun h ↦ by
    obtain ⟨h1, h2⟩ := clique_pair_cross_edge_unique (n := 6) (by omega) hcyc hA hB hAB
      (ha_mem i) (ha_mem i₀) (hb_mem j) (hb_mem j₀) h hadj
    exact ⟨rfl, ha_inj h1, hb_inj h2⟩, fun ⟨_, hi, hj⟩ ↦ hi ▸ hj ▸ hadj⟩

private lemma cross_edge_iff_false_5 {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {a b : Fin 5 → V} (ha_mem : ∀ i, a i ∈ A) (hb_mem : ∀ i, b i ∈ B)
    (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) (i j : Fin 5) :
    G.Adj (a i) (b j) ↔ false = true ∧ i = (0 : Fin 5) ∧ j = (0 : Fin 5) :=
  ⟨fun h ↦ False.elim (hno _ (ha_mem i) _ (hb_mem j) h), fun ⟨h, _⟩ ↦ by cases h⟩

private def crossBool15 (e01 : Bool) (a₀₁ b₀₁ : Fin 5)
    (e12 : Bool) (b₁₂ c₁₂ : Fin 5) (e02 : Bool) (a₀₂ c₀₂ : Fin 5) (i j : Fin 15) : Bool :=
  if i.val / 5 = 0 ∧ j.val / 5 = 1 then e01 && decide (i.val = a₀₁.val ∧ j.val = 5 + b₀₁.val)
  else if i.val / 5 = 1 ∧ j.val / 5 = 0 then e01 && decide (j.val = a₀₁.val ∧ i.val = 5 + b₀₁.val)
  else if i.val / 5 = 1 ∧ j.val / 5 = 2 then
    e12 && decide (i.val = 5 + b₁₂.val ∧ j.val = 10 + c₁₂.val)
  else if i.val / 5 = 2 ∧ j.val / 5 = 1 then
    e12 && decide (j.val = 5 + b₁₂.val ∧ i.val = 10 + c₁₂.val)
  else if i.val / 5 = 0 ∧ j.val / 5 = 2 then
    e02 && decide (i.val = a₀₂.val ∧ j.val = 10 + c₀₂.val)
  else if i.val / 5 = 2 ∧ j.val / 5 = 0 then
    e02 && decide (j.val = a₀₂.val ∧ i.val = 10 + c₀₂.val)
  else false

private def r15Cross (k : Fin 5) : Fin 15 → Fin 15 → Bool :=
  match k.val with
  | 0 => crossBool15 true 0 0 true 0 0 false 0 0
  | 1 => crossBool15 true 0 0 true 1 0 false 0 0
  | 2 => crossBool15 true 0 0 true 0 0 true 0 0
  | 3 => crossBool15 true 0 0 false 0 0 false 0 0
  | _ => crossBool15 false 0 0 false 0 0 false 0 0

private lemma R15_adj_iff_r15Cross :
    ∀ k : Fin 5, ∀ i j : Fin 15,
      (R15 k).Adj i j ↔ (i ≠ j ∧ i.val / 5 = j.val / 5) ∨ r15Cross k i j = true := by decide

private lemma iso_R15_of_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 15) {A B C : Finset V} (hA : G.IsNClique 5 A)
    (hB : G.IsNClique 5 B) (hC : G.IsNClique 5 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {a b c : Fin 5 → V} (hai : Function.Injective a)
    (hbi : Function.Injective b) (hci : Function.Injective c) (ham : ∀ i, a i ∈ A)
    (hbm : ∀ i, b i ∈ B) (hcm : ∀ i, c i ∈ C) (k : Fin 5) {e01 e12 e02 : Bool}
    {a₀₁ b₀₁ b₁₂ c₁₂ a₀₂ c₀₂ : Fin 5}
    (hspec : r15Cross k = crossBool15 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂)
    (hab : ∀ i j : Fin 5, G.Adj (a i) (b j) ↔ e01 = true ∧ i = a₀₁ ∧ j = b₀₁)
    (hbc : ∀ i j : Fin 5, G.Adj (b i) (c j) ↔ e12 = true ∧ i = b₁₂ ∧ j = c₁₂)
    (hac : ∀ i j : Fin 5, G.Adj (a i) (c j) ↔ e02 = true ∧ i = a₀₂ ∧ j = c₀₂) :
    Nonempty (G ≃g R15 k) := by
  let f := pack3Blocks5 a b c
  have disj_ne : ∀ {X Y : Finset V}, Disjoint X Y → ∀ {x y}, x ∈ X → y ∈ Y → x ≠ y :=
    fun h _ _ hx hy heq ↦ Finset.disjoint_left.mp h hx (heq ▸ hy)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    dsimp only [f, pack3Blocks5] at hij; split_ifs at hij
    all_goals first
      | exact Fin.ext (by have := congrArg Fin.val (hai hij); simp at this; omega)
      | exact Fin.ext (by have := congrArg Fin.val (hbi hij); simp at this; omega)
      | exact Fin.ext (by have := congrArg Fin.val (hci hij); simp at this; omega)
      | exact absurd hij (disj_ne hAB (ham _) (hbm _))
      | exact absurd hij.symm (disj_ne hAB (ham _) (hbm _))
      | exact absurd hij (disj_ne hAC (ham _) (hcm _))
      | exact absurd hij.symm (disj_ne hAC (ham _) (hcm _))
      | exact absurd hij (disj_ne hBC (hbm _) (hcm _))
      | exact absurd hij.symm (disj_ne hBC (hbm _) (hcm _))
  let e : Fin 15 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩)
  refine ⟨Iso.symm ⟨e, fun {i j} ↦ ?_⟩⟩
  rw [iff_comm]; change (R15 k).Adj i j ↔ G.Adj (f i) (f j)
  suffices h : ∀ p q : Fin 15, p.val / 5 ≤ q.val / 5 → ((R15 k).Adj p q ↔ G.Adj (f p) (f q)) by
    rcases le_or_gt (i.val / 5) (j.val / 5) with hle | hgt
    exacts [h i j hle, ((R15 k).adj_comm _ _).trans ((h j i hgt.le).trans (G.adj_comm _ _))]
  intro p q hpq; rw [R15_adj_iff_r15Cross k, hspec]
  have hf0 (r : Fin 15) (hr : r.val < 5) : f r = a ⟨r.val, hr⟩ := by
    simp only [f, pack3Blocks5, hr, dite_true]
  have hf1 (r : Fin 15) (h0 : ¬ r.val < 5) (hr : r.val < 10) :
      f r = b ⟨r.val - 5, by omega⟩ := by
    simp only [f, pack3Blocks5, h0, hr, dite_true, dite_false]
  have hf2 (r : Fin 15) (h0 : ¬ r.val < 5) (h1 : ¬ r.val < 10) :
      f r = c ⟨r.val - 10, by omega⟩ := by simp only [f, pack3Blocks5, h0, h1, dite_false]
  have hsame : ∀ {S : Finset V}, G.IsClique (S : Set V) → f p ∈ S → f q ∈ S →
      p.val / 5 = q.val / 5 →
      ((p ≠ q ∧ p.val / 5 = q.val / 5) ∨
        crossBool15 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂ p q = true ↔ G.Adj (f p) (f q)) :=
    fun hS hp fq hpqd ↦ by
      have hcb : crossBool15 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂ p q = false := by
        dsimp only [crossBool15]; split_ifs <;> first | rfl | omega
      rw [hcb]
      exact ⟨fun h ↦ hS hp fq (hf_inj.ne (h.resolve_right Bool.false_ne_true).1),
        fun hadj ↦ Or.inl ⟨fun h ↦ G.ne_of_adj hadj (by rw [h]), hpqd⟩⟩
  have hk : ∀ {u v : V}, p.val / 5 ≠ q.val / 5 →
      (crossBool15 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂ p q = true ↔ G.Adj u v) →
      ((p ≠ q ∧ p.val / 5 = q.val / 5) ∨
        crossBool15 e01 a₀₁ b₀₁ e12 b₁₂ c₁₂ e02 a₀₂ c₀₂ p q = true ↔ G.Adj u v) :=
    fun hnd hc ↦ ⟨fun h ↦ hc.mp (h.resolve_left fun h1 ↦ hnd h1.2), fun h ↦ Or.inr (hc.mpr h)⟩
  rcases (by omega : p.val < 5 ∨ (5 ≤ p.val ∧ p.val < 10) ∨ 10 ≤ p.val) with hp0 | hp1 | hp2 <;>
    rcases (by omega : q.val < 5 ∨ (5 ≤ q.val ∧ q.val < 10) ∨ 10 ≤ q.val) with hq0 | hq1 | hq2 <;>
    try omega
  · exact hsame hA.isClique (hf0 p hp0 ▸ ham _) (hf0 q hq0 ▸ ham _) (by omega)
  · rw [hf0 p hp0, hf1 q (by omega) hq1.2]
    refine hk (by omega) ?_
    dsimp only [crossBool15]; split_ifs <;> (try omega)
    rw [hab ⟨p.val, hp0⟩ ⟨q.val - 5, by omega⟩, Fin.ext_iff, Fin.ext_iff]
    dsimp; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
  · rw [hf0 p hp0, hf2 q (by omega) (by omega)]
    refine hk (by omega) ?_
    dsimp only [crossBool15]; split_ifs <;> (try omega)
    rw [hac ⟨p.val, hp0⟩ ⟨q.val - 10, by omega⟩, Fin.ext_iff, Fin.ext_iff]
    dsimp; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
  · exact hsame hB.isClique (hf1 p (by omega) hp1.2 ▸ hbm _)
      (hf1 q (by omega) hq1.2 ▸ hbm _) (by omega)
  · rw [hf1 p (by omega) hp1.2, hf2 q (by omega) (by omega)]
    refine hk (by omega) ?_
    dsimp only [crossBool15]; split_ifs <;> (try omega)
    rw [hbc ⟨p.val - 5, by omega⟩ ⟨q.val - 10, by omega⟩, Fin.ext_iff, Fin.ext_iff]
    dsimp; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, by omega⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, by omega⟩⟩
  · exact hsame hC.isClique (hf2 p (by omega) (by omega) ▸ hcm _)
      (hf2 q (by omega) (by omega) ▸ hcm _) (by omega)

private lemma exists_enum5_any {V : Type*} {S : Finset V} (hS : #S = 5) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i, f i ∈ S :=
  let e := S.equivFinOfCardEq hS
  ⟨Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, fun i ↦ (e.symm i).2⟩

private lemma exists_enum5_one {V : Type*} {S : Finset V} (hS : #S = 5) (i₀ : Fin 5)
    {x : V} (hx : x ∈ S) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ f i₀ = x :=
  let e := S.equivFinOfCardEq hS; let σ := Equiv.swap i₀ (e ⟨x, hx⟩)
  ⟨Subtype.val ∘ e.symm ∘ σ, Subtype.val_injective.comp (e.symm.injective.comp σ.injective),
    fun i ↦ (e.symm (σ i)).2, by simp [σ]⟩

private lemma exists_enum5_two {V : Type*} {S : Finset V} (hS : #S = 5)
    {i₀ i₁ : Fin 5} (hi : i₀ ≠ i₁) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ∃ f : Fin 5 → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ f i₀ = x ∧ f i₁ = y := by
  obtain ⟨g, hgi, hgm, hg0⟩ := exists_enum5_one hS i₀ hx
  have hbij : Function.Bijective fun i : Fin 5 ↦ (⟨g i, hgm i⟩ : S) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hgi (congrArg Subtype.val h), by simp [hS]⟩
  obtain ⟨j, hj⟩ := hbij.surjective ⟨y, hy⟩; let σ := Equiv.swap i₁ j
  have h0j : i₀ ≠ j := fun h ↦ hxy (hg0 ▸ h ▸ congrArg Subtype.val hj)
  exact ⟨g ∘ σ, hgi.comp σ.injective, fun i ↦ hgm _,
    by simp only [Function.comp_apply, σ, Equiv.swap_apply_of_ne_of_ne hi h0j, hg0],
    by simp only [Function.comp_apply, σ, Equiv.swap_apply_left]; exact congrArg Subtype.val hj⟩

private lemma exists_two_more_in_k5 {V : Type*} {C : Finset V} {c₁ c₂ : V}
    (hC : #C = 5) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    ∃ c₃ ∈ C, ∃ c₄ ∈ C, c₃ ≠ c₁ ∧ c₃ ≠ c₂ ∧ c₄ ≠ c₁ ∧ c₄ ≠ c₂ ∧ c₃ ≠ c₄ := by
  classical
  have hc3 : 3 ≤ #((C.erase c₁).erase c₂) := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩),
      Finset.card_erase_of_mem hc₁, hC]
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ #((C.erase c₁).erase c₂))
  obtain ⟨c₃, c₄, h34, hTeq⟩ := Finset.card_eq_two.mp hT
  have hm3 := Finset.mem_erase.mp (hTS (hTeq ▸ Finset.mem_insert_self c₃ {c₄}))
  have hm4 := Finset.mem_erase.mp
    (hTS (hTeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₄)))
  have hm3' := Finset.mem_erase.mp hm3.2; have hm4' := Finset.mem_erase.mp hm4.2
  exact ⟨c₃, hm3'.2, c₄, hm4'.2, hm3'.1, hm3.1, hm4'.1, hm4.1, h34⟩

private lemma lemma4_two_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 15) (hcyc : (cycleGraph 6).Free G) {A B C : Finset V}
    (hA : G.IsNClique 5 A) (hB : G.IsNClique 5 B) (hC : G.IsNClique 5 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ b₀₁ b₁₂ c₁₂ : V} (ha : a₀₁ ∈ A)
    (hb1 : b₀₁ ∈ B) (hb2 : b₁₂ ∈ B) (hc : c₁₂ ∈ C) (hab : G.Adj a₀₁ b₀₁) (hbc : G.Adj b₁₂ c₁₂)
    (hnoAC : ∀ x ∈ A, ∀ z ∈ C, ¬ G.Adj x z) : ∃ k : Fin 5, Nonempty (G ≃g R15 k) := by
  obtain ⟨a, hai, ham, ha0⟩ := exists_enum5_one hA.card_eq 0 ha
  obtain ⟨c, hci, hcm, hc0⟩ := exists_enum5_one hC.card_eq 0 hc
  by_cases hbeq : b₀₁ = b₁₂
  · subst hbeq; obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum5_one hB.card_eq 0 hb1
    exact ⟨0, iso_R15_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 0 rfl
      (cross_edge_iff_of_adj_5 hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj_5 hcyc hB hC hBC hbi hci hbm hcm (hb0 ▸ hc0 ▸ hbc))
      (cross_edge_iff_false_5 ham hcm hnoAC)⟩
  · obtain ⟨b, hbi, hbm, hb0, hb1'⟩ :=
      exists_enum5_two hB.card_eq (by decide : (0 : Fin 5) ≠ 1) hb1 hb2 hbeq
    exact ⟨1, iso_R15_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 1 rfl
      (cross_edge_iff_of_adj_5 hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj_5 hcyc hB hC hBC hbi hci hbm hcm (hb1' ▸ hc0 ▸ hbc))
      (cross_edge_iff_false_5 ham hcm hnoAC)⟩

private lemma not_c6_three_two_eq {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 6).Free G) {A B C : Finset V} (hC : G.IsNClique 5 C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {a b c₁ c₂ : V} (ha : a ∈ A) (hb : b ∈ B) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hc12 : c₁ ≠ c₂)
    (hab : G.Adj a b) (hbc : G.Adj b c₁) (hac : G.Adj a c₂) : False := by
  have disj : ∀ {X Y : Finset V}, Disjoint X Y → ∀ {x y}, x ∈ X → y ∈ Y → x ≠ y :=
    fun h _ _ hx hy heq ↦ Finset.disjoint_left.mp h hx (heq ▸ hy)
  obtain ⟨c₃, hc₃, c₄, hc₄, h31, h32, h41, h42, h34⟩ :=
    exists_two_more_in_k5 hC.card_eq hc₁ hc₂ hc12
  exact not_c6 hcyc (disj hAB ha hb) (disj hAC ha hc₁) (disj hAC ha hc₃) (disj hAC ha hc₄)
    (disj hAC ha hc₂) (disj hBC hb hc₁) (disj hBC hb hc₃) (disj hBC hb hc₄) (disj hBC hb hc₂)
    h31.symm h41.symm hc12 h34 h32 h42
    hab hbc (hC.isClique hc₁ hc₃ h31.symm) (hC.isClique hc₃ hc₄ h34)
    (hC.isClique hc₄ hc₂ h42) hac.symm

private lemma not_c6_three_one_eq {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 6).Free G) {A B C : Finset V} (hB : G.IsNClique 5 B)
    (hC : G.IsNClique 5 C) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {a b₁ b₂ c₁ c₂ : V} (ha : a ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hc₁ : c₁ ∈ C)
    (hc₂ : c₂ ∈ C) (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂) (hab : G.Adj a b₁) (hbc : G.Adj b₂ c₁)
    (hac : G.Adj a c₂) : False := by
  have disj : ∀ {X Y : Finset V}, Disjoint X Y → ∀ {x y}, x ∈ X → y ∈ Y → x ≠ y :=
    fun h _ _ hx hy heq ↦ Finset.disjoint_left.mp h hx (heq ▸ hy)
  obtain ⟨c₃, hc₃, _, _, h31, h32, _, _, _⟩ :=
    exists_two_more_in_k5 hC.card_eq hc₁ hc₂ hc12
  exact not_c6 hcyc (disj hAB ha hb₁) (disj hAB ha hb₂) (disj hAC ha hc₁) (disj hAC ha hc₃)
    (disj hAC ha hc₂) hb12 (disj hBC hb₁ hc₁) (disj hBC hb₁ hc₃) (disj hBC hb₁ hc₂)
    (disj hBC hb₂ hc₁) (disj hBC hb₂ hc₃) (disj hBC hb₂ hc₂) h31.symm hc12 h32
    hab (hB.isClique hb₁ hb₂ hb12) hbc (hC.isClique hc₁ hc₃ h31.symm)
    (hC.isClique hc₃ hc₂ h32) hac.symm

private lemma not_c6_three_none_eq {V : Type*} {G : SimpleGraph V}
    (hcyc : (cycleGraph 6).Free G) {A B C : Finset V} (hA : G.IsNClique 5 A)
    (hB : G.IsNClique 5 B) (hC : G.IsNClique 5 C) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {a₁ a₂ b₁ b₂ c₁ c₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (ha12 : a₁ ≠ a₂)
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂) (hab : G.Adj a₁ b₁) (hbc : G.Adj b₂ c₁)
    (hac : G.Adj a₂ c₂) : False := by
  have disj : ∀ {X Y : Finset V}, Disjoint X Y → ∀ {x y}, x ∈ X → y ∈ Y → x ≠ y :=
    fun h _ _ hx hy heq ↦ Finset.disjoint_left.mp h hx (heq ▸ hy)
  exact not_c6 hcyc (disj hAB ha₁ hb₁) (disj hAB ha₁ hb₂) (disj hAC ha₁ hc₁) (disj hAC ha₁ hc₂)
    ha12 hb12 (disj hBC hb₁ hc₁) (disj hBC hb₁ hc₂) (disj hAB ha₂ hb₁).symm
    (disj hBC hb₂ hc₁) (disj hBC hb₂ hc₂) (disj hAB ha₂ hb₂).symm hc12
    (disj hAC ha₂ hc₁).symm (disj hAC ha₂ hc₂).symm
    hab (hB.isClique hb₁ hb₂ hb12) hbc (hC.isClique hc₁ hc₂ hc12) hac.symm
    (hA.isClique ha₂ ha₁ ha12.symm)

private lemma lemma4_three_cross {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 15) (hcyc : (cycleGraph 6).Free G) {A B C : Finset V}
    (hA : G.IsNClique 5 A) (hB : G.IsNClique 5 B) (hC : G.IsNClique 5 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ a₀₂ b₀₁ b₁₂ c₀₂ c₁₂ : V} (ha1 : a₀₁ ∈ A)
    (ha2 : a₀₂ ∈ A) (hb1 : b₀₁ ∈ B) (hb2 : b₁₂ ∈ B) (hc2 : c₀₂ ∈ C) (hc1 : c₁₂ ∈ C)
    (hab : G.Adj a₀₁ b₀₁) (hbc : G.Adj b₁₂ c₁₂) (hac : G.Adj a₀₂ c₀₂) :
    ∃ k : Fin 5, Nonempty (G ≃g R15 k) := by
  by_cases ha : a₀₁ = a₀₂ <;> by_cases hb : b₀₁ = b₁₂ <;> by_cases hc : c₀₂ = c₁₂
  · obtain ⟨a, hai, ham, ha0⟩ := exists_enum5_one hA.card_eq 0 ha1
    obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum5_one hB.card_eq 0 hb1
    obtain ⟨c, hci, hcm, hc0⟩ := exists_enum5_one hC.card_eq 0 hc2
    exact ⟨2, iso_R15_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 2 rfl
      (cross_edge_iff_of_adj_5 hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
      (cross_edge_iff_of_adj_5 hcyc hB hC hBC hbi hci hbm hcm (hb0 ▸ hc0 ▸ hb ▸ hc ▸ hbc))
      (cross_edge_iff_of_adj_5 hcyc hA hC hAC hai hci ham hcm (ha0 ▸ hc0 ▸ ha ▸ hac))⟩
  · exact (not_c6_three_two_eq hcyc hC hAB hAC hBC ha1 hb1 hc1 hc2 (Ne.symm hc)
      hab (hb ▸ hbc) (ha ▸ hac)).elim
  · exact (not_c6_three_two_eq hcyc hB hAC hAB hBC.symm ha1 hc2 hb2 hb1 (Ne.symm hb)
      (ha ▸ hac) (hc ▸ hbc.symm) hab).elim
  · exact (not_c6_three_one_eq hcyc hB hC hAB hAC hBC ha1 hb1 hb2 hc1 hc2 hb
      (Ne.symm hc) hab hbc (ha ▸ hac)).elim
  · exact (not_c6_three_two_eq hcyc hA hBC hAB.symm hAC.symm hb1 hc1 ha2 ha1 (Ne.symm ha)
      (hb ▸ hbc) (hc ▸ hac.symm) hab.symm).elim
  · exact (not_c6_three_one_eq hcyc hA hC hAB.symm hBC hAC hb1 ha1 ha2 hc2 hc1 ha hc
      hab.symm hac (hb ▸ hbc)).elim
  · exact (not_c6_three_one_eq hcyc hA hB hAC.symm hBC.symm hAB hc2 ha2 ha1 hb1 hb2
      (Ne.symm ha) hb hac.symm hab (hc ▸ hbc.symm)).elim
  · exact (not_c6_three_none_eq hcyc hA hB hC hAB hAC hBC ha1 ha2 hb1 hb2 hc1 hc2
      ha hb (Ne.symm hc) hab hbc hac).elim

private lemma lemma4_ordered {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V = 15) (hcyc : (cycleGraph 6).Free G) {A B C : Finset V}
    (hA : G.IsNClique 5 A) (hB : G.IsNClique 5 B) (hC : G.IsNClique 5 C) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) {a₀₁ b₀₁ : V} (ha : a₀₁ ∈ A) (hb : b₀₁ ∈ B)
    (hab : G.Adj a₀₁ b₀₁) : ∃ k : Fin 5, Nonempty (G ≃g R15 k) := by
  classical
  by_cases h12 : ∃ y ∈ B, ∃ z ∈ C, G.Adj y z
  · rcases h12 with ⟨b₁₂, hb₁₂, c₁₂, hc₁₂, hbc⟩
    by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
    · rcases h02 with ⟨a₀₂, ha₀₂, c₀₂, hc₀₂, hac⟩
      exact lemma4_three_cross hcard hcyc hA hB hC hAB hAC hBC
        ha ha₀₂ hb hb₁₂ hc₀₂ hc₁₂ hab hbc hac
    · push Not at h02
      exact lemma4_two_cross hcard hcyc hA hB hC hAB hAC hBC ha hb hb₁₂ hc₁₂ hab hbc h02
  · push Not at h12
    by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
    · rcases h02 with ⟨a₀₂, ha₀₂, c₀₂, hc₀₂, hac⟩
      exact lemma4_two_cross hcard hcyc hB hA hC hAB.symm hBC hAC hb ha ha₀₂ hc₀₂ hab.symm hac h12
    · push Not at h02
      obtain ⟨a, hai, ham, ha0⟩ := exists_enum5_one hA.card_eq 0 ha
      obtain ⟨b, hbi, hbm, hb0⟩ := exists_enum5_one hB.card_eq 0 hb
      obtain ⟨c, hci, hcm⟩ := exists_enum5_any hC.card_eq
      exact ⟨3, iso_R15_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 3 rfl
        (cross_edge_iff_of_adj_5 hcyc hA hB hAB hai hbi ham hbm (ha0 ▸ hb0 ▸ hab))
        (cross_edge_iff_false_5 hbm hcm h12) (cross_edge_iff_false_5 ham hcm h02)⟩

/-- Every `(C_6, I_4)`-free graph on 15 vertices is isomorphic to `R15 k` (`k : Fin 5`). -/
theorem lemma4 {V : Type*} [Fintype V] {G : SimpleGraph V} (hcard : Fintype.card V = 15)
    (hcyc : (cycleGraph 6).Free G) (hind : G.IndepSetFree 4) :
    ∃ k : Fin 5, Nonempty (G ≃g R15 k) := by
  classical
  obtain ⟨f, hf, hdisj⟩ := containsDisjointCliques_iff.mp
    (containsDisjointCliques_3_of_cycleGraph_free_indepSetFree_four (by omega) hcard hcyc hind)
  let A := f 0; let B := f 1; let C := f 2
  have hA := hf 0; have hB := hf 1; have hC := hf 2
  have hAB := hdisj 0 1 (by decide); have hAC := hdisj 0 2 (by decide)
  have hBC := hdisj 1 2 (by decide)
  by_cases h01 : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y
  · rcases h01 with ⟨x, hx, y, hy, hxy⟩
    exact lemma4_ordered hcard hcyc hA hB hC hAB hAC hBC hx hy hxy
  · by_cases h12 : ∃ y ∈ B, ∃ z ∈ C, G.Adj y z
    · rcases h12 with ⟨y, hy, z, hz, hyz⟩
      exact lemma4_ordered hcard hcyc hB hC hA hBC hAB.symm hAC.symm hy hz hyz
    · by_cases h02 : ∃ x ∈ A, ∃ z ∈ C, G.Adj x z
      · rcases h02 with ⟨x, hx, z, hz, hxz⟩
        exact lemma4_ordered hcard hcyc hA hC hB hAC hAB hBC.symm hx hz hxz
      · push Not at h01 h12 h02
        obtain ⟨a, hai, ham⟩ := exists_enum5_any hA.card_eq
        obtain ⟨b, hbi, hbm⟩ := exists_enum5_any hB.card_eq
        obtain ⟨c, hci, hcm⟩ := exists_enum5_any hC.card_eq
        exact ⟨4, iso_R15_of_cross hcard hA hB hC hAB hAC hBC hai hbi hci ham hbm hcm 4 rfl
          (cross_edge_iff_false_5 ham hbm h01) (cross_edge_iff_false_5 hbm hcm h12)
          (cross_edge_iff_false_5 ham hcm h02)⟩

end

end Papers.arxiv_1901_04802
