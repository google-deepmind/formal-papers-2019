module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerco van Heerdt, Clemens Kupke, Jurriaan
   Rot, Alexandra Silva, "Learning Weighted Automata over Principal Ideal Domains",
   arXiv:1911.04404, https://arxiv.org/abs/1911.04404. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_04404.Algorithm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Solvability, Closedness Strategies (Proposition 1), and Finite Semirings (Example 2)

Formalizes Proposition 1 (`prop:strategy`, `main.tex:696-705`) and Example 2 (weighted languages
over finite semirings, `main.tex:850-863`) of arXiv:1911.04404 ("Learning Weighted Automata over
Principal Ideal Domains" by Gerco van Heerdt, Clemens Kupke, Jurriaan Rot, and Alexandra Silva).

## Main results

* `isLinearSol_iff_isRightLinearSol`: left- and right-linear systems coincide over any commutative
  semiring.
* `uniformClosednessStrategy_iff_isSolvable`: **Proposition 1** (`prop:strategy`,
  `main.tex:696-705`) — existence of a uniform computable closedness strategy for WFA-accepted
  languages over `S` is equivalent to solvability of `S`.
* `closednessStrategyOfSolvable`: constructs a `ClosednessStrategy L` for any language `L` over a
  solvable semiring.
* `finiteSemiring_isSolvable`, `finiteSemiring_progressMeasure`, `finiteSemiring_hankel_acc`,
  `finiteSemiring_termination`: **Example 2** (`main.tex:850-863`), showing Algorithm 1 can be
  instantiated and terminates over every finite semiring.
-/

public section

namespace Papers.arxiv_1911_04404

open Finset

/-! ### Section 4: Proposition 1 (`prop:strategy`) — Solvability vs. Closedness Strategies -/

section Proposition1

variable {S : Type*} [Semiring S]

private theorem zipWith_sum_eq_fin_sum (x : List S) (rows : List (List S)) (i : ℕ)
    (hlen : x.length = rows.length) :
    (List.zipWith (fun c r ↦ c * r.getD i 0) x rows).sum =
      ∑ j : Fin rows.length, x.getD j.1 0 * (rows[j.1]).getD i 0 := by
  induction rows generalizing x with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases x with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.zipWith_cons_cons, List.sum_cons, ih cs hlen]
      change _ = ∑ j : Fin (rs.length + 1), (c :: cs).getD j.1 0 * (r :: rs)[j.1].getD i 0
      rw [Fin.sum_univ_succ]
      simp

private theorem zipWith_comm_sum {R : Type*} [CommSemiring R]
    (x : List R) (rows : List (List R)) (i : ℕ) (hlen : x.length = rows.length) :
    (List.zipWith (fun c r ↦ c * r.getD i 0) x rows).sum =
      (List.zipWith (fun a c ↦ a * c) (rows.map fun r ↦ r.getD i 0) x).sum := by
  induction rows generalizing x with
  | nil => cases x <;> simp
  | cons r rs ih =>
    cases x with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.map_cons, List.zipWith_cons_cons, List.zipWith_cons_cons,
        List.sum_cons, List.sum_cons, ih cs hlen, mul_comm]

/-- Equivalence between left-linear and right-linear systems over any commutative semiring. -/
theorem isLinearSol_iff_isRightLinearSol {R : Type*} [CommSemiring R]
    (rows : List (List R)) (b : List R) (x : List R) :
    let mat := (List.range b.length).map fun i ↦ rows.map fun r ↦ r.getD i 0
    IsLinearSol rows b x ↔ x.length = rows.length ∧ IsRightLinearSol mat b x := by
  intro mat
  rw [isLinearSol_iff, isRightLinearSol_iff]
  have hget : ∀ (i : ℕ) (hi : i < b.length),
      mat.getD i [] = rows.map fun r ↦ r.getD i 0 := by
    intro i hi
    have hlen : i < mat.length := by simp [mat, hi]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    simp [mat]
  constructor
  · rintro ⟨hlen, hcol⟩
    refine ⟨hlen, by simp [mat], fun i hi ↦ ?_⟩
    rw [hget i hi, ← zipWith_comm_sum x rows i hlen]
    exact hcol i hi
  · rintro ⟨hlen, -, hcol⟩
    refine ⟨hlen, fun i hi ↦ ?_⟩
    have hi' := hcol i hi
    rw [hget i hi] at hi'
    rw [zipWith_comm_sum x rows i hlen]
    exact hi'

/-- Computable state-vector step for an `EncodedWFA S`. -/
def encodedStep (e : EncodedWFA S) (v : List S) (a : ℕ) : List S :=
  (List.range e.numStates).map fun q' ↦
    ((List.range e.numStates).map fun q ↦
      v.getD q 0 * ((e.delta.getD q []).getD a []).getD q' 0).sum

/-- Computable word evaluation for an `EncodedWFA S`. -/
def encodedEval (e : EncodedWFA S) (w : List ℕ) : S :=
  if w.all (fun a ↦ decide (a < e.alphaSize)) then
    let initV := (List.range e.numStates).map fun q ↦ e.init.getD q 0
    let finalV := w.foldl (encodedStep e) initV
    ((List.range e.numStates).map fun q ↦ finalV.getD q 0 * e.out.getD q 0).sum
  else
    0

private theorem list_range_sum_eq_fin_sum (n : ℕ) (f : ℕ → S) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem encodedStep_getD (e : EncodedWFA S) (v : List S) (a : ℕ) (ha : a < e.alphaSize)
    (m : Fin e.numStates →₀ S) (hv : ∀ q : Fin e.numStates, v.getD q.1 0 = m q)
    (q' : Fin e.numStates) :
    (encodedStep e v a).getD q'.1 0 = e.toWFA.deltaStep ⟨a, ha⟩ m q' := by
  have hlen : q'.1 < (encodedStep e v a).length := by
    simp [encodedStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp only [Option.getD_some, encodedStep, List.getElem_map, List.getElem_range]
  rw [list_range_sum_eq_fin_sum, WFA.deltaStep_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hv q, EncodedWFA.toWFA_delta]

theorem encodedEval_eq_languageNat (e : EncodedWFA S) (w : List ℕ) :
    encodedEval e w = e.languageNat w := by
  unfold encodedEval
  by_cases hw : ∀ a ∈ w, a < e.alphaSize
  · have hall : w.all (fun a ↦ decide (a < e.alphaSize)) = true :=
      List.all_eq_true.mpr fun a ha ↦ decide_eq_true (hw a ha)
    simp only [hall, ↓reduceIte]
    rw [EncodedWFA.languageNat_of_valid e w hw]
    have hfold : ∀ (u : List ℕ) (hu : ∀ a ∈ u, a < e.alphaSize) (q : Fin e.numStates),
        (u.foldl (encodedStep e)
          ((List.range e.numStates).map fun q ↦ e.init.getD q 0)).getD q.1 0 =
        e.toWFA.reachWord (u.pmap (fun a ha ↦ ⟨a, ha⟩) hu) q := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro hu q
        have hlen : q.1 < ((List.range e.numStates).map fun r ↦ e.init.getD r 0).length := by
          simp [q.2]
        rw [List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        simp [WFA.reachWord_nil, EncodedWFA.toWFA_init]
      | append_singleton u a ih =>
        intro hu q
        have hu' : ∀ c ∈ u, c < e.alphaSize := fun c hc ↦ hu c (by simp [hc])
        have ha : a < e.alphaSize := hu a (by simp)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpmap : (u ++ [a]).pmap (fun c hc ↦ (⟨c, hc⟩ : Fin e.alphaSize)) hu =
            u.pmap (fun c hc ↦ (⟨c, hc⟩ : Fin e.alphaSize)) hu' ++ [⟨a, ha⟩] := by
          simp [List.pmap_append]
        rw [hpmap, WFA.reachWord_append_singleton]
        exact encodedStep_getD e _ a ha _ (ih hu') q
    rw [list_range_sum_eq_fin_sum, WFA.language_eq_out_reachWord, linearise_apply_finset]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hfold w hw q, smul_eq_mul, EncodedWFA.toWFA_out]
  · have hall : w.all (fun a ↦ decide (a < e.alphaSize)) = false := by
      rw [List.all_eq_false]
      push Not at hw
      obtain ⟨a, ha, hge⟩ := hw
      exact ⟨a, ha, by simp [Nat.not_lt.mpr hge]⟩
    simp only [hall, Bool.false_eq_true, ↓reduceIte]
    rw [EncodedWFA.languageNat_of_invalid e w hw]

private theorem computable_encodedStep [Primcodable S] (hOps : ComputableSemiringOps S) :
    Computable (fun p : (EncodedWFA S × List S) × ℕ ↦ encodedStep p.1.1 p.1.2 p.2) := by
  have hNum : Computable (EncodedWFA.numStates (S := S)) := EncodedWFA.computable_numStates
  have hDelta : Computable (EncodedWFA.delta (S := S)) := EncodedWFA.computable_delta
  have hE : Computable (fun p : (EncodedWFA S × List S) × ℕ ↦ p.1.1) :=
    Computable.fst.comp Computable.fst
  let inner : ((EncodedWFA S × List S) × ℕ) × ℕ → ℕ → S := fun x q ↦
    x.1.1.2.getD q 0 * ((x.1.1.1.delta.getD q []).getD x.1.2 []).getD x.2 0
  have hInner : Computable₂ inner := by
    refine Computable₂.mk ?_
    have hv : Computable fun x : (((EncodedWFA S × List S) × ℕ) × ℕ) × ℕ ↦
        x.1.1.1.2.getD x.2 0 :=
      (computable_list_getD (0 : S)).comp
        (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        Computable.snd
    have hd1 : Computable fun x : (((EncodedWFA S × List S) × ℕ) × ℕ) × ℕ ↦
        x.1.1.1.1.delta.getD x.2 [] :=
      (computable_list_getD ([] : List (List S))).comp
        (hDelta.comp (hE.comp (Computable.fst.comp Computable.fst)))
        Computable.snd
    have hd2 : Computable fun x : (((EncodedWFA S × List S) × ℕ) × ℕ) × ℕ ↦
        (x.1.1.1.1.delta.getD x.2 []).getD x.1.1.2 [] :=
      (computable_list_getD ([] : List S)).comp hd1
        (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hd3 : Computable fun x : (((EncodedWFA S × List S) × ℕ) × ℕ) × ℕ ↦
        ((x.1.1.1.1.delta.getD x.2 []).getD x.1.1.2 []).getD x.1.2 0 :=
      (computable_list_getD (0 : S)).comp hd2 (Computable.snd.comp Computable.fst)
    exact hOps.mul_computable.comp hv hd3
  let entry : ((EncodedWFA S × List S) × ℕ) → ℕ → S := fun p q' ↦
    ((List.range p.1.1.numStates).map fun q ↦ inner (p, q') q).sum
  have hEntry : Computable₂ entry := by
    refine Computable₂.mk ?_
    exact (computable_list_sum hOps).comp
      (computable_list_map
        (Primrec.list_range.to_comp.comp (hNum.comp (hE.comp Computable.fst))) hInner)
  exact computable_list_map (Primrec.list_range.to_comp.comp (hNum.comp hE)) hEntry

theorem computable_encodedEval [Primcodable S] (hOps : ComputableSemiringOps S) :
    Computable₂ (encodedEval (S := S)) := by
  have hAlpha : Computable (EncodedWFA.alphaSize (S := S)) := EncodedWFA.computable_alphaSize
  have hNum : Computable (EncodedWFA.numStates (S := S)) := EncodedWFA.computable_numStates
  have hInit : Computable (EncodedWFA.init (S := S)) := EncodedWFA.computable_init
  have hOut : Computable (EncodedWFA.out (S := S)) := EncodedWFA.computable_out
  have hCond : Computable fun p : EncodedWFA S × List ℕ ↦
      p.2.all fun a ↦ decide (a < p.1.alphaSize) := by
    refine computable_list_all Computable.snd ?_
    refine Computable₂.mk ?_
    exact computable_decide_lt.comp Computable.snd
      (hAlpha.comp (Computable.fst.comp Computable.fst))
  let initV : EncodedWFA S × List ℕ → List S := fun p ↦
    (List.range p.1.numStates).map fun q ↦ p.1.init.getD q 0
  have hInitV : Computable initV := by
    refine computable_list_map (Primrec.list_range.to_comp.comp (hNum.comp Computable.fst)) ?_
    refine Computable₂.mk ?_
    exact (computable_list_getD (0 : S)).comp
      (hInit.comp (Computable.fst.comp Computable.fst)) Computable.snd
  let finalV : EncodedWFA S × List ℕ → List S := fun p ↦
    p.2.foldl (encodedStep p.1) (initV p)
  have hFinalV : Computable finalV := by
    let fstep : (EncodedWFA S × List ℕ) → List S × ℕ → List S := fun p q ↦
      encodedStep p.1 q.1 q.2
    have hfstep : Computable₂ fstep := by
      have h1 : Computable fun x : (EncodedWFA S × List ℕ) × (List S × ℕ) ↦ x.1.1 :=
        Computable.fst.comp Computable.fst
      have h2 : Computable fun x : (EncodedWFA S × List ℕ) × (List S × ℕ) ↦ x.2.1 :=
        Computable.fst.comp Computable.snd
      have h3 : Computable fun x : (EncodedWFA S × List ℕ) × (List S × ℕ) ↦ x.2.2 :=
        Computable.snd.comp Computable.snd
      have h12 : Computable fun x : (EncodedWFA S × List ℕ) × (List S × ℕ) ↦ (x.1.1, x.2.1) :=
        Computable.pair h1 h2
      have h123 : Computable fun x : (EncodedWFA S × List ℕ) × (List S × ℕ) ↦
          ((x.1.1, x.2.1), x.2.2) :=
        Computable.pair h12 h3
      have hstep := Computable.comp (computable_encodedStep hOps) h123
      exact Computable₂.mk (hstep.of_eq fun _ ↦ rfl)
    exact (computable_list_foldl Computable.snd hInitV hfstep).of_eq fun _ ↦ rfl
  let outSum : EncodedWFA S × List ℕ → S := fun p ↦
    ((List.range p.1.numStates).map fun q ↦ (finalV p).getD q 0 * p.1.out.getD q 0).sum
  have hThen : Computable outSum := by
    refine (computable_list_sum hOps).comp ?_
    refine computable_list_map (Primrec.list_range.to_comp.comp (hNum.comp Computable.fst)) ?_
    refine Computable₂.mk ?_
    exact hOps.mul_computable.comp
      ((computable_list_getD (0 : S)).comp (hFinalV.comp Computable.fst) Computable.snd)
      ((computable_list_getD (0 : S)).comp
        (hOut.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  refine Computable₂.mk ?_
  exact (Computable.cond hCond hThen (Computable.const (0 : S))).of_eq fun p ↦ by
    simp only [encodedEval, outSum, finalV, initV, Bool.cond_eq_ite]

/-- Transition entry of `linearSystemWFA rows b`. -/
def linearSystemDeltaEntry (rows : List (List S)) (b : List S) (q a q' : ℕ) : S :=
  let n := rows.length
  if q = 0 then
    if a < n then
      if q' = 4 + a then 1 else 0
    else if a = n then
      if q' = 1 then 1 else 0
    else 0
  else if q = 1 then
    if a = n && q' = 2 then 1 else 0
  else if q = 2 then
    if n + 1 ≤ a && q' = 3 then b.getD (a - (n + 1)) 0 else 0
  else if q = 3 then
    0
  else
    if n + 1 ≤ a && q' = 3 then (rows.getD (q - 4) []).getD (a - (n + 1)) 0 else 0

/-- Encode a finite linear system `(rows, b)` into a finite-support `EncodedWFA S` whose table on
single-letter words `[0], ..., [n]` and `[n+1], ..., [n+m]` reproduces `(rows, b)` verbatim
(`prop:strategy`, `main.tex:701-703`). -/
def linearSystemWFA (rows : List (List S)) (b : List S) : EncodedWFA S :=
  let n := rows.length
  let m := b.length
  let alpha := n + 1 + m
  let states := n + 4
  let init := (List.range states).map fun q ↦ if q = 0 then (1 : S) else 0
  let out := (List.range states).map fun q ↦ if q = 3 then (1 : S) else 0
  let delta := (List.range states).map fun q ↦
    (List.range alpha).map fun a ↦
      (List.range states).map fun q' ↦ linearSystemDeltaEntry rows b q a q'
  ⟨alpha, states, init, out, delta⟩

private theorem linearSystemWFA_alphaSize (rows : List (List S)) (b : List S) :
    (linearSystemWFA rows b).alphaSize = rows.length + 1 + b.length := rfl

private theorem linearSystemWFA_numStates (rows : List (List S)) (b : List S) :
    (linearSystemWFA rows b).numStates = rows.length + 4 := rfl

private theorem linearSystemWFA_delta (rows : List (List S)) (b : List S)
    (q : Fin (linearSystemWFA rows b).numStates)
    (a : Fin (linearSystemWFA rows b).alphaSize)
    (q' : Fin (linearSystemWFA rows b).numStates) :
    (linearSystemWFA rows b).toWFA.delta q a q' =
      linearSystemDeltaEntry rows b q.1 a.1 q'.1 := by
  rw [EncodedWFA.toWFA_delta]
  have hq : q.1 < rows.length + 4 := q.2
  have ha : a.1 < rows.length + 1 + b.length := a.2
  have hq' : q'.1 < rows.length + 4 := q'.2
  dsimp only [linearSystemWFA]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    hq, ha, hq', Option.map_some, Option.getD_some]

private theorem linearSystemWFA_init_single (rows : List (List S)) (b : List S) :
    WFA.vecToFinsupp (linearSystemWFA rows b).toWFA.init =
      Finsupp.single ⟨0, by rw [linearSystemWFA_numStates]; omega⟩ (1 : S) := by
  ext q
  rw [WFA.vecToFinsupp_apply, EncodedWFA.toWFA_init]
  have hq : q.1 < rows.length + 4 := q.2
  dsimp only [linearSystemWFA]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    hq, Option.map_some, Option.getD_some]
  by_cases h0 : q.1 = 0
  · have hq0 : q = ⟨0, by rw [linearSystemWFA_numStates]; exact Nat.zero_lt_succ _⟩ := Fin.ext h0
    rw [hq0]
    simp only [↓reduceIte]
    exact Finsupp.single_eq_same.symm
  · have hq0 : q ≠ (⟨0, by rw [linearSystemWFA_numStates]; exact Nat.zero_lt_succ _⟩ :
        Fin (linearSystemWFA rows b).numStates) := fun h ↦ h0 (congrArg Fin.val h)
    simp only [h0, ↓reduceIte]
    exact (Finsupp.single_eq_of_ne hq0).symm

private theorem linearSystemWFA_out_apply (rows : List (List S)) (b : List S)
    (q : Fin (linearSystemWFA rows b).numStates) :
    (linearSystemWFA rows b).toWFA.out q = if q.1 = 3 then 1 else 0 := by
  rw [EncodedWFA.toWFA_out]
  have hq : q.1 < rows.length + 4 := q.2
  dsimp only [linearSystemWFA]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    hq, Option.map_some, Option.getD_some]

private theorem linearSystemWFA_eval_row (rows : List (List S)) (b : List S)
    (j : ℕ) (hj : j < rows.length) (i : ℕ) (hi : i < b.length) :
    (linearSystemWFA rows b).languageNat [j, rows.length + 1 + i] =
      (rows.getD j []).getD i 0 := by
  let e := linearSystemWFA rows b
  have halpha : ∀ c ∈ [j, rows.length + 1 + i], c < e.alphaSize := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [linearSystemWFA_alphaSize] <;> omega
  rw [EncodedWFA.languageNat_of_valid e _ halpha]
  let a₁ : Fin e.alphaSize := ⟨j, halpha j (by simp)⟩
  let a₂ : Fin e.alphaSize := ⟨rows.length + 1 + i, halpha _ (by simp)⟩
  let q0 : Fin e.numStates := ⟨0, by rw [linearSystemWFA_numStates]; omega⟩
  let qRow : Fin e.numStates := ⟨4 + j, by rw [linearSystemWFA_numStates]; omega⟩
  let qAcc : Fin e.numStates := ⟨3, by rw [linearSystemWFA_numStates]; omega⟩
  change e.toWFA.language [a₁, a₂] = _
  rw [WFA.language_apply, linearSystemWFA_init_single, WFA.obs_cons, WFA.deltaStep_single]
  have hstep1 : WFA.vecToFinsupp (e.toWFA.delta q0 a₁) = Finsupp.single qRow (1 : S) := by
    ext q'
    rw [WFA.vecToFinsupp_apply, linearSystemWFA_delta]
    simp only [q0, qRow, a₁, linearSystemDeltaEntry, ↓reduceIte, hj, Finsupp.single_apply,
      Fin.ext_iff]
    by_cases h : q'.1 = 4 + j <;> simp [h, eq_comm]
  rw [hstep1, WFA.obs_cons, WFA.deltaStep_single, WFA.obs_nil, linearise_apply_finset]
  have hsum : ∑ q : Fin e.numStates, e.toWFA.delta qRow a₂ q * e.toWFA.out q =
      e.toWFA.delta qRow a₂ qAcc := by
    rw [Finset.sum_eq_single qAcc]
    · rw [linearSystemWFA_out_apply]
      simp [qAcc]
    · intro q _ hq
      have hne : q.1 ≠ 3 := fun h ↦ hq (Fin.ext h)
      rw [linearSystemWFA_out_apply]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [WFA.vecToFinsupp_apply, smul_eq_mul]
  rw [hsum, linearSystemWFA_delta]
  have hge : rows.length + 1 ≤ a₂.1 := by dsimp [a₂]; omega
  have hsub1 : 4 + j - 4 = j := by omega
  have hsub2 : a₂.1 - (rows.length + 1) = i := by dsimp [a₂]; omega
  have h1 : 4 + j ≠ 1 := by omega
  have h2 : 4 + j ≠ 2 := by omega
  have h3 : 4 + j ≠ 3 := by omega
  simp [qRow, qAcc, linearSystemDeltaEntry, h1, h2, h3, hge, hsub1, hsub2]

private theorem linearSystemWFA_eval_pad (rows : List (List S)) (b : List S)
    (i : ℕ) (hi : i < b.length) :
    (linearSystemWFA rows b).languageNat [rows.length, rows.length + 1 + i] = 0 := by
  let e := linearSystemWFA rows b
  have halpha : ∀ c ∈ [rows.length, rows.length + 1 + i], c < e.alphaSize := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rw [linearSystemWFA_alphaSize] <;> omega
  rw [EncodedWFA.languageNat_of_valid e _ halpha]
  let a₁ : Fin e.alphaSize := ⟨rows.length, halpha _ (by simp)⟩
  let a₂ : Fin e.alphaSize := ⟨rows.length + 1 + i, halpha _ (by simp)⟩
  let q0 : Fin e.numStates := ⟨0, by rw [linearSystemWFA_numStates]; omega⟩
  let q1 : Fin e.numStates := ⟨1, by rw [linearSystemWFA_numStates]; omega⟩
  change e.toWFA.language [a₁, a₂] = 0
  rw [WFA.language_apply, linearSystemWFA_init_single, WFA.obs_cons, WFA.deltaStep_single]
  have hstep1 : WFA.vecToFinsupp (e.toWFA.delta q0 a₁) = Finsupp.single q1 (1 : S) := by
    ext q'
    rw [WFA.vecToFinsupp_apply, linearSystemWFA_delta]
    simp only [q0, q1, a₁, linearSystemDeltaEntry, lt_irrefl, ↓reduceIte, Finsupp.single_apply,
      Fin.ext_iff]
    by_cases h : q'.1 = 1 <;> simp [h, eq_comm]
  rw [hstep1, WFA.obs_cons, WFA.deltaStep_single, WFA.obs_nil, linearise_apply_finset]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [WFA.vecToFinsupp_apply, linearSystemWFA_delta]
  have hne : a₂.1 ≠ rows.length := by dsimp [a₂]; omega
  simp [q1, linearSystemDeltaEntry, hne]

private theorem linearSystemWFA_eval_rhs (rows : List (List S)) (b : List S)
    (i : ℕ) (hi : i < b.length) :
    (linearSystemWFA rows b).languageNat [rows.length, rows.length, rows.length + 1 + i] =
      b.getD i 0 := by
  let e := linearSystemWFA rows b
  have halpha : ∀ c ∈ [rows.length, rows.length, rows.length + 1 + i], c < e.alphaSize := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> rw [linearSystemWFA_alphaSize] <;> omega
  rw [EncodedWFA.languageNat_of_valid e _ halpha]
  let a₁ : Fin e.alphaSize := ⟨rows.length, halpha _ (by simp)⟩
  let a₂ : Fin e.alphaSize := ⟨rows.length + 1 + i, halpha _ (by simp)⟩
  let q0 : Fin e.numStates := ⟨0, by rw [linearSystemWFA_numStates]; omega⟩
  let q1 : Fin e.numStates := ⟨1, by rw [linearSystemWFA_numStates]; omega⟩
  let q2 : Fin e.numStates := ⟨2, by rw [linearSystemWFA_numStates]; omega⟩
  let qAcc : Fin e.numStates := ⟨3, by rw [linearSystemWFA_numStates]; omega⟩
  change e.toWFA.language [a₁, a₁, a₂] = _
  rw [WFA.language_apply, linearSystemWFA_init_single, WFA.obs_cons, WFA.deltaStep_single]
  have hstep1 : WFA.vecToFinsupp (e.toWFA.delta q0 a₁) = Finsupp.single q1 (1 : S) := by
    ext q'
    rw [WFA.vecToFinsupp_apply, linearSystemWFA_delta]
    simp only [q0, q1, a₁, linearSystemDeltaEntry, lt_irrefl, ↓reduceIte, Finsupp.single_apply,
      Fin.ext_iff]
    by_cases h : q'.1 = 1 <;> simp [h, eq_comm]
  rw [hstep1, WFA.obs_cons, WFA.deltaStep_single]
  have hstep2 : WFA.vecToFinsupp (e.toWFA.delta q1 a₁) = Finsupp.single q2 (1 : S) := by
    ext q'
    rw [WFA.vecToFinsupp_apply, linearSystemWFA_delta]
    simp only [q1, q2, a₁, linearSystemDeltaEntry, Nat.one_ne_zero, ↓reduceIte,
      Finsupp.single_apply, Fin.ext_iff]
    by_cases h : q'.1 = 2 <;> simp [h, eq_comm]
  rw [hstep2, WFA.obs_cons, WFA.deltaStep_single, WFA.obs_nil, linearise_apply_finset]
  have hsum : ∑ q : Fin e.numStates, e.toWFA.delta q2 a₂ q * e.toWFA.out q =
      e.toWFA.delta q2 a₂ qAcc := by
    rw [Finset.sum_eq_single qAcc]
    · rw [linearSystemWFA_out_apply]
      simp [qAcc]
    · intro q _ hq
      have hne : q.1 ≠ 3 := fun h ↦ hq (Fin.ext h)
      rw [linearSystemWFA_out_apply]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [WFA.vecToFinsupp_apply, smul_eq_mul]
  rw [hsum, linearSystemWFA_delta]
  have hge : rows.length + 1 ≤ a₂.1 := by dsimp [a₂]; omega
  have hsub : a₂.1 - (rows.length + 1) = i := by dsimp [a₂]; omega
  simp [q2, qAcc, linearSystemDeltaEntry, hge, hsub]

private theorem computable_linearSystemDeltaEntry [Primcodable S] :
    Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      linearSystemDeltaEntry x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2 := by
  let hp : Computable (fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦ x.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  let hq : Computable (fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦ x.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  let ha : Computable (fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦ x.1.2) :=
    Computable.snd.comp Computable.fst
  let hq' : Computable (fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦ x.2) :=
    Computable.snd
  let hn : Computable (fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦ x.1.1.1.1.length) :=
    Computable.list_length.comp (Computable.fst.comp hp)
  have hq0_a : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.2 = 4 + x.1.2)) (1 : S) 0 :=
    Computable.cond (computable_decide_eq.comp hq'
      (Primrec.nat_add.to_comp.comp (Computable.const 4) ha))
      (Computable.const (1 : S)) (Computable.const (0 : S))
  have hq0_b : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.1.2 = x.1.1.1.1.length)) (cond (decide (x.2 = 1)) (1 : S) 0) 0 :=
    Computable.cond (computable_decide_eq.comp ha hn)
      (Computable.cond (computable_decide_eq.comp hq' (Computable.const 1))
        (Computable.const (1 : S)) (Computable.const (0 : S)))
      (Computable.const (0 : S))
  have hq0 : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.1.2 < x.1.1.1.1.length))
        (cond (decide (x.2 = 4 + x.1.2)) (1 : S) 0)
        (cond (decide (x.1.2 = x.1.1.1.1.length)) (cond (decide (x.2 = 1)) (1 : S) 0) 0) :=
    Computable.cond (computable_decide_lt.comp ha hn) hq0_a hq0_b
  have hq1 : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.1.2 = x.1.1.1.1.length) && decide (x.2 = 2)) (1 : S) 0 :=
    Computable.cond
      (Primrec.and.to_comp.comp (computable_decide_eq.comp ha hn)
        (computable_decide_eq.comp hq' (Computable.const 2)))
      (Computable.const (1 : S)) (Computable.const (0 : S))
  have haGe : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      decide (x.1.1.1.1.length + 1 ≤ x.1.2) && decide (x.2 = 3) :=
    Primrec.and.to_comp.comp
      (computable_decide_le.comp (Primrec.nat_add.to_comp.comp hn (Computable.const 1)) ha)
      (computable_decide_eq.comp hq' (Computable.const 3))
  have haSub : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      x.1.2 - (x.1.1.1.1.length + 1) :=
    Primrec.nat_sub.to_comp.comp ha (Primrec.nat_add.to_comp.comp hn (Computable.const 1))
  have hq2 : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.1.1.1.1.length + 1 ≤ x.1.2) && decide (x.2 = 3))
        (x.1.1.1.2.getD (x.1.2 - (x.1.1.1.1.length + 1)) 0) 0 :=
    Computable.cond haGe
      ((computable_list_getD (0 : S)).comp (Computable.snd.comp hp) haSub)
      (Computable.const (0 : S))
  have hqRest : Computable fun x : (((List (List S) × List S) × ℕ) × ℕ) × ℕ ↦
      cond (decide (x.1.1.1.1.length + 1 ≤ x.1.2) && decide (x.2 = 3))
        ((x.1.1.1.1.getD (x.1.1.2 - 4) []).getD (x.1.2 - (x.1.1.1.1.length + 1)) 0) 0 :=
    Computable.cond haGe
      ((computable_list_getD (0 : S)).comp
        ((computable_list_getD ([] : List S)).comp (Computable.fst.comp hp)
          (Primrec.nat_sub.to_comp.comp hq (Computable.const 4)))
        haSub)
      (Computable.const (0 : S))
  refine (Computable.cond (computable_decide_eq.comp hq (Computable.const 0)) hq0
    (Computable.cond (computable_decide_eq.comp hq (Computable.const 1)) hq1
      (Computable.cond (computable_decide_eq.comp hq (Computable.const 2)) hq2
        (Computable.cond (computable_decide_eq.comp hq (Computable.const 3))
          (Computable.const (0 : S)) hqRest)))).of_eq fun x ↦ by
    simp only [linearSystemDeltaEntry, Bool.cond_eq_ite, decide_eq_true_eq]

private theorem computable_linearSystemWFA [Primcodable S] :
    Computable (fun p : List (List S) × List S ↦ linearSystemWFA p.1 p.2) := by
  have hn : Computable (fun p : List (List S) × List S ↦ p.1.length) :=
    Computable.list_length.comp Computable.fst
  have hm : Computable (fun p : List (List S) × List S ↦ p.2.length) :=
    Computable.list_length.comp Computable.snd
  have hAlpha : Computable (fun p : List (List S) × List S ↦ p.1.length + 1 + p.2.length) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hn (Computable.const 1)) hm
  have hStates : Computable (fun p : List (List S) × List S ↦ p.1.length + 4) :=
    Primrec.nat_add.to_comp.comp hn (Computable.const 4)
  have hInit : Computable (fun p : List (List S) × List S ↦
      (List.range (p.1.length + 4)).map fun q ↦ if q = 0 then (1 : S) else 0) := by
    refine computable_list_map (Primrec.list_range.to_comp.comp hStates) ?_
    refine Computable₂.mk ?_
    exact (Computable.cond (computable_decide_eq.comp Computable.snd (Computable.const 0))
      (Computable.const (1 : S)) (Computable.const (0 : S))).of_eq fun _ ↦ by
        simp
  have hOut : Computable (fun p : List (List S) × List S ↦
      (List.range (p.1.length + 4)).map fun q ↦ if q = 3 then (1 : S) else 0) := by
    refine computable_list_map (Primrec.list_range.to_comp.comp hStates) ?_
    refine Computable₂.mk ?_
    exact (Computable.cond (computable_decide_eq.comp Computable.snd (Computable.const 3))
      (Computable.const (1 : S)) (Computable.const (0 : S))).of_eq fun _ ↦ by
        simp
  have hDelta : Computable (fun p : List (List S) × List S ↦ (linearSystemWFA p.1 p.2).delta) := by
    refine computable_list_map (Primrec.list_range.to_comp.comp hStates) ?_
    refine Computable₂.mk ?_
    refine computable_list_map
      (Primrec.list_range.to_comp.comp (hAlpha.comp Computable.fst)) ?_
    refine Computable₂.mk ?_
    refine computable_list_map
      (Primrec.list_range.to_comp.comp (hStates.comp (Computable.fst.comp Computable.fst))) ?_
    exact Computable₂.mk computable_linearSystemDeltaEntry
  exact EncodedWFA.computable_mk hAlpha hStates hInit hOut hDelta

/-- **Proposition 1** (`prop:strategy`, `main.tex:696-705`): over any semiring `S` with computable
operations, there exists a uniform computable closedness strategy for WFA-accepted languages if
and only if `S` is solvable. -/
theorem uniformClosednessStrategy_iff_isSolvable [Primcodable S]
    (hOps : ComputableSemiringOps S) :
    HasUniformClosednessStrategy S ↔ IsSolvable S := by
  rw [hasUniformClosednessStrategy_iff, isSolvable_iff]
  constructor
  · -- (→) Encode any finite rectangular linear system into `linearSystemWFA`.
    rintro ⟨cs, hcs_comp, hcs_spec⟩
    let solve : List (List S) × List S → Option (List S) := fun p ↦
      let n := p.1.length
      let m := p.2.length
      let e := linearSystemWFA p.1 p.2
      let rowsW := (List.range (n + 1)).map fun j ↦ [j]
      let colsW := (List.range m).map fun i ↦ [n + 1 + i]
      (cs (e, rowsW, colsW, [n, n])).map (List.take n)
    refine ⟨solve, ?_, ?_⟩
    · have hrowsW : Computable fun p : List (List S) × List S ↦
          (List.range (p.1.length + 1)).map fun j ↦ [j] := by
        refine computable_list_map
          (Primrec.list_range.to_comp.comp
            (Primrec.nat_add.to_comp.comp
              (Computable.list_length.comp Computable.fst) (Computable.const 1))) ?_
        refine Computable₂.mk ?_
        exact Computable.list_cons.comp Computable.snd (Computable.const [])
      have hcolsW : Computable fun p : List (List S) × List S ↦
          (List.range p.2.length).map fun i ↦ [p.1.length + 1 + i] := by
        refine computable_list_map
          (Primrec.list_range.to_comp.comp (Computable.list_length.comp Computable.snd)) ?_
        refine Computable₂.mk ?_
        refine Computable.list_cons.comp ?_ (Computable.const [])
        exact Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Computable.list_length.comp (Computable.fst.comp Computable.fst))
            (Computable.const 1))
          Computable.snd
      have ht : Computable fun p : List (List S) × List S ↦ [p.1.length, p.1.length] :=
        Computable.list_cons.comp (Computable.list_length.comp Computable.fst)
          (Computable.list_cons.comp (Computable.list_length.comp Computable.fst)
            (Computable.const []))
      refine Computable.option_map
        (hcs_comp.comp (computable_linearSystemWFA.pair (hrowsW.pair (hcolsW.pair ht)))) ?_
      refine Computable₂.mk ?_
      exact Primrec.list_take.to_comp.comp
        (Computable.list_length.comp (Computable.fst.comp Computable.fst)) Computable.snd
    · intro rows b hrect
      let n := rows.length
      let m := b.length
      let e := linearSystemWFA rows b
      let rowsW := (List.range (n + 1)).map fun j ↦ [j]
      let colsW := (List.range m).map fun i ↦ [n + 1 + i]
      have hR : ∀ u ∈ rowsW, ∀ c ∈ u, c < e.alphaSize := by
        intro u hu c hc
        simp only [rowsW, List.mem_map, List.mem_range] at hu
        obtain ⟨j, hj, rfl⟩ := hu
        simp only [List.mem_singleton] at hc
        subst hc
        rw [linearSystemWFA_alphaSize]; omega
      have hC : ∀ v ∈ colsW, ∀ c ∈ v, c < e.alphaSize := by
        intro v hv c hc
        simp only [colsW, List.mem_map, List.mem_range] at hv
        obtain ⟨i, hi, rfl⟩ := hv
        simp only [List.mem_singleton] at hc
        subst hc
        rw [linearSystemWFA_alphaSize]; omega
      have hwMem : [n] ∈ rowsW := by simp [rowsW]
      have haLt : n < e.alphaSize := by rw [linearSystemWFA_alphaSize]; omega
      have hspec := hcs_spec e rowsW colsW [n] n hR hC hwMem haLt
      have hrowVecs :
          rowsW.map (fun u ↦ colsW.map fun v ↦ e.languageNat (u ++ v)) =
            rows ++ [List.replicate m 0] := by
        refine List.ext_getElem (by simp [rowsW, n]) fun j hj₁ hj₂ ↦ ?_
        have hjlt : j < n + 1 := by simpa [rowsW] using hj₁
        by_cases hjn : j < n
        · have hjr : j < rows.length := hjn
          rw [List.getElem_append_left hjr]
          have hlenj : rows[j].length = m := hrect rows[j] (List.getElem_mem hjr)
          refine List.ext_getElem (by simp [colsW, hlenj]) fun i hi₁ hi₂ ↦ ?_
          have him : i < m := by simpa [colsW] using hi₁
          simp only [rowsW, colsW, List.getElem_map, List.getElem_range, List.cons_append,
            List.nil_append]
          rw [linearSystemWFA_eval_row rows b j hjn i him]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr,
            List.getElem?_eq_getElem (by omega : i < rows[j].length)]
        · have hjEq : j = n := by omega
          subst hjEq
          rw [List.getElem_append_right (le_refl rows.length)]
          refine List.ext_getElem (by simp [colsW]) fun i hi₁ hi₂ ↦ ?_
          have him : i < m := by simpa [colsW] using hi₁
          simp only [rowsW, colsW, List.getElem_map, List.getElem_range, List.cons_append,
            List.nil_append, Nat.sub_self, List.getElem_singleton, List.getElem_replicate]
          exact linearSystemWFA_eval_pad rows b i him
      have hsrowVec : colsW.map (fun v ↦ e.languageNat ([n] ++ [n] ++ v)) = b := by
        refine List.ext_getElem (by simp [colsW, m]) fun i hi₁ hi₂ ↦ ?_
        have him : i < m := hi₂
        simp only [colsW, List.getElem_map, List.getElem_range, List.cons_append, List.nil_append]
        rw [linearSystemWFA_eval_rhs rows b i him]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem him]
      dsimp only [solve]
      change match (cs (e, rowsW, colsW, [n] ++ [n])).map (List.take n) with
        | none => ¬ ∃ x, IsLinearSol rows b x
        | some x => IsLinearSol rows b x
      rw [hrowVecs, hsrowVec] at hspec
      cases hres : cs (e, rowsW, colsW, [n] ++ [n]) with
      | none =>
        rw [hres] at hspec
        simp only [Option.map_none]
        rintro ⟨x, hx⟩
        obtain ⟨hxlen, hxcol⟩ := (isLinearSol_iff _ _ _).mp hx
        refine hspec ⟨x ++ [0], (isLinearSol_iff _ _ _).mpr ⟨by simp [hxlen], fun i hi ↦ ?_⟩⟩
        rw [List.zipWith_append hxlen, List.sum_append, hxcol i hi]
        simp
      | some x' =>
        rw [hres] at hspec
        simp only [Option.map_some]
        obtain ⟨hx'len, hx'col⟩ := (isLinearSol_iff _ _ _).mp hspec
        have hlen_take : (x'.take n).length = rows.length := by
          simp only [List.length_take, hx'len, List.length_append, List.length_singleton, n]
          omega
        refine (isLinearSol_iff _ _ _).mpr ⟨hlen_take, fun i hi ↦ ?_⟩
        have hx'split : x' = x'.take n ++ x'.drop n := (List.take_append_drop n x').symm
        have hdrop_len : (x'.drop n).length = 1 := by
          simp only [List.length_drop, hx'len, List.length_append, List.length_singleton, n]
          omega
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hdrop_len
        have hcol := hx'col i hi
        rw [hx'split, hc, List.zipWith_append hlen_take, List.sum_append] at hcol
        have hrep : (List.replicate m (0 : S)).getD i 0 = 0 := by
          have hi' : i < (List.replicate m (0 : S)).length := by simp [m, hi]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
          simp
        have hzero :
            (List.zipWith (fun c r ↦ c * r.getD i 0) [c] [List.replicate m 0]).sum = 0 := by
          rw [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil,
            hrep, mul_zero, add_zero]
        rw [hzero, add_zero] at hcol
        exact hcol
  · -- (←) Given a computable solver for `S`, evaluate the encoded table and invoke `solve`.
    rintro ⟨solve, hsolve_comp, hsolve_spec⟩
    let cs : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ → Option (List S) := fun q ↦
      let e := q.1
      let rowsW := q.2.1
      let colsW := q.2.2.1
      let t := q.2.2.2
      let rowVecs := rowsW.map fun u ↦ colsW.map fun v ↦ encodedEval e (u ++ v)
      let srowVec := colsW.map fun v ↦ encodedEval e (t ++ v)
      solve (rowVecs, srowVec)
    refine ⟨cs, ?_, ?_⟩
    · have he : Computable (fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.1) := Computable.fst
      have hR : Computable (fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.2.1) := Computable.fst.comp Computable.snd
      have hC : Computable (fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.2.2.1) := Computable.fst.comp (Computable.snd.comp Computable.snd)
      have hT : Computable (fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.2.2.2) := Computable.snd.comp (Computable.snd.comp Computable.snd)
      have hRowVecs : Computable fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.2.1.map fun u ↦ q.2.2.1.map fun v ↦ encodedEval q.1 (u ++ v) := by
        refine computable_list_map hR ?_
        refine Computable₂.mk ?_
        refine computable_list_map (hC.comp Computable.fst) ?_
        refine Computable₂.mk ?_
        exact (computable_encodedEval hOps).comp
          (he.comp (Computable.fst.comp Computable.fst))
          (Computable.list_append.comp (Computable.snd.comp Computable.fst) Computable.snd)
      have hSrowVec : Computable fun q : EncodedWFA S × List (List ℕ) × List (List ℕ) × List ℕ ↦
          q.2.2.1.map fun v ↦ encodedEval q.1 (q.2.2.2 ++ v) := by
        refine computable_list_map hC ?_
        refine Computable₂.mk ?_
        exact (computable_encodedEval hOps).comp (he.comp Computable.fst)
          (Computable.list_append.comp (hT.comp Computable.fst) Computable.snd)
      exact hsolve_comp.comp (hRowVecs.pair hSrowVec)
    · intro e rowsW colsW w a _ _ _ _
      have hEq1 :
          rowsW.map (fun u ↦ colsW.map fun v ↦ encodedEval e (u ++ v)) =
            rowsW.map (fun u ↦ colsW.map fun v ↦ e.languageNat (u ++ v)) := by
        simp [encodedEval_eq_languageNat]
      have hEq2 :
          colsW.map (fun v ↦ encodedEval e (w ++ [a] ++ v)) =
            colsW.map (fun v ↦ e.languageNat (w ++ [a] ++ v)) := by
        simp [encodedEval_eq_languageNat]
      dsimp only [cs]
      rw [hEq1, hEq2]
      refine hsolve_spec _ _ ?_
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨u, _, rfl⟩ := hr
      simp

/-- From a solvable semiring `S`, construct a `ClosednessStrategy` for any language
`L : List A → S`. -/
noncomputable def closednessStrategyOfSolvable {A : Type*} [DecidableEq A] [Primcodable S]
    (hSolv : IsSolvable S) (L : List A → S) : ClosednessStrategy L := by
  classical
  have hSolv' := (isSolvable_iff S).mp hSolv
  let solve : List (List S) × List S → Option (List S) := hSolv'.choose
  have hspec : ∀ (rows : List (List S)) (b : List S),
      (∀ r ∈ rows, r.length = b.length) →
      match solve (rows, b) with
      | none => ¬ ∃ x, IsLinearSol rows b x
      | some x => IsLinearSol rows b x := hSolv'.choose_spec.2
  let toRows (T : FinTable A) : List (List A) := T.rows.toList
  let toCols (T : FinTable A) : List (List A) := T.cols.toList
  let mkMat (T : FinTable A) : List (List S) :=
    (toRows T).map fun u ↦ (toCols T).map fun v ↦ L (u ++ v)
  let mkRhs (T : FinTable A) (w : List A) (a : A) : List S :=
    (toCols T).map fun v ↦ L (w ++ [a] ++ v)
  have hrect (T : FinTable A) (w : List A) (a : A) :
      ∀ r ∈ mkMat T, r.length = (mkRhs T w a).length := by
    intro r hr
    simp only [mkMat, List.mem_map] at hr
    obtain ⟨u, _, rfl⟩ := hr
    simp [mkRhs]
  have hlen_mat (T : FinTable A) : (mkMat T).length = (toRows T).length := List.length_map _
  let idxEquiv (T : FinTable A) : Fin (mkMat T).length ≃ ↥(T.rows : Set (List A)) :=
    { toFun := fun j ↦
        ⟨(toRows T)[j.1]'(hlen_mat T ▸ j.2),
          Finset.mem_toList.mp (List.getElem_mem _)⟩
      invFun := fun s ↦
        ⟨(toRows T).idxOf s.1, by
          rw [hlen_mat T]
          exact List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr s.2)⟩
      left_inv := fun j ↦ by
        apply Fin.ext
        exact List.Nodup.idxOf_getElem (Finset.nodup_toList T.rows) j.1 (hlen_mat T ▸ j.2)
      right_inv := fun s ↦ by
        apply Subtype.ext
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr s.2)) }
  have hbridge (T : FinTable A) (w : List A) (a : A) (x : List S)
      (hx : IsLinearSol (mkMat T) (mkRhs T w a) x) :
      let α : ↥(T.rows : Set (List A)) →₀ S :=
        Finsupp.equivFunOnFinite.symm fun s ↦ x.getD ((toRows T).idxOf s.1) 0
      rowLin L T.rows T.cols α = srow L T.cols w a := by
    intro α
    obtain ⟨hlen, hcol⟩ := (isLinearSol_iff _ _ _).mp hx
    ext ⟨v, hv⟩
    have hvmem : v ∈ toCols T := Finset.mem_toList.mpr hv
    have hi : (toCols T).idxOf v < (mkRhs T w a).length := by
      simp [mkRhs, List.idxOf_lt_length_iff.mpr hvmem]
    have hsol := hcol ((toCols T).idxOf v) hi
    have hrhs : (mkRhs T w a)[(toCols T).idxOf v]'hi = L (w ++ [a] ++ v) := by simp [mkRhs]
    rw [hrhs] at hsol
    rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply, ← hsol]
    rw [zipWith_sum_eq_fin_sum x (mkMat T) ((toCols T).idxOf v) hlen]
    symm
    refine Fintype.sum_equiv (idxEquiv T) _ _ fun j ↦ ?_
    have hj : j.1 < (toRows T).length := hlen_mat T ▸ j.2
    have hidx : (toRows T).idxOf (toRows T)[j.1] = j.1 :=
      List.Nodup.idxOf_getElem (Finset.nodup_toList T.rows) j.1 hj
    have hcoeff : α (idxEquiv T j) = x.getD j.1 0 := by
      change x.getD ((toRows T).idxOf (toRows T)[j.1]) 0 = _
      rw [hidx]
    have hentry : ((mkMat T)[j.1]).getD ((toCols T).idxOf v) 0 = L ((toRows T)[j.1] ++ v) := by
      have hci : (toCols T).idxOf v < (toCols T).length := List.idxOf_lt_length_iff.mpr hvmem
      simp [mkMat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci]
    rw [hcoeff, hentry]
    rfl
  refine
    { eval := fun T w _ a ↦
        match solve (mkMat T, mkRhs T w a) with
        | none => none
        | some x =>
          some (Finsupp.equivFunOnFinite.symm fun s ↦ x.getD ((toRows T).idxOf s.1) 0)
      none_spec := fun T w _ a hnone ↦ by
        have hsp := hspec (mkMat T) (mkRhs T w a) (hrect T w a)
        cases hs : solve (mkMat T, mkRhs T w a) with
        | some x => simp [hs] at hnone
        | none =>
          rw [hs] at hsp
          rintro ⟨α, hα⟩
          let x : List S := (toRows T).map fun u ↦ if hu : u ∈ T.rows then α ⟨u, hu⟩ else 0
          have hlen' : x.length = (mkMat T).length := by simp [x, mkMat]
          refine hsp ⟨x, (isLinearSol_iff _ _ _).mpr ⟨hlen', fun i hi ↦ ?_⟩⟩
          have hi' : i < (toCols T).length := by simpa [mkRhs] using hi
          let v := (toCols T)[i]
          have hv : v ∈ T.cols := Finset.mem_toList.mp (List.getElem_mem hi')
          have hαv := congrFun hα ⟨v, hv⟩
          rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply] at hαv
          rw [zipWith_sum_eq_fin_sum x (mkMat T) i hlen']
          have hsum_eq :
              ∑ j : Fin (mkMat T).length, x.getD j.1 0 * ((mkMat T)[j.1]).getD i 0 =
              ∑ s : ↥(T.rows : Set (List A)), α s * L (s.1 ++ v) := by
            refine Fintype.sum_equiv (idxEquiv T) _ _ fun j ↦ ?_
            have hj : j.1 < (toRows T).length := hlen_mat T ▸ j.2
            have hjx : j.1 < x.length := by simp [x, hj]
            have hmem : (toRows T)[j.1] ∈ T.rows := Finset.mem_toList.mp (List.getElem_mem hj)
            have hxj : x.getD j.1 0 = α (idxEquiv T j) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx]
              simp [x, idxEquiv, hmem]
            have hmj : ((mkMat T)[j.1]).getD i 0 = L ((idxEquiv T j).1 ++ v) := by
              simp [mkMat, idxEquiv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', v]
            rw [hxj, hmj]
          rw [hsum_eq, hαv]
          simp [mkRhs, v]
      some_spec := fun T w _ a α hsome ↦ by
        have hsp := hspec (mkMat T) (mkRhs T w a) (hrect T w a)
        cases hs : solve (mkMat T, mkRhs T w a) with
        | none => simp [hs] at hsome
        | some x =>
          rw [hs] at hsp hsome
          simp only [Option.some.injEq] at hsome
          rw [← hsome]
          exact hbridge T w a x hsp }

end Proposition1

/-! ### Section 4, Example 2: Weighted Languages over Finite Semirings (`main.tex:850-863`) -/

section FiniteSemirings

variable {S A : Type*} [Semiring S]

/-- Every function out of a finite `Primcodable` type is computable. -/
theorem computable_of_finite {α β : Type*} [Finite α] [Primcodable α] [Primcodable β]
    (f : α → β) : Computable f :=
  (Primrec.dom_finite f).to_comp

/-- Every finite semiring has computable semiring operations. -/
theorem finiteSemiring_computableOps [Finite S] [Primcodable S] :
    ComputableSemiringOps S where
  add_computable := computable_of_finite fun p : S × S ↦ p.1 + p.2
  mul_computable := computable_of_finite fun p : S × S ↦ p.1 * p.2

/-- **Example 2, solvability** (`main.tex:850-853`): every finite semiring is solvable via brute
force search over all candidate vectors of length `rows.length`. -/
theorem finiteSemiring_isSolvable [Finite S] [Primcodable S] :
    IsSolvable S := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let elems : List S := (Finset.univ : Finset S).toList
  let extendStep : List (List S) → List (List S) := fun prev ↦
    (elems.map fun c ↦ prev.map fun xs ↦ c :: xs).flatten
  let allLists : ℕ → List (List S) := fun n ↦
    Nat.rec ([[]] : List (List S)) (fun _ prev ↦ extendStep prev) n
  have hExtend : Computable extendStep := by
    refine Primrec.list_flatten.to_comp.comp ?_
    refine computable_list_map (Computable.const elems) ?_
    refine Computable₂.mk ?_
    refine computable_list_map Computable.fst ?_
    refine Computable₂.mk ?_
    exact Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd
  have hAllLists : Computable allLists := by
    have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × List (List S)) ↦ extendStep p.2) :=
      Computable₂.mk (hExtend.comp (Computable.snd.comp Computable.snd))
    exact Computable.nat_rec Computable.id (Computable.const ([[]] : List (List S))) hstep
  have hmem_allLists : ∀ (n : ℕ) (x : List S), x.length = n → x ∈ allLists n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      cases x with
      | nil => simp [allLists]
      | cons _ _ => simp at hx
    | succ n ih =>
      intro x hx
      cases x with
      | nil => simp at hx
      | cons c xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
        simp only [allLists, extendStep, List.mem_flatten, List.mem_map]
        refine ⟨(allLists n).map (c :: ·),
          ⟨c, Finset.mem_toList.mpr (Finset.mem_univ c), rfl⟩,
          List.mem_map.mpr ⟨xs, ih xs hx, rfl⟩⟩
  have hOps := finiteSemiring_computableOps (S := S)
  have hPred := computablePred_isLinearSol hOps
  let check : (List (List S) × List S) → List S → Bool := fun p x ↦
    decide (IsLinearSol p.1 p.2 x)
  have hcheck : Computable₂ check := Computable₂.mk hPred.decide
  let accStep : (List (List S) × List S) → Option (List S) × List S → Option (List S) :=
    fun p q ↦ Option.casesOn q.1 (if check p q.2 then some q.2 else none) some
  let solve : List (List S) × List S → Option (List S) := fun p ↦
    (allLists p.1.length).foldl (fun acc x ↦ accStep p (acc, x)) none
  rw [isSolvable_iff]
  refine ⟨solve, ?_, ?_⟩
  · have hAccStep : Computable₂ accStep := by
      refine Computable₂.mk ?_
      refine Computable.option_casesOn (Computable.fst.comp Computable.snd) ?_
        (Computable.option_some.comp Computable.snd).to₂
      refine (Computable.cond
        (hcheck.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Computable.option_some.comp (Computable.snd.comp Computable.snd))
        (Computable.const (none : Option (List S)))).of_eq fun _ ↦ by
        simp [Bool.cond_eq_ite]
    exact computable_list_foldl
      (hAllLists.comp (Computable.list_length.comp Computable.fst))
      (Computable.const (none : Option (List S))) hAccStep
  · intro rows b _
    have hfold_some : ∀ (xs : List (List S)) (x : List S),
        xs.foldl (fun a y ↦ accStep (rows, b) (a, y)) (some x) = some x := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons y ys ih => intro x; exact ih x
    have hfold_none : ∀ (xs : List (List S)),
        match xs.foldl (fun a y ↦ accStep (rows, b) (a, y)) none with
        | none => ∀ x ∈ xs, ¬ IsLinearSol rows b x
        | some x => IsLinearSol rows b x := by
      intro xs
      induction xs with
      | nil => intro _ h; simp at h
      | cons y ys ih =>
        rw [List.foldl_cons]
        by_cases hy : IsLinearSol rows b y
        · have hstep : accStep (rows, b) (none, y) = some y := by
            simp [accStep, check, hy]
          rw [hstep, hfold_some ys y]
          exact hy
        · have hstep : accStep (rows, b) (none, y) = none := by
            simp [accStep, check, hy]
          rw [hstep]
          cases hval : ys.foldl (fun a z ↦ accStep (rows, b) (a, z)) none with
          | some x =>
            rw [hval] at ih
            exact ih
          | none =>
            rw [hval] at ih
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzy
            · exact hy
            · exact ih z hzy
    have h := hfold_none (allLists rows.length)
    dsimp only [solve]
    cases hval : (allLists rows.length).foldl (fun a y ↦ accStep (rows, b) (a, y)) none with
    | some x =>
      rw [hval] at h
      exact h
    | none =>
      rw [hval] at h
      rintro ⟨x, hx⟩
      exact h x (hmem_allLists rows.length x ((isLinearSol_iff _ _ _).mp hx).1) hx

/-- **Example 2, progress measure** (`main.tex:855-859`): over a finite semiring, the cardinality
of the semimodule generated by `(S, E)` is a progress measure for any WFA-accepted language. -/
noncomputable def finiteSemiring_progressMeasure [Finite S] {L : List A → S}
    (hRec : IsRecognizable L) : ProgressMeasure L := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hEx := isRecognizable_iff.mp hRec
  let n : ℕ := hEx.choose
  let aut : WFA S A (Fin n) := hEx.choose_spec.choose
  have hL : aut.language = L := hEx.choose_spec.choose_spec
  let size : FinTable A → ℕ := fun T ↦ Nat.card (tableSubmodule L T.rows T.cols)
  refine ⟨size, ?_, ?_⟩
  · have : Finite (Fin n →₀ S) :=
      Finite.of_equiv (Fin n → S) Finsupp.equivFunOnFinite.symm
    have : Finite (LinearMap.range aut.obs) :=
      Finite.of_surjective aut.obs.rangeRestrict (LinearMap.surjective_rangeRestrict aut.obs)
    have hcardObs : Nat.card (LinearMap.range aut.obs) ≤ Fintype.card (Fin n → S) := by
      have : Fintype (LinearMap.range aut.obs) := Fintype.ofFinite _
      have : Fintype (Fin n →₀ S) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card (LinearMap.range aut.obs)
          ≤ Fintype.card (Fin n →₀ S) :=
            Fintype.card_le_of_surjective aut.obs.rangeRestrict
              (LinearMap.surjective_rangeRestrict aut.obs)
        _ = Fintype.card (Fin n → S) := Fintype.card_congr Finsupp.equivFunOnFinite
    refine ⟨Fintype.card (Fin n → S), fun T ↦ ?_⟩
    have hsub : tableInfSubmodule L T.rows ≤ LinearMap.range aut.obs := by
      rw [← hL]
      refine (tableInfSubmodule_le_hankel aut.language T.rows).trans ?_
      rw [hankelSubmodule_eq_range, ← aut.obs_comp_reach]
      exact LinearMap.range_comp_le_range _ _
    have : Finite (tableInfSubmodule L T.rows) :=
      Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    let res : tableInfSubmodule L T.rows → tableSubmodule L T.rows T.cols := fun x ↦
      ⟨restrictAllCols T.cols x.1, by
        obtain ⟨α, hα⟩ := (mem_tableInfSubmodule_iff _ _ _).mp x.2
        exact (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, by rw [← hα, restrictAllCols_rowInfLin]⟩⟩
    have hsurj : Function.Surjective res := by
      rintro ⟨y, hy⟩
      obtain ⟨α, rfl⟩ := (mem_tableSubmodule_iff _ _ _ _).mp hy
      exact ⟨⟨rowInfLin L T.rows α, (mem_tableInfSubmodule_iff _ _ _).mpr ⟨α, rfl⟩⟩,
        Subtype.ext (restrictAllCols_rowInfLin L T.rows T.cols α)⟩
    have : Fintype (tableSubmodule L T.rows T.cols) := Fintype.ofFinite _
    have : Fintype (tableInfSubmodule L T.rows) := Fintype.ofFinite _
    have : Fintype (LinearMap.range aut.obs) := Fintype.ofFinite _
    change Nat.card (tableSubmodule L T.rows T.cols) ≤ Fintype.card (Fin n → S)
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (tableSubmodule L T.rows T.cols)
        ≤ Fintype.card (tableInfSubmodule L T.rows) :=
          Fintype.card_le_of_surjective res hsurj
      _ ≤ Fintype.card (LinearMap.range aut.obs) :=
          Fintype.card_le_of_injective (Submodule.inclusion hsub)
            (Submodule.inclusion_injective hsub)
      _ = Nat.card (LinearMap.range aut.obs) := Nat.card_eq_fintype_card.symm
      _ ≤ Fintype.card (Fin n → S) := hcardObs
  · intro R E₁ E₂ s₁ s₂ hsub heq hne
    let f : tableSubmodule L R E₂ → tableSubmodule L R E₁ := fun x ↦
      ⟨restrictCols (Finset.coe_subset.mpr hsub) x.1, by
        obtain ⟨α, hα⟩ := (mem_tableSubmodule_iff _ _ _ _).mp x.2
        exact (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, by rw [← hα, restrictCols_rowLin]⟩⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      obtain ⟨α, rfl⟩ := (mem_tableSubmodule_iff _ _ _ _).mp hy
      exact ⟨⟨rowLin L R E₂ α, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨α, rfl⟩⟩,
        Subtype.ext (restrictCols_rowLin L R _ α)⟩
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hx : f ⟨rowLin L R E₂ s₁, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨s₁, rfl⟩⟩ =
          f ⟨rowLin L R E₂ s₂, (mem_tableSubmodule_iff _ _ _ _).mpr ⟨s₂, rfl⟩⟩ := by
        apply Subtype.ext
        change restrictCols (Finset.coe_subset.mpr hsub) (rowLin L R E₂ s₁) =
          restrictCols (Finset.coe_subset.mpr hsub) (rowLin L R E₂ s₂)
        rw [restrictCols_rowLin, restrictCols_rowLin, heq]
      exact hne (congrArg Subtype.val (hinj hx))
    have : Fintype (tableSubmodule L R E₁) := Fintype.ofFinite _
    have : Fintype (tableSubmodule L R E₂) := Fintype.ofFinite _
    change Nat.card (tableSubmodule L R E₁) < Nat.card (tableSubmodule L R E₂)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    by_contra hge
    push Not at hge
    have hle : Fintype.card (tableSubmodule L R E₁) ≤ Fintype.card (tableSubmodule L R E₂) :=
      Fintype.card_le_of_surjective f hsurj
    have hcard_eq : Fintype.card (tableSubmodule L R E₂) = Fintype.card (tableSubmodule L R E₁) :=
      le_antisymm hge hle
    exact hnotinj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩).1

/-- **Example 2, ascending chain condition** (`main.tex:857-860`): over a finite semiring, the
Hankel matrix of a WFA-accepted language is finite and hence satisfies the ascending chain
condition. -/
theorem finiteSemiring_hankel_acc [Finite S] {L : List A → S} (hRec : IsRecognizable L) :
    SatisfiesACC S (hankelSubmodule L) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨n, aut, rfl⟩ := isRecognizable_iff.mp hRec
  have hfinH : Finite (hankelSubmodule aut.language) := by
    have hsub : hankelSubmodule aut.language ≤ LinearMap.range aut.obs := by
      rw [hankelSubmodule_eq_range, ← aut.obs_comp_reach]
      exact LinearMap.range_comp_le_range _ _
    have : Finite (Fin n →₀ S) :=
      Finite.of_equiv (Fin n → S) Finsupp.equivFunOnFinite.symm
    have : Finite (LinearMap.range aut.obs) :=
      Finite.of_surjective aut.obs.rangeRestrict (LinearMap.surjective_rangeRestrict aut.obs)
    exact Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
  rw [satisfiesACC_iff]
  intro c
  have : Fintype (hankelSubmodule aut.language) := Fintype.ofFinite _
  let cardOf : ℕ → ℕ := fun k ↦ Nat.card (c k)
  have hle : ∀ k, cardOf k ≤ Fintype.card (hankelSubmodule aut.language) := fun k ↦ by
    have : Fintype (c k) := Fintype.ofFinite _
    rw [show cardOf k = Fintype.card (c k) from Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hmono : Monotone cardOf := fun i j hij ↦ by
    have : Fintype (c i) := Fintype.ofFinite _
    have : Fintype (c j) := Fintype.ofFinite _
    rw [show cardOf i = Fintype.card (c i) from Nat.card_eq_fintype_card,
      show cardOf j = Fintype.card (c j) from Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (Submodule.inclusion (c.monotone hij))
      (Submodule.inclusion_injective _)
  have hmax : ∃ n, ∀ m ≥ n, cardOf m = cardOf n := by
    by_contra h
    push Not at h
    have hgrow : ∀ d, ∃ k, d ≤ cardOf k := by
      intro d
      induction d with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ d ih =>
        obtain ⟨k, hk⟩ := ih
        obtain ⟨m, hkm, hne⟩ := h k
        have hlt : cardOf k < cardOf m := lt_of_le_of_ne (hmono hkm) (Ne.symm hne)
        exact ⟨m, by omega⟩
    obtain ⟨k, hk⟩ := hgrow (Fintype.card (hankelSubmodule aut.language) + 1)
    have hbd := hle k
    omega
  obtain ⟨N, hN⟩ := hmax
  refine ⟨N, fun m hm ↦ ?_⟩
  have hinc : c N ≤ c m := c.monotone hm
  have hcard : Nat.card (c m) = Nat.card (c N) := hN m hm
  have : Fintype (c N) := Fintype.ofFinite _
  have : Fintype (c m) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hbij := (Fintype.bijective_iff_injective_and_card
    (Submodule.inclusion hinc)).mpr ⟨Submodule.inclusion_injective hinc, hcard.symm⟩
  refine le_antisymm (fun x hx ↦ ?_) hinc
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have : y = x := congrArg Subtype.val hyx
  rwa [← this]

/-- **Example 2, termination** (`main.tex:850-863`): Algorithm 1 can be instantiated and terminates
for any language accepted by a WFA over a finite semiring. -/
theorem finiteSemiring_termination [Finite S] [Primcodable S] [DecidableEq A]
    {L : List A → S} (hRec : IsRecognizable L) :
    HasUniformClosednessStrategy S ∧
      ∀ cs : ClosednessStrategy L, AlgTerminates L cs := by
  have hSolv : IsSolvable S := finiteSemiring_isSolvable
  have hUCS : HasUniformClosednessStrategy S :=
    (uniformClosednessStrategy_iff_isSolvable finiteSemiring_computableOps).mpr hSolv
  exact ⟨hUCS, fun cs ↦
    termination_acc L cs (finiteSemiring_progressMeasure hRec) (finiteSemiring_hankel_acc hRec)⟩

end FiniteSemirings

end Papers.arxiv_1911_04404
