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

public import Papers.arxiv_1911_04404.Defs
public import Mathlib.Computability.RE
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.WellFounded

/-!
# General Learning Algorithm, Computable List Combinators, and Termination (Theorem 1)

Formalizes the abstract learning algorithm termination theorem of Section 4 (`sec:algo`) of
arXiv:1911.04404 ("Learning Weighted Automata over Principal Ideal Domains" by Gerco van Heerdt,
Clemens Kupke, Jurriaan Rot, and Alexandra Silva), together with reusable `Computable` list
combinators supporting Section 4 (`Solvability.lean`) and Section 6 (`PID.lean`).

## Main results

* `computable_list_foldl`, `computable_list_map`, `computable_list_all`, `computable_list_sum`,
  `computable_list_zipWith`, `computablePred_isLinearSol`: `Computable` list and linear-system
  combinators over any `Primcodable` semiring with computable operations.
* `counterexample_suffix_progress`: self-contained proof over any semiring of the counterexample
  progress lemma cited from van Heerdt (2017, Section 6) in the proof of Theorem 1
  (`main.tex:810-815`).
* `termination_no_infinite_run`, `termination_acc`, `runAlgorithm`, `runAlgorithm_correct`:
  **Theorem 1** (`thm:termination`, `main.tex:798-820`), establishing termination and correctness
  of Algorithm 1 in the presence of a progress measure and the ascending chain condition on the
  Hankel matrix.
-/

public section

namespace Papers.arxiv_1911_04404

open Finset

/-! ### Reusable `Computable` Combinators on Lists and Linear Systems -/

section ComputableHelpers

variable {α β γ σ : Type*}

/-- Prefix-indexed fold helper used to prove `Computable` for `List.foldl`. -/
def listFoldIdx (l : List β) (init : σ) (step : σ → β → σ) : ℕ → σ
  | 0 => init
  | k + 1 =>
    match l[k]? with
    | none => listFoldIdx l init step k
    | some b => step (listFoldIdx l init step k) b

theorem listFoldIdx_take (l : List β) (init : σ) (step : σ → β → σ) (k : ℕ) :
    listFoldIdx l init step k = (l.take k).foldl step init := by
  induction k with
  | zero => simp [listFoldIdx]
  | succ k ih =>
    simp only [listFoldIdx, ih]
    cases h : l[k]? with
    | none =>
      have hk : l.length ≤ k := List.getElem?_eq_none_iff.mp h
      rw [List.take_of_length_le hk, List.take_of_length_le (Nat.le_succ_of_le hk)]
    | some b =>
      have hlt : k < l.length := by
        by_contra hge
        simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
      have hb : l[k] = b := by
        simpa [List.getElem?_eq_getElem hlt] using h
      rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, hb]

theorem listFoldIdx_length (l : List β) (init : σ) (step : σ → β → σ) :
    listFoldIdx l init step l.length = l.foldl step init := by
  rw [listFoldIdx_take, List.take_length]

variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem computable_list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  let step : α → ℕ × σ → σ := fun a p ↦
    Option.casesOn ((f a)[p.1]?) p.2 (fun b ↦ h a (p.2, b))
  have hstep : Computable₂ step := by
    refine Computable₂.mk ?_
    refine Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) ?_
    refine Computable₂.mk ?_
    exact hh.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ σ) (g a) (fun y ih ↦ step a (y, ih)) (f a).length :=
    Computable.nat_rec (Computable.list_length.comp hf) hg hstep
  refine hrec.of_eq fun a ↦ ?_
  have hEq : ∀ n,
      Nat.rec (motive := fun _ ↦ σ) (g a) (fun y ih ↦ step a (y, ih)) n =
      listFoldIdx (f a) (g a) (fun s b ↦ h a (s, b)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [listFoldIdx, step, ih]
      cases (f a)[k]? <;> rfl
  rw [hEq, listFoldIdx_length]

theorem computable_list_map {f : α → List β} {g : α → β → σ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) := by
  let step : α → List σ × β → List σ := fun a p ↦ p.1 ++ [g a p.2]
  have hstep : Computable₂ step := by
    refine Computable₂.mk ?_
    exact Computable.list_concat.comp (Computable.fst.comp Computable.snd)
      (hg.comp Computable.fst (Computable.snd.comp Computable.snd))
  have hfold : Computable fun a ↦ (f a).foldl (fun s b ↦ step a (s, b)) ([] : List σ) :=
    computable_list_foldl hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a ↦ ?_
  suffices ∀ (l : List β) (acc : List σ),
      l.foldl (fun s b ↦ s ++ [g a b]) acc = acc ++ l.map (g a) by
    simpa [step] using this (f a) []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp [List.foldl_cons, ih, List.append_assoc]

theorem computable_list_all {f : α → List β} {p : α → β → Bool}
    (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).all (p a) := by
  let step : α → Bool × β → Bool := fun a q ↦ q.1 && p a q.2
  have hstep : Computable₂ step := by
    refine Computable₂.mk ?_
    exact Primrec.and.to_comp.comp (Computable.fst.comp Computable.snd)
      (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
  have hfold : Computable fun a ↦ (f a).foldl (fun s b ↦ step a (s, b)) true :=
    computable_list_foldl hf (Computable.const true) hstep
  refine hfold.of_eq fun a ↦ ?_
  suffices ∀ (l : List β) (acc : Bool),
      l.foldl (fun s b ↦ s && p a b) acc = (acc && l.all (p a)) by
    simpa [step] using this (f a) true
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp [List.foldl_cons, ih, Bool.and_assoc]

theorem computable_list_getD (d : β) : Computable₂ (fun (l : List β) (i : ℕ) ↦ l.getD i d) :=
  (Primrec.list_getD d).to_comp

theorem computable_decide_eq [DecidableEq α] :
    Computable₂ (fun (x y : α) ↦ decide (x = y)) :=
  Computable₂.mk (Primrec.eq (α := α)).computablePred.decide

theorem computable_decide_lt : Computable₂ (fun (x y : ℕ) ↦ decide (x < y)) :=
  Computable₂.mk Primrec.nat_lt.computablePred.decide

theorem computable_decide_le : Computable₂ (fun (x y : ℕ) ↦ decide (x ≤ y)) :=
  Computable₂.mk Primrec.nat_le.computablePred.decide

theorem computable_list_sum {S : Type*} [Semiring S] [Primcodable S]
    (hOps : ComputableSemiringOps S) :
    Computable (List.sum : List S → S) := by
  let step : List S → S × S → S := fun _ p ↦ p.1 + p.2
  have hstep : Computable₂ step := by
    refine Computable₂.mk ?_
    exact hOps.add_computable.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  have hfold : Computable fun l : List S ↦ l.foldl (fun s b ↦ step l (s, b)) (0 : S) :=
    computable_list_foldl Computable.id (Computable.const (0 : S)) hstep
  refine hfold.of_eq fun l ↦ ?_
  suffices ∀ (xs : List S) (acc : S), xs.foldl (· + ·) acc = acc + xs.sum by
    simpa [step] using this l 0
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp [List.foldl_cons, ih, add_assoc]

theorem computable_list_zipWith {f : α → List β} {g : α → List γ} {h : α → β × γ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ List.zipWith (fun b c ↦ h a (b, c)) (f a) (g a) := by
  let k : α → ℕ := fun a ↦ min (f a).length (g a).length
  have hk : Computable k :=
    Primrec.nat_min.to_comp.comp (Computable.list_length.comp hf)
      (Computable.list_length.comp hg)
  let step : α → List σ × ℕ → List σ := fun a p ↦
    Option.casesOn ((f a)[p.2]?) p.1 fun b ↦
      Option.casesOn ((g a)[p.2]?) p.1 fun c ↦ p.1 ++ [h a (b, c)]
  have hstep : Computable₂ step := by
    refine Computable₂.mk ?_
    refine Computable.option_casesOn
      (Computable.list_getElem?.comp (hf.comp Computable.fst)
        (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd) ?_
    refine Computable₂.mk ?_
    refine Computable.option_casesOn
      (Computable.list_getElem?.comp (hg.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.fst.comp (Computable.snd.comp Computable.fst)) ?_
    refine Computable₂.mk ?_
    exact Computable.list_concat.comp
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (hh.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have hcomp : Computable fun a ↦
      (List.range (k a)).foldl (fun acc i ↦ step a (acc, i)) ([] : List σ) :=
    computable_list_foldl (Primrec.list_range.to_comp.comp hk) (Computable.const ([] : List σ))
      hstep
  refine hcomp.of_eq fun a ↦ ?_
  have hlen : ∀ n ≤ min (f a).length (g a).length,
      (List.range n).foldl (fun acc i ↦ step a (acc, i)) ([] : List σ) =
      List.zipWith (fun b c ↦ h a (b, c)) ((f a).take n) ((g a).take n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hnf : n < (f a).length := lt_of_lt_of_le (Nat.lt_succ_self n)
        (le_trans hn (Nat.min_le_left _ _))
      have hng : n < (g a).length := lt_of_lt_of_le (Nat.lt_succ_self n)
        (le_trans hn (Nat.min_le_right _ _))
      rw [List.range_succ, List.foldl_append, ih (Nat.le_of_succ_le hn)]
      simp only [List.foldl_cons, List.foldl_nil, step, List.getElem?_eq_getElem hnf,
        List.getElem?_eq_getElem hng]
      rw [List.take_succ_eq_append_getElem hnf, List.take_succ_eq_append_getElem hng]
      rw [List.zipWith_append]
      · simp
      · simp [List.length_take, Nat.le_of_lt hnf, Nat.le_of_lt hng]
  rw [hlen (k a) le_rfl]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [k, List.length_zipWith, List.length_take]
  · simp [List.getElem_zipWith, List.getElem_take]

theorem computablePred_isLinearSol {S : Type*} [Semiring S] [Primcodable S]
    (hOps : ComputableSemiringOps S) :
    ComputablePred (fun p : (List (List S) × List S) × List S ↦
      IsLinearSol p.1.1 p.1.2 p.2) := by
  classical
  let colCheck : ((List (List S) × List S) × List S) → ℕ → Bool := fun p i ↦
    decide ((List.zipWith (fun c r ↦ c * r.getD i 0) p.2 p.1.1).sum = p.1.2.getD i 0)
  have hcolCheck : Computable₂ colCheck := by
    refine Computable₂.mk ?_
    let mulTerm : (((List (List S) × List S) × List S) × ℕ) → S × List S → S :=
      fun q cr ↦ cr.1 * cr.2.getD q.2 0
    have hmulTerm : Computable₂ mulTerm := by
      refine Computable₂.mk ?_
      exact hOps.mul_computable.comp (Computable.fst.comp Computable.snd)
        ((computable_list_getD (0 : S)).comp
          (Computable.snd.comp Computable.snd) (Computable.snd.comp Computable.fst))
    have hzip : Computable fun q : ((List (List S) × List S) × List S) × ℕ ↦
        List.zipWith (fun c r ↦ mulTerm q (c, r)) q.1.2 q.1.1.1 :=
      computable_list_zipWith (Computable.snd.comp Computable.fst)
        (Computable.fst.comp (Computable.fst.comp Computable.fst)) hmulTerm
    exact computable_decide_eq.comp
      ((computable_list_sum hOps).comp hzip)
      ((computable_list_getD (0 : S)).comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd)
  let check : (List (List S) × List S) × List S → Bool := fun p ↦
    decide (p.2.length = p.1.1.length) && (List.range p.1.2.length).all (colCheck p)
  have hcheck : Computable check :=
    Primrec.and.to_comp.comp
      (computable_decide_eq.comp (Computable.list_length.comp Computable.snd)
        (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
      (computable_list_all
        (Primrec.list_range.to_comp.comp
          (Computable.list_length.comp (Computable.snd.comp Computable.fst)))
        hcolCheck)
  refine ComputablePred.computable_iff.mpr ⟨check, hcheck, ?_⟩
  funext ⟨⟨rows, b⟩, x⟩
  apply propext
  rw [isLinearSol_iff]
  simp only [check, colCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hcol⟩
    refine ⟨hlen, fun i hi ↦ ?_⟩
    have hci := hcol i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hci
  · rintro ⟨hlen, hcol⟩
    refine ⟨hlen, fun i hi ↦ ?_⟩
    have hci := hcol i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hci

end ComputableHelpers

/-! ### Section 4: Counterexample Suffix Progress Lemma and Theorem 1 (`thm:termination`) -/

section Termination

variable {S A : Type*} [Semiring S] [DecidableEq A]

/-- Counterexample suffix progress lemma (cf. van Heerdt 2017, Section 6, cited at
`main.tex:810-815`), proved unconditionally over any semiring `S`: adding all suffixes of a
counterexample `w` to a closed table `(S, E)` either destroys closedness or distinguishes two
linear combinations of rows in `V(S)` that agreed on `E`. -/
theorem counterexample_suffix_progress (L : List A → S) (cs : ClosednessStrategy L)
    (T : FinTable A) (hεS : [] ∈ T.rows)
    (hcl : IsTableClosed L T.rows T.cols) (w : List A)
    (hce : (hypothesis L cs T).language w ≠ L w) :
    let E' := T.cols ∪ suffixes w
    ¬ IsTableClosed L T.rows E' ∨
      ∃ α₁ α₂ : ↥(T.rows : Set (List A)) →₀ S,
        rowLin L T.rows T.cols α₁ = rowLin L T.rows T.cols α₂ ∧
        rowLin L T.rows E' α₁ ≠ rowLin L T.rows E' α₂ := by
  intro E'
  by_cases hcl' : IsTableClosed L T.rows E'
  · right
    by_contra hnodist
    push Not at hnodist
    have hdelta' : ∀ (s : ↥(T.rows : Set (List A))) (a : A),
        rowLin L T.rows E' (WFA.vecToFinsupp ((hypothesis L cs T).delta s a)) =
          srow L E' s.1 a := by
      intro s a
      obtain ⟨β, hβ⟩ := (isTableClosed_iff _ _ _).mp hcl' s.1 s.2 a
      have hres : rowLin L T.rows T.cols β = srow L T.cols s.1 a := by
        have hsub : (T.cols : Set (List A)) ⊆ (E' : Set (List A)) := fun x hx ↦
          Finset.mem_union_left _ hx
        have h1 := congrArg (restrictCols (S := S) hsub) hβ
        rw [restrictCols_rowLin, restrictCols_srow] at h1
        exact h1
      have hEqE :
          rowLin L T.rows T.cols (WFA.vecToFinsupp ((hypothesis L cs T).delta s a)) =
            rowLin L T.rows T.cols β := by
        rw [hypothesis_rowLin_delta L cs T hcl s a, hres]
      rw [hnodist _ _ hEqE, hβ]
    -- Show by induction on suffixes `v` of `w` that `obs_H(m)(v) = rowLin_{E'}(m)(v)`.
    have hobs : ∀ (v : List A) (hv : v ∈ suffixes w) (m : ↥(T.rows : Set (List A)) →₀ S),
        (hypothesis L cs T).obs m v = rowLin L T.rows E' m ⟨v, Finset.mem_union_right _ hv⟩ := by
      intro v
      induction v with
      | nil =>
        intro hv m
        rw [WFA.obs_nil, linearise_apply_finset, rowLin_apply, Finsupp.sum_fintype]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [hypothesis_out]
        · intro _; simp
      | cons a u ih =>
        intro hv m
        have hu : u ∈ suffixes w := tail_mem_suffixes hv
        rw [WFA.obs_cons, ih hu]
        rw [(hypothesis L cs T).deltaStep_eq_sum a m, map_sum, Finset.sum_apply]
        rw [rowLin_apply, Finsupp.sum_fintype]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hdelta' s a, srow_apply]
          simp [List.append_assoc]
        · intro _; simp
    have hLw : (hypothesis L cs T).language w = L w := by
      rw [WFA.language_apply, hypothesis_init_eq_single L cs T hεS,
        hobs w (self_mem_suffixes w), rowLin_single]
      simp
    exact hce hLw
  · exact Or.inl hcl'

private theorem algStep_invariants {L : List A → S} {cs : ClosednessStrategy L}
    {T T' : FinTable A} (hstep : AlgStep L cs T T') :
    T.rows ⊆ T'.rows ∧ T.cols ⊆ T'.cols := by
  cases hstep with
  | close w _ a _ =>
    exact ⟨Finset.subset_insert _ _, Finset.Subset.refl _⟩
  | counterexample _ w _ =>
    exact ⟨Finset.Subset.refl _, Finset.subset_union_left⟩

private theorem infiniteRun_invariants {L : List A → S} {cs : ClosednessStrategy L}
    {run : ℕ → FinTable A} (hrun : IsInfiniteRun L cs run) :
    (∀ n, [] ∈ (run n).rows ∧ [] ∈ (run n).cols) ∧
    (∀ n, (run n).rows ⊆ (run (n + 1)).rows ∧ (run n).cols ⊆ (run (n + 1)).cols) := by
  obtain ⟨h0, hsteps⟩ := (isInfiniteRun_iff _ _ _).mp hrun
  have hstep : ∀ n, (run n).rows ⊆ (run (n + 1)).rows ∧ (run n).cols ⊆ (run (n + 1)).cols :=
    fun n ↦ algStep_invariants (hsteps n)
  refine ⟨fun n ↦ ?_, hstep⟩
  induction n with
  | zero =>
    rw [h0]
    simp
  | succ n ih =>
    exact ⟨(hstep n).1 ih.1, (hstep n).2 ih.2⟩

/-- **Theorem 1** (`thm:termination`, `main.tex:798-820`), infinite-run formulation: in the
presence of a progress measure and the ascending chain condition on the Hankel matrix,
Algorithm 1 admits no infinite run. -/
theorem termination_no_infinite_run (L : List A → S) (cs : ClosednessStrategy L)
    (pm : ProgressMeasure L) (hACC : SatisfiesACC S (hankelSubmodule L)) :
    ¬ ∃ run : ℕ → FinTable A, IsInfiniteRun L cs run := by
  rintro ⟨run, hrun⟩
  obtain ⟨hnil, hsub⟩ := infiniteRun_invariants hrun
  obtain ⟨_, hsteps⟩ := (isInfiniteRun_iff _ _ _).mp hrun
  -- Step 1: Ascending chain `H_n ≤ hankelSubmodule L` generated by `(S_n, A*)`.
  let H : ℕ → Submodule S (hankelSubmodule L) := fun n ↦
    (tableInfSubmodule L (run n).rows).comap (hankelSubmodule L).subtype
  have hH_mono : Monotone H := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    refine Submodule.comap_mono (tableInfSubmodule_mono L ?_)
    exact Finset.coe_subset.mpr (hsub n).1
  obtain ⟨N, hN⟩ := (satisfiesACC_iff _ _).mp hACC ⟨H, hH_mono⟩
  -- Step 2: Every step `k ≥ N` must be a counterexample step.
  have hno_close : ∀ k ≥ N, IsTableClosed L (run k).rows (run k).cols := by
    intro k hk
    by_contra hnc
    have hstep := hsteps k
    generalize hnext : run (k + 1) = Tnext at hstep
    cases hstep with
    | counterexample hcl _ _ => exact hnc hcl
    | close w hw a hdef =>
      have hnotmem : (fun v ↦ L (w ++ [a] ++ v)) ∉ tableInfSubmodule L (run k).rows := by
        rw [mem_tableInfSubmodule_iff]
        rintro ⟨α, hα⟩
        have hres := congrArg (restrictAllCols (S := S) (run k).cols) hα
        rw [restrictAllCols_rowInfLin, restrictAllCols_srow] at hres
        exact cs.none_spec (run k) w hw a hdef ⟨α, hres⟩
      have hmem_next : (fun v ↦ L (w ++ [a] ++ v)) ∈
          tableInfSubmodule L
            ((insert (w ++ [a]) (run k).rows : Finset (List A)) : Set (List A)) := by
        rw [mem_tableInfSubmodule_iff]
        have hmem_rows : w ++ [a] ∈ (insert (w ++ [a]) (run k).rows : Finset (List A)) :=
          Finset.mem_insert_self _ _
        refine ⟨Finsupp.single ⟨w ++ [a], hmem_rows⟩ (1 : S), ?_⟩
        ext v
        rw [rowInfLin_single]
        simp
      have hmem_hank : (fun v ↦ L (w ++ [a] ++ v)) ∈ hankelSubmodule L :=
        tableInfSubmodule_le_hankel L
          ((insert (w ++ [a]) (run k).rows : Finset (List A)) : Set (List A)) hmem_next
      have hEq : H (k + 1) = H k := by
        have h1 : H (k + 1) = H N := hN (k + 1) (Nat.le_succ_of_le hk)
        have h2 : H k = H N := hN k hk
        exact h1.trans h2.symm
      have hin : (⟨fun v ↦ L (w ++ [a] ++ v), hmem_hank⟩ : hankelSubmodule L) ∈ H (k + 1) := by
        change (fun v ↦ L (w ++ [a] ++ v)) ∈ tableInfSubmodule L (run (k + 1)).rows
        rw [hnext]
        exact hmem_next
      rw [hEq] at hin
      exact hnotmem hin
  -- Step 3: For all `k ≥ N`, `size (run k) < size (run (k + 1))`.
  have hstrict : ∀ k ≥ N, pm.size (run k) < pm.size (run (k + 1)) := by
    intro k hk
    have hstep := hsteps k
    generalize hnext : run (k + 1) = Tnext at hstep
    cases hstep with
    | close w hw a hdef =>
      have hcl := hno_close k hk
      exact absurd ((isTableClosed_iff _ _ _).mp hcl w hw a) (cs.none_spec (run k) w hw a hdef)
    | counterexample hcl w hce =>
      have hcl_next : IsTableClosed L (run k).rows
          (((run k).cols ∪ suffixes w : Finset (List A)) : Set (List A)) := by
        have h := hno_close (k + 1) (Nat.le_succ_of_le hk)
        rw [hnext] at h
        exact h
      have hprog := counterexample_suffix_progress L cs (run k) (hnil k).1 hcl w hce
      rcases hprog with hnc' | ⟨α₁, α₂, heq, hne⟩
      · exact absurd hcl_next hnc'
      · exact pm.strict_mono (run k).rows (run k).cols ((run k).cols ∪ suffixes w)
          α₁ α₂ Finset.subset_union_left heq hne
  -- Step 4: Unbounded growth contradicts the uniform upper bound on `pm.size`.
  have hgrow : ∀ d : ℕ, pm.size (run N) + d ≤ pm.size (run (N + d)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hlt : pm.size (run (N + d)) < pm.size (run (N + (d + 1))) := by
        simpa only [Nat.add_assoc] using hstrict (N + d) (Nat.le_add_right N d)
      omega
  obtain ⟨B, hB⟩ := pm.bounded
  have h1 := hgrow (B + 1)
  have h2 := hB (run (N + (B + 1)))
  omega

/-- **Theorem 1** (`thm:termination`, `main.tex:798-820`), well-founded accessibility formulation:
`initTable` is accessible under the reversed `AlgStep` relation, so every execution terminates
in finitely many steps. -/
theorem termination_acc (L : List A → S) (cs : ClosednessStrategy L)
    (pm : ProgressMeasure L) (hACC : SatisfiesACC S (hankelSubmodule L)) :
    AlgTerminates L cs := by
  classical
  rw [algTerminates_iff]
  by_contra hnotacc
  have hstep_of_not_acc : ∀ T, ¬ Acc (fun T' T ↦ AlgStep L cs T T') T →
      ∃ T', AlgStep L cs T T' ∧ ¬ Acc (fun T' T ↦ AlgStep L cs T T') T' := by
    intro T hT
    by_contra hall
    push Not at hall
    exact hT (Acc.intro T fun T' hstep ↦ hall T' hstep)
  let seq : ℕ → { T : FinTable A // ¬ Acc (fun T' T ↦ AlgStep L cs T T') T } :=
    Nat.rec ⟨initTable, hnotacc⟩ fun _ cur ↦
      let h := hstep_of_not_acc cur.1 cur.2
      ⟨h.choose, h.choose_spec.2⟩
  refine termination_no_infinite_run L cs pm hACC
    ⟨fun n ↦ (seq n).1, (isInfiniteRun_iff _ _ _).mpr ⟨rfl, fun n ↦ ?_⟩⟩
  exact (hstep_of_not_acc (seq n).1 (seq n).2).choose_spec.1

/-- Deterministic execution of Algorithm 1 given a defect selector and an equivalence teacher,
terminating by well-founded recursion on `AlgTerminates L cs`. -/
noncomputable def runAlgorithm (L : List A → S) (cs : ClosednessStrategy L)
    (pickDefect : (T : FinTable A) → ¬ IsTableClosed L T.rows T.cols →
      { p : List A × A // ∃ hw : p.1 ∈ T.rows, cs.eval T p.1 hw p.2 = none })
    (teacher : (T : FinTable A) → (hcl : IsTableClosed L T.rows T.cols) →
      Option { w : List A // (hypothesis L cs T).language w ≠ L w })
    (hteacher_none : ∀ T hcl, teacher T hcl = none → (hypothesis L cs T).language = L)
    (hterm : AlgTerminates L cs) :
    { T : FinTable A // AlgTerminal L cs T } := by
  classical
  have hacc : Acc (fun T' T ↦ AlgStep L cs T T') initTable := (algTerminates_iff _ _).mp hterm
  refine Acc.rec (motive := fun T _ ↦ [] ∈ T.rows → [] ∈ T.cols →
      { T' : FinTable A // AlgTerminal L cs T' })
    (fun T _ ih hεS hεE ↦
      if hcl : IsTableClosed L T.rows T.cols then
        match hq : teacher T hcl with
        | none => ⟨T, ⟨hεS, hεE, hcl, hteacher_none T hcl hq⟩⟩
        | some ⟨w, hce⟩ =>
          ih ⟨T.rows, T.cols ∪ suffixes w⟩ (AlgStep.counterexample T hcl w hce)
            hεS (Finset.mem_union_left _ hεE)
      else
        let d := pickDefect T hcl
        ih ⟨insert (d.1.1 ++ [d.1.2]) T.rows, T.cols⟩
          (AlgStep.close T d.1.1 d.2.choose d.1.2 d.2.choose_spec)
          (Finset.mem_insert_of_mem hεS) hεE)
    hacc (by simp) (by simp)

/-- Correctness of the hypothesis WFA returned by `runAlgorithm` (`alg:main`, line 15,
`main.tex:724, 741-742`). -/
theorem runAlgorithm_correct (L : List A → S) (cs : ClosednessStrategy L)
    (pickDefect : (T : FinTable A) → ¬ IsTableClosed L T.rows T.cols →
      { p : List A × A // ∃ hw : p.1 ∈ T.rows, cs.eval T p.1 hw p.2 = none })
    (teacher : (T : FinTable A) → (hcl : IsTableClosed L T.rows T.cols) →
      Option { w : List A // (hypothesis L cs T).language w ≠ L w })
    (hteacher_none : ∀ T hcl, teacher T hcl = none → (hypothesis L cs T).language = L)
    (hterm : AlgTerminates L cs) :
    (hypothesis L cs
      (runAlgorithm L cs pickDefect teacher hteacher_none hterm).1).language = L :=
  (runAlgorithm L cs pickDefect teacher hteacher_none hterm).2.correct

end Termination

end Papers.arxiv_1911_04404
