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
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Overview Examples and Non-Termination over the Natural Numbers

Formalizes the running examples of Section 2 (`sec:overview`, `sec:execution_example_original`)
and the main negative result of Section 5 (`sec:naturals`, Theorem 2, `main.tex:871-1006`) of
arXiv:1911.04404 ("Learning Weighted Automata over Principal Ideal Domains" by Gerco van Heerdt,
Clemens Kupke, Jurriaan Rot, and Alexandra Silva).

## Main results

* `overviewExampleWFA_aaa`: Section 2 WFA over `ℝ` assigns weight `23` to `aaa`
  (`main.tex:258-277`).
* `exampleRealA1_aaa`, `exampleRealA2_language`: Section 2.1 hypotheses `A₁` (giving `9 ≠ 7` on
  `aaa`) and `A₂` (recognizing `a^j ↦ 2^j - 1` over `ℝ`, `main.tex:392-477`).
* `natCounterexampleWFA`, `natCounterexampleWFA_language`: the 2-state WFA `A_ℕ` over `ℕ`
  accepting `a^j ↦ 2^j - 1` (`eq:famous-automaton-over-N`, `main.tex:504-512, 886-919`).
* `natCounterexample_not_closed_of_nonempty_col`: Case 2 (`main.tex:966-995`) — no finite table
  containing `ε` and a nonempty column is closed for `L_{A_ℕ}` over `ℕ`.
* `natCounterexample_hypothesis_ne_language`: Case 1 (`main.tex:926-964`) — no closed table
  containing `ε` yields a hypothesis accepting `L_{A_ℕ}`.
* `natCounterexample_hankel_not_fg`: Remark (`main.tex:880`) — the Hankel matrix of `L_{A_ℕ}`
  over `ℕ` is not finitely generated.
* `nontermination_nat`: **Theorem 2** (`main.tex:882-997`) and Remark (`main.tex:999-1002`) —
  Algorithm 1 does not terminate on `L_{A_ℕ}` regardless of the closedness strategy used.
-/

public section

namespace Papers.arxiv_1911_04404

open Finset

/-! ### Helper lemma for words over a unary alphabet `Unit` -/

theorem list_unit_eq_replicate (w : List Unit) : w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases a
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-! ### Section 2: Running Examples over `ℝ` (`main.tex:258-277, 392-477`) -/

section RealExamples

/-- The 2-state WFA over `ℝ` from Section 2 (`main.tex:258-270`). -/
def overviewExampleWFA : WFA ℝ Unit (Fin 2) where
  delta q _ q' :=
    match q.1, q'.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 2
    | _, _ => 0
  init q := if q = 0 then 1 else 0
  out q := if q = 0 then 2 else 3

theorem overviewExampleWFA_aaa :
    overviewExampleWFA.language [(), (), ()] = 23 := by
  have hq0 : overviewExampleWFA.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ℝ)) =
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [overviewExampleWFA, WFA.deltaStep_single]
  have hq1 : overviewExampleWFA.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ℝ)) =
      (2 : ℝ) • Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [overviewExampleWFA, WFA.deltaStep_single]
  have hinit : WFA.vecToFinsupp overviewExampleWFA.init = Finsupp.single (0 : Fin 2) (1 : ℝ) := by
    ext q
    fin_cases q <;> simp [overviewExampleWFA]
  rw [WFA.language_apply, hinit]
  simp only [WFA.obs_cons, map_add, map_smul, hq0, hq1, WFA.obs_nil, linearise_single, smul_eq_mul]
  simp only [overviewExampleWFA]
  norm_num

/-- First hypothesis WFA `A₁` over `ℝ` in Section 2.1 (`main.tex:429-441`). -/
def exampleRealA1 : WFA ℝ Unit (Fin 2) where
  delta q _ q' :=
    match q.1, q'.1 with
    | 0, 1 => 1
    | 1, 1 => 3
    | _, _ => 0
  init q := if q = 0 then 1 else 0
  out q := if q = 0 then 0 else 1

theorem exampleRealA1_aaa : exampleRealA1.language [(), (), ()] = 9 := by
  have hq0 : exampleRealA1.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ℝ)) =
      Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [exampleRealA1, WFA.deltaStep_single]
  have hq1 : exampleRealA1.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ℝ)) =
      (3 : ℝ) • Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [exampleRealA1, WFA.deltaStep_single]
  have hinit : WFA.vecToFinsupp exampleRealA1.init = Finsupp.single (0 : Fin 2) (1 : ℝ) := by
    ext q
    fin_cases q <;> simp [exampleRealA1]
  rw [WFA.language_apply, hinit, WFA.obs_cons, hq0, WFA.obs_cons, hq1,
    WFA.obs_cons, map_smul, hq1, WFA.obs_nil]
  simp only [map_smul, linearise_single, smul_eq_mul, exampleRealA1]
  norm_num

/-- Second (correct) hypothesis WFA `A₂` over `ℝ` in Section 2.1 (`main.tex:460-476`). -/
def exampleRealA2 : WFA ℝ Unit (Fin 2) where
  delta q _ q' :=
    match q.1, q'.1 with
    | 0, 1 => 1
    | 1, 0 => -2
    | 1, 1 => 3
    | _, _ => 0
  init q := if q = 0 then 1 else 0
  out q := if q = 0 then 0 else 1

theorem exampleRealA2_language (j : ℕ) :
    exampleRealA2.language (List.replicate j ()) = (2 : ℝ) ^ j - 1 := by
  have hq0 : exampleRealA2.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ℝ)) =
      Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [exampleRealA2, WFA.deltaStep_single]
  have hq1 : exampleRealA2.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ℝ)) =
      (-2 : ℝ) • Finsupp.single (0 : Fin 2) 1 + (3 : ℝ) • Finsupp.single (1 : Fin 2) 1 := by
    ext q
    fin_cases q <;> simp [exampleRealA2, WFA.deltaStep_single]
  have hboth : ∀ n : ℕ,
      exampleRealA2.obs (Finsupp.single (0 : Fin 2) 1) (List.replicate n ()) = (2 : ℝ) ^ n - 1 ∧
      exampleRealA2.obs (Finsupp.single (1 : Fin 2) 1) (List.replicate n ()) =
        (2 : ℝ) ^ (n + 1) - 1 := by
    intro n
    induction n with
    | zero =>
      simp only [List.replicate_zero, WFA.obs_nil, linearise_single, smul_eq_mul, exampleRealA2]
      norm_num
    | succ n ih =>
      constructor
      · rw [List.replicate_succ, WFA.obs_cons, hq0]
        exact ih.2
      · rw [List.replicate_succ, WFA.obs_cons, hq1, map_add, Pi.add_apply,
          map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ih.1, ih.2]
        ring
  have hinit : WFA.vecToFinsupp exampleRealA2.init = Finsupp.single (0 : Fin 2) (1 : ℝ) := by
    ext q
    fin_cases q <;> simp [exampleRealA2]
  rw [WFA.language_apply, hinit]
  exact (hboth j).1

end RealExamples

/-! ### Section 5: Non-Termination over `ℕ` (`sec:naturals`, `main.tex:871-1006`) -/

section NatCounterexample

/-- The 2-state WFA `A_ℕ` over `ℕ` from eq. `(1)` and Theorem 2 (`main.tex:504-512, 886-901`). -/
def natCounterexampleWFA : WFA ℕ Unit (Fin 2) where
  delta q _ q' :=
    match q.1, q'.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 2
    | _, _ => 0
  init q := if q = 0 then 1 else 0
  out q := if q = 0 then 0 else 1

private theorem natCounterexampleWFA_delta_q0 :
    natCounterexampleWFA.deltaStep () (Finsupp.single (0 : Fin 2) (1 : ℕ)) =
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 := by
  ext q
  fin_cases q <;> simp [natCounterexampleWFA, WFA.deltaStep_single]

private theorem natCounterexampleWFA_delta_q1 :
    natCounterexampleWFA.deltaStep () (Finsupp.single (1 : Fin 2) (1 : ℕ)) =
      (2 : ℕ) • Finsupp.single (1 : Fin 2) 1 := by
  ext q
  fin_cases q <;> simp [natCounterexampleWFA, WFA.deltaStep_single]

/-- Observability of state `q₁`: `obs_{A_ℕ}(q₁)(a^j) = 2^j` (`main.tex:903`). -/
theorem natCounterexampleWFA_obs_q1 (j : ℕ) :
    natCounterexampleWFA.obs (Finsupp.single (1 : Fin 2) 1) (List.replicate j ()) = 2 ^ j := by
  induction j with
  | zero =>
    simp [natCounterexampleWFA]
  | succ j ih =>
    rw [List.replicate_succ, WFA.obs_cons, natCounterexampleWFA_delta_q1,
      map_smul, Pi.smul_apply, smul_eq_mul, ih]
    ring

/-- Observability of state `q₀`: `obs_{A_ℕ}(q₀)(a^j) = 2^j - 1` (`main.tex:904-918`). -/
theorem natCounterexampleWFA_obs_q0 (j : ℕ) :
    natCounterexampleWFA.obs (Finsupp.single (0 : Fin 2) 1) (List.replicate j ()) = 2 ^ j - 1 := by
  induction j with
  | zero =>
    simp [natCounterexampleWFA]
  | succ j ih =>
    rw [List.replicate_succ, WFA.obs_cons, natCounterexampleWFA_delta_q0,
      map_add, Pi.add_apply, ih, natCounterexampleWFA_obs_q1]
    have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega

/-- The language accepted by `A_ℕ` is `a^j ↦ 2^j - 1` (`main.tex:902-905`). -/
theorem natCounterexampleWFA_language (w : List Unit) :
    natCounterexampleWFA.language w = 2 ^ w.length - 1 := by
  have hinit : WFA.vecToFinsupp natCounterexampleWFA.init =
      Finsupp.single (0 : Fin 2) (1 : ℕ) := by
    ext q
    fin_cases q <;> simp [natCounterexampleWFA]
  rw [WFA.language_apply, hinit]
  conv_lhs => rw [list_unit_eq_replicate w]
  exact natCounterexampleWFA_obs_q0 w.length

/-- The language `L_{A_ℕ}` is injective (`main.tex:919`). -/
theorem natCounterexampleWFA_language_injective :
    Function.Injective natCounterexampleWFA.language := by
  intro w₁ w₂ h
  rw [natCounterexampleWFA_language, natCounterexampleWFA_language] at h
  have h1 : 1 ≤ 2 ^ w₁.length := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ w₂.length := Nat.one_le_two_pow
  have hpow : 2 ^ w₁.length = 2 ^ w₂.length := by omega
  have hlen : w₁.length = w₂.length := Nat.pow_right_injective (by norm_num) hpow
  rw [list_unit_eq_replicate w₁, list_unit_eq_replicate w₂, hlen]

/-- Elementary `ℕ` identity avoiding subtraction pitfalls:
`2^(j + m) - 1 = 2^m * (2^j - 1) + (2^m - 1)`. -/
private theorem two_pow_add_sub_one (j m : ℕ) :
    2 ^ (j + m) - 1 = 2 ^ m * (2 ^ j - 1) + (2 ^ m - 1) := by
  have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hm : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hjm : 1 ≤ 2 ^ (j + m) := Nat.one_le_two_pow
  zify [hj, hm, hjm]
  rw [pow_add]
  ring

/-- Core contradiction from `∑ k_s * (2^{|s|} - 1) = 2^{n+1} - 1` and `∑ k_s = 1` when
`∀ s ∈ S, |s| ≤ n` (`main.tex:960-962, 992-993`). -/
private theorem contradiction_of_sum_eq_one {S : Finset (List Unit)} {n : ℕ}
    (hmax : ∀ s ∈ S, s.length ≤ n) (k : ↥(S : Set (List Unit)) → ℕ)
    (hsum1 : ∑ s : ↥(S : Set (List Unit)), k s = 1)
    (hval : ∑ s : ↥(S : Set (List Unit)), k s * (2 ^ s.1.length - 1) = 2 ^ (n + 1) - 1) :
    False := by
  have hex : ∃ s₁ : ↥(S : Set (List Unit)), k s₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ s : ↥(S : Set (List Unit)), k s = 0 := Finset.sum_eq_zero fun s _ ↦ hall s
    omega
  obtain ⟨s₁, hs₁_ne⟩ := hex
  have hle1 : k s₁ ≤ 1 := by
    have h := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₁)
    omega
  have hs₁ : k s₁ = 1 := by omega
  have hzero : ∀ s : ↥(S : Set (List Unit)), s ≠ s₁ → k s = 0 := by
    intro s hne
    have hpair : k s₁ + k s ≤ ∑ x : ↥(S : Set (List Unit)), k x := by
      have hsub : ({s₁, s} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := k) hsub
      rw [Finset.sum_pair hne.symm] at hle
      exact hle
    omega
  have hsingle : ∑ s : ↥(S : Set (List Unit)), k s * (2 ^ s.1.length - 1) =
      2 ^ s₁.1.length - 1 := by
    rw [Finset.sum_eq_single s₁]
    · simp [hs₁]
    · intro s _ hsne
      simp [hzero s hsne]
    · intro h; exact absurd (Finset.mem_univ s₁) h
  rw [hsingle] at hval
  have h1 : 1 ≤ 2 ^ s₁.1.length := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hpow : 2 ^ s₁.1.length = 2 ^ (n + 1) := by omega
  have hlen : s₁.1.length = n + 1 := Nat.pow_right_injective (by norm_num) hpow
  have hle : s₁.1.length ≤ n := hmax s₁.1 s₁.2
  omega

/-- **Section 5, Case 2** (`main.tex:966-995`): no finite table `(S, E)` with `ε ∈ S`, `ε ∈ E`, and
at least one nonempty column `a^m ∈ E` (`m ≥ 1`) is closed for `L_{A_ℕ}` over `ℕ`. -/
theorem natCounterexample_not_closed_of_nonempty_col (T : FinTable Unit)
    (hεS : [] ∈ T.rows) (hεE : [] ∈ T.cols)
    (hne : ∃ e ∈ T.cols, 1 ≤ e.length) :
    ¬ IsTableClosed natCounterexampleWFA.language T.rows T.cols := by
  intro hcl
  obtain ⟨e, heE, hm⟩ := hne
  let J : Finset ℕ := T.rows.image List.length
  have hJne : J.Nonempty := ⟨0, Finset.mem_image.mpr ⟨[], hεS, rfl⟩⟩
  let n : ℕ := J.max' hJne
  have hn_mem : n ∈ J := Finset.max'_mem J hJne
  obtain ⟨w_max, hw_max_mem, hw_max_len⟩ := Finset.mem_image.mp hn_mem
  have hmax : ∀ s ∈ T.rows, s.length ≤ n := fun s hs ↦
    Finset.le_max' J s.length (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  obtain ⟨α, hα⟩ := (isTableClosed_iff _ _ _).mp hcl w_max hw_max_mem ()
  -- Evaluate at column `[] ∈ T.cols`.
  have h0 := congrFun hα ⟨[], hεE⟩
  rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply] at h0
  simp only [List.append_nil, natCounterexampleWFA_language, List.length_append,
    List.length_singleton, hw_max_len] at h0
  -- Evaluate at column `e ∈ T.cols` with `m = e.length ≥ 1`.
  have hm_eq := congrFun hα ⟨e, heE⟩
  rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply] at hm_eq
  simp only [natCounterexampleWFA_language, List.length_append, List.length_singleton,
    hw_max_len] at hm_eq
  -- Expand `2^(|s| + m) - 1 = 2^m * (2^|s| - 1) + (2^m - 1)` on both sides.
  have hexp : ∑ s : ↥(T.rows : Set (List Unit)), α s * (2 ^ (s.1.length + e.length) - 1) =
      2 ^ e.length * (∑ s : ↥(T.rows : Set (List Unit)), α s * (2 ^ s.1.length - 1)) +
      (2 ^ e.length - 1) * (∑ s : ↥(T.rows : Set (List Unit)), α s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [two_pow_add_sub_one s.1.length e.length]
    ring
  rw [hexp, h0, two_pow_add_sub_one (n + 1) e.length] at hm_eq
  have hpow_ge : 2 ≤ 2 ^ e.length := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e.length := Nat.pow_le_pow_right (by norm_num) hm
  have hpos : 0 < 2 ^ e.length - 1 := by omega
  have hmul_eq : (2 ^ e.length - 1) * (∑ s : ↥(T.rows : Set (List Unit)), α s) =
      (2 ^ e.length - 1) * 1 := by
    omega
  have hsum1 : ∑ s : ↥(T.rows : Set (List Unit)), α s = 1 :=
    Nat.eq_of_mul_eq_mul_left hpos hmul_eq
  exact contradiction_of_sum_eq_one hmax (fun s ↦ α s) hsum1 h0

/-- **Section 5, Case 1** (`main.tex:926-964`): for any closedness strategy `cs` and any closed
finite table `(S, E)` with `ε ∈ S` and `ε ∈ E`, the constructed hypothesis does not accept
`L_{A_ℕ}`. -/
theorem natCounterexample_hypothesis_ne_language
    (cs : ClosednessStrategy natCounterexampleWFA.language) (T : FinTable Unit)
    (hεS : [] ∈ T.rows) (hεE : [] ∈ T.cols)
    (hcl : IsTableClosed natCounterexampleWFA.language T.rows T.cols) :
    (hypothesis natCounterexampleWFA.language cs T).language ≠ natCounterexampleWFA.language := by
  intro hEq
  let H := hypothesis natCounterexampleWFA.language cs T
  let J : Finset ℕ := T.rows.image List.length
  have hJne : J.Nonempty := ⟨0, Finset.mem_image.mpr ⟨[], hεS, rfl⟩⟩
  let n : ℕ := J.max' hJne
  have hmax : ∀ s ∈ T.rows, s.length ≤ n := fun s hs ↦
    Finset.le_max' J s.length (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
  -- `k` is the state-weight vector reached by `H` on `a^(n+1)`.
  let m₁ : ↥(T.rows : Set (List Unit)) →₀ ℕ := H.reachWord (List.replicate (n + 1) ())
  have hval1 : ∑ s : ↥(T.rows : Set (List Unit)), m₁ s * (2 ^ s.1.length - 1) =
      2 ^ (n + 1) - 1 := by
    have hL := congrFun hEq (List.replicate (n + 1) ())
    rw [WFA.language_eq_out_reachWord, linearise_apply_finset, natCounterexampleWFA_language,
      List.length_replicate] at hL
    simpa [H, hypothesis_out, natCounterexampleWFA_language, smul_eq_mul, m₁] using hL
  -- Next step `a^(n+2) = a^(n+1) ++ [()]`.
  have hval2 : ∑ s : ↥(T.rows : Set (List Unit)), m₁ s * (2 ^ (s.1.length + 1) - 1) =
      2 ^ (n + 2) - 1 := by
    have hL := congrFun hEq (List.replicate (n + 1) () ++ [()])
    have hlen : (List.replicate (n + 1) () ++ [()]).length = n + 2 := by simp
    rw [WFA.language_eq_out_reachWord, WFA.reachWord_append_singleton,
      natCounterexampleWFA_language, hlen] at hL
    have hstep : H.deltaStep () m₁ =
        ∑ s : ↥(T.rows : Set (List Unit)),
          m₁ s • WFA.vecToFinsupp (H.delta s ()) :=
      H.deltaStep_eq_sum () m₁
    rw [show H.reachWord (List.replicate (n + 1) ()) = m₁ from rfl, hstep, map_sum] at hL
    have hterm : ∀ s : ↥(T.rows : Set (List Unit)),
        linearise H.out (m₁ s • WFA.vecToFinsupp (H.delta s ())) =
          m₁ s * (2 ^ (s.1.length + 1) - 1) := by
      intro s
      rw [map_smul, smul_eq_mul]
      congr 1
      have hrow := congrFun (hypothesis_rowLin_delta natCounterexampleWFA.language cs T hcl s ())
        ⟨[], hεE⟩
      rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply] at hrow
      rw [linearise_apply_finset]
      have hlhs : ∑ x : ↥(T.rows : Set (List Unit)),
          WFA.vecToFinsupp (H.delta s ()) x • H.out x =
          ∑ x : ↥(T.rows : Set (List Unit)),
            WFA.vecToFinsupp (H.delta s ()) x * natCounterexampleWFA.language (x.1 ++ []) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [H, hypothesis_out]
      rw [hlhs, hrow, List.append_nil, natCounterexampleWFA_language]
      simp
    have hsum_eq : ∑ s : ↥(T.rows : Set (List Unit)),
        linearise H.out (m₁ s • WFA.vecToFinsupp (H.delta s ())) =
        ∑ s : ↥(T.rows : Set (List Unit)), m₁ s * (2 ^ (s.1.length + 1) - 1) :=
      Finset.sum_congr rfl fun s _ ↦ hterm s
    rw [hsum_eq] at hL
    exact hL
  -- Expand `2^(|s| + 1) - 1 = 2 * (2^|s| - 1) + 1`.
  have hexp : ∑ s : ↥(T.rows : Set (List Unit)), m₁ s * (2 ^ (s.1.length + 1) - 1) =
      2 * (∑ s : ↥(T.rows : Set (List Unit)), m₁ s * (2 ^ s.1.length - 1)) +
      ∑ s : ↥(T.rows : Set (List Unit)), m₁ s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 := two_pow_add_sub_one s.1.length 1
    simp only [pow_one, Nat.reduceSub] at h1
    rw [h1]
    ring
  rw [hexp, hval1] at hval2
  have h2 := two_pow_add_sub_one (n + 1) 1
  simp only [pow_one, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd] at h2
  have hsum1 : ∑ s : ↥(T.rows : Set (List Unit)), m₁ s = 1 := by omega
  exact contradiction_of_sum_eq_one hmax (fun s ↦ m₁ s) hsum1 hval1

/-- **Section 5 Remark** (`main.tex:999-1002`): no closedness strategy admits any terminal
observation table `(S, E)` for `L_{A_ℕ}`. -/
theorem natCounterexample_no_terminal
    (cs : ClosednessStrategy natCounterexampleWFA.language) :
    ¬ ∃ T : FinTable Unit, AlgTerminal natCounterexampleWFA.language cs T := by
  rintro ⟨T, hterm⟩
  exact natCounterexample_hypothesis_ne_language cs T hterm.nil_mem_rows hterm.nil_mem_cols
    hterm.closed hterm.correct

/-- **Section 5, explicit infinite run**: for any closedness strategy `cs`, Algorithm 1 admits an
infinite execution on `L_{A_ℕ}`. -/
theorem natCounterexample_exists_infinite_run
    (cs : ClosednessStrategy natCounterexampleWFA.language) :
    ∃ run : ℕ → FinTable Unit, IsInfiniteRun natCounterexampleWFA.language cs run := by
  classical
  have hnext : ∀ T : FinTable Unit, [] ∈ T.rows → [] ∈ T.cols →
      ∃ T' : FinTable Unit, AlgStep natCounterexampleWFA.language cs T T' ∧
        [] ∈ T'.rows ∧ [] ∈ T'.cols := by
    intro T hεS hεE
    by_cases hcl : IsTableClosed natCounterexampleWFA.language T.rows T.cols
    · have hne : (hypothesis natCounterexampleWFA.language cs T).language ≠
          natCounterexampleWFA.language :=
        natCounterexample_hypothesis_ne_language cs T hεS hεE hcl
      have hex : ∃ w : List Unit,
          (hypothesis natCounterexampleWFA.language cs T).language w ≠
            natCounterexampleWFA.language w := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨w, hce⟩ := hex
      exact ⟨⟨T.rows, T.cols ∪ suffixes w⟩, AlgStep.counterexample T hcl w hce,
        hεS, Finset.mem_union_left _ hεE⟩
    · rw [cs.isTableClosed_iff T] at hcl
      push Not at hcl
      obtain ⟨w, hw, a, hnone⟩ := hcl
      cases hval : cs.eval T w hw a with
      | some _ => simp [hval] at hnone
      | none =>
        exact ⟨⟨insert (w ++ [a]) T.rows, T.cols⟩, AlgStep.close T w hw a hval,
          Finset.mem_insert_of_mem hεS, hεE⟩
  let seq : ℕ → { T : FinTable Unit // [] ∈ T.rows ∧ [] ∈ T.cols } :=
    Nat.rec ⟨initTable, by simp, by simp⟩ fun _ cur ↦
      let h := hnext cur.1 cur.2.1 cur.2.2
      ⟨h.choose, h.choose_spec.2⟩
  refine ⟨fun n ↦ (seq n).1, (isInfiniteRun_iff _ _ _).mpr ⟨rfl, fun n ↦ ?_⟩⟩
  exact (hnext (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.1

/-- **Section 5, Remark on Hankel matrix** (`main.tex:880`): the Hankel matrix of `L_{A_ℕ}` over
`ℕ` is not finitely generated. -/
theorem natCounterexample_hankel_not_fg :
    ¬ (hankelSubmodule natCounterexampleWFA.language).FG := by
  classical
  rintro ⟨G, hG⟩
  -- Each generator `g ∈ G` lies in `hankelSubmodule`, hence is a finite combination of rows.
  have hmem : ∀ g ∈ G, ∃ α : List Unit →₀ ℕ, rowFullLin natCounterexampleWFA.language α = g :=
    fun g hg ↦ (mem_hankelSubmodule_iff _ _).mp (hG ▸ Submodule.subset_span hg)
  choose αOf hαOf using hmem
  let S : Finset (List Unit) := insert [] (G.attach.biUnion fun g ↦ (αOf g.1 g.2).support)
  let E : Finset (List Unit) := {[], [()]}
  have hclosed : IsTableClosed natCounterexampleWFA.language S E := by
    rw [isTableClosed_iff]
    intro w hw a
    have hrow_in : (fun v ↦ natCounterexampleWFA.language (w ++ [a] ++ v)) ∈
        hankelSubmodule natCounterexampleWFA.language := by
      rw [mem_hankelSubmodule_iff]
      refine ⟨Finsupp.single (w ++ [a]) (1 : ℕ), ?_⟩
      ext v; simp [rowFullLin_single]
    rw [← hG] at hrow_in
    -- Express `hrow_in` as a finite `ℕ`-linear combination of `G`, hence of `S`.
    obtain ⟨c, -, hc⟩ := (Submodule.mem_span_finset (R := ℕ) (s := G)).mp hrow_in
    let β : List Unit →₀ ℕ := ∑ g ∈ G.attach, c g.1 • αOf g.1 g.2
    have hβ_row : rowFullLin natCounterexampleWFA.language β =
        fun v ↦ natCounterexampleWFA.language (w ++ [a] ++ v) := by
      rw [map_sum]
      have h1 : ∑ g ∈ G.attach,
          rowFullLin natCounterexampleWFA.language (c g.1 • αOf g.1 g.2) =
          ∑ g ∈ G, c g • g := by
        rw [← Finset.sum_attach G (fun g ↦ c g • g)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [map_smul, hαOf g.1 g.2]
      rw [h1, hc]
    have hsupp : β.support ⊆ S := by
      intro u hu
      by_contra huS
      have hzero : β u = 0 := by
        change Finsupp.applyAddHom u (∑ g ∈ G.attach, c g.1 • αOf g.1 g.2) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        have hu_not : u ∉ (αOf g.1 g.2).support := fun hmem ↦
          huS (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, Finset.mem_attach _ g, hmem⟩))
        have h0 : αOf g.1 g.2 u = 0 := Finsupp.notMem_support_iff.mp hu_not
        change c g.1 * αOf g.1 g.2 u = 0
        simp [h0]
      exact (Finsupp.mem_support_iff.mp hu) hzero
    let γ : ↥(S : Set (List Unit)) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun s ↦ β s.1
    refine ⟨γ, ?_⟩
    ext ⟨v, hv⟩
    rw [rowLin_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), srow_apply]
    have hfull := congrFun hβ_row v
    rw [rowFullLin_apply] at hfull
    rw [← hfull, Finsupp.sum]
    have hlhs : ∑ i : ↥(S : Set (List Unit)),
        γ i * natCounterexampleWFA.language (i.1 ++ v) =
        ∑ u ∈ S, β u * natCounterexampleWFA.language (u ++ v) := by
      simpa [γ] using (Finset.sum_coe_sort S fun u ↦ β u * natCounterexampleWFA.language (u ++ v))
    rw [hlhs]
    symm
    refine Finset.sum_subset hsupp fun x _ hx ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hx]
  exact natCounterexample_not_closed_of_nonempty_col ⟨S, E⟩ (Finset.mem_insert_self _ _)
    (by simp [E]) ⟨[()], by simp [E], by simp⟩ hclosed

/-- **Theorem 2** (`main.tex:882-997`): there exists a WFA `A_ℕ` over `ℕ` such that Algorithm 1
does not terminate on `L_{A_ℕ}` regardless of the closedness strategy used. -/
theorem nontermination_nat :
    ∃ aut : WFA ℕ Unit (Fin 2),
      ∀ cs : ClosednessStrategy aut.language,
        ¬ AlgTerminates aut.language cs ∧
        (¬ ∃ T : FinTable Unit, AlgTerminal aut.language cs T) ∧
        ∃ run : ℕ → FinTable Unit, IsInfiniteRun aut.language cs run := by
  refine ⟨natCounterexampleWFA, fun cs ↦ ?_⟩
  have hinf := natCounterexample_exists_infinite_run cs
  have hnoterm : ¬ AlgTerminates natCounterexampleWFA.language cs := by
    rw [algTerminates_iff]
    intro hacc
    obtain ⟨run, hrun⟩ := hinf
    obtain ⟨hrun0, hrunstep⟩ := (isInfiniteRun_iff _ _ _).mp hrun
    have hnot : ∀ T, Acc (fun T' T ↦ AlgStep natCounterexampleWFA.language cs T T') T →
        ∀ k, run k = T → False := by
      intro T hT
      induction hT with
      | intro T _ ih =>
        intro k hk
        exact ih (run (k + 1)) (hk ▸ hrunstep k) (k + 1) rfl
    exact hnot initTable hacc 0 hrun0
  exact ⟨hnoterm, natCounterexample_no_terminal cs, hinf⟩

end NatCounterexample

end Papers.arxiv_1911_04404
