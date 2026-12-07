module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Wallis, "Subrearrangement-invariant
   function spaces", arXiv:1903.04009v2, https://arxiv.org/abs/1903.04009v2. Original paper
   copyright (c) 2019-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Papers.arxiv_1903_04009.GarlingSeqBasis

import Mathlib.Data.Finset.Sort

/-!
# Non-Symmetry of Garling Sequence Spaces `g(w, p)`

Self-contained formalization of the non-symmetry of the canonical unit-vector basis of `g(w, p)`
and the failure of essential rearrangement-invariance of `garlingSeqFunctionNorm` (`[AAW18]`
Proposition 2.4 and `[AALW18]` Lemma 3.1) supporting Section 3 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms:

- **Failure of essential rearrangement-invariance**:
  `not_isEssentiallyRearrangementInvariantNorm_garlingSeqFunctionNorm`.
- **Non-symmetry of the unit-vector basis**:
  `not_isSymmetric_garlingSeqBasis`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Non-Symmetry of `g(w, p)` (`[AAW18]` Prop. 2.4, `[AALW18]` Lemma 3.1) -/

private lemma exists_next_garling_cutoff (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (s n : ℕ) (K : ℝ) :
    ∃ n' : ℕ, n < n' ∧ (2 ^ (s + 1) + 1 : ℝ) * garlingWeightSum w n ≤ garlingWeightSum w n' ∧
      w n' * max K 0 ≤ 1 := by
  have h1 : ∀ᶠ m in atTop, n < m := eventually_gt_atTop n
  have h2 : ∀ᶠ m in atTop, (2 ^ (s + 1) + 1 : ℝ) * garlingWeightSum w n ≤ garlingWeightSum w m :=
    (tendsto_garlingWeightSum_atTop hw).eventually_ge_atTop _
  have h3 : ∀ᶠ m in atTop, w m * max K 0 ≤ 1 := by
    have h_lim : Tendsto (fun m => w m * max K 0) atTop (𝓝 0) := by
      simpa using hw.tendsto_zero.mul_const (max K 0)
    exact (h_lim.eventually_lt_const zero_lt_one).mono fun _ hm => hm.le
  exact (h1.and (h2.and h3)).exists

private noncomputable def garlingCutoffPair (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) :
    ℕ → ℕ × ℝ :=
  Nat.rec (0, 0) fun s prev =>
    let n' := Nat.find (exists_next_garling_cutoff w hw s prev.1 prev.2)
    (n', prev.2 + (garlingWeightSum w n' - garlingWeightSum w prev.1)⁻¹ * (n' : ℝ))

private noncomputable def garlingSeqCutoff (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (s : ℕ) : ℕ :=
  (garlingCutoffPair w hw s).1

private noncomputable def garlingSeqAcc (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (s : ℕ) : ℝ :=
  (garlingCutoffPair w hw s).2

@[simp] private lemma garlingSeqCutoff_zero (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) :
    garlingSeqCutoff w hw 0 = 0 := rfl

@[simp] private lemma garlingSeqAcc_zero (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) :
    garlingSeqAcc w hw 0 = 0 := rfl

private lemma garlingSeqCutoff_lt_succ (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (s : ℕ) :
    garlingSeqCutoff w hw s < garlingSeqCutoff w hw (s + 1) :=
  (Nat.find_spec (exists_next_garling_cutoff w hw s
    (garlingSeqCutoff w hw s) (garlingSeqAcc w hw s))).1

private lemma garlingSeqCutoff_strictMono (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) :
    StrictMono (garlingSeqCutoff w hw) :=
  strictMono_nat_of_lt_succ (garlingSeqCutoff_lt_succ w hw)

private lemma garlingSeqCutoff_sum_growth (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (s : ℕ) :
    (2 ^ (s + 1) + 1 : ℝ) * garlingWeightSum w (garlingSeqCutoff w hw s) ≤
      garlingWeightSum w (garlingSeqCutoff w hw (s + 1)) :=
  (Nat.find_spec (exists_next_garling_cutoff w hw s
    (garlingSeqCutoff w hw s) (garlingSeqAcc w hw s))).2.1

private lemma garlingSeqAcc_nonneg (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (s : ℕ) :
    0 ≤ garlingSeqAcc w hw s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hdiff : 0 < garlingWeightSum w (garlingSeqCutoff w hw (s + 1)) -
        garlingWeightSum w (garlingSeqCutoff w hw s) :=
      sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw s))
    change 0 ≤ garlingSeqAcc w hw s +
      (garlingWeightSum w (garlingSeqCutoff w hw (s + 1)) -
        garlingWeightSum w (garlingSeqCutoff w hw s))⁻¹ *
          (garlingSeqCutoff w hw (s + 1) : ℝ)
    positivity

private lemma garlingSeqAcc_eq_sum (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (s : ℕ) :
    garlingSeqAcc w hw s =
      ∑ t ∈ Finset.range s,
        (garlingWeightSum w (garlingSeqCutoff w hw (t + 1)) -
          garlingWeightSum w (garlingSeqCutoff w hw t))⁻¹ *
            (garlingSeqCutoff w hw (t + 1) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma garlingSeq_w_mul_acc_le_one (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (s : ℕ) :
    w (garlingSeqCutoff w hw (s + 1)) * garlingSeqAcc w hw s ≤ 1 := by
  have h := (Nat.find_spec (exists_next_garling_cutoff w hw s
    (garlingSeqCutoff w hw s) (garlingSeqAcc w hw s))).2.2
  have hcut : garlingSeqCutoff w hw (s + 1) =
      Nat.find (exists_next_garling_cutoff w hw s
        (garlingSeqCutoff w hw s) (garlingSeqAcc w hw s)) := rfl
  have hmax : max (garlingSeqAcc w hw s) 0 = garlingSeqAcc w hw s :=
    max_eq_left (garlingSeqAcc_nonneg w hw s)
  calc w (garlingSeqCutoff w hw (s + 1)) * garlingSeqAcc w hw s
    _ = w (Nat.find (exists_next_garling_cutoff w hw s
          (garlingSeqCutoff w hw s) (garlingSeqAcc w hw s))) *
        max (garlingSeqAcc w hw s) 0 := by rw [← hcut, hmax]
    _ ≤ 1 := h

private noncomputable def garlingRevPerm (N : ℕ → ℕ) (_hN0 : N 0 = 0) (hN : StrictMono N)
    (n : ℕ) : ℕ :=
  let k := Nat.find (show ∃ j, n < N j from ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_apply_of_strictMono_nat hN _)⟩)
  let m := k - 1
  N m + (N (m + 1) - 1 - n)

private lemma garlingRevPerm_mem {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN : StrictMono N)
    {m n : ℕ} (hlo : N m ≤ n) (hhi : n < N (m + 1)) :
    garlingRevPerm N hN0 hN n = N m + (N (m + 1) - 1 - n) := by
  have h_ex : ∃ j, n < N j := ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_apply_of_strictMono_nat hN _)⟩
  have hk_eq : Nat.find h_ex = m + 1 := by
    refine le_antisymm (Nat.find_min' h_ex hhi) ?_
    by_contra hlt
    have hk_le : Nat.find h_ex ≤ m := Nat.lt_succ_iff.1 (not_le.1 hlt)
    have hP : n < N (Nat.find h_ex) := Nat.find_spec h_ex
    exact not_lt.2 (hlo.trans' (hN.monotone hk_le)) hP
  dsimp only [garlingRevPerm]
  rw [hk_eq]
  simp

private lemma garlingRevPerm_involutive (N : ℕ → ℕ) (hN0 : N 0 = 0) (hN : StrictMono N) :
    Function.Involutive (garlingRevPerm N hN0 hN) := by
  intro n
  let h_ex : ∃ j, n < N j := ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_apply_of_strictMono_nat hN _)⟩
  let k := Nat.find h_ex
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
    have hlt : n < N k := Nat.find_spec h_ex
    rw [hk0, hN0] at hlt
    omega
  let m := k - 1
  have hm_succ : m + 1 = k := Nat.sub_add_cancel hk_pos
  have hlo : N m ≤ n := not_lt.1 (Nat.find_min h_ex (by omega : m < k))
  have hhi : n < N (m + 1) := hm_succ ▸ Nat.find_spec h_ex
  have h1 : garlingRevPerm N hN0 hN n = N m + (N (m + 1) - 1 - n) :=
    garlingRevPerm_mem hN0 hN hlo hhi
  have hlo' : N m ≤ garlingRevPerm N hN0 hN n := by rw [h1]; omega
  have hhi' : garlingRevPerm N hN0 hN n < N (m + 1) := by rw [h1]; omega
  rw [garlingRevPerm_mem hN0 hN hlo' hhi', h1]
  omega

private noncomputable def garlingRevPermEquiv (N : ℕ → ℕ) (hN0 : N 0 = 0) (hN : StrictMono N) :
    ℕ ≃ ℕ :=
  (garlingRevPerm_involutive N hN0 hN).toPerm (garlingRevPerm N hN0 hN)

@[simp] private lemma garlingRevPermEquiv_symm (N : ℕ → ℕ) (hN0 : N 0 = 0) (hN : StrictMono N) :
    (garlingRevPermEquiv N hN0 hN).symm = garlingRevPermEquiv N hN0 hN := rfl

private lemma garlingRevPermEquiv_apply_add {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN : StrictMono N)
    {m r : ℕ} (hr : r < N (m + 1) - N m) :
    garlingRevPermEquiv N hN0 hN (N m + r) = N (m + 1) - 1 - r := by
  have hle : N m ≤ N (m + 1) := (hN (Nat.lt_succ_self m)).le
  have hlo : N m ≤ N m + r := Nat.le_add_right _ _
  have hhi : N m + r < N (m + 1) := by omega
  change garlingRevPerm N hN0 hN (N m + r) = _
  rw [garlingRevPerm_mem hN0 hN hlo hhi]
  omega

private noncomputable def garlingNonSymmCoeff (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (t : ℕ) : ℝ :=
  (garlingWeightSum w (garlingSeqCutoff w hw (t + 1)) -
    garlingWeightSum w (garlingSeqCutoff w hw t)) ^ (-(1 / p))

private lemma garlingNonSymmCoeff_pos (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (p : ℝ) (t : ℕ) :
    0 < garlingNonSymmCoeff w hw p t := by
  have hdiff : 0 < garlingWeightSum w (garlingSeqCutoff w hw (t + 1)) -
      garlingWeightSum w (garlingSeqCutoff w hw t) :=
    sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))
  exact Real.rpow_pos_of_pos hdiff _

private lemma garlingNonSymmCoeff_rpow (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) (t : ℕ) :
    garlingNonSymmCoeff w hw p t ^ p =
      (garlingWeightSum w (garlingSeqCutoff w hw (t + 1)) -
        garlingWeightSum w (garlingSeqCutoff w hw t))⁻¹ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hdiff : 0 ≤ garlingWeightSum w (garlingSeqCutoff w hw (t + 1)) -
      garlingWeightSum w (garlingSeqCutoff w hw t) :=
    (sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))).le
  rw [garlingNonSymmCoeff, ← Real.rpow_mul hdiff, neg_mul, one_div_mul_cancel hp_pos.ne',
    Real.rpow_neg_one]

private noncomputable def garlingForwardBlock (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M : ℕ) : GarlingSeqSpace w hw p hp :=
  ∑ t ∈ Finset.range M,
    ∑ k ∈ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1)),
      garlingNonSymmCoeff w hw p t • garlingSeqBasis w hw p hp k

private noncomputable def garlingBackwardBlock (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M : ℕ) : GarlingSeqSpace w hw p hp :=
  ∑ t ∈ Finset.range M,
    ∑ k ∈ Finset.Ico (garlingSeqCutoff w hw M - garlingSeqCutoff w hw (t + 1))
        (garlingSeqCutoff w hw M - garlingSeqCutoff w hw t),
      garlingNonSymmCoeff w hw p t • garlingSeqBasis w hw p hp k

private lemma garlingForwardBlock_val (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M n : ℕ) :
    (garlingForwardBlock w hw p hp M).val n =
      ∑ t ∈ Finset.range M,
        if n ∈ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1))
        then garlingNonSymmCoeff w hw p t else 0 := by
  rw [garlingForwardBlock, garlingSeq_val_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [garlingSeq_val_sum]
  simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private lemma garlingBackwardBlock_val (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M n : ℕ) :
    (garlingBackwardBlock w hw p hp M).val n =
      ∑ t ∈ Finset.range M,
        if n ∈ Finset.Ico (garlingSeqCutoff w hw M - garlingSeqCutoff w hw (t + 1))
            (garlingSeqCutoff w hw M - garlingSeqCutoff w hw t)
        then garlingNonSymmCoeff w hw p t else 0 := by
  rw [garlingBackwardBlock, garlingSeq_val_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [garlingSeq_val_sum]
  simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private lemma garlingBackwardBlock_val_eq_rev (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M n : ℕ) :
    (garlingBackwardBlock w hw p hp M).val n =
      if n < garlingSeqCutoff w hw M then
        (garlingForwardBlock w hw p hp M).val (garlingSeqCutoff w hw M - 1 - n)
      else 0 := by
  let N := garlingSeqCutoff w hw
  have hN_mono : StrictMono N := garlingSeqCutoff_strictMono w hw
  rw [garlingBackwardBlock_val]
  split_ifs with hn
  · rw [garlingForwardBlock_val]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t < M := Finset.mem_range.1 ht
    have h1 : N (t + 1) ≤ N M := hN_mono.monotone ht_lt
    have h2 : N t ≤ N (t + 1) := (hN_mono.lt_iff_lt.2 (Nat.lt_succ_self t)).le
    have hn' : n < N M := hn
    have hiff : n ∈ Finset.Ico (N M - N (t + 1)) (N M - N t) ↔
        N M - 1 - n ∈ Finset.Ico (N t) (N (t + 1)) := by
      simp only [Finset.mem_Ico]
      omega
    by_cases hmem : n ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
    · have hmem' : N M - 1 - n ∈ Finset.Ico (N t) (N (t + 1)) := hiff.1 hmem
      simp only [N] at hmem hmem'
      simp only [hmem, hmem', ↓reduceIte]
    · have hmem' : N M - 1 - n ∉ Finset.Ico (N t) (N (t + 1)) := fun h => hmem (hiff.2 h)
      simp only [N] at hmem hmem'
      simp only [hmem, hmem', ↓reduceIte]
  · refine Finset.sum_eq_zero fun t _ => ?_
    have hn' : ¬ n < N M := hn
    have h_not : n ∉ Finset.Ico (N M - N (t + 1)) (N M - N t) := by
      simp only [Finset.mem_Ico]
      omega
    simp only [N] at h_not
    simp only [h_not, ↓reduceIte]

private lemma garlingForwardBlock_backwardBlock_equimeasurable (w : ℕ → ℝ)
    (hw : IsGarlingSeqWeight w) (p : ℝ) (hp : 1 ≤ p) (M : ℕ) :
    EquimeasurableENorm ((garlingForwardBlock w hw p hp M).val : ℕ → ℝ) Measure.count
      ((garlingBackwardBlock w hw p hp M).val : ℕ → ℝ) Measure.count := by
  let NM := garlingSeqCutoff w hw M
  let rev : ℕ → ℕ := fun n => if n < NM then NM - 1 - n else n
  have hrev_inv : Function.Involutive rev := fun n => by
    dsimp [rev]
    split_ifs with h1 h2 <;> omega
  let e : ℕ ≃ ℕ := hrev_inv.toPerm rev
  have he_mp : MeasurePreserving e Measure.count Measure.count := equiv_measurePreserving_count e
  have h_comp : ((garlingForwardBlock w hw p hp M).val ∘ e) =
      (garlingBackwardBlock w hw p hp M).val := by
    ext n
    change (garlingForwardBlock w hw p hp M).val (rev n) = _
    rw [garlingBackwardBlock_val_eq_rev]
    dsimp only [rev]
    split_ifs with hn
    · rfl
    · rw [garlingForwardBlock_val, Finset.sum_eq_zero]
      intro t ht
      have hle : garlingSeqCutoff w hw (t + 1) ≤ NM :=
        (garlingSeqCutoff_strictMono w hw).monotone (Finset.mem_range.1 ht)
      have h_not : n ∉ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1)) := by
        simp only [Finset.mem_Ico]
        omega
      simp only [h_not, ↓reduceIte]
  rw [← h_comp]
  exact (he_mp.equimeasurableENorm_comp (measurable_of_countable _).aestronglyMeasurable).symm

private lemma garlingForwardBlock_norm_rpow_ge (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M : ℕ) :
    (M : ℝ) ≤ ‖garlingForwardBlock w hw p hp M‖ ^ p := by
  let N := garlingSeqCutoff w hw
  have hN_mono : StrictMono N := garlingSeqCutoff_strictMono w hw
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_sum := sum_rpow_le_norm_rpow (garlingForwardBlock w hw p hp M) strictMono_id
    (Finset.range (N M))
  have h_part : ∑ n ∈ Finset.range (N M), |(garlingForwardBlock w hw p hp M).val n| ^ p * w n =
      (M : ℝ) := by
    have h_range_eq : ∀ n ∈ Finset.range (N M),
        |(garlingForwardBlock w hw p hp M).val n| ^ p * w n =
          ∑ t ∈ Finset.range M,
            if n ∈ Finset.Ico (N t) (N (t + 1))
            then garlingNonSymmCoeff w hw p t ^ p * w n else 0 := by
      intro n _
      rw [garlingForwardBlock_val]
      have h_disj : ∀ t₁ ∈ Finset.range M, ∀ t₂ ∈ Finset.range M, t₁ ≠ t₂ →
          ¬ (n ∈ Finset.Ico (N t₁) (N (t₁ + 1)) ∧ n ∈ Finset.Ico (N t₂) (N (t₂ + 1))) := by
        intro t₁ _ t₂ _ hne ⟨h1, h2⟩
        simp only [Finset.mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : N (t₁ + 1) ≤ N t₂ := hN_mono.monotone hlt
          omega
        · have : N (t₂ + 1) ≤ N t₁ := hN_mono.monotone hlt
          omega
      by_cases hhit : ∃ t ∈ Finset.range M, n ∈ Finset.Ico (N t) (N (t + 1))
      · rcases hhit with ⟨t₀, ht₀, hn₀⟩
        have h_eq1 : (∑ t ∈ Finset.range M,
            if n ∈ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1))
            then garlingNonSymmCoeff w hw p t else 0) =
            garlingNonSymmCoeff w hw p t₀ := by
          rw [Finset.sum_eq_single t₀]
          · have hn₀' : n ∈ Finset.Ico (garlingSeqCutoff w hw t₀)
                (garlingSeqCutoff w hw (t₀ + 1)) := hn₀
            simp [hn₀']
          · intro t ht htt₀
            have hnot : n ∉ Finset.Ico (garlingSeqCutoff w hw t)
                (garlingSeqCutoff w hw (t + 1)) :=
              fun h => h_disj t ht t₀ ht₀ htt₀ ⟨h, hn₀⟩
            simp [hnot]
          · intro hnot; exact absurd ht₀ hnot
        have h_eq2 : (∑ t ∈ Finset.range M,
            if n ∈ Finset.Ico (N t) (N (t + 1))
            then garlingNonSymmCoeff w hw p t ^ p * w n else 0) =
            garlingNonSymmCoeff w hw p t₀ ^ p * w n := by
          rw [Finset.sum_eq_single t₀]
          · simp [hn₀]
          · intro t ht htt₀
            have hnot : n ∉ Finset.Ico (N t) (N (t + 1)) :=
              fun h => h_disj t ht t₀ ht₀ htt₀ ⟨h, hn₀⟩
            simp [hnot]
          · intro hnot; exact absurd ht₀ hnot
        rw [h_eq1, h_eq2, abs_of_pos (garlingNonSymmCoeff_pos w hw p t₀)]
      · push Not at hhit
        have h_zero1 : (∑ t ∈ Finset.range M,
            if n ∈ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1))
            then garlingNonSymmCoeff w hw p t else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hh : n ∉ Finset.Ico (garlingSeqCutoff w hw t)
                (garlingSeqCutoff w hw (t + 1)) := hhit t ht
            simp [hh]
        have h_zero2 : (∑ t ∈ Finset.range M,
            if n ∈ Finset.Ico (N t) (N (t + 1))
            then garlingNonSymmCoeff w hw p t ^ p * w n else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hhit t ht]
        rw [h_zero1, h_zero2, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    rw [Finset.sum_congr rfl h_range_eq, Finset.sum_comm]
    calc ∑ t ∈ Finset.range M, ∑ n ∈ Finset.range (N M),
          (if n ∈ Finset.Ico (N t) (N (t + 1))
            then garlingNonSymmCoeff w hw p t ^ p * w n else 0)
      _ = ∑ t ∈ Finset.range M, ∑ n ∈ Finset.Ico (N t) (N (t + 1)),
            garlingNonSymmCoeff w hw p t ^ p * w n := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hsub : Finset.Ico (N t) (N (t + 1)) ⊆ Finset.range (N M) := fun k hk =>
            Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le
              (hN_mono.monotone (Finset.mem_range.1 ht)))
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
      _ = ∑ t ∈ Finset.range M, 1 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.mul_sum, garlingNonSymmCoeff_rpow w hw hp t]
          have h_ico : ∑ n ∈ Finset.Ico (N t) (N (t + 1)), w n =
              garlingWeightSum w (N (t + 1)) - garlingWeightSum w (N t) := by
            rw [garlingWeightSum_def, garlingWeightSum_def]
            have hle : N t ≤ N (t + 1) := (hN_mono.lt_iff_lt.2 (Nat.lt_succ_self t)).le
            rw [← Finset.sum_range_add_sum_Ico w hle, add_sub_cancel_left]
          have hdiff : garlingWeightSum w (N (t + 1)) - garlingWeightSum w (N t) ≠ 0 :=
            (sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))).ne'
          rw [h_ico, inv_mul_cancel₀ hdiff]
      _ = (M : ℝ) := by simp
  exact h_part ▸ h_sum

private lemma garlingWeightSum_sub_le_sum (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (A m : ℕ) :
    garlingWeightSum w (A + m) - garlingWeightSum w A ≤ garlingWeightSum w m := by
  rw [garlingWeightSum_def, garlingWeightSum_def, garlingWeightSum_def]
  have hle : A ≤ A + m := Nat.le_add_right A m
  rw [← Finset.sum_range_add_sum_Ico w hle, add_sub_cancel_left, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  exact Finset.sum_le_sum fun r _ => hw.antitone (Nat.le_add_left r A)

private lemma garlingWeightSum_sub_le_mul (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) (A m : ℕ) :
    garlingWeightSum w (A + m) - garlingWeightSum w A ≤ (m : ℝ) * w A := by
  rw [garlingWeightSum_def, garlingWeightSum_def]
  have hle : A ≤ A + m := Nat.le_add_right A m
  rw [← Finset.sum_range_add_sum_Ico w hle, add_sub_cancel_left]
  calc ∑ k ∈ Finset.Ico A (A + m), w k
    _ ≤ ∑ _k ∈ Finset.Ico A (A + m), w A :=
        Finset.sum_le_sum fun k hk => hw.antitone (Finset.mem_Ico.1 hk).1
    _ = (m : ℝ) * w A := by simp [Nat.card_Ico]

private lemma garlingBackwardBlock_norm_rpow_le (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (M : ℕ) :
    ‖garlingBackwardBlock w hw p hp M‖ ^ p ≤ 6 := by
  let N := garlingSeqCutoff w hw
  let S := garlingWeightSum w
  have hN_mono : StrictMono N := garlingSeqCutoff_strictMono w hw
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : (0 : ℝ) ≤ 6), norm_rpow_eq_iSup]
  refine iSup_le fun φ => ?_
  have h_zero : ∀ j ∉ Finset.range (N M),
      ‖(garlingBackwardBlock w hw p hp M).val (φ.1 j)‖ₑ ^ p * ENNReal.ofReal (w j) = 0 := by
    intro j hj
    have hj_ge : N M ≤ φ.1 j :=
      (not_lt.1 (Finset.mem_range.not.1 hj)).trans (le_apply_of_strictMono_nat φ.2 j)
    have hval0 : (garlingBackwardBlock w hw p hp M).val (φ.1 j) = 0 := by
      rw [garlingBackwardBlock_val_eq_rev]
      have hnot : ¬ φ.1 j < garlingSeqCutoff w hw M := not_lt.2 hj_ge
      simp only [hnot, ↓reduceIte]
    simp [hval0, ENNReal.zero_rpow_of_pos hp_pos]
  rw [tsum_eq_sum h_zero]
  have hterm : ∀ j : ℕ, ‖(garlingBackwardBlock w hw p hp M).val (φ.1 j)‖ₑ ^ p *
      ENNReal.ofReal (w j) =
      ENNReal.ofReal (|(garlingBackwardBlock w hw p hp M).val (φ.1 j)| ^ p * w j) := fun j => by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.eNorm_eq_ofReal_abs]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hw.nonneg j))]
  refine ENNReal.ofReal_le_ofReal ?_
  let J : ℕ → Finset ℕ := fun t =>
    (Finset.range (N M)).filter (fun j => φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t))
  have h_rew :
      ∑ j ∈ Finset.range (N M), |(garlingBackwardBlock w hw p hp M).val (φ.1 j)| ^ p * w j =
        ∑ t ∈ Finset.range M, garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j := by
    have h_each : ∀ j ∈ Finset.range (N M),
        |(garlingBackwardBlock w hw p hp M).val (φ.1 j)| ^ p * w j =
          ∑ t ∈ Finset.range M,
            if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
            then garlingNonSymmCoeff w hw p t ^ p * w j else 0 := by
      intro j _
      rw [garlingBackwardBlock_val]
      change |∑ t ∈ Finset.range M,
          if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
          then garlingNonSymmCoeff w hw p t else 0| ^ p * w j = _
      have h_disj : ∀ t₁ ∈ Finset.range M, ∀ t₂ ∈ Finset.range M, t₁ ≠ t₂ →
          ¬ (φ.1 j ∈ Finset.Ico (N M - N (t₁ + 1)) (N M - N t₁) ∧
             φ.1 j ∈ Finset.Ico (N M - N (t₂ + 1)) (N M - N t₂)) := by
        intro t₁ ht₁ t₂ ht₂ hne ⟨h1, h2⟩
        simp only [Finset.mem_Ico] at h1 h2
        have hlt₁ : N (t₁ + 1) ≤ N M := hN_mono.monotone (Finset.mem_range.1 ht₁)
        have hlt₂ : N (t₂ + 1) ≤ N M := hN_mono.monotone (Finset.mem_range.1 ht₂)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : N (t₁ + 1) ≤ N t₂ := hN_mono.monotone hlt
          omega
        · have : N (t₂ + 1) ≤ N t₁ := hN_mono.monotone hlt
          omega
      by_cases hhit : ∃ t ∈ Finset.range M, φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
      · rcases hhit with ⟨t₀, ht₀, hn₀⟩
        have h_eq1 : (∑ t ∈ Finset.range M,
            if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
            then garlingNonSymmCoeff w hw p t else 0) = garlingNonSymmCoeff w hw p t₀ := by
          rw [Finset.sum_eq_single t₀]
          · simp [hn₀]
          · intro t ht htt₀
            have hnot : φ.1 j ∉ Finset.Ico (N M - N (t + 1)) (N M - N t) :=
              fun h => h_disj t ht t₀ ht₀ htt₀ ⟨h, hn₀⟩
            simp [hnot]
          · intro hnot; exact absurd ht₀ hnot
        have h_eq2 : (∑ t ∈ Finset.range M,
            if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
            then garlingNonSymmCoeff w hw p t ^ p * w j else 0) =
            garlingNonSymmCoeff w hw p t₀ ^ p * w j := by
          rw [Finset.sum_eq_single t₀]
          · simp [hn₀]
          · intro t ht htt₀
            have hnot : φ.1 j ∉ Finset.Ico (N M - N (t + 1)) (N M - N t) :=
              fun h => h_disj t ht t₀ ht₀ htt₀ ⟨h, hn₀⟩
            simp [hnot]
          · intro hnot; exact absurd ht₀ hnot
        rw [h_eq1, h_eq2, abs_of_pos (garlingNonSymmCoeff_pos w hw p t₀)]
      · push Not at hhit
        have h_zero1 : (∑ t ∈ Finset.range M,
            if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
            then garlingNonSymmCoeff w hw p t else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hhit t ht]
        have h_zero2 : (∑ t ∈ Finset.range M,
            if φ.1 j ∈ Finset.Ico (N M - N (t + 1)) (N M - N t)
            then garlingNonSymmCoeff w hw p t ^ p * w j else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by simp [hhit t ht]
        rw [h_zero1, h_zero2, abs_zero, Real.zero_rpow hp_pos.ne', zero_mul]
    rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
  rw [h_rew]
  let m : ℕ → ℕ := fun t => (J t).card
  let A : ℕ → ℕ := fun t => ∑ u ∈ Finset.Ioo t M, m u
  have hm_le : ∀ t ∈ Finset.range M, m t ≤ N (t + 1) := fun t ht => by
    have h_card : ((J t).image φ.1).card = m t :=
      Finset.card_image_of_injective _ φ.2.injective
    have h_sub : (J t).image φ.1 ⊆ Finset.Ico (N M - N (t + 1)) (N M - N t) := by
      rintro k hk
      rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.1 hj).2
    have hle_ico := h_card ▸ (Finset.card_le_card h_sub)
    rw [Nat.card_Ico] at hle_ico
    have hNM : N (t + 1) ≤ N M := hN_mono.monotone (Finset.mem_range.1 ht)
    omega
  have h_ord_J : ∀ {t u : ℕ}, t < u → u < M → ∀ j ∈ J t, ∀ j' ∈ J u, j' < j := by
    intro t u htu _ j hj j' hj'
    have hjt := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).2).1
    have hju := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj').2).2
    have hNu : N (t + 1) ≤ N u := hN_mono.monotone htu
    have hφ_lt : φ.1 j' < φ.1 j := by omega
    exact (φ.2.lt_iff_lt).1 hφ_lt
  have h_A_le : ∀ t ∈ Finset.range M, ∀ j ∈ J t, A t ≤ j := by
    intro t _ j hj
    let U : Finset ℕ := (Finset.Ioo t M).biUnion J
    have hU_sub : U ⊆ Finset.range j := by
      intro j' hj'
      rcases Finset.mem_biUnion.1 hj' with ⟨u, hu, hju⟩
      rw [Finset.mem_Ioo] at hu
      exact Finset.mem_range.2 (h_ord_J hu.1 hu.2 j hj j' hju)
    have h_disj : Set.PairwiseDisjoint (Finset.Ioo t M : Set ℕ) J := by
      intro u₁ _ u₂ _ hne
      change Disjoint (J u₁) (J u₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hx1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hx₁).2).1
        have hx2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hx₂).2).2
        have : N (u₁ + 1) ≤ N u₂ := hN_mono.monotone hlt
        omega
      · have hx2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hx₂).2).1
        have hx1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 hx₁).2).2
        have : N (u₂ + 1) ≤ N u₁ := hN_mono.monotone hlt
        omega
    have hU_card : U.card = A t := Finset.card_biUnion h_disj
    calc A t = U.card := hU_card.symm
      _ ≤ (Finset.range j).card := Finset.card_le_card hU_sub
      _ = j := Finset.card_range j
  have h_sum_J_le : ∀ t ∈ Finset.range M,
      ∑ j ∈ J t, w j ≤ S (A t + m t) - S (A t) := fun t ht => by
    let e : Fin (m t) ≃o J t := (J t).orderIsoOfFin rfl
    have h_ge_Ar : ∀ r : Fin (m t), A t + r.1 ≤ (e r).1 := fun r => by
      have hj_le : ∀ rn : ℕ, (hrn : rn < m t) → A t + rn ≤ (e ⟨rn, hrn⟩).1 := by
        intro rn
        induction rn with
        | zero => intro h0; simpa using h_A_le t ht _ (e ⟨0, h0⟩).2
        | succ rn ih =>
          intro hrn
          have hr' : rn < m t := Nat.lt_of_succ_lt hrn
          exact Nat.add_succ (A t) rn ▸ Nat.succ_le_of_lt
            ((ih hr').trans_lt
              (Subtype.coe_lt_coe.2 (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self rn)))))
      exact hj_le r.1 r.2
    rw [← Finset.sum_coe_sort (J t), ← Equiv.sum_comp e.toEquiv]
    have h_sum_r : ∑ r : Fin (m t), w (e r).1 ≤ ∑ r : Fin (m t), w (A t + r.1) :=
      Finset.sum_le_sum fun r _ => hw.antitone (h_ge_Ar r)
    refine h_sum_r.trans_eq ?_
    dsimp only [S]
    rw [Fin.sum_univ_eq_sum_range (fun r => w (A t + r)), garlingWeightSum_def,
      garlingWeightSum_def, ← Finset.sum_range_add_sum_Ico w (Nat.le_add_right (A t) (m t)),
      add_sub_cancel_left, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have h_le_small : ∀ t : ℕ, m t ≤ N t →
      garlingNonSymmCoeff w hw p t ^ p * (S (A t + m t) - S (A t)) ≤ (1 / 2 : ℝ) ^ (t + 1) := by
    intro t hm_small
    rw [garlingNonSymmCoeff_rpow w hw hp t]
    have h_diff_pos : 0 < S (N (t + 1)) - S (N t) :=
      sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))
    have h_num : S (A t + m t) - S (A t) ≤ S (N t) :=
      (garlingWeightSum_sub_le_sum w hw (A t) (m t)).trans (garlingWeightSum_monotone hw hm_small)
    have h_growth := garlingSeqCutoff_sum_growth w hw t
    have h_2pow : (2 : ℝ) ^ (t + 1) * S (N t) ≤ S (N (t + 1)) - S (N t) := by
      change (2 ^ (t + 1) + 1 : ℝ) * S (N t) ≤ S (N (t + 1)) at h_growth
      linarith
    calc (S (N (t + 1)) - S (N t))⁻¹ * (S (A t + m t) - S (A t))
      _ ≤ (S (N (t + 1)) - S (N t))⁻¹ * S (N t) :=
          mul_le_mul_of_nonneg_left h_num (inv_nonneg.2 h_diff_pos.le)
      _ ≤ (S (N (t + 1)) - S (N t))⁻¹ * ((1 / 2 : ℝ) ^ (t + 1) * (S (N (t + 1)) - S (N t))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h_diff_pos.le)
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
      _ = (1 / 2 : ℝ) ^ (t + 1) := by
          rw [← mul_assoc, mul_comm _ ((1 / 2 : ℝ) ^ (t + 1)), mul_assoc,
            inv_mul_cancel₀ h_diff_pos.ne', mul_one]
  have h_le_two : ∀ t : ℕ, garlingNonSymmCoeff w hw p t ^ p * S (N (t + 1)) ≤ 2 := by
    intro t
    rw [garlingNonSymmCoeff_rpow w hw hp t]
    have h_diff_pos : 0 < S (N (t + 1)) - S (N t) :=
      sub_pos.2 (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))
    have h_growth := garlingSeqCutoff_sum_growth w hw t
    have h_2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) + 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := one_le_pow₀ (by norm_num)
      linarith
    have h_le2 : 2 * S (N t) ≤ S (N (t + 1)) :=
      (mul_le_mul_of_nonneg_right h_2ge (garlingWeightSum_nonneg hw (N t))).trans h_growth
    have h_S_le : S (N (t + 1)) ≤ 2 * (S (N (t + 1)) - S (N t)) := by linarith
    rw [inv_mul_le_iff₀ h_diff_pos]
    linarith
  have h_term_le : ∀ t ∈ Finset.range M,
      garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j ≤
        garlingNonSymmCoeff w hw p t ^ p * (S (A t + m t) - S (A t)) := fun t ht =>
    mul_le_mul_of_nonneg_left (h_sum_J_le t ht)
      (Real.rpow_nonneg (garlingNonSymmCoeff_pos w hw p t).le p)
  let T : Finset ℕ := (Finset.range M).filter (fun t => N t < m t)
  have h_sum_half : ∀ s : Finset ℕ, s ⊆ Finset.range M →
      ∑ t ∈ s, (1 / 2 : ℝ) ^ (t + 1) ≤ 1 := fun s _ => by
    have h_sub : ∑ t ∈ s, (1 / 2 : ℝ) ^ (t + 1) ≤
        ∑ t ∈ Finset.range (s.sup id + 1), (1 / 2 : ℝ) ^ (t + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)))
        fun _ _ _ => by positivity
    refine h_sub.trans ?_
    have h_geo : ∀ K : ℕ, ∑ t ∈ Finset.range K, (1 / 2 : ℝ) ^ (t + 1) =
        1 - (1 / 2 : ℝ) ^ K := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [h_geo]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (s.sup id + 1) by positivity]
  by_cases hT : T.Nonempty
  · let tstar : ℕ := T.max' hT
    have htstar_mem : tstar ∈ T := Finset.max'_mem T hT
    have htstar_range : tstar ∈ Finset.range M := (Finset.mem_filter.1 htstar_mem).1
    have htstar_ltM : tstar < M := Finset.mem_range.1 htstar_range
    have htstar_gt : N tstar < m tstar := (Finset.mem_filter.1 htstar_mem).2
    have h_A_ge : ∀ t < tstar, N tstar ≤ A t := fun t htt => by
      have hmem : tstar ∈ Finset.Ioo t M := Finset.mem_Ioo.2 ⟨htt, htstar_ltM⟩
      have hm_le_A : m tstar ≤ A t :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact htstar_gt.le.trans hm_le_A
    have h_split_gt : ∑ t ∈ (Finset.range M).filter (fun t => tstar < t),
        garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j ≤ 1 := by
      refine (Finset.sum_le_sum fun t ht => ?_).trans
        (h_sum_half _ (Finset.filter_subset _ _))
      have ht_range := (Finset.mem_filter.1 ht).1
      have ht_gt := (Finset.mem_filter.1 ht).2
      have hm_not : m t ≤ N t := by
        by_contra hlt
        exact not_lt.2 (Finset.le_max' T t (Finset.mem_filter.2 ⟨ht_range, not_le.1 hlt⟩)) ht_gt
      exact (h_term_le t ht_range).trans (h_le_small t hm_not)
    have h_tstar_le : garlingNonSymmCoeff w hw p tstar ^ p * ∑ j ∈ J tstar, w j ≤ 2 := by
      refine (h_term_le tstar htstar_range).trans ?_
      have h_S_le : S (A tstar + m tstar) - S (A tstar) ≤ S (N (tstar + 1)) :=
        (garlingWeightSum_sub_le_sum w hw (A tstar) (m tstar)).trans
          (garlingWeightSum_monotone hw (hm_le tstar htstar_range))
      exact (mul_le_mul_of_nonneg_left h_S_le
        (Real.rpow_nonneg (garlingNonSymmCoeff_pos w hw p tstar).le p)).trans (h_le_two tstar)
    have h_pred_le : ∀ (hp1 : 1 ≤ tstar),
        garlingNonSymmCoeff w hw p (tstar - 1) ^ p * ∑ j ∈ J (tstar - 1), w j ≤ 2 := by
      intro hp1
      have ht_range : tstar - 1 ∈ Finset.range M := Finset.mem_range.2 (by omega)
      have h_sub : (tstar - 1) + 1 = tstar := Nat.sub_add_cancel hp1
      refine (h_term_le (tstar - 1) ht_range).trans ?_
      have h_mul : S (A (tstar - 1) + m (tstar - 1)) - S (A (tstar - 1)) ≤
          (N tstar : ℝ) * w (N tstar) := by
        refine (garlingWeightSum_sub_le_mul w hw (A (tstar - 1)) (m (tstar - 1))).trans ?_
        have hm1 : (m (tstar - 1) : ℝ) ≤ N tstar := by
          exact_mod_cast h_sub ▸ hm_le (tstar - 1) ht_range
        have hw1 : w (A (tstar - 1)) ≤ w (N tstar) :=
          hw.antitone (h_A_ge (tstar - 1) (by omega))
        exact mul_le_mul hm1 hw1 (hw.nonneg _) (Nat.cast_nonneg _)
      have h_S_le := h_mul.trans (garlingWeightSum_mul_le_sum hw (N tstar))
      calc garlingNonSymmCoeff w hw p (tstar - 1) ^ p *
            (S (A (tstar - 1) + m (tstar - 1)) - S (A (tstar - 1)))
        _ ≤ garlingNonSymmCoeff w hw p (tstar - 1) ^ p * S (N tstar) :=
            mul_le_mul_of_nonneg_left h_S_le
              (Real.rpow_nonneg (garlingNonSymmCoeff_pos w hw p (tstar - 1)).le p)
        _ ≤ 2 := h_sub ▸ h_le_two (tstar - 1)
    have h_lt_pred_le : ∑ t ∈ Finset.range (tstar - 1),
        garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j ≤ 1 := by
      by_cases hp1 : 1 ≤ tstar
      · have h_sub_eq : (tstar - 1) + 1 = tstar := Nat.sub_add_cancel hp1
        have h_each : ∀ t ∈ Finset.range (tstar - 1),
            garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j ≤
              w (N tstar) * ((S (N (t + 1)) - S (N t))⁻¹ * (N (t + 1) : ℝ)) := by
          intro t ht
          have ht_lt : t < tstar - 1 := Finset.mem_range.1 ht
          have ht_range : t ∈ Finset.range M := Finset.mem_range.2 (by omega)
          refine (h_term_le t ht_range).trans ?_
          have h1 : S (A t + m t) - S (A t) ≤ (N (t + 1) : ℝ) * w (N tstar) := by
            refine (garlingWeightSum_sub_le_mul w hw (A t) (m t)).trans ?_
            exact mul_le_mul (by exact_mod_cast hm_le t ht_range)
              (hw.antitone (h_A_ge t (by omega))) (hw.nonneg _) (Nat.cast_nonneg _)
          rw [garlingNonSymmCoeff_rpow w hw hp t]
          refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (sub_pos.2
            (garlingWeightSum_strictMono hw (garlingSeqCutoff_lt_succ w hw t))).le)).trans_eq ?_
          ring
        refine (Finset.sum_le_sum h_each).trans ?_
        rw [← Finset.mul_sum, ← garlingSeqAcc_eq_sum]
        simpa [h_sub_eq, N] using garlingSeq_w_mul_acc_le_one w hw (tstar - 1)
      · have ht0 : tstar = 0 := by omega
        simp [ht0]
    let g := fun t => garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j
    have h_part_M : ∑ t ∈ Finset.range M, g t =
        (∑ t ∈ (Finset.range M).filter (fun t => t ≤ tstar), g t) +
          ∑ t ∈ (Finset.range M).filter (fun t => tstar < t), g t := by
      have h_not : (Finset.range M).filter (fun t => ¬ t ≤ tstar) =
          (Finset.range M).filter (fun t => tstar < t) := by
        ext t; simp [not_le]
      rw [← h_not]
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun t => t ≤ tstar) g).symm
    have h_le_tstar_eq : (Finset.range M).filter (fun t => t ≤ tstar) =
        Finset.range (tstar + 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h_part_M, h_le_tstar_eq, Finset.sum_range_succ]
    by_cases hp1 : 1 ≤ tstar
    · have h_sub_eq : (tstar - 1) + 1 = tstar := Nat.sub_add_cancel hp1
      have h_pred : ∑ t ∈ Finset.range tstar, g t =
          (∑ t ∈ Finset.range (tstar - 1), g t) + g (tstar - 1) := by
        nth_rw 1 [← h_sub_eq, Finset.sum_range_succ]
      rw [h_pred]
      have h1 := h_lt_pred_le
      have h2 := h_pred_le hp1
      have h3 := h_tstar_le
      have h4 := h_split_gt
      dsimp only [g] at *
      linarith
    · have ht0 : tstar = 0 := by omega
      have h3 := h_tstar_le
      have h4 := h_split_gt
      dsimp only [g] at *
      rw [ht0] at h3 h4
      rw [ht0, Finset.range_zero, Finset.sum_empty, zero_add]
      linarith
  · have h_all : ∑ t ∈ Finset.range M, garlingNonSymmCoeff w hw p t ^ p * ∑ j ∈ J t, w j ≤ 1 := by
      refine (Finset.sum_le_sum fun t ht => ?_).trans (h_sum_half _ Subset.rfl)
      have hm_not : m t ≤ N t := by
        by_contra hlt
        exact hT ⟨t, Finset.mem_filter.2 ⟨ht, not_le.1 hlt⟩⟩
      exact (h_term_le t ht).trans (h_le_small t hm_not)
    linarith

/-- `g(w, p)` is not essentially rearrangement-invariant
(`[AAW18]` Prop. 2.4, `[AALW18]` Lemma 3.1). -/
theorem not_isEssentiallyRearrangementInvariantNorm_garlingSeqFunctionNorm
    (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsEssentiallyRearrangementInvariantNorm (garlingSeqFunctionNorm w hw p hp) := by
  intro h_ess
  rw [isEssentiallyRearrangementInvariantNorm_iff] at h_ess
  rcases h_ess with ⟨N, hN_eqv, hN_ri⟩
  rw [isEquivBanachNorm_iff] at hN_eqv
  rw [isRearrangementInvariantNorm_iff] at hN_ri
  rcases hN_eqv with ⟨_, _, _, c, hc, C, hC, hN_bnd⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 < 1 / p := one_div_pos.2 hp_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((C * (6 : ℝ) ^ (1 / p) / c) ^ p)
  have hM_nonneg : 0 ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
  have h_pow : (C * (6 : ℝ) ^ (1 / p) / c) ^ p < (M₀ : ℝ) := hM₀
  have h_rpow : C * (6 : ℝ) ^ (1 / p) / c < (M₀ : ℝ) ^ (1 / p) := by
    have h_nn : 0 ≤ C * (6 : ℝ) ^ (1 / p) / c := by positivity
    calc C * (6 : ℝ) ^ (1 / p) / c
      _ = ((C * (6 : ℝ) ^ (1 / p) / c) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul h_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ < (M₀ : ℝ) ^ (1 / p) := Real.rpow_lt_rpow (by positivity) h_pow hp_inv
  have h_lt : C * (6 : ℝ) ^ (1 / p) < c * (M₀ : ℝ) ^ (1 / p) :=
    mul_comm c _ ▸ (div_lt_iff₀ hc).1 h_rpow
  have h_fwd : (M₀ : ℝ) ^ (1 / p) ≤ ‖garlingForwardBlock w hw p hp M₀‖ := by
    calc (M₀ : ℝ) ^ (1 / p)
      _ ≤ (‖garlingForwardBlock w hw p hp M₀‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hM_nonneg (garlingForwardBlock_norm_rpow_ge w hw p hp M₀) hp_inv.le
      _ = ‖garlingForwardBlock w hw p hp M₀‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h_bwd : ‖garlingBackwardBlock w hw p hp M₀‖ ≤ (6 : ℝ) ^ (1 / p) := by
    calc ‖garlingBackwardBlock w hw p hp M₀‖
      _ = (‖garlingBackwardBlock w hw p hp M₀‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (6 : ℝ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
            (garlingBackwardBlock_norm_rpow_le w hw p hp M₀) hp_inv.le
  have h_ri := hN_ri (garlingForwardBlock w hw p hp M₀) (garlingBackwardBlock w hw p hp M₀)
    (garlingForwardBlock_backwardBlock_equimeasurable w hw p hp M₀)
  have hc_le : c * (M₀ : ℝ) ^ (1 / p) ≤ N (garlingForwardBlock w hw p hp M₀) :=
    (mul_le_mul_of_nonneg_left h_fwd hc.le).trans (hN_bnd _).1
  have hC_ge : N (garlingBackwardBlock w hw p hp M₀) ≤ C * (6 : ℝ) ^ (1 / p) :=
    (hN_bnd _).2.trans (mul_le_mul_of_nonneg_left h_bwd hC.le)
  linarith

/-- The canonical unit-vector basis of `g(w, p)` is not symmetric (`[AAW18]` Prop. 2.4). -/
theorem not_isSymmetric_garlingSeqBasis (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) :
    ¬ (garlingSeqBasis w hw p hp).IsSymmetric := by
  intro h_sym
  let N := garlingSeqCutoff w hw
  let L : ℕ → ℕ := Nat.rec 0 fun m prev => prev + N (m + 1)
  have hL0 : L 0 = 0 := rfl
  have hL_succ : ∀ m, L (m + 1) = L m + N (m + 1) := fun _ => rfl
  have hL_strict : StrictMono L := strictMono_nat_of_lt_succ fun m => by
    rw [hL_succ]
    exact lt_add_of_pos_right _ ((garlingSeqCutoff_zero w hw) ▸ garlingSeqCutoff_strictMono w hw
      (Nat.succ_pos m))
  let π : ℕ ≃ ℕ := garlingRevPermEquiv L hL0 hL_strict
  have h_eqv :=
    (UnconditionalSchauderBasis.isSymmetric_def (garlingSeqBasis w hw p hp)).1 h_sym π
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds] at h_eqv
  rcases h_eqv with ⟨_, _, C, hC, h_bnds⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 < 1 / p := one_div_pos.2 hp_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((C * (6 : ℝ) ^ (1 / p)) ^ p)
  let M : ℕ := M₀ + 1
  have hLM : L M = L M₀ + N M := hL_succ M₀
  have hM_nonneg : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have h_lt : C * (6 : ℝ) ^ (1 / p) < (M : ℝ) ^ (1 / p) := by
    have h_nn : 0 ≤ C * (6 : ℝ) ^ (1 / p) := by positivity
    have h_lt_M : (C * (6 : ℝ) ^ (1 / p)) ^ p < (M : ℝ) := by
      have : (M₀ : ℝ) < M := by simp [M]
      exact hM₀.trans this
    calc C * (6 : ℝ) ^ (1 / p)
      _ = ((C * (6 : ℝ) ^ (1 / p)) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul h_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ < (M : ℝ) ^ (1 / p) := Real.rpow_lt_rpow (by positivity) h_lt_M hp_inv
  let s : Finset ℕ := Finset.Ico (L M₀) (L M)
  let a : ℕ → ℝ := fun i => (garlingForwardBlock w hw p hp M).val (i - L M₀)
  have h_bnds_s := h_bnds s a
  let φ : ℕ → ℕ := fun k => L M₀ + k
  have hφ : StrictMono φ := fun x y hxy => Nat.add_lt_add_left hxy (L M₀)
  have h_fwd_sum : ∑ k ∈ Finset.range (N M), a (φ k) • garlingSeqBasis w hw p hp k =
      garlingForwardBlock w hw p hp M := by
    refine garlingSeqSpace_ext fun n => ?_
    rw [garlingSeq_val_sum]
    simp_rw [garlingSeq_val_smul, garlingSeqBasis_val, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hn : n < N M
    · simp only [Finset.mem_range, hn, ↓reduceIte, a, φ, Nat.add_sub_cancel_left]
    · simp only [Finset.mem_range, hn, ↓reduceIte]
      rw [garlingForwardBlock_val, Finset.sum_eq_zero]
      intro t ht
      have hle : N (t + 1) ≤ N M :=
        (garlingSeqCutoff_strictMono w hw).monotone (Finset.mem_range.1 ht)
      have h_not : n ∉ Finset.Ico (garlingSeqCutoff w hw t) (garlingSeqCutoff w hw (t + 1)) := by
        simp only [Finset.mem_Ico]
        change ¬ (N t ≤ n ∧ n < N (t + 1))
        omega
      simp only [h_not, ↓reduceIte]
  have h_rhs_norm : ‖∑ i ∈ s, a i • garlingSeqBasis w hw p hp i‖ =
      ‖garlingForwardBlock w hw p hp M‖ := by
    have himg : (Finset.range (N M)).image φ = s := by
      ext i; constructor
      · intro hi
        rcases Finset.mem_image.1 hi with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range] at hk
        simp only [s, φ, Finset.mem_Ico, hLM]
        omega
      · intro hi
        simp only [s, Finset.mem_Ico, hLM] at hi
        refine Finset.mem_image.2 ⟨i - L M₀, Finset.mem_range.2 (by omega), ?_⟩
        dsimp only [φ]; omega
    rw [← himg, Finset.sum_image (fun x _ y _ hxy => hφ.injective hxy),
      norm_sum_garlingSeqBasis_comp_strictMono w hw p hp hφ, h_fwd_sum]
  have h_lhs_sum : ∑ i ∈ s, a i • ((garlingSeqBasis w hw p hp).reindex π) i =
      ∑ k ∈ Finset.range (N M),
        (garlingBackwardBlock w hw p hp M).val k • garlingSeqBasis w hw p hp (φ k) := by
    have himg : (Finset.range (N M)).image (fun k => L M₀ + (N M - 1 - k)) = s := by
      ext i; constructor
      · intro hi
        rcases Finset.mem_image.1 hi with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range] at hk
        simp only [s, Finset.mem_Ico, hLM]
        omega
      · intro hi
        simp only [s, Finset.mem_Ico, hLM] at hi
        refine Finset.mem_image.2 ⟨N M - 1 - (i - L M₀), Finset.mem_range.2 (by omega), ?_⟩
        omega
    have hinj : ∀ x ∈ (Finset.range (N M) : Set ℕ), ∀ y ∈ (Finset.range (N M) : Set ℕ),
        L M₀ + (N M - 1 - x) = L M₀ + (N M - 1 - y) → x = y := fun x hx y hy hxy => by
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      omega
    rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < garlingSeqCutoff w hw M := Finset.mem_range.1 hk
    rw [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply, garlingRevPermEquiv_symm]
    have hπk : π (L M₀ + (N M - 1 - k)) = L M₀ + k := by
      have hkN : k < N M := hk'
      have hr : N M - 1 - k < L (M₀ + 1) - L M₀ := by
        change N M - 1 - k < L M - L M₀
        rw [hLM]; omega
      have h_app := garlingRevPermEquiv_apply_add hL0 hL_strict hr
      change _ = L M - 1 - (N M - 1 - k) at h_app
      rw [hLM] at h_app
      exact h_app.trans (by omega)
    rw [hπk]
    dsimp only [a, φ]
    rw [Nat.add_sub_cancel_left, garlingBackwardBlock_val_eq_rev]
    simp only [hk', ↓reduceIte]
    rfl
  have h_bwd_sum : ∑ k ∈ Finset.range (N M),
      (garlingBackwardBlock w hw p hp M).val k • garlingSeqBasis w hw p hp k =
      garlingBackwardBlock w hw p hp M := by
    refine garlingSeqSpace_ext fun n => ?_
    rw [garlingSeq_val_sum]
    simp_rw [garlingSeq_val_smul, garlingSeqBasis_val, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hn : n < N M
    · simp [hn]
    · simp only [Finset.mem_range, hn, ↓reduceIte]
      rw [garlingBackwardBlock_val_eq_rev]
      have hn' : ¬ n < garlingSeqCutoff w hw M := hn
      simp only [hn', ↓reduceIte]
  have h_lhs_norm : ‖∑ i ∈ s, a i • ((garlingSeqBasis w hw p hp).reindex π) i‖ =
      ‖garlingBackwardBlock w hw p hp M‖ := by
    rw [h_lhs_sum, norm_sum_garlingSeqBasis_comp_strictMono w hw p hp hφ, h_bwd_sum]
  have h_fwd : (M : ℝ) ^ (1 / p) ≤ ‖garlingForwardBlock w hw p hp M‖ := by
    calc (M : ℝ) ^ (1 / p)
      _ ≤ (‖garlingForwardBlock w hw p hp M‖ ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hM_nonneg (garlingForwardBlock_norm_rpow_ge w hw p hp M) hp_inv.le
      _ = ‖garlingForwardBlock w hw p hp M‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h_bwd : ‖garlingBackwardBlock w hw p hp M‖ ≤ (6 : ℝ) ^ (1 / p) := by
    calc ‖garlingBackwardBlock w hw p hp M‖
      _ = (‖garlingBackwardBlock w hw p hp M‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (6 : ℝ) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
            (garlingBackwardBlock_norm_rpow_le w hw p hp M) hp_inv.le
  rw [h_rhs_norm, h_lhs_norm] at h_bnds_s
  have hC_ge : C * ‖garlingBackwardBlock w hw p hp M‖ ≤ C * (6 : ℝ) ^ (1 / p) :=
    mul_le_mul_of_nonneg_left h_bwd hC.le
  linarith [h_bnds_s.2]

end Papers.arxiv_1903_04009
