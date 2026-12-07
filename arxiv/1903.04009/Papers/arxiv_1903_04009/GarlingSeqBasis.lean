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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1903_04009.GarlingSeqSpace
public import TauCeti.Analysis.Normed.Module.Bases.Unconditional

import Mathlib.Data.Finset.Sort

/-!
# Canonical Unit-Vector Basis of Garling Sequence Spaces `g(w, p)`

Formalization of `c₀` decay, finite-prefix norm approximation, and the canonical unit-vector
unconditional Schauder basis of the Garling sequence space `g(w, p)` (`[AALW18]` Lemma 3.1,
`[AAW18]` Proposition 2.4) supporting Section 3 of Ben Wallis, *"Subrearrangement-invariant
function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean axioms:

- **`c₀` decay and finite-prefix approximation**: `tendsto_norm_apply_atTop_zero` and
  `tendsto_norm_sub_indicator_atTop_zero`.
- **Unit-vector unconditional Schauder basis**: `garlingSeqCoord` and `garlingSeqBasis`.
- **Normalization, monotonicity, `1`-unconditionality, `1`-subsymmetry, and constant-coefficient
  norm formula**: `norm_garlingSeqBasis_apply`, `isNormalized_garlingSeqBasis`,
  `isMonotone_garlingSeqBasis`, `norm_sum_garlingSeqBasis_le_of_abs_le`,
  `norm_sum_garlingSeqBasis_comp_strictMono`, `norm_sum_range_garlingSeqBasis`, and
  `norm_sum_const_garlingSeqBasis`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### `c₀` Decay, Basis Approximation, and `garlingSeqBasis` -/

/-- Every sequence in `g(w, p)` tends to `0`. -/
theorem tendsto_norm_apply_atTop_zero {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp) :
    Tendsto (fun n : ℕ => ‖f.val n‖) atTop (𝓝 0) := by
  by_contra h_not
  rw [Metric.tendsto_atTop] at h_not
  push Not at h_not
  rcases h_not with ⟨ε, hε, h_inf⟩
  have h_step : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ ‖f.val n‖ := fun N => by
    obtain ⟨n, hn, hfn⟩ := h_inf N
    refine ⟨n, hn, ?_⟩
    simpa [Real.dist_0_eq_abs] using hfn
  let next : ℕ → ℕ := fun N => Nat.find (h_step N)
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
    change φ k < next (φ k + 1)
    exact (Nat.find_spec (h_step (φ k + 1))).1
  have hφ_ge : ∀ k : ℕ, ε ≤ ‖f.val (φ k)‖ := fun k => by
    cases k with
    | zero => exact (Nat.find_spec (h_step 0)).2
    | succ k => exact (Nat.find_spec (h_step (φ k + 1))).2
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h_bound : ∀ K : ℕ, ε ^ p * garlingWeightSum w K ≤ ‖f‖ ^ p := fun K => by
    calc ε ^ p * garlingWeightSum w K
      _ = ∑ k ∈ Finset.range K, ε ^ p * w k := by
          rw [garlingWeightSum_def, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range K, |f.val (φ k)| ^ p * w k := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hε.le (by simpa [Real.norm_eq_abs] using hφ_ge k) hp_pos.le)
            (hw.nonneg k)
      _ ≤ ‖f‖ ^ p := sum_rpow_le_norm_rpow f hφ_mono (Finset.range K)
  have h_atTop : Tendsto (fun K => ε ^ p * garlingWeightSum w K) atTop atTop :=
    (tendsto_garlingWeightSum_atTop hw).const_mul_atTop (Real.rpow_pos_of_pos hε p)
  obtain ⟨K, hK⟩ := (h_atTop.eventually_gt_atTop (‖f‖ ^ p)).exists
  exact (not_le_of_gt hK) (h_bound K)

/-- Finite-prefix truncations converge in norm to `f` in `g(w, p)`. -/
theorem tendsto_norm_sub_indicator_atTop_zero {w : ℕ → ℝ} {hw : IsGarlingSeqWeight w}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSeqSpace w hw p hp) :
    Tendsto (fun N : ℕ =>
      ‖f - f.indicator (show MeasurableSet {k : ℕ | k < N} from MeasurableSet.of_discrete)‖)
      atTop (𝓝 0) := by
  let tail : ℕ → GarlingSeqSpace w hw p hp := fun N =>
    f - f.indicator (show MeasurableSet {k : ℕ | k < N} from MeasurableSet.of_discrete)
  have h_tail_val : ∀ (N k : ℕ), (tail N).val k = if k < N then 0 else f.val k := fun N k => by
    rw [garlingSeq_val_sub, garlingSeq_val_indicator f MeasurableSet.of_discrete]
    by_cases hk : k < N <;> simp [hk]
  have h_anti : Antitone (fun N => ‖tail N‖) := fun N₁ N₂ hN =>
    norm_le_norm_of_abs_le fun k => by
      rw [h_tail_val, h_tail_val]
      by_cases hk1 : k < N₁
      · have hk2 : k < N₂ := hk1.trans_le hN
        simp [hk1, hk2]
      · by_cases hk2 : k < N₂ <;> simp [hk1, hk2]
  by_contra h_not
  rw [Metric.tendsto_atTop] at h_not
  push Not at h_not
  rcases h_not with ⟨δ, hδ, h_inf⟩
  have h_ge_δ : ∀ N : ℕ, δ ≤ ‖tail N‖ := fun N => by
    obtain ⟨M, hNM, hM⟩ := h_inf N
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hM
    exact hM.trans (h_anti hNM)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hδp_pos : 0 < δ ^ p := Real.rpow_pos_of_pos hδ p
  let η : ℝ := δ ^ p / 2
  have hη_pos : 0 < η := by positivity
  have h_step : ∀ r : ℕ, ∃ (M : ℕ) (ψ : Fin M → ℕ),
      StrictMono ψ ∧ (r : ℝ) * (η / 2) ≤ ∑ i : Fin M, |f.val (ψ i)| ^ p * w i.1 := by
    intro r
    induction r with
    | zero => exact ⟨0, Fin.elim0, fun a => a.elim0, by simp⟩
    | @succ r ih =>
      rcases ih with ⟨M, ψ, hψ_mono, hψ_sum⟩
      let bound : ℕ := if hM : M = 0 then 0 else
        ψ ⟨M - 1, Nat.sub_lt (Nat.pos_of_ne_zero hM) zero_lt_one⟩ + 1
      have h_f_pow_zero : Tendsto (fun n : ℕ => |f.val n| ^ p * garlingWeightSum w M) atTop
          (𝓝 0) := by
        have h_abs : Tendsto (fun n : ℕ => |f.val n|) atTop (𝓝 0) := by
          simpa [Real.norm_eq_abs] using tendsto_norm_apply_atTop_zero f
        have h_rpow : Tendsto (fun n : ℕ => |f.val n| ^ p) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hp_pos.ne'] using h_abs.rpow_const (Or.inr hp_pos.le)
        simpa using h_rpow.mul_const (garlingWeightSum w M)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 h_f_pow_zero (η / 2) (by positivity)
      let N : ℕ := max bound N₀
      have hN_bound : ∀ i : Fin M, ψ i < N := fun i => by
        have hM_ne : M ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
        have hi_le : i ≤ ⟨M - 1, Nat.sub_lt (Nat.pos_of_ne_zero hM_ne) zero_lt_one⟩ :=
          Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt i.2)
        have hψ_lt : ψ i < bound := by
          simp only [bound, hM_ne, ↓reduceDIte]
          exact Nat.lt_succ_of_le (hψ_mono.monotone hi_le)
        exact hψ_lt.trans_le (le_max_left _ _)
      have hN_small : ∀ n : ℕ, N ≤ n → |f.val n| ^ p * garlingWeightSum w M < η / 2 :=
        fun n hn => by
          have hn' := hN₀ n ((le_max_right bound N₀).trans hn)
          rwa [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (garlingWeightSum_nonneg hw M))] at hn'
      have h_norm_gt : ENNReal.ofReal (3 / 2 * η) < ENNReal.ofReal (‖tail N‖ ^ p) := by
        refine (ENNReal.ofReal_lt_ofReal_iff
          (Real.rpow_pos_of_pos (hδ.trans_le (h_ge_δ N)) p)).2 ?_
        have hδp : δ ^ p ≤ ‖tail N‖ ^ p := Real.rpow_le_rpow hδ.le (h_ge_δ N) hp_pos.le
        dsimp only [η]
        linarith
      rw [norm_rpow_eq_iSup, lt_iSup_iff] at h_norm_gt
      rcases h_norm_gt with ⟨φ, hφ_gt⟩
      rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hφ_gt
      rcases hφ_gt with ⟨L, hL_gt⟩
      have hL_real : 3 / 2 * η < ∑ k ∈ Finset.range L, |(tail N).val (φ.1 k)| ^ p * w k := by
        have hterm : ∀ k : ℕ, ‖(tail N).val (φ.1 k)‖ₑ ^ p * ENNReal.ofReal (w k) =
            ENNReal.ofReal (|(tail N).val (φ.1 k)| ^ p * w k) := fun k => by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
            ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.eNorm_eq_ofReal_abs]
        simp_rw [hterm] at hL_gt
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hw.nonneg k))] at hL_gt
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hL_gt
      let s : Finset ℕ := (Finset.range L).filter (fun k => N ≤ φ.1 k)
      have hs_eq : ∑ k ∈ s, |f.val (φ.1 k)| ^ p * w k =
          ∑ k ∈ Finset.range L, |(tail N).val (φ.1 k)| ^ p * w k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h_tail_val]
        by_cases hlt : φ.1 k < N
        · have hnot : ¬ N ≤ φ.1 k := not_le.2 hlt
          simp [hlt, hnot, Real.zero_rpow hp_pos.ne']
        · have hle : N ≤ φ.1 k := not_lt.1 hlt
          simp [hlt, hle]
      let s_lo : Finset ℕ := s.filter (fun k => k < M)
      let s_hi : Finset ℕ := s.filter (fun k => M ≤ k)
      have hs_lo_le : ∑ k ∈ s_lo, |f.val (φ.1 k)| ^ p * w k ≤ η / 2 := by
        by_cases hs_empty : s_lo.Nonempty
        · have h_each : ∀ k ∈ s_lo, |f.val (φ.1 k)| ^ p * garlingWeightSum w M ≤ η / 2 :=
            fun k hk => (hN_small (φ.1 k) (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2).le
          have h_sub : s_lo ⊆ Finset.range M := fun k hk =>
            Finset.mem_range.2 (Finset.mem_filter.1 hk).2
          have hM_pos : 0 < garlingWeightSum w M := by
            rcases hs_empty with ⟨k, hk⟩
            exact garlingWeightSum_pos hw (Nat.zero_lt_of_lt (Finset.mem_filter.1 hk).2)
          have h_each' : ∀ k ∈ s_lo, |f.val (φ.1 k)| ^ p ≤ (η / 2) / garlingWeightSum w M :=
            fun k hk => (le_div_iff₀ hM_pos).2 (h_each k hk)
          calc ∑ k ∈ s_lo, |f.val (φ.1 k)| ^ p * w k
            _ ≤ ∑ k ∈ s_lo, ((η / 2) / garlingWeightSum w M) * w k :=
                Finset.sum_le_sum fun k hk =>
                  mul_le_mul_of_nonneg_right (h_each' k hk) (hw.nonneg k)
            _ = ((η / 2) / garlingWeightSum w M) * ∑ k ∈ s_lo, w k := (Finset.mul_sum _ _ _).symm
            _ ≤ ((η / 2) / garlingWeightSum w M) * garlingWeightSum w M :=
                mul_le_mul_of_nonneg_left
                  ((garlingWeightSum_def w M).symm ▸
                    Finset.sum_le_sum_of_subset_of_nonneg h_sub fun k _ _ => hw.nonneg k)
                  (by positivity)
            _ = η / 2 := div_mul_cancel₀ _ hM_pos.ne'
        · rw [Finset.not_nonempty_iff_eq_empty.1 hs_empty, Finset.sum_empty]
          positivity
      have hs_split : ∑ k ∈ s, |f.val (φ.1 k)| ^ p * w k =
          (∑ k ∈ s_lo, |f.val (φ.1 k)| ^ p * w k) + ∑ k ∈ s_hi, |f.val (φ.1 k)| ^ p * w k := by
        simpa [s_lo, s_hi] using (Finset.sum_filter_add_sum_filter_not s (fun k => k < M)
          (fun k => |f.val (φ.1 k)| ^ p * w k)).symm
      have hs_hi_gt : η / 2 ≤ ∑ k ∈ s_hi, |f.val (φ.1 k)| ^ p * w k := by linarith
      let d : ℕ := s_hi.card
      let e : Fin d ≃o s_hi := s_hi.orderIsoOfFin rfl
      let ψ' : Fin (M + d) → ℕ := fun i =>
        if hi : i.1 < M then ψ ⟨i.1, hi⟩
        else φ.1 (e ⟨i.1 - M, by omega⟩).1
      have hψ'_mono : StrictMono ψ' := fun i j hij => by
        have hij_val : i.1 < j.1 := Fin.lt_def.1 hij
        by_cases hj : j.1 < M
        · have hi : i.1 < M := hij_val.trans hj
          simpa only [ψ', hi, hj, ↓reduceDIte] using hψ_mono (Fin.mk_lt_mk.2 hij_val)
        · by_cases hi : i.1 < M
          · simp only [ψ', hi, hj, ↓reduceDIte]
            have h1 : ψ ⟨i.1, hi⟩ < N := hN_bound ⟨i.1, hi⟩
            have h2 : N ≤ φ.1 (e ⟨j.1 - M, by omega⟩).1 :=
              (Finset.mem_filter.1 (Finset.mem_filter.1 (e ⟨j.1 - M, by omega⟩).2).1).2
            exact h1.trans_le h2
          · simp only [ψ', hi, hj, ↓reduceDIte]
            exact φ.2 (Subtype.coe_lt_coe.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega))))
      have h_ge_Mj : ∀ j : Fin d, M + j.1 ≤ (e j).1 := fun j => by
        have hj_le : ∀ jn : ℕ, (hjn : jn < d) → M + jn ≤ (e ⟨jn, hjn⟩).1 := by
          intro jn
          induction jn with
          | zero => intro h0; simpa using (Finset.mem_filter.1 (e ⟨0, h0⟩).2).2
          | succ jn ih =>
            intro hjn
            have hj' : jn < d := Nat.lt_of_succ_lt hjn
            exact Nat.add_succ M jn ▸ Nat.succ_le_of_lt
              ((ih hj').trans_lt
                (Subtype.coe_lt_coe.2 (e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self jn)))))
        exact hj_le j.1 j.2
      have h_sum_split : ∑ i : Fin (M + d), |f.val (ψ' i)| ^ p * w i.1 =
          (∑ i : Fin M, |f.val (ψ i)| ^ p * w i.1) +
            ∑ j : Fin d, |f.val (φ.1 (e j).1)| ^ p * w (M + j.1) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [ψ', i.2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ M + j.1 < M := by omega
          simp [ψ', hnot]
      have h_hi_sum : ∑ k ∈ s_hi, |f.val (φ.1 k)| ^ p * w k ≤
          ∑ j : Fin d, |f.val (φ.1 (e j).1)| ^ p * w (M + j.1) := by
        rw [← Finset.sum_coe_sort s_hi, ← Equiv.sum_comp e.toEquiv]
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hw.antitone (h_ge_Mj j))
          (Real.rpow_nonneg (abs_nonneg _) p)
      refine ⟨M + d, ψ', hψ'_mono, ?_⟩
      rw [h_sum_split, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  obtain ⟨R, hR⟩ := exists_nat_gt (‖f‖ ^ p / (η / 2))
  have hR' : ‖f‖ ^ p < (R : ℝ) * (η / 2) := (div_lt_iff₀ (by positivity)).1 hR
  obtain ⟨M, ψ, hψ_mono, hψ_sum⟩ := h_step R
  let B : ℕ := if hM : M = 0 then 0 else
    ψ ⟨M - 1, Nat.sub_lt (Nat.pos_of_ne_zero hM) zero_lt_one⟩ + 1
  let ψ_inf : ℕ → ℕ := fun n => if hn : n < M then ψ ⟨n, hn⟩ else B + n
  have hψ_inf_mono : StrictMono ψ_inf := fun i j hij => by
    by_cases hj : j < M
    · have hi : i < M := hij.trans hj
      simpa only [ψ_inf, hi, hj, ↓reduceDIte] using hψ_mono (Fin.mk_lt_mk.2 hij)
    · by_cases hi : i < M
      · simp only [ψ_inf, hi, hj, ↓reduceDIte]
        have hM_ne : M ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) hi)
        have hi_le : (⟨i, hi⟩ : Fin M) ≤ ⟨M - 1, Nat.sub_lt (Nat.pos_of_ne_zero hM_ne)
            zero_lt_one⟩ := Fin.mk_le_mk.2 (Nat.le_sub_one_of_lt hi)
        have hlt : ψ ⟨i, hi⟩ < B := by
          simp only [B, hM_ne, ↓reduceDIte]
          exact Nat.lt_succ_of_le (hψ_mono.monotone hi_le)
        omega
      · simp only [ψ_inf, hi, hj, ↓reduceDIte]
        omega
  have h_sum_eq : ∑ i : Fin M, |f.val (ψ i)| ^ p * w i.1 =
      ∑ i ∈ Finset.range M, |f.val (ψ_inf i)| ^ p * w i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ψ_inf, i.2]
  have h_le_norm : ∑ i ∈ Finset.range M, |f.val (ψ_inf i)| ^ p * w i ≤ ‖f‖ ^ p :=
    sum_rpow_le_norm_rpow f hψ_inf_mono (Finset.range M)
  linarith

private noncomputable def garlingSeqBasisVec (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) : GarlingSeqSpace w hw p hp :=
  FunctionSpace.ofMeasurable
    (measurable_of_countable (Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ))) <| by
    rw [garlingSeqFunctionNorm_apply]
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
    have h_le : garlingSeqNorm w p
        (fun k => ‖Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ) k‖ₑ) ≤
        ENNReal.ofReal (w 0) ^ (1 / p) := by
      rw [garlingSeqNorm_def]
      refine iSup_le fun φ => ENNReal.rpow_le_rpow ?_ hp_inv
      by_cases hhit : ∃ k : ℕ, φ.1 k = n
      · rcases hhit with ⟨k₀, hk₀⟩
        rw [tsum_eq_single k₀]
        · have hk0' : ‖Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ) (φ.1 k₀)‖ₑ = 1 := by
            simp [hk₀]
          rw [hk0', ENNReal.one_rpow, one_mul]
          exact ENNReal.ofReal_le_ofReal (hw.antitone (Nat.zero_le k₀))
        · intro k hkk₀
          have hne : φ.1 k ≠ n := fun h => hkk₀ (φ.2.injective (h.trans hk₀.symm))
          simp [hne, ENNReal.zero_rpow_of_pos hp_pos]
      · push Not at hhit
        have hzero : ∀ k : ℕ,
            ‖Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ) (φ.1 k)‖ₑ ^ p *
              ENNReal.ofReal (w k) = 0 :=
          fun k => by simp [hhit k, ENNReal.zero_rpow_of_pos hp_pos]
        simp_rw [hzero]
        simp
    exact h_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp_inv ENNReal.ofReal_ne_top)

private lemma garlingSeqBasisVec_val (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n k : ℕ) :
    (garlingSeqBasisVec w hw p hp n).val k = Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ) k :=
  garlingSeq_val_ofMeasurable _ _ k

/-- Coordinate functional `f ↦ f(n)` on `g(w, p)`. -/
noncomputable def garlingSeqCoord (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) : StrongDual ℝ (GarlingSeqSpace w hw p hp) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val n
      map_add' := fun f g => garlingSeq_val_add f g n
      map_smul' := fun c f => garlingSeq_val_smul c f n }
    (w 0 ^ (-(1 / p))) fun f => by
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      let φ : ℕ → ℕ := fun k => k + n
      have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right hab n
      have h_pt : |f.val n| ^ p * w 0 ≤ ‖f‖ ^ p := by
        simpa [φ] using sum_rpow_le_norm_rpow f hφ {0}
      have h_pow : |f.val n| ^ p ≤ (w 0)⁻¹ * ‖f‖ ^ p := by
        rw [inv_mul_eq_div, le_div_iff₀ (hw.pos 0)]
        exact h_pt
      have h_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) h_pow
        (one_div_pos.2 hp_pos).le
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow (inv_nonneg.2 (hw.nonneg 0)) (Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_neg_one (w 0), ← Real.rpow_mul (hw.nonneg 0), neg_one_mul] at h_rpow
      simpa [Real.norm_eq_abs] using h_rpow

@[simp] theorem garlingSeqCoord_apply (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) (f : GarlingSeqSpace w hw p hp) :
    garlingSeqCoord w hw p hp n f = f.val n := by
  unfold garlingSeqCoord; rfl

/-- The canonical unit-vector unconditional Schauder basis of `g(w, p)`. -/
noncomputable def garlingSeqBasis (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) : UnconditionalSchauderBasis ℕ ℝ (GarlingSeqSpace w hw p hp) where
  basis := garlingSeqBasisVec w hw p hp
  coord := garlingSeqCoord w hw p hp
  ortho i j := by
    rw [garlingSeqCoord_apply, garlingSeqBasisVec_val]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  expansion f := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_norm_sub_indicator_atTop_zero f) ε hε
    refine ⟨Finset.range N, fun s hs => ?_⟩
    have hN' : ‖f - f.indicator (show MeasurableSet {k : ℕ | k < N}
        from MeasurableSet.of_discrete)‖ < ε := by
      simpa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] using hN N le_rfl
    have h_diff_le : ‖(∑ i ∈ s, garlingSeqCoord w hw p hp i f •
        garlingSeqBasisVec w hw p hp i) - f‖ ≤
        ‖f - f.indicator (show MeasurableSet {k : ℕ | k < N}
          from MeasurableSet.of_discrete)‖ := by
      refine norm_le_norm_of_abs_le fun k => ?_
      rw [garlingSeq_val_sub, garlingSeq_val_sum, garlingSeq_val_sub,
        garlingSeq_val_indicator f MeasurableSet.of_discrete]
      have h_sum_k : (∑ i ∈ s, (garlingSeqCoord w hw p hp i f •
          garlingSeqBasisVec w hw p hp i).val k) =
          if k ∈ s then f.val k else 0 := by
        simp_rw [garlingSeq_val_smul, garlingSeqBasisVec_val, garlingSeqCoord_apply,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      rw [h_sum_k]
      by_cases hkN : k < N
      · have hks : k ∈ s := hs (Finset.mem_range.2 hkN)
        simp [hkN, hks]
      · by_cases hks : k ∈ s <;> simp [hkN, hks]
    rw [dist_eq_norm]
    exact h_diff_le.trans_lt hN'

private lemma garlingSeqBasis_apply (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    garlingSeqBasis w hw p hp n = garlingSeqBasisVec w hw p hp n := rfl

@[simp] theorem garlingSeqBasis_coord (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    (garlingSeqBasis w hw p hp).coord n = garlingSeqCoord w hw p hp n := by
  unfold garlingSeqBasis; rfl

theorem garlingSeqBasis_val (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n k : ℕ) :
    (garlingSeqBasis w hw p hp n).val k = Pi.single (M := fun _ : ℕ => ℝ) n (1 : ℝ) k := by
  rw [garlingSeqBasis_apply, garlingSeqBasisVec_val]

theorem norm_sum_garlingSeqBasis_eq_ennreal (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (s : Finset ℕ) (a : ℕ → ℝ) :
    ENNReal.ofReal ‖∑ i ∈ s, a i • garlingSeqBasis w hw p hp i‖ =
      garlingSeqNorm w p (fun k => if k ∈ s then ‖a k‖ₑ else 0) := by
  rw [ennreal_norm_eq_garlingSeqNorm]
  congr 1
  ext k
  rw [garlingSeq_val_sum]
  simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hks : k ∈ s <;> simp [hks]

theorem norm_garlingSeqBasis_apply (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (n : ℕ) :
    ‖garlingSeqBasis w hw p hp n‖ = w 0 ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  have h1 : ENNReal.ofReal ‖garlingSeqBasis w hw p hp n‖ = ENNReal.ofReal (w 0 ^ (1 / p)) := by
    have h_eq : garlingSeqBasis w hw p hp n =
        ∑ i ∈ ({n} : Finset ℕ), (1 : ℝ) • garlingSeqBasis w hw p hp i := by simp
    rw [h_eq, norm_sum_garlingSeqBasis_eq_ennreal, garlingSeqNorm_def]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun φ => (ENNReal.rpow_le_rpow ?_ hp_inv).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (hw.nonneg 0) hp_inv)
      by_cases hhit : ∃ k : ℕ, φ.1 k = n
      · rcases hhit with ⟨k₀, hk₀⟩
        rw [tsum_eq_single k₀]
        · simp only [hk₀, Finset.mem_singleton, ↓reduceIte, eNorm_one, ENNReal.one_rpow, one_mul]
          exact ENNReal.ofReal_le_ofReal (hw.antitone (Nat.zero_le k₀))
        · intro k hkk₀
          have hne : φ.1 k ≠ n := fun h => hkk₀ (φ.2.injective (h.trans hk₀.symm))
          simp [hne, ENNReal.zero_rpow_of_pos hp_pos]
      · push Not at hhit
        have hzero : ∀ k : ℕ,
            (if φ.1 k ∈ ({n} : Finset ℕ) then ‖(1 : ℝ)‖ₑ else 0) ^ p *
              ENNReal.ofReal (w k) = 0 := fun k => by
          simp [hhit k, ENNReal.zero_rpow_of_pos hp_pos]
        simp_rw [hzero]
        simp
    · let φ : ℕ → ℕ := fun k => k + n
      have hφ : StrictMono φ := fun a b hab => Nat.add_lt_add_right hab n
      have h_term0 : (∑' k : ℕ, (if φ k ∈ ({n} : Finset ℕ) then ‖(1 : ℝ)‖ₑ else 0) ^ p *
          ENNReal.ofReal (w k)) ^ (1 / p) = ENNReal.ofReal (w 0 ^ (1 / p)) := by
        rw [tsum_eq_single 0]
        · simp only [φ, zero_add, Finset.mem_singleton, ↓reduceIte, eNorm_one,
            ENNReal.one_rpow, one_mul]
          exact ENNReal.ofReal_rpow_of_nonneg (hw.nonneg 0) hp_inv
        · intro k hk
          have hne : φ k ≠ n := by dsimp only [φ]; omega
          simp [hne, ENNReal.zero_rpow_of_pos hp_pos]
      rw [← h_term0]
      exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
        (∑' k : ℕ, (if ψ.1 k ∈ ({n} : Finset ℕ) then ‖(1 : ℝ)‖ₑ else 0) ^ p *
          ENNReal.ofReal (w k)) ^ (1 / p)) ⟨φ, hφ⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (Real.rpow_nonneg (hw.nonneg 0) (1 / p))).1 h1

theorem isNormalized_garlingSeqBasis {w : ℕ → ℝ} (hw : IsGarlingSeqWeight w)
    (hw0 : w 0 = 1) (p : ℝ) (hp : 1 ≤ p) :
    (garlingSeqBasis w hw p hp).IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff]
  intro n
  simp [norm_garlingSeqBasis_apply, hw0]

/-- An unconditional Schauder basis `b` indexed by `ℕ` is **monotone** if every initial
coordinate projection `b.proj (Finset.range n)` has operator norm at most `1`. -/
def IsMonotoneBasis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) : Prop :=
  ∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1

@[simp] theorem isMonotoneBasis_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ℕ ℝ X) :
    IsMonotoneBasis b ↔ ∀ n : ℕ, ‖b.proj (Finset.range n)‖ ≤ 1 :=
  Iff.rfl

theorem isMonotone_garlingSeqBasis (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) :
    IsMonotoneBasis (garlingSeqBasis w hw p hp) := by
  rw [isMonotoneBasis_iff]
  intro n
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  refine norm_le_norm_of_abs_le fun k => ?_
  rw [GeneralSchauderBasis.proj_apply, garlingSeq_val_sum]
  simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
    garlingSeqBasis_coord, garlingSeqCoord_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  by_cases hks : k < n <;> simp [hks]

theorem norm_sum_garlingSeqBasis_le_of_abs_le (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (A : Finset ℕ) (a c : ℕ → ℝ) (hac : ∀ i ∈ A, |a i| ≤ |c i|) :
    ‖∑ i ∈ A, a i • garlingSeqBasis w hw p hp i‖ ≤
      ‖∑ i ∈ A, c i • garlingSeqBasis w hw p hp i‖ := by
  refine norm_le_norm_of_abs_le fun k => ?_
  rw [garlingSeq_val_sum, garlingSeq_val_sum]
  simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases hks : k ∈ A
  · simp [hks, hac k hks]
  · simp [hks]

theorem norm_sum_garlingSeqBasis_comp_strictMono (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) {φ : ℕ → ℕ} (hφ : StrictMono φ) (A : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)‖ =
      ‖∑ i ∈ A, a i • garlingSeqBasis w hw p hp i‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  rw [← ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _),
    ennreal_norm_eq_garlingSeqNorm, norm_sum_garlingSeqBasis_eq_ennreal,
    garlingSeqNorm_def, garlingSeqNorm_def]
  have hval_eq : ∀ k : ℕ, (∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val k =
      if h : ∃ i ∈ A, φ i = k then a (Classical.choose h) else 0 := fun k => by
    rw [garlingSeq_val_sum]
    simp_rw [garlingSeq_val_smul, garlingSeqBasis_val,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hk : ∃ i ∈ A, φ i = k
    · rcases hk with ⟨i, hiA, hik⟩
      have hex : ∃ j ∈ A, φ j = k := ⟨i, hiA, hik⟩
      have h_uniq : Classical.choose hex = i :=
        hφ.injective ((Classical.choose_spec hex).2.trans hik.symm)
      simp only [hex, ↓reduceDIte, h_uniq]
      rw [Finset.sum_eq_single i]
      · simp [hik]
      · intro j _ hji
        have hne : k ≠ φ j := fun h => hji (hφ.injective (h.symm.trans hik.symm))
        simp [hne]
      · intro hnot; exact absurd hiA hnot
    · simp only [hk, ↓reduceDIte]
      rw [Finset.sum_eq_zero]
      intro j hj
      have hne : k ≠ φ j := fun h => hk ⟨j, hj, h.symm⟩
      simp [hne]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ψ => ?_
    have h_le : ∃ η : {η : ℕ → ℕ // StrictMono η},
        ∑' k : ℕ, ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 k)‖ₑ ^ p *
            ENNReal.ofReal (w k) ≤
          ∑' j : ℕ, (if η.1 j ∈ A then ‖a (η.1 j)‖ₑ else 0) ^ p * ENNReal.ofReal (w j) := by
      let B_up : ℕ := (A.image φ).sup id + 1
      let S : Finset ℕ := (Finset.range B_up).filter (fun k => ∃ i ∈ A, φ i = k)
      let S_ψ : Finset ℕ := (Finset.range B_up).filter (fun k => ψ.1 k ∈ S)
      let M : ℕ := S_ψ.card
      let e : Fin M ≃o S_ψ := S_ψ.orderIsoOfFin rfl
      have h_zero : ∀ k ∉ S_ψ,
          ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 k)‖ₑ ^ p *
            ENNReal.ofReal (w k) = 0 := by
        intro k hk
        by_cases hex : ∃ i ∈ A, φ i = ψ.1 k
        · rcases hex with ⟨i, hiA, hik⟩
          have hlt_B : ψ.1 k < B_up :=
            Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_image.2 ⟨i, hiA, hik⟩))
          have hk_lt : k < B_up := (le_apply_of_strictMono_nat ψ.2 k).trans_lt hlt_B
          have hk_mem : k ∈ S_ψ := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt,
            Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt_B, i, hiA, hik⟩⟩
          exact absurd hk_mem hk
        · simp [hval_eq, hex, ENNReal.zero_rpow_of_pos hp_pos]
      rw [tsum_eq_sum h_zero]
      let ι_fun : Fin M → ℕ := fun r =>
        Classical.choose (Finset.mem_filter.1 (Finset.mem_filter.1 (e r).2).2).2
      have hι_spec : ∀ r : Fin M, ι_fun r ∈ A ∧ φ (ι_fun r) = ψ.1 (e r).1 := fun r =>
        Classical.choose_spec (Finset.mem_filter.1 (Finset.mem_filter.1 (e r).2).2).2
      have hι_mono : StrictMono ι_fun := fun r₁ r₂ hr => by
        have hlt : φ (ι_fun r₁) < φ (ι_fun r₂) := by
          rw [(hι_spec r₁).2, (hι_spec r₂).2]
          exact ψ.2 (Subtype.coe_lt_coe.2 (e.strictMono hr))
        exact (hφ.lt_iff_lt).1 hlt
      let B_A : ℕ := A.sup id + 1
      let η : ℕ → ℕ := fun j => if hj : j < M then ι_fun ⟨j, hj⟩ else B_A + j
      have hη_mono : StrictMono η := fun i j hij => by
        by_cases hj : j < M
        · have hi : i < M := hij.trans hj
          simpa only [η, hi, hj, ↓reduceDIte] using hι_mono (Fin.mk_lt_mk.2 hij)
        · by_cases hi : i < M
          · simp only [η, hi, hj, ↓reduceDIte]
            have hle : ι_fun ⟨i, hi⟩ ≤ A.sup id := Finset.le_sup (f := id) (hι_spec ⟨i, hi⟩).1
            omega
          · simp only [η, hi, hj, ↓reduceDIte]
            omega
      refine ⟨⟨η, hη_mono⟩, ?_⟩
      rw [← Finset.sum_coe_sort S_ψ, ← Equiv.sum_comp e.toEquiv]
      have h_le_fin : ∑ r : Fin M,
          ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 (e r).1)‖ₑ ^ p *
            ENNReal.ofReal (w (e r).1) ≤
          ∑ r : Fin M, (if η r.1 ∈ A then ‖a (η r.1)‖ₑ else 0) ^ p * ENNReal.ofReal (w r.1) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hr_le : r.1 ≤ (e r).1 :=
          le_apply_of_strictMono_fin (fun a b hab => Subtype.coe_lt_coe.2 (e.strictMono hab)) r
        have h_spec := hι_spec r
        have hηr : η r.1 = ι_fun r := by simp [η, r.2]
        have hval_r : (∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 (e r).1) =
            a (ι_fun r) := by
          rw [hval_eq]
          have hex : ∃ i ∈ A, φ i = ψ.1 (e r).1 := ⟨ι_fun r, h_spec.1, h_spec.2⟩
          simp only [hex, ↓reduceDIte]
          have heq := hφ.injective ((Classical.choose_spec hex).2.trans h_spec.2.symm)
          rw [heq]
        change ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 (e r).1)‖ₑ ^ p *
            ENNReal.ofReal (w (e r).1) ≤
          (if η r.1 ∈ A then ‖a (η r.1)‖ₑ else 0) ^ p * ENNReal.ofReal (w r.1)
        rw [hval_r, hηr]
        simp only [h_spec.1, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hw.antitone hr_le)) zero_le
      refine h_le_fin.trans ?_
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        (if η j ∈ A then ‖a (η j)‖ₑ else 0) ^ p * ENNReal.ofReal (w j))]
      exact sum_le_tsum (Finset.range M)
    rcases h_le with ⟨η, hη⟩
    exact (ENNReal.rpow_le_rpow hη hp_inv).trans
      (le_iSup (fun ψ' : {ψ' : ℕ → ℕ // StrictMono ψ'} =>
        (∑' j : ℕ, (if ψ'.1 j ∈ A then ‖a (ψ'.1 j)‖ₑ else 0) ^ p * ENNReal.ofReal (w j)) ^
          (1 / p)) η)
  · refine iSup_le fun η => ?_
    have hψ : StrictMono (φ ∘ η.1) := hφ.comp η.2
    have h_eq : ∀ k : ℕ,
        ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val ((φ ∘ η.1) k)‖ₑ =
          if η.1 k ∈ A then ‖a (η.1 k)‖ₑ else 0 := fun k => by
      rw [hval_eq]
      by_cases hmem : η.1 k ∈ A
      · have hex : ∃ i ∈ A, φ i = φ (η.1 k) := ⟨η.1 k, hmem, rfl⟩
        simp only [Function.comp_apply, hex, ↓reduceDIte, hmem, ↓reduceIte]
        have heq := hφ.injective (Classical.choose_spec hex).2
        rw [heq]
      · have hnot : ¬ ∃ i ∈ A, φ i = φ (η.1 k) := by
          rintro ⟨i, hiA, hik⟩
          exact hmem (hφ.injective hik ▸ hiA)
        simp [hmem, hnot]
    simp_rw [← h_eq]
    exact le_iSup (fun ψ : {ψ : ℕ → ℕ // StrictMono ψ} =>
      (∑' k : ℕ, ‖(∑ i ∈ A, a i • garlingSeqBasis w hw p hp (φ i)).val (ψ.1 k)‖ₑ ^ p *
        ENNReal.ofReal (w k)) ^ (1 / p)) ⟨φ ∘ η.1, hψ⟩

theorem norm_sum_range_garlingSeqBasis (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, garlingSeqBasis w hw p hp k‖ = garlingWeightSum w N ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  have h1 : ENNReal.ofReal ‖∑ k ∈ Finset.range N, garlingSeqBasis w hw p hp k‖ =
      ENNReal.ofReal (garlingWeightSum w N ^ (1 / p)) := by
    have hsum_eq : ∑ k ∈ Finset.range N, garlingSeqBasis w hw p hp k =
        ∑ k ∈ Finset.range N, (1 : ℝ) • garlingSeqBasis w hw p hp k := by simp
    rw [hsum_eq, norm_sum_garlingSeqBasis_eq_ennreal, garlingSeqNorm_def,
      ← ENNReal.ofReal_rpow_of_nonneg (garlingWeightSum_nonneg hw N) hp_inv]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun φ => ENNReal.rpow_le_rpow ?_ hp_inv
      have h_zero : ∀ j ∉ Finset.range N,
          (if φ.1 j ∈ Finset.range N then ‖(1 : ℝ)‖ₑ else 0) ^ p * ENNReal.ofReal (w j) = 0 := by
        intro j hj
        have hjN : N ≤ φ.1 j := (not_lt.1 (Finset.mem_range.not.1 hj)).trans
          (le_apply_of_strictMono_nat φ.2 j)
        have hnot : φ.1 j ∉ Finset.range N := Finset.mem_range.not.2 (not_lt.2 hjN)
        simp [hnot, ENNReal.zero_rpow_of_pos hp_pos]
      rw [tsum_eq_sum h_zero, garlingWeightSum_def,
        ENNReal.ofReal_sum_of_nonneg (fun k _ => hw.nonneg k)]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hmem : φ.1 j ∈ Finset.range N
      · simp [hmem]
      · simp [hmem, ENNReal.zero_rpow_of_pos hp_pos]
    · have h_id : (∑' k : ℕ, (if k ∈ Finset.range N then ‖(1 : ℝ)‖ₑ else 0) ^ p *
          ENNReal.ofReal (w k)) ^ (1 / p) = ENNReal.ofReal (garlingWeightSum w N) ^ (1 / p) := by
        rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by
          simp [hk, ENNReal.zero_rpow_of_pos hp_pos])]
        congr 1
        rw [garlingWeightSum_def, ENNReal.ofReal_sum_of_nonneg (fun k _ => hw.nonneg k)]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [hk, ↓reduceIte, eNorm_one, ENNReal.one_rpow, one_mul]
      rw [← h_id]
      exact le_iSup (fun φ : {φ : ℕ → ℕ // StrictMono φ} =>
        (∑' k : ℕ, (if φ.1 k ∈ Finset.range N then ‖(1 : ℝ)‖ₑ else 0) ^ p *
          ENNReal.ofReal (w k)) ^ (1 / p)) ⟨id, strictMono_id⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _)
    (Real.rpow_nonneg (garlingWeightSum_nonneg hw N) (1 / p))).1 h1

theorem norm_sum_const_garlingSeqBasis (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    (p : ℝ) (hp : 1 ≤ p) (s : Finset ℕ) :
    ‖∑ k ∈ s, garlingSeqBasis w hw p hp k‖ = garlingWeightSum w s.card ^ (1 / p) := by
  let N : ℕ := s.card
  let e : Fin N ≃o s := s.orderIsoOfFin rfl
  let B : ℕ := s.sup id + 1
  let φ : ℕ → ℕ := fun j => if hj : j < N then (e ⟨j, hj⟩).1 else B + j
  have hφ : StrictMono φ := fun i j hij => by
    by_cases hj : j < N
    · have hi : i < N := hij.trans hj
      simp only [φ, hi, hj, ↓reduceDIte]
      exact Subtype.coe_lt_coe.2 (e.strictMono (Fin.mk_lt_mk.2 hij))
    · by_cases hi : i < N
      · simp only [φ, hi, hj, ↓reduceDIte]
        have hle : (e ⟨i, hi⟩).1 ≤ s.sup id := Finset.le_sup (f := id) (e ⟨i, hi⟩).2
        omega
      · simp only [φ, hi, hj, ↓reduceDIte]
        omega
  have himg : (Finset.range N).image φ = s := by
    ext k; constructor
    · intro hk
      rcases Finset.mem_image.1 hk with ⟨j, hj, rfl⟩
      simp only [Finset.mem_range] at hj
      simp only [φ, hj, ↓reduceDIte]
      exact (e ⟨j, hj⟩).2
    · intro hk
      let j := e.symm ⟨k, hk⟩
      refine Finset.mem_image.2 ⟨j.1, Finset.mem_range.2 j.2, ?_⟩
      simp only [φ, j.2, ↓reduceDIte]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨k, hk⟩)
  conv_lhs => rw [← himg, Finset.sum_image (fun i _ j _ hij => hφ.injective hij)]
  have hsub := norm_sum_garlingSeqBasis_comp_strictMono w hw p hp hφ (Finset.range N) (fun _ => 1)
  simp only [one_smul] at hsub
  rw [hsub, norm_sum_range_garlingSeqBasis]

end Papers.arxiv_1903_04009
