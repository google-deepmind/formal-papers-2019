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

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import Papers.arxiv_1903_04009.GarlingSeqBasis
public import TauCeti.Analysis.Normed.Lp.Basis

/-!
# `(1 + ε)`-`ℓ_p` Block Basic Sequences in Garling Sequence Spaces `g(w, p)`

Self-contained formalization of normalized constant-coefficient block basic sequences `(1 + ε)`-
equivalent to the canonical `ℓ_p` basis in the Garling sequence space `g(w, p)` (`[AAW18]` §3)
supporting Section 3 of Ben Wallis, *"Subrearrangement-invariant function spaces"*
(`arXiv:1903.04009v2`), proved under standard Lean axioms:

- **Block `ℓ_p` basic sequence (`[AAW18]` §3)**:
  `exists_garlingSeq_blockBasicSeq_lp`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology lp

namespace Papers.arxiv_1903_04009

/-! ### `(1 + ε)`-`ℓ_p` Constant-Coefficient Block Basic Sequence (`[AAW18]` §3) -/

private lemma exists_block_step (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w) {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) : ∃ m : ℕ, 0 < m ∧ garlingWeightSum w k ≤ δ * garlingWeightSum w m := by
  have h1 : ∀ᶠ m in atTop, 0 < m := eventually_gt_atTop 0
  have h2 : ∀ᶠ m in atTop, garlingWeightSum w k ≤ δ * garlingWeightSum w m :=
    ((tendsto_garlingWeightSum_atTop hw).const_mul_atTop hδ).eventually_ge_atTop _
  exact (h1.and h2).exists

/-- **Block `ℓ_p` subspace (`[AAW18]` §3)**: for every `ε > 0`, the unit-vector basis of
`g(w, p)` admits a normalized constant-coefficient block basic sequence `(y_r)` that is
`(1 + ε)`-equivalent to the canonical basis of `ℓ_p(ℕ, ℝ)`. -/
theorem exists_garlingSeq_blockBasicSeq_lp (w : ℕ → ℝ) (hw : IsGarlingSeqWeight w)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    let p_enn : ℝ≥0∞ := ENNReal.ofReal p
    let _ : Fact (1 ≤ p_enn) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (k : ℕ → ℕ) (y : ℕ → GarlingSeqSpace w hw p hp),
      k 0 = 0 ∧ StrictMono k ∧ (∀ r : ℕ, ‖y r‖ = 1) ∧
      (∀ r : ℕ, y r =
        (‖∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingSeqBasis w hw p hp n‖)⁻¹ •
          ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingSeqBasis w hw p hp n) ∧
      (∀ (s : Finset ℕ) (a : ℕ → ℝ),
        (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖∑ r ∈ s, a r • y r‖ ∧
          ‖∑ r ∈ s, a r • y r‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p)) ∧
      NormedSpace.IsQuasiEquivalentSeq ℝ y
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p_enn) ENNReal.ofReal_ne_top) := by
  intro p_enn hp_fact
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 < 1 / p := one_div_pos.2 hp_pos
  have h1ε : 1 < 1 + ε := lt_add_of_pos_right 1 hε
  have hrpow_lt : (1 + ε) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h1ε (neg_lt_zero.2 hp_pos)
  let δ : ℝ := 1 - (1 + ε) ^ (-p)
  have hδ_pos : 0 < δ := sub_pos.2 hrpow_lt
  let k : ℕ → ℕ := Nat.rec 0 fun _ prev =>
    prev + Nat.find (exists_block_step w hw hδ_pos prev)
  have hk0 : k 0 = 0 := rfl
  have hk_step : ∀ r : ℕ, k r < k (r + 1) ∧
      garlingWeightSum w (k r) ≤ δ * garlingWeightSum w (k (r + 1) - k r) := fun r => by
    have hspec := Nat.find_spec (exists_block_step w hw hδ_pos (k r))
    have hk_succ : k (r + 1) = k r + Nat.find (exists_block_step w hw hδ_pos (k r)) := rfl
    rw [hk_succ, Nat.add_sub_cancel_left]
    exact ⟨lt_add_of_pos_right _ hspec.1, hspec.2⟩
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun r => (hk_step r).1
  let y' : ℕ → GarlingSeqSpace w hw p hp := fun r =>
    ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingSeqBasis w hw p hp n
  let y : ℕ → GarlingSeqSpace w hw p hp := fun r => (‖y' r‖)⁻¹ • y' r
  have hy'_norm : ∀ r : ℕ, ‖y' r‖ = garlingWeightSum w (k (r + 1) - k r) ^ (1 / p) := fun r => by
    dsimp only [y']
    rw [norm_sum_const_garlingSeqBasis, Nat.card_Ico]
  have hy'_pos : ∀ r : ℕ, 0 < ‖y' r‖ := fun r => by
    rw [hy'_norm]
    exact Real.rpow_pos_of_pos (garlingWeightSum_pos hw (Nat.sub_pos_of_lt (hk_step r).1)) _
  have hy_norm : ∀ r : ℕ, ‖y r‖ = 1 := fun r => by
    dsimp only [y]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hy'_pos r).ne']
  have hy_val : ∀ r n : ℕ, (y r).val n =
      if n ∈ Finset.Ico (k r) (k (r + 1)) then (‖y' r‖)⁻¹ else 0 := fun r n => by
    dsimp only [y, y']
    rw [garlingSeq_val_smul, garlingSeq_val_sum]
    simp_rw [garlingSeqBasis_val, Pi.single_apply, Finset.sum_ite_eq]
    by_cases h : n ∈ Finset.Ico (k r) (k (r + 1)) <;> simp [h]
  have h_disj : ∀ {r₁ r₂ n : ℕ}, r₁ ≠ r₂ →
      n ∈ Finset.Ico (k r₁) (k (r₁ + 1)) → n ∉ Finset.Ico (k r₂) (k (r₂ + 1)) := by
    intro r₁ r₂ n hne h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k (r₁ + 1) ≤ k r₂ := hk_strict.monotone hlt
      omega
    · have : k (r₂ + 1) ≤ k r₁ := hk_strict.monotone hlt
      omega
  have h_bnds : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖∑ r ∈ s, a r • y r‖ ∧
        ‖∑ r ∈ s, a r • y r‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := fun s a => by
    let z : GarlingSeqSpace w hw p hp := ∑ r ∈ s, a r • y r
    have hz_val : ∀ n : ℕ, z.val n =
        ∑ r ∈ s, if n ∈ Finset.Ico (k r) (k (r + 1)) then a r * (‖y' r‖)⁻¹ else 0 := fun n => by
      dsimp only [z]
      rw [garlingSeq_val_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [garlingSeq_val_smul, hy_val]
      split_ifs <;> simp
    have hz_pow : ∀ n : ℕ, |z.val n| ^ p = ∑ r ∈ s, |a r| ^ p * |(y r).val n| ^ p := fun n => by
      rw [hz_val]
      by_cases hhit : ∃ r ∈ s, n ∈ Finset.Ico (k r) (k (r + 1))
      · rcases hhit with ⟨r₀, hr₀, hn₀⟩
        have h_eq1 : (∑ r ∈ s,
            if n ∈ Finset.Ico (k r) (k (r + 1)) then a r * (‖y' r‖)⁻¹ else 0) =
            a r₀ * (‖y' r₀‖)⁻¹ := by
          rw [Finset.sum_eq_single r₀]
          · simp [hn₀]
          · intro r _ hne; simp [h_disj hne.symm hn₀]
          · intro hnot; exact absurd hr₀ hnot
        have h_eq2 : (∑ r ∈ s, |a r| ^ p * |(y r).val n| ^ p) =
            |a r₀| ^ p * |(‖y' r₀‖)⁻¹| ^ p := by
          rw [Finset.sum_eq_single r₀]
          · simp [hy_val, hn₀]
          · intro r _ hne; simp [hy_val, h_disj hne.symm hn₀, Real.zero_rpow hp_pos.ne']
          · intro hnot; exact absurd hr₀ hnot
        rw [h_eq1, h_eq2, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · push Not at hhit
        have h1 : (∑ r ∈ s,
            if n ∈ Finset.Ico (k r) (k (r + 1)) then a r * (‖y' r‖)⁻¹ else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [hhit r hr]
        have h2 : ∑ r ∈ s, |a r| ^ p * |(y r).val n| ^ p = 0 :=
          Finset.sum_eq_zero fun r hr => by
            simp [hy_val, hhit r hr, Real.zero_rpow hp_pos.ne']
        rw [h1, h2, abs_zero, Real.zero_rpow hp_pos.ne']
    have h_upp_pow : ‖z‖ ^ p ≤ ∑ r ∈ s, |a r| ^ p := by
      rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (abs_nonneg _) p), norm_rpow_eq_iSup]
      refine iSup_le fun φ => ?_
      let K_up : ℕ := s.sup (fun r => k (r + 1)) + 1
      have h_zero : ∀ j ∉ Finset.range K_up,
          ‖z.val (φ.1 j)‖ₑ ^ p * ENNReal.ofReal (w j) = 0 := fun j hj => by
        have hj_ge : K_up ≤ φ.1 j :=
          (not_lt.1 (Finset.mem_range.not.1 hj)).trans (le_apply_of_strictMono_nat φ.2 j)
        have hz0 : z.val (φ.1 j) = 0 := by
          rw [hz_val, Finset.sum_eq_zero]
          intro r hr
          have hr_lt : k (r + 1) < K_up :=
            Nat.lt_succ_of_le (Finset.le_sup (f := fun r => k (r + 1)) hr)
          have hnot : φ.1 j ∉ Finset.Ico (k r) (k (r + 1)) := by
            simp only [Finset.mem_Ico]; omega
          simp [hnot]
        simp [hz0, ENNReal.zero_rpow_of_pos hp_pos]
      rw [tsum_eq_sum h_zero]
      have hterm : ∀ j : ℕ, ‖z.val (φ.1 j)‖ₑ ^ p * ENNReal.ofReal (w j) =
          ENNReal.ofReal (|z.val (φ.1 j)| ^ p * w j) := fun j => by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) p),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le, Real.eNorm_eq_ofReal_abs]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (hw.nonneg j))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∑ j ∈ Finset.range K_up, |z.val (φ.1 j)| ^ p * w j
        _ = ∑ j ∈ Finset.range K_up, (∑ r ∈ s, |a r| ^ p * |(y r).val (φ.1 j)| ^ p) * w j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hz_pow]
        _ = ∑ r ∈ s, |a r| ^ p * ∑ j ∈ Finset.range K_up, |(y r).val (φ.1 j)| ^ p * w j := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ r ∈ s, |a r| ^ p * ‖y r‖ ^ p := by
            refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
              (sum_rpow_le_norm_rpow (y r) φ.2 (Finset.range K_up))
              (Real.rpow_nonneg (abs_nonneg _) p)
        _ = ∑ r ∈ s, |a r| ^ p := by simp [hy_norm]
    have h_upp : ‖z‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := by
      calc ‖z‖ = (‖z‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) h_upp_pow hp_inv.le
    have h_low_pow : (1 + ε) ^ (-p) * ∑ r ∈ s, |a r| ^ p ≤ ‖z‖ ^ p := by
      let K_up : ℕ := s.sup (fun r => k (r + 1)) + 1
      have h_id_le := sum_rpow_le_norm_rpow z strictMono_id (Finset.range K_up)
      have h_id_eq : ∑ n ∈ Finset.range K_up, |z.val n| ^ p * w n =
          ∑ r ∈ s, |a r| ^ p *
            ((garlingWeightSum w (k (r + 1)) - garlingWeightSum w (k r)) /
              garlingWeightSum w (k (r + 1) - k r)) := by
        calc ∑ n ∈ Finset.range K_up, |z.val n| ^ p * w n
          _ = ∑ n ∈ Finset.range K_up, (∑ r ∈ s, |a r| ^ p * |(y r).val n| ^ p) * w n := by
              refine Finset.sum_congr rfl fun n _ => by rw [hz_pow]
          _ = ∑ r ∈ s, |a r| ^ p * ∑ n ∈ Finset.range K_up, |(y r).val n| ^ p * w n := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r ∈ s, |a r| ^ p *
                ((garlingWeightSum w (k (r + 1)) - garlingWeightSum w (k r)) /
                  garlingWeightSum w (k (r + 1) - k r)) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              congr 1
              have hsub : Finset.Ico (k r) (k (r + 1)) ⊆ Finset.range K_up := fun n hn =>
                Finset.mem_range.2 ((Finset.mem_Ico.1 hn).2.trans
                  (Nat.lt_succ_of_le (Finset.le_sup (f := fun r => k (r + 1)) hr)))
              have h_sum_r : ∑ n ∈ Finset.range K_up, |(y r).val n| ^ p * w n =
                  ∑ n ∈ Finset.Ico (k r) (k (r + 1)), |(‖y' r‖)⁻¹| ^ p * w n := by
                rw [← Finset.sum_subset hsub]
                · refine Finset.sum_congr rfl fun n hn => by simp [hy_val, hn]
                · intro n _ hnIco
                  simp [hy_val, hnIco, Real.zero_rpow hp_pos.ne']
              rw [h_sum_r, ← Finset.mul_sum, abs_of_pos (inv_pos.2 (hy'_pos r)), Real.inv_rpow
                (hy'_pos r).le, hy'_norm, ← Real.rpow_mul
                (garlingWeightSum_nonneg hw (k (r + 1) - k r)), one_div_mul_cancel hp_pos.ne',
                Real.rpow_one]
              have h_ico : ∑ n ∈ Finset.Ico (k r) (k (r + 1)), w n =
                  garlingWeightSum w (k (r + 1)) - garlingWeightSum w (k r) := by
                rw [garlingWeightSum_def, garlingWeightSum_def,
                  ← Finset.sum_range_add_sum_Ico w (hk_step r).1.le, add_sub_cancel_left]
              rw [h_ico, inv_mul_eq_div]
      have h_each_ge : ∀ r : ℕ, (1 + ε) ^ (-p) ≤
          (garlingWeightSum w (k (r + 1)) - garlingWeightSum w (k r)) /
            garlingWeightSum w (k (r + 1) - k r) := fun r => by
        have h_den_pos : 0 < garlingWeightSum w (k (r + 1) - k r) :=
          garlingWeightSum_pos hw (Nat.sub_pos_of_lt (hk_step r).1)
        have h_sub_le : garlingWeightSum w (k (r + 1) - k r) ≤ garlingWeightSum w (k (r + 1)) :=
          garlingWeightSum_monotone hw (Nat.sub_le _ _)
        have h_step_r := (hk_step r).2
        rw [le_div_iff₀ h_den_pos]
        dsimp only [δ] at h_step_r
        linarith
      calc (1 + ε) ^ (-p) * ∑ r ∈ s, |a r| ^ p
        _ = ∑ r ∈ s, |a r| ^ p * (1 + ε) ^ (-p) := by rw [Finset.mul_sum]; simp [mul_comm]
        _ ≤ ∑ r ∈ s, |a r| ^ p *
              ((garlingWeightSum w (k (r + 1)) - garlingWeightSum w (k r)) /
                garlingWeightSum w (k (r + 1) - k r)) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (h_each_ge r) (Real.rpow_nonneg (abs_nonneg _) p)
        _ = ∑ n ∈ Finset.range K_up, |z.val n| ^ p * w n := h_id_eq.symm
        _ ≤ ‖z‖ ^ p := h_id_le
    have h_low : (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖z‖ := by
      have h_rpow := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by positivity) (-p))
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p))
        h_low_pow hp_inv.le
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) (-p))
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) p),
        ← Real.rpow_mul (by positivity), neg_mul, mul_one_div_cancel hp_pos.ne',
        Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel hp_pos.ne',
        Real.rpow_one] at h_rpow
      exact h_rpow
    exact ⟨h_low, h_upp⟩
  refine ⟨k, y, hk0, hk_strict, hy_norm, fun _ => rfl, h_bnds, ?_⟩
  let b_lp := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p_enn) ENNReal.ofReal_ne_top
  have hp_toReal : p_enn.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have h_lp_norm : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ r ∈ s, a r • b_lp r‖ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := fun s a => by
    have h_eq : ∑ r ∈ s, a r • b_lp r = ∑ r ∈ s, lp.single p_enn r (a r) :=
      Finset.sum_congr rfl fun r _ => by
        rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    have h_pow : ‖∑ r ∈ s, a r • b_lp r‖ ^ p = ∑ r ∈ s, |a r| ^ p := by
      rw [h_eq, ← hp_toReal, lp.norm_sum_single (hp_toReal.symm ▸ hp_pos)]
      refine Finset.sum_congr rfl fun r _ => by simp [Real.norm_eq_abs]
    calc ‖∑ r ∈ s, a r • b_lp r‖
      _ = (‖∑ r ∈ s, a r • b_lp r‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := by rw [h_pow]
  rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
    NormedSpace.isQuasiDominatedBy_iff]
  refine ⟨⟨1, one_pos, fun s a => ?_⟩, ⟨1 + ε, by linarith, fun s a => ?_⟩⟩
  · rw [one_mul, h_lp_norm]
    exact (h_bnds s a).2
  · rw [h_lp_norm]
    have h1 := mul_le_mul_of_nonneg_left (h_bnds s a).1 (show (0 : ℝ) ≤ 1 + ε by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (1 + ε : ℝ) ≠ 0), one_mul] at h1

end Papers.arxiv_1903_04009
