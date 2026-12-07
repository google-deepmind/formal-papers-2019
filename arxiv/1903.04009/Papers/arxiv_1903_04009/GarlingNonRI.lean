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

public import Papers.arxiv_1903_04009.GarlingSeparation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Non-Equivalence of Rearrangement-Invariant Norms on Garling Spaces

Formalization of `Theorem 3.9` from Section 3 of Ben Wallis, *"Subrearrangement-invariant function
spaces"* (`arXiv:1903.04009v2`), proved under standard Lean axioms:

- `garlingSepWeight` and `isGarlingWeight_garlingSepWeight`: `W(t) = (t + 1)^{-1/2}` is a valid
  Garling weight (`IsGarlingWeight`).
- `garlingSepTestFun` (`f_r`) and `garlingSepRearrFun` (`f_r^*`): equimeasurable families
  (`equimeasurableENorm_garlingSepTestFun_garlingSepRearrFun`) satisfying `‖f_r‖_G ≤ 4`
  (`norm_garlingSepTestFun_le_four`, via `garling_monotone_support_attained` and Garling's
  split-integral bound) and `log(r + 1) ≤ ‖f_r^*‖_G`
  (`real_log_add_one_le_norm_garlingSepRearrFun`).
- `not_isEssentiallyRearrangementInvariantNorm_garlingSep` and
  `not_isRearrangementInvariant_garlingSep`: `G_{W,1}(0, ∞)` admits no equivalent
  rearrangement-invariant norm (and in particular its canonical norm is not
  rearrangement-invariant).
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### The Weight `W(t) = (t + 1)^{-1/2}` -/

/-- The Garling weight `W(t) = (t + 1)^{-1/2}` separating subrearrangement-invariance from
rearrangement-invariance. -/
noncomputable def garlingSepWeight (t : ℝ) : ℝ :=
  (t + 1) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `garlingSepWeight`. -/
theorem garlingSepWeight_def :
    garlingSepWeight = fun t ↦ (t + 1) ^ (-(1 / 2 : ℝ)) := by
  unfold garlingSepWeight; rfl

/-- Pointwise evaluation of `garlingSepWeight`. -/
@[simp] theorem garlingSepWeight_apply (t : ℝ) :
    garlingSepWeight t = (t + 1) ^ (-(1 / 2 : ℝ)) := by
  unfold garlingSepWeight; rfl

/-- `garlingSepWeight` is a valid Garling weight (`IsGarlingWeight`). -/
theorem isGarlingWeight_garlingSepWeight : IsGarlingWeight garlingSepWeight := by
  refine (isGarlingWeight_iff garlingSepWeight).2
    ⟨(isGarlingPreWeight_iff garlingSepWeight).2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hm : Measurable garlingSepWeight := by
      rw [garlingSepWeight_def]
      exact (measurable_id.add measurable_const).pow_const _
    exact hm.comp measurable_posRealLeb_val
  · intro t ht
    rw [garlingSepWeight_apply]
    exact Real.rpow_pos_of_pos (by linarith) _
  · intro x hx y hy hxy
    simp only [garlingSepWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [mem_Ioi.1 hx]) (by linarith) (by norm_num)
  · rw [garlingSepWeight_def]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  · have h_Ioi0 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ⊤ :=
      TauCeti.lintegral_ofReal_rpow_Ioi _
    have h_Ioc1 :
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal 2 := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc,
        TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) zero_le_one]
      norm_num
    have h_Ioi1 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ⊤ := by
      by_contra hne
      have h_sub : Ioi (0 : ℝ) ⊆ Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := fun t ht ↦ by
        rcases le_or_gt t 1 with h | h <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr h]
      have h_lt :
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) < ⊤ := by
        refine (lintegral_mono_set h_sub).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
        rw [h_Ioc1]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.2 hne⟩
      rw [h_Ioi0] at h_lt
      exact lt_irrefl ⊤ h_lt
    have h_const_inf :
        ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ))) *
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ⊤ := by
      rw [h_Ioi1, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos two_pos _)).ne']
    refine top_le_iff.1 (h_const_inf.symm.le.trans ?_)
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ ?_)
    have ht1 : 1 < t := ht
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _), garlingSepWeight_apply,
      ← Real.mul_rpow two_pos.le (zero_lt_one.trans ht1).le]
    refine ENNReal.ofReal_le_ofReal ?_
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  · have h_le :
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (garlingSepWeight t) ≤
          ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht ↦ ?_)
      rw [garlingSepWeight_apply, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (t + 1) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [ht.1]) (by norm_num)
      simpa using h1
    refine h_le.trans_lt ?_
    simp [Real.volume_Ioc]

/-! ### Equimeasurable Separating Families `f_r` and `f_r^*` -/

/-- Pointwise representative on `PosRealLeb` of the increasing test function
`f_r(t) = (r + 1 - t)^{-1/2} 1_{(0, r)}(t)`. -/
noncomputable def garlingSepTestFunVal (r : ℝ) (t : PosRealLeb) : ℝ :=
  if t.val < r then (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) else 0

/-- Definitional unfolding of `garlingSepTestFunVal`. -/
theorem garlingSepTestFunVal_def (r : ℝ) :
    garlingSepTestFunVal r = fun t : PosRealLeb ↦
      if t.val < r then (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold garlingSepTestFunVal; rfl

/-- Pointwise evaluation of `garlingSepTestFunVal`. -/
@[simp] theorem garlingSepTestFunVal_apply (r : ℝ) (t : PosRealLeb) :
    garlingSepTestFunVal r t = if t.val < r then (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold garlingSepTestFunVal; rfl

/-- Pointwise representative on `PosRealLeb` of the decreasing rearrangement
`f_r^*(t) = (t + 1)^{-1/2} 1_{(0, r)}(t)`. -/
noncomputable def garlingSepRearrFunVal (r : ℝ) (t : PosRealLeb) : ℝ :=
  if t.val < r then (t.val + 1) ^ (-(1 / 2 : ℝ)) else 0

/-- Definitional unfolding of `garlingSepRearrFunVal`. -/
theorem garlingSepRearrFunVal_def (r : ℝ) :
    garlingSepRearrFunVal r = fun t : PosRealLeb ↦
      if t.val < r then (t.val + 1) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold garlingSepRearrFunVal; rfl

/-- Pointwise evaluation of `garlingSepRearrFunVal`. -/
@[simp] theorem garlingSepRearrFunVal_apply (r : ℝ) (t : PosRealLeb) :
    garlingSepRearrFunVal r t = if t.val < r then (t.val + 1) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold garlingSepRearrFunVal; rfl

private lemma measurable_garlingSepTestFunVal (r : ℝ) : Measurable (garlingSepTestFunVal r) := by
  rw [garlingSepTestFunVal_def]
  have hm : Measurable fun t : PosRealLeb ↦ (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) :=
    (measurable_const.sub measurable_posRealLeb_val).pow_const _
  exact Measurable.ite (measurableSet_lt measurable_posRealLeb_val measurable_const) hm
    measurable_const

private lemma measurable_garlingSepRearrFunVal (r : ℝ) :
    Measurable (garlingSepRearrFunVal r) := by
  rw [garlingSepRearrFunVal_def]
  have hm : Measurable fun t : PosRealLeb ↦ (t.val + 1) ^ (-(1 / 2 : ℝ)) :=
    (measurable_posRealLeb_val.add measurable_const).pow_const _
  exact Measurable.ite (measurableSet_lt measurable_posRealLeb_val measurable_const) hm
    measurable_const

private lemma garlingSepTestFunVal_norm_le_four (r : ℝ) :
    garlingFunctionNorm garlingSepWeight isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1
      le_rfl (fun t : PosRealLeb ↦ ‖garlingSepTestFunVal r t‖ₑ) ≤ 4 := by
  let ρ := garlingFunctionNorm garlingSepWeight
    isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl
  rcases le_or_gt r 0 with hr | hr
  · have h0 : (fun t : PosRealLeb ↦ ‖garlingSepTestFunVal r t‖ₑ) = 0 := by
      ext t
      have hnt : ¬ t.val < r := not_lt.2 (hr.trans t.mem.le)
      rw [garlingSepTestFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnt]
      simp
    rw [h0, ρ.zero_apply]
    exact zero_le
  · let f : PosRealLeb → ℝ≥0∞ := fun t ↦ ‖garlingSepTestFunVal r t‖ₑ
    have hf_eq : ∀ t : PosRealLeb,
        f t = if t.val < r then ENNReal.ofReal ((r + 1 - t.val) ^ (-(1 / 2 : ℝ))) else 0 := by
      intro t
      dsimp only [f]
      rw [garlingSepTestFunVal_apply]
      split_ifs with ht
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      · simp
    have hf_meas : Measurable f := (measurable_garlingSepTestFunVal r).eNorm
    have hf_mono : MonotoneOn f {t : PosRealLeb | t.val < r} := by
      intro x hx y hy hxy
      have hx' : x.val < r := hx
      have hy' : y.val < r := hy
      rw [hf_eq x, hf_eq y, ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
        ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
      refine ENNReal.ofReal_le_ofReal ?_
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [LebesgueSub.coe_le_coe.2 hxy])
        (by norm_num)
    have hf_zero : ∀ t : PosRealLeb, r ≤ t.val → f t = 0 := fun t ht ↦ by
      rw [hf_eq t, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht)]
    have hf_bdd : ∃ M : ℝ, ∀ t : PosRealLeb, t.val < r → f t ≤ ENNReal.ofReal M := by
      refine ⟨1, fun t ht ↦ ?_⟩
      rw [hf_eq t, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
      simpa using h1
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      garling_monotone_support_attained isGarlingWeight_garlingSepWeight
        le_rfl hr hf_meas hf_mono hf_zero hf_bdd
    simp only [ENNReal.rpow_one, one_div, inv_one] at hs_eq
    change ρ f = _ at hs_eq
    rw [hs_eq]
    have hs_nonneg : 0 ≤ s := hs_mem.1
    have hs_le_r : s ≤ r := hs_mem.2
    have h_sub : Ioo (0 : ℝ) s ⊆ Ioo (0 : ℝ) (s / 2) ∪ Ico (s / 2) s := fun t ⟨ht0, hts⟩ ↦ by
      rcases lt_or_ge t (s / 2) with h | h <;> [exact Or.inl ⟨ht0, h⟩; exact Or.inr ⟨h, hts⟩]
    have h_integrand : ∀ t ∈ Ioo (0 : ℝ) s,
        posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t) =
          ENNReal.ofReal ((s + 1 - t) ^ (-(1 / 2 : ℝ)) * (t + 1) ^ (-(1 / 2 : ℝ))) := by
      intro t ht
      have h_pos : 0 < t + r - s := by linarith [ht.1, hs_le_r]
      have h_lt : t + r - s < r := by linarith [ht.2]
      rw [posRealExtend_of_pos f h_pos, hf_eq ⟨t + r - s, h_pos⟩,
        ite_eq_left_iff.mpr fun h ↦ absurd h_lt h, garlingSepWeight_apply,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [ht.2]) _)]
      congr 1
      have h_eq : r + 1 - (t + r - s) = s + 1 - t := by ring
      rw [h_eq]
    have h_half_nonneg : 0 ≤ (s / 2 + 1) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    have h_calc : (s / 2 + 1) ^ (-(1 / 2 : ℝ)) *
        ((s / 2 + 1) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) = 2 := by
      have h_pos : 0 < s / 2 + 1 := by linarith
      have h_pow : (s / 2 + 1) ^ (-(1 / 2 : ℝ)) * (s / 2 + 1) ^ (-(1 / 2 : ℝ) + 1) = 1 := by
        rw [← Real.rpow_add h_pos]
        norm_num
      rw [← mul_div_assoc, h_pow]
      norm_num
    have h1 :
        ∫⁻ t in Ioo (0 : ℝ) (s / 2),
          posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t) ≤ 2 := by
      have h_le1 :
          ∫⁻ t in Ioo (0 : ℝ) (s / 2),
              posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t) ≤
            ENNReal.ofReal ((s / 2 + 1) ^ (-(1 / 2 : ℝ))) *
              ∫⁻ t in Ioo (0 : ℝ) (s / 2), ENNReal.ofReal ((t + 1) ^ (-(1 / 2 : ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
        have ht_mem : t ∈ Ioo (0 : ℝ) s := ⟨ht.1, lt_of_lt_of_le ht.2 (half_le_self hs_nonneg)⟩
        rw [h_integrand t ht_mem, ← ENNReal.ofReal_mul h_half_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.1]) _)
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.2]) (by norm_num)
      have h_pre : (fun t : ℝ ↦ t + 1) ⁻¹' Ioo 1 (s / 2 + 1) = Ioo 0 (s / 2) := by
        ext t; simp only [mem_preimage, mem_Ioo]
        constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      have h_shift :
          ∫⁻ t in Ioo (0 : ℝ) (s / 2), ENNReal.ofReal ((t + 1) ^ (-(1 / 2 : ℝ))) =
            ∫⁻ u in Ioo 1 (s / 2 + 1), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
        rw [← h_pre]
        exact (measurePreserving_add_right volume (1 : ℝ)).setLIntegral_comp_preimage
          measurableSet_Ioo (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      have h_sub_Ioo : Ioo 1 (s / 2 + 1) ⊆ Ioo (0 : ℝ) (s / 2 + 1) :=
        Ioo_subset_Ioo_left zero_le_one
      have h_int_bound :
          ∫⁻ u in Ioo 1 (s / 2 + 1), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ≤
            ENNReal.ofReal ((s / 2 + 1) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) := by
        refine (lintegral_mono_set h_sub_Ioo).trans_eq ?_
        exact TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) (by linarith)
      rw [h_shift] at h_le1
      refine h_le1.trans ((mul_le_mul' le_rfl h_int_bound).trans_eq ?_)
      rw [← ENNReal.ofReal_mul h_half_nonneg, h_calc]
      norm_num
    have h2 :
        ∫⁻ t in Ico (s / 2) s,
          posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t) ≤ 2 := by
      have h_le2 :
          ∫⁻ t in Ico (s / 2) s,
              posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t) ≤
            ENNReal.ofReal ((s / 2 + 1) ^ (-(1 / 2 : ℝ))) *
              ∫⁻ t in Ico (s / 2) s, ENNReal.ofReal ((s + 1 - t) ^ (-(1 / 2 : ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun t ht ↦ ?_)
        have ht_mem : t ∈ Ioo (0 : ℝ) s := ⟨by linarith [ht.1, ht.2], ht.2⟩
        rw [h_integrand t ht_mem, ← ENNReal.ofReal_mul h_half_nonneg, mul_comm]
        refine ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [ht.2]) _)
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hs_nonneg]) (by linarith [ht.1])
          (by norm_num)
      have h_neg_mp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
        refine ⟨measurable_neg, ?_⟩
        have h_eq : (fun t : ℝ ↦ -t) = fun t : ℝ ↦ (-1 : ℝ) * t := funext fun t ↦ by ring
        rw [h_eq, Real.map_volume_mul_left (by norm_num)]
        simp
      have h_mp : MeasurePreserving (fun t : ℝ ↦ s + 1 - t) volume volume := by
        have h_comp := (measurePreserving_add_left volume (s + 1)).comp h_neg_mp
        simpa only [Function.comp_def, ← sub_eq_add_neg] using h_comp
      have h_pre : (fun t : ℝ ↦ s + 1 - t) ⁻¹' Ioc 1 (s / 2 + 1) = Ico (s / 2) s := by
        ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
      have h_shift :
          ∫⁻ t in Ico (s / 2) s, ENNReal.ofReal ((s + 1 - t) ^ (-(1 / 2 : ℝ))) =
            ∫⁻ u in Ioc 1 (s / 2 + 1), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
        rw [← h_pre]
        exact h_mp.setLIntegral_comp_preimage measurableSet_Ioc
          (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
      have h_sub_Ioc : Ioc 1 (s / 2 + 1) ⊆ Ioc (0 : ℝ) (s / 2 + 1) :=
        Ioc_subset_Ioc_left zero_le_one
      have h_int_bound :
          ∫⁻ u in Ioc 1 (s / 2 + 1), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ≤
            ENNReal.ofReal ((s / 2 + 1) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) := by
        refine (lintegral_mono_set h_sub_Ioc).trans_eq ?_
        rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
        exact TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) (by linarith)
      rw [h_shift] at h_le2
      refine h_le2.trans ((mul_le_mul' le_rfl h_int_bound).trans_eq ?_)
      rw [← ENNReal.ofReal_mul h_half_nonneg, h_calc]
      norm_num
    refine (lintegral_mono_set h_sub).trans ((lintegral_union_le _ _ _).trans ?_)
    calc (∫⁻ t in Ioo (0 : ℝ) (s / 2),
            posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t)) +
          ∫⁻ t in Ico (s / 2) s,
            posRealExtend f (t + r - s) * ENNReal.ofReal (garlingSepWeight t)
      _ ≤ 2 + 2 := add_le_add h1 h2
      _ = 4 := by norm_num

private lemma garlingSepRearrFunVal_norm_lt_top (r : ℝ) :
    garlingFunctionNorm garlingSepWeight isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1
      le_rfl (fun t : PosRealLeb ↦ ‖garlingSepRearrFunVal r t‖ₑ) < ⊤ := by
  let ρ := garlingFunctionNorm garlingSepWeight
    isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl
  rcases le_or_gt r 0 with hr | hr
  · have h0 : (fun t : PosRealLeb ↦ ‖garlingSepRearrFunVal r t‖ₑ) = 0 := by
      ext t
      have hnt : ¬ t.val < r := not_lt.2 (hr.trans (mem_Ioi.1 t.mem).le)
      rw [garlingSepRearrFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnt]
      simp
    rw [h0, ρ.zero_apply]
    exact ENNReal.zero_lt_top
  · let ind : PosRealLeb → ℝ≥0∞ := fun t ↦ if t.val < r then 1 else 0
    have hind_meas : Measurable ind :=
      Measurable.ite (measurableSet_lt measurable_posRealLeb_val measurable_const)
        measurable_const measurable_const
    have hind_mono : MonotoneOn ind {t : PosRealLeb | t.val < r} := by
      intro x hx y hy _
      have hx' : x.val < r := hx
      have hy' : y.val < r := hy
      dsimp only [ind]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h, ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
    have hind_zero : ∀ t : PosRealLeb, r ≤ t.val → ind t = 0 := fun t ht ↦ by
      dsimp only [ind]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht)]
    have hf_le_ind : (fun t : PosRealLeb ↦ ‖garlingSepRearrFunVal r t‖ₑ) ≤ ind := fun t ↦ by
      have ht0 : 0 < t.val := mem_Ioi.1 t.mem
      dsimp only [ind]
      rw [garlingSepRearrFunVal_apply]
      split_ifs with ht
      · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
          ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (t.val + 1) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
        simpa using h1
      · simp
    have h_mono := ρ.mono (measurable_garlingSepRearrFunVal r).eNorm hind_meas hf_le_ind
    have h_sup := garling_monotone_support_eq_iSup
      isGarlingWeight_garlingSepWeight.isGarlingPreWeight le_rfl hr hind_meas hind_mono hind_zero
    simp only [ENNReal.rpow_one, one_div, inv_one] at h_sup
    have h_ind_le : ρ ind ≤ ENNReal.ofReal r := by
      change garlingFunctionNorm garlingSepWeight
        isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl ind ≤ ENNReal.ofReal r
      rw [h_sup]
      refine iSup₂_le fun b hb ↦ ?_
      have h_int_le :
          ∫⁻ t in Ioo (0 : ℝ) b,
              posRealExtend ind (t + r - b) * ENNReal.ofReal (garlingSepWeight t) ≤
            ∫⁻ _ in Ioo (0 : ℝ) r, (1 : ℝ≥0∞) := by
        refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo_right hb.2))
        refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
        have hf1 : posRealExtend ind (t + r - b) ≤ 1 := by
          by_cases hpos : 0 < t + r - b
          · rw [posRealExtend_of_pos ind hpos]
            dsimp only [ind]
            split_ifs <;> simp
          · rw [posRealExtend_of_nonpos ind (not_lt.1 hpos)]
            exact zero_le_one
        have hW1 : ENNReal.ofReal (garlingSepWeight t) ≤ 1 := by
          rw [garlingSepWeight_apply, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (t + 1) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [ht.1]) (by norm_num)
          simpa using h1
        simpa using mul_le_mul' hf1 hW1
      refine h_int_le.trans_eq ?_
      simp [Real.volume_Ioo]
    exact (h_mono.trans h_ind_le).trans_lt ENNReal.ofReal_lt_top

/-- Test function `f_r ∈ G_{W,1}(0, ∞)` representing `(r + 1 - t)^{-1/2} 1_{(0, r)}(t)`. -/
noncomputable def garlingSepTestFun (r : ℝ) :
    GarlingSpace garlingSepWeight isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl :=
  FunctionSpace.ofMeasurable (measurable_garlingSepTestFunVal r)
    ((garlingSepTestFunVal_norm_le_four r).trans_lt (by norm_num))

/-- Decreasing rearrangement `f_r^* ∈ G_{W,1}(0, ∞)` representing
`(t + 1)^{-1/2} 1_{(0, r)}(t)`. -/
noncomputable def garlingSepRearrFun (r : ℝ) :
    GarlingSpace garlingSepWeight isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl :=
  FunctionSpace.ofMeasurable (measurable_garlingSepRearrFunVal r)
    (garlingSepRearrFunVal_norm_lt_top r)

private lemma val_garlingSepTestFun (r : ℝ) :
    (garlingSepTestFun r).val =
      AEEqFun.mk (garlingSepTestFunVal r)
        (measurable_garlingSepTestFunVal r).aestronglyMeasurable := by
  unfold garlingSepTestFun
  exact FunctionSpace.val_ofMeasurable _ _

private lemma val_garlingSepRearrFun (r : ℝ) :
    (garlingSepRearrFun r).val =
      AEEqFun.mk (garlingSepRearrFunVal r)
        (measurable_garlingSepRearrFunVal r).aestronglyMeasurable := by
  unfold garlingSepRearrFun
  exact FunctionSpace.val_ofMeasurable _ _

/-! ### Uniform Upper Bound, Logarithmic Lower Bound, and Equimeasurability -/

/-- Uniform norm bound `‖f_r‖_G ≤ 4` independent of `r > 0`. -/
theorem norm_garlingSepTestFun_le_four (r : ℝ) (_hr : 0 < r) :
    ‖garlingSepTestFun r‖ ≤ 4 := by
  have h_enn :
      ENNReal.ofReal ‖garlingSepTestFun r‖ ≤ ENNReal.ofReal 4 := by
    rw [FunctionSpace.ennreal_ofReal_norm, val_garlingSepTestFun,
      FunctionNorm.evalAEEqFun_eq_of_measurable _ (garlingSepTestFunVal r)
        (measurable_garlingSepTestFunVal r)]
    simpa using garlingSepTestFunVal_norm_le_four r
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h_enn

/-- Logarithmic lower bound `log(r + 1) ≤ ‖f_r^*‖_G` for every `r > 0`. -/
theorem real_log_add_one_le_norm_garlingSepRearrFun (r : ℝ) (hr : 0 < r) :
    Real.log (r + 1) ≤ ‖garlingSepRearrFun r‖ := by
  let ρ := garlingFunctionNorm garlingSepWeight
    isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl
  let U : {S : Set PosRealLeb // MeasurableSet S} := ⟨univ, MeasurableSet.univ⟩
  have h_eval :
      ENNReal.ofReal ‖garlingSepRearrFun r‖ =
        ρ (fun t : PosRealLeb ↦ ‖garlingSepRearrFunVal r t‖ₑ) := by
    rw [FunctionSpace.ennreal_ofReal_norm, val_garlingSepRearrFun,
      FunctionNorm.evalAEEqFun_eq_of_measurable _ (garlingSepRearrFunVal r)
        (measurable_garlingSepRearrFunVal r)]
  have h_norm_ge :
      ∫⁻ t : U.1, ‖garlingSepRearrFunVal r t.1‖ₑ * ENNReal.ofReal (garlingSepWeight t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) ≤
        ENNReal.ofReal ‖garlingSepRearrFun r‖ := by
    rw [h_eval]
    dsimp only [ρ]
    rw [garlingFunctionNorm_apply]
    refine le_trans ?_
      (le_iSup_of_le U (le_iSup_of_le U (le_iSup_of_le (MOIso.refl _) le_rfl)))
    simp [MOIso.refl_apply]
  have h_integrand_meas :
      AEMeasurable
        (fun t : ℝ ↦
          posRealExtend (fun x : PosRealLeb ↦ ‖garlingSepRearrFunVal r x‖ₑ) t *
            posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (garlingSepWeight x.val)) t)
        volume := by
    have hf := aemeasurable_posRealExtend (measurable_garlingSepRearrFunVal r).eNorm
    have hw := aemeasurable_posRealExtend
      (ENNReal.measurable_ofReal.comp
        isGarlingWeight_garlingSepWeight.isGarlingPreWeight.measurable)
    exact hf.mul hw
  have h_img_univ : (LebesgueSub.val '' U.1 : Set ℝ) = Ioi (0 : ℝ) := by
    ext t
    exact ⟨by rintro ⟨x, _, rfl⟩; exact x.mem, fun ht ↦ ⟨⟨t, ht⟩, trivial, rfl⟩⟩
  have h_comap_eq :
      ∫⁻ t : U.1, ‖garlingSepRearrFunVal r t.1‖ₑ * ENNReal.ofReal (garlingSepWeight t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t in Ioi (0 : ℝ),
          posRealExtend (fun x : PosRealLeb ↦ ‖garlingSepRearrFunVal r x‖ₑ) t *
            posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (garlingSepWeight x.val)) t := by
    have h_congr :
        ∫⁻ t : U.1, ‖garlingSepRearrFunVal r t.1‖ₑ * ENNReal.ofReal (garlingSepWeight t.1.val)
            ∂(posRealLebMeasure.comap Subtype.val) =
          ∫⁻ t : U.1,
            (posRealExtend (fun x : PosRealLeb ↦ ‖garlingSepRearrFunVal r x‖ₑ) t.1.val *
              posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (garlingSepWeight x.val))
                t.1.val)
            ∂(posRealLebMeasure.comap Subtype.val) := by
      refine lintegral_congr fun t ↦ ?_
      rw [posRealExtend_val, posRealExtend_val]
    rw [h_congr, lintegral_posReal_subtype_eq_setLIntegral U.2 h_integrand_meas, h_img_univ]
  have h_Ioo_le :
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((t + 1)⁻¹) ≤
        ∫⁻ t in Ioi (0 : ℝ),
          posRealExtend (fun x : PosRealLeb ↦ ‖garlingSepRearrFunVal r x‖ₑ) t *
            posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (garlingSepWeight x.val)) t := by
    refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) r ⊆ Ioi 0))
    refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
    rw [posRealExtend_of_pos _ ht.1, posRealExtend_of_pos _ ht.1, garlingSepRearrFunVal_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h, garlingSepWeight_apply,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [ht.1]) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add (by linarith [ht.1])]
    norm_num
    rw [Real.rpow_neg_one]
  have h_log :
      ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((t + 1)⁻¹) = ENNReal.ofReal (Real.log (r + 1)) := by
    have h_pre : (fun t : ℝ ↦ t + 1) ⁻¹' Ioo 1 (r + 1) = Ioo 0 r := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    have h_shift :
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal ((t + 1)⁻¹) =
          ∫⁻ u in Ioo 1 (r + 1), ENNReal.ofReal u⁻¹ := by
      rw [← h_pre]
      exact (measurePreserving_add_right volume (1 : ℝ)).setLIntegral_comp_preimage
        measurableSet_Ioo (ENNReal.measurable_ofReal.comp measurable_id.inv)
    have h_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo 1 (r + 1)) :=
      (intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ ↦ x)
        (fun x hx ↦ by
          rw [uIcc_of_le (by linarith)] at hx
          exact (zero_lt_one.trans_le hx.1).ne')
        continuousOn_id).1.mono_set Ioo_subset_Ioc_self
    have h_nn : 0 ≤ᵐ[volume.restrict (Ioo (1 : ℝ) (r + 1))] fun u : ℝ ↦ u⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact inv_nonneg.2 (zero_lt_one.trans hu.1).le
    rw [h_shift, ← ofReal_integral_eq_lintegral_ofReal h_int h_nn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      integral_inv_of_pos zero_lt_one (by linarith), div_one]
  have h_enn_log : ENNReal.ofReal (Real.log (r + 1)) ≤ ENNReal.ofReal ‖garlingSepRearrFun r‖ := by
    rw [← h_log]
    exact h_Ioo_le.trans (h_comap_eq.symm.le.trans h_norm_ge)
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h_enn_log

/-- For every `r > 0`, `f_r` and `f_r^*` are norm-equimeasurable on `(0, ∞)`. -/
theorem equimeasurableENorm_garlingSepTestFun_garlingSepRearrFun (r : ℝ) (hr : 0 < r) :
    EquimeasurableENorm (garlingSepTestFun r).val posRealLebMeasure
      (garlingSepRearrFun r).val posRealLebMeasure := by
  have h_ae_test : (garlingSepTestFun r).val =ᵐ[posRealLebMeasure] garlingSepTestFunVal r := by
    rw [val_garlingSepTestFun]
    exact AEEqFun.coeFn_mk _ _
  have h_ae_rearr : (garlingSepRearrFun r).val =ᵐ[posRealLebMeasure] garlingSepRearrFunVal r := by
    rw [val_garlingSepRearrFun]
    exact AEEqFun.coeFn_mk _ _
  refine EquimeasurableENorm.congr_ae h_ae_test.symm h_ae_rearr.symm ?_
  rw [equimeasurableENorm_iff]
  intro c
  rw [posRealLebMeasure_image_eq_volume, posRealLebMeasure_image_eq_volume]
  rcases le_or_gt 1 c with hc1 | hc1
  · have h_emp1 :
        LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepTestFunVal r t‖ₑ} = ∅ := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht _
      rw [garlingSepTestFunVal_apply] at ht
      have h_le1 : ‖if t.val < r then (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) else 0‖ₑ ≤ 1 := by
        split_ifs with htr
        · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (r + 1 - t.val) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
          simpa using h1
        · simp
      exact (hc1.trans_lt (ht.trans_le h_le1)).false
    have h_emp2 :
        LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepRearrFunVal r t‖ₑ} = ∅ := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht _
      have ht0 : 0 < t.val := mem_Ioi.1 t.mem
      rw [garlingSepRearrFunVal_apply] at ht
      have h_le1 : ‖if t.val < r then (t.val + 1) ^ (-(1 / 2 : ℝ)) else 0‖ₑ ≤ 1 := by
        split_ifs with htr
        · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (t.val + 1) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
          simpa using h1
        · simp
      exact (hc1.trans_lt (ht.trans_le h_le1)).false
    rw [h_emp1, h_emp2]
  · have hc_ne_top : c ≠ ⊤ := ne_top_of_lt hc1
    let s : ℝ := c.toReal
    have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
    have hs_lt1 : s < 1 := by
      simpa [s] using (ENNReal.toReal_lt_toReal hc_ne_top ENNReal.one_ne_top).2 hc1
    have hc_eq : c = ENNReal.ofReal s := (ENNReal.ofReal_toReal hc_ne_top).symm
    rcases le_or_gt s ((1 + r) ^ (-(1 / 2 : ℝ))) with hsr | hsr
    · have h_set1 :
          LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepTestFunVal r t‖ₑ} = Ioo 0 r := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩
          rw [mem_ofPred_eq] at ht
          refine ⟨t.mem, ?_⟩
          by_contra hx
          rw [garlingSepTestFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx] at ht
          simp at ht
        · rintro ⟨hx0, hxr⟩
          refine ⟨⟨x, mem_Ioi.2 hx0⟩, ?_, rfl⟩
          rw [mem_ofPred_eq, hc_eq, garlingSepTestFunVal_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hxr h,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)]
          have h_strict : (1 + r) ^ (-(1 / 2 : ℝ)) < (r + 1 - x) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num))
          exact hsr.trans_lt h_strict
      have h_set2 :
          LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepRearrFunVal r t‖ₑ} = Ioo 0 r := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩
          rw [mem_ofPred_eq] at ht
          refine ⟨t.mem, ?_⟩
          by_contra hx
          rw [garlingSepRearrFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx] at ht
          simp at ht
        · rintro ⟨hx0, hxr⟩
          refine ⟨⟨x, mem_Ioi.2 hx0⟩, ?_, rfl⟩
          rw [mem_ofPred_eq, hc_eq, garlingSepRearrFunVal_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hxr h,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)]
          have h_strict : (1 + r) ^ (-(1 / 2 : ℝ)) < (x + 1) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
            exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) _)
              (Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num))
          exact hsr.trans_lt h_strict
      rw [h_set1, h_set2]
    · have hs_pos : 0 < s := (Real.rpow_pos_of_pos (by linarith) _).trans hsr
      let a : ℝ := (s ^ 2)⁻¹
      have ha_gt1 : 1 < a := by
        dsimp only [a]
        rw [one_lt_inv₀ (sq_pos_of_pos hs_pos)]
        nlinarith
      have ha_lt : a < 1 + r := by
        have h_pos_r : 0 < (1 + r) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        rw [Real.rpow_neg (by linarith)] at hsr
        have h_inv_s : s⁻¹ < (1 + r) ^ (1 / 2 : ℝ) := (inv_lt_comm₀ h_pos_r hs_pos).1 hsr
        have h_sq_lt : s⁻¹ ^ 2 < 1 + r := by
          have h_pow2 : s⁻¹ ^ (2 : ℕ) < ((1 + r) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
            sq_lt_sq' (by linarith [inv_pos.2 hs_pos]) h_inv_s
          have h_eq : ((1 + r) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 1 + r := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          rwa [h_eq] at h_pow2
        simpa [a, inv_pow] using h_sq_lt
      have h_equiv : ∀ {u : ℝ}, 0 < u → (s < u ^ (-(1 / 2 : ℝ)) ↔ u < a) := fun {u} hu ↦ by
        rw [Real.rpow_neg hu.le]
        have hu_half : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu _
        have h_eq : (u ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
          norm_num
        constructor
        · intro h
          have h_lt : u ^ (1 / 2 : ℝ) < s⁻¹ := (lt_inv_comm₀ hs_pos hu_half).1 h
          have h_sq : (u ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < s⁻¹ ^ (2 : ℕ) :=
            sq_lt_sq' (by linarith) h_lt
          rw [h_eq] at h_sq
          simpa [a, inv_pow] using h_sq
        · intro h
          have h_sq : (u ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < s⁻¹ ^ (2 : ℕ) := by
            rw [h_eq]
            simpa [a, inv_pow] using h
          have h_lt : u ^ (1 / 2 : ℝ) < s⁻¹ := by
            exact lt_of_pow_lt_pow_left₀ 2 (inv_nonneg.2 hs_pos.le) h_sq
          exact (lt_inv_comm₀ hs_pos hu_half).2 h_lt
      have h_set1 :
          LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepTestFunVal r t‖ₑ} =
            Ioo (r + 1 - a) r := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩
          rw [mem_ofPred_eq] at ht
          by_cases htr : t.val < r
          · rw [hc_eq, garlingSepTestFunVal_apply, ite_eq_left_iff.mpr fun h ↦ absurd htr h,
              Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
              ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)] at ht
            exact ⟨by linarith [(h_equiv (by linarith : 0 < r + 1 - t.val)).1 ht], htr⟩
          · rw [garlingSepTestFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h htr] at ht
            simp at ht
        · rintro ⟨hx_lo, hx_hi⟩
          have hx0 : 0 < x := by linarith
          refine ⟨⟨x, mem_Ioi.2 hx0⟩, ?_, rfl⟩
          rw [mem_ofPred_eq, hc_eq, garlingSepTestFunVal_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hx_hi h,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)]
          exact (h_equiv (by linarith : 0 < r + 1 - x)).2 (by linarith)
      have h_set2 :
          LebesgueSub.val '' {t : PosRealLeb | c < ‖garlingSepRearrFunVal r t‖ₑ} =
            Ioo 0 (a - 1) := by
        ext x; constructor
        · rintro ⟨t, ht, rfl⟩
          have ht0 : 0 < t.val := mem_Ioi.1 t.mem
          rw [mem_ofPred_eq] at ht
          by_cases htr : t.val < r
          · rw [hc_eq, garlingSepRearrFunVal_apply, ite_eq_left_iff.mpr fun h ↦ absurd htr h,
              Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
              ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)] at ht
            exact ⟨t.mem, by linarith [(h_equiv (by linarith : 0 < t.val + 1)).1 ht]⟩
          · rw [garlingSepRearrFunVal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h htr] at ht
            simp at ht
        · rintro ⟨hx_lo, hx_hi⟩
          have hxr : x < r := by linarith
          refine ⟨⟨x, mem_Ioi.2 hx_lo⟩, ?_, rfl⟩
          rw [mem_ofPred_eq, hc_eq, garlingSepRearrFunVal_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd hxr h,
            Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (by linarith) _)]
          exact (h_equiv (by linarith : 0 < x + 1)).2 (by linarith)
      rw [h_set1, h_set2, Real.volume_Ioo, Real.volume_Ioo]
      congr 1
      ring

/-! ### Failure of Essential Rearrangement-Invariance (`Theorem 3.9`) -/

/-- `G_{W,1}(0, ∞)` with `W(t) = (t + 1)^{-1/2}` fails to admit an equivalent
rearrangement-invariant norm. -/
theorem not_isEssentiallyRearrangementInvariantNorm_garlingSep :
    ¬ IsEssentiallyRearrangementInvariantNorm
      (garlingFunctionNorm garlingSepWeight
        isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl) := by
  rw [isEssentiallyRearrangementInvariantNorm_iff]
  rintro ⟨N, hN_equiv, hN_ri⟩
  rw [isEquivBanachNorm_iff] at hN_equiv
  rcases hN_equiv with ⟨_, _, _, c, hc_pos, C, hC_pos, hcC⟩
  rw [isRearrangementInvariantNorm_iff] at hN_ri
  let r : ℝ := Real.exp (5 * C / c)
  have hr : 0 < r := Real.exp_pos _
  have h_log : 5 * C / c < Real.log (r + 1) := by
    have h_lt : Real.log r < Real.log (r + 1) := Real.log_lt_log hr (by linarith)
    simpa [r, Real.log_exp] using h_lt
  have h_chain : c * Real.log (r + 1) ≤ C * 4 := by
    have h1 := mul_le_mul_of_nonneg_left (real_log_add_one_le_norm_garlingSepRearrFun r hr)
      hc_pos.le
    have h2 := (hcC (garlingSepRearrFun r)).1
    have h_eq := hN_ri (garlingSepRearrFun r) (garlingSepTestFun r)
      (equimeasurableENorm_garlingSepTestFun_garlingSepRearrFun r hr).symm
    have h3 := (hcC (garlingSepTestFun r)).2
    have h4 := mul_le_mul_of_nonneg_left (norm_garlingSepTestFun_le_four r hr) hC_pos.le
    exact h1.trans (h2.trans (h_eq ▸ h3.trans h4))
  have h_strict : 5 * C < c * Real.log (r + 1) := by
    have := mul_lt_mul_of_pos_left h_log hc_pos
    rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
  linarith

/-- In particular, the canonical Garling function norm for `W(t) = (t + 1)^{-1/2}` and `p = 1`
is not rearrangement-invariant. -/
theorem not_isRearrangementInvariant_garlingSep :
    ¬ (garlingFunctionNorm garlingSepWeight
        isGarlingWeight_garlingSepWeight.isGarlingPreWeight 1 le_rfl).IsRearrangementInvariant :=
  by
  intro hρ
  apply not_isEssentiallyRearrangementInvariantNorm_garlingSep
  rw [isEssentiallyRearrangementInvariantNorm_iff]
  refine ⟨fun f ↦ ‖f‖, isEquivBanachNorm_norm _, ?_⟩
  rw [isRearrangementInvariantNorm_iff]
  intro f g heq
  exact hρ.norm_eq_of_equimeasurableENorm heq

end Papers.arxiv_1903_04009
