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

public import Papers.arxiv_1903_04009.GarlingSpaces

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Monotone-Support Attainment and Unboundedness Counterexample for Garling Spaces

Formalization of `Lemma 3.5` from Section 3 of Ben Wallis, *"Subrearrangement-invariant function
spaces"* (`arXiv:1903.04009v2`), together with the finite-norm unboundedness counterexample
(Formalization Note 3), proved under standard Lean axioms:

- `garling_monotone_support_attained`: under an upper bound on `(0, r)`, the supremum in
  `garling_monotone_support_eq_iSup` is attained at some `s ∈ [0, r]` by continuity on the
  compact interval `[0, r]`.
- `erratum3Weight`, `isGarlingWeight_erratum3Weight`, `erratum3Fun`, `erratum3FunReal`,
  `erratum3GarlingFun`, and `erratum3_garling_attainment_counterexample`: for
  `W(t) = (√t + t)⁻¹` and `f(t) = (1 - t)^{-1/2} 1_{(0,1)}(t)`, we have `W ∈ 𝕎` and
  `f ∈ G_{W,1}(0, ∞)` (with `‖f‖_G ≤ 4`), yet no `s ∈ [0, 1]` attains `‖f‖_G`.
-/

public section

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Monotone-Support Attainment (`Lemma 3.5`) -/

/-- Attainment of the monotone-support norm formula when `f` is bounded on `(0, r)`: the shifted
integral functional is continuous on the compact interval `[0, r]` via dominated convergence and
countable-discontinuity clamping, hence attains its maximum at some `s ∈ [0, r]`. -/
theorem garling_monotone_support_attained {W : ℝ → ℝ} (hW : IsGarlingWeight W)
    {p : ℝ} (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) {f : PosRealLeb → ℝ≥0∞} (hf : Measurable f)
    (hf_mono : MonotoneOn f {t : PosRealLeb | t.val < r})
    (hf_zero : ∀ t : PosRealLeb, r ≤ t.val → f t = 0)
    (hf_bdd : ∃ M : ℝ, ∀ t : PosRealLeb, t.val < r → f t ≤ ENNReal.ofReal M) :
    ∃ s ∈ Set.Icc (0 : ℝ) r,
      garlingFunctionNorm W hW.isGarlingPreWeight p hp f =
        (∫⁻ t in Set.Ioo (0 : ℝ) s,
          (posRealExtend f (t + r - s)) ^ p * ENNReal.ofReal (W t)) ^ (1 / p) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨M₀, hM₀⟩ := hf_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hf_le_M : ∀ x : ℝ, posRealExtend f x ≤ ENNReal.ofReal M := by
    intro x
    by_cases hx : 0 < x
    · rw [posRealExtend_of_pos f hx]
      by_cases hxr : x < r
      · exact (hM₀ ⟨x, hx⟩ hxr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · rw [hf_zero ⟨x, hx⟩ (not_lt.1 hxr)]
        exact zero_le
    · rw [posRealExtend_of_nonpos f (not_lt.1 hx)]
      exact zero_le
  let fReal : ℝ → ℝ := fun x ↦ (posRealExtend f x).toReal
  have hfReal_nonneg : ∀ x, 0 ≤ fReal x := fun _ ↦ ENNReal.toReal_nonneg
  have hfReal_le : ∀ x, fReal x ≤ M := fun x ↦
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf_le_M x)).trans_eq
      (ENNReal.toReal_ofReal hM_nonneg)
  have h_ofReal_fReal : ∀ x, ENNReal.ofReal (fReal x) = posRealExtend f x := fun x ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf_le_M x))
  have hfReal_mono_Ioo : MonotoneOn fReal (Ioo 0 r) := by
    intro x hx y hy hxy
    have hx_ne : posRealExtend f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf_le_M x)
    have hy_ne : posRealExtend f y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf_le_M y)
    refine ENNReal.toReal_mono hy_ne ?_
    rw [posRealExtend_of_pos f hx.1, posRealExtend_of_pos f hy.1]
    exact hf_mono hx.2 hy.2 (LebesgueSub.coe_le_coe.1 hxy)
  let F_clamp : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else if r ≤ x then M else fReal x
  have hF_mono : Monotone F_clamp := by
    intro x y hxy
    dsimp only [F_clamp]
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx0 h]
      split_ifs
      · exact le_rfl
      · exact hM_nonneg
      · exact hfReal_nonneg y
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx0)]
      have hy0 : ¬ y ≤ 0 := not_le.2 (hx0.trans_le hxy)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
      rcases le_or_gt r x with hrx | hxr
      · have hry : r ≤ y := hrx.trans hxy
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hrx h, ite_eq_left_iff.mpr fun h ↦ absurd hry h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hxr)]
        split_ifs with hry
        · exact hfReal_le x
        · exact hfReal_mono_Ioo ⟨hx0, hxr⟩ ⟨hx0.trans_le hxy, not_le.1 hry⟩ hxy
  have hF_eq : ∀ {x : ℝ}, x ∈ Ioo 0 r → F_clamp x = fReal x := fun hx ↦ by
    dsimp only [F_clamp]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx.1),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hx.2)]
  let D : Set ℝ := {x : ℝ | ¬ ContinuousAt F_clamp x}
  have hD_count : D.Countable := hF_mono.countable_not_continuousAt
  let wExt : ℝ → ℝ≥0∞ := posRealExtend (fun t : PosRealLeb ↦ ENNReal.ofReal (W t.val))
  let wReal : ℝ → ℝ := fun t ↦ (wExt t).toReal
  have hwExt_ae : AEMeasurable wExt volume :=
    aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.isGarlingPreWeight.measurable)
  have hwReal_ae : AEStronglyMeasurable wReal volume :=
    hwExt_ae.ennreal_toReal.aestronglyMeasurable
  have hwReal_eq : ∀ {t : ℝ}, 0 < t → wReal t = W t := fun {t} ht ↦ by
    dsimp only [wReal, wExt]
    rw [posRealExtend_of_pos _ ht, ENNReal.toReal_ofReal (hW.isGarlingPreWeight.pos ht).le]
  have hwReal_nonneg : ∀ t, 0 ≤ wReal t := fun _ ↦ ENNReal.toReal_nonneg
  let bound : ℝ → ℝ := fun t ↦ M ^ p * wReal t
  have h_bound_meas : AEStronglyMeasurable bound (volume.restrict (Ioo 0 r)) :=
    (hwReal_ae.const_mul (M ^ p)).restrict
  have h_bound_lt : ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (bound t) < ⊤ := by
    have h_congr :
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (bound t) =
          ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (M ^ p) * ENNReal.ofReal (W t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [bound]
      rw [hwReal_eq ht.1, ENNReal.ofReal_mul (Real.rpow_nonneg hM_nonneg p)]
    rw [h_congr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hW.lintegral_Ioo_lt_top r)
  have h_bound_int : IntegrableOn bound (Ioo 0 r) :=
    (lintegral_ofReal_ne_top_iff_integrable h_bound_meas
      (.of_forall fun t ↦ mul_nonneg (Real.rpow_nonneg hM_nonneg p) (hwReal_nonneg t))).1
      h_bound_lt.ne
  have hf_ae : AEMeasurable (posRealExtend f) volume := aemeasurable_posRealExtend hf
  let g : ℝ → ℝ → ℝ := fun b t ↦ if t < b then fReal (t + r - b) ^ p * wReal t else 0
  have hg_meas : ∀ b : ℝ, AEStronglyMeasurable (g b) (volume.restrict (Ioo 0 r)) := fun b ↦ by
    have h_tr : AEMeasurable (fun t : ℝ ↦ posRealExtend f (t + r - b)) volume := by
      have h_tr0 : AEMeasurable (fun t : ℝ ↦ posRealExtend f (t + (r - b))) volume :=
        hf_ae.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (r - b)).quasiMeasurePreserving
      exact h_tr0.congr (ae_of_all _ fun t ↦ by dsimp only; rw [add_sub_assoc])
    have h_fReal_b : AEMeasurable (fun t : ℝ ↦ fReal (t + r - b) ^ p) volume :=
      (measurable_id.pow_const p).comp_aemeasurable h_tr.ennreal_toReal
    have h_prod : AEStronglyMeasurable (fun t : ℝ ↦ fReal (t + r - b) ^ p * wReal t) volume :=
      (h_fReal_b.mul hwReal_ae.aemeasurable).aestronglyMeasurable
    have h_ind : g b = (Iio b).indicator (fun t ↦ fReal (t + r - b) ^ p * wReal t) :=
      funext fun t ↦ by
        dsimp only [g]
        by_cases h : t < b
        · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', indicator_of_mem (mem_Iio.2 h)]
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, indicator_of_notMem (mem_Iio.not.2 h)]
    rw [h_ind]
    exact (h_prod.indicator measurableSet_Iio).restrict
  have hg_bound : ∀ b : ℝ, ∀ᵐ t ∂(volume.restrict (Ioo 0 r)), ‖g b t‖ ≤ bound t := fun b ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    dsimp only [g, bound]
    split_ifs
    · have h_nonneg : 0 ≤ fReal (t + r - b) ^ p * wReal t :=
        mul_nonneg (Real.rpow_nonneg (hfReal_nonneg _) p) (hwReal_nonneg t)
      rw [Real.norm_of_nonneg h_nonneg]
      have h_rpow : fReal (t + r - b) ^ p ≤ M ^ p :=
        Real.rpow_le_rpow (hfReal_nonneg _) (hfReal_le _) hp_pos.le
      exact mul_le_mul_of_nonneg_right h_rpow (hwReal_nonneg t)
    · rw [norm_zero]
      exact mul_nonneg (Real.rpow_nonneg hM_nonneg p) (hwReal_nonneg t)
  have hg_int : ∀ b : ℝ, IntegrableOn (g b) (Ioo 0 r) := fun b ↦
    h_bound_int.mono' (hg_meas b) (hg_bound b)
  let φ_enn : ℝ → ℝ≥0∞ := fun b ↦
    ∫⁻ t in Ioo (0 : ℝ) b, (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t)
  let φ_real : ℝ → ℝ := fun b ↦ (φ_enn b).toReal
  have h_φ_eq_int : ∀ b ∈ Icc (0 : ℝ) r,
      φ_enn b = ENNReal.ofReal (∫ t in Ioo (0 : ℝ) r, g b t) := fun b hb ↦ by
    have h_nonneg_ae : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) r)] g b :=
      ae_of_all _ fun t ↦ by
        dsimp only [g]
        split_ifs
        · exact mul_nonneg (Real.rpow_nonneg (hfReal_nonneg _) p) (hwReal_nonneg t)
        · exact le_rfl
    have h_ind_eq :
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (g b t) =
          ∫⁻ t in Ioo (0 : ℝ) r,
            (Ioo (0 : ℝ) b).indicator
              (fun t ↦ (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t)) t := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [g]
      by_cases htb : t < b
      · have h_mem : t ∈ Ioo (0 : ℝ) b := ⟨ht.1, htb⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h, indicator_of_mem h_mem,
          ENNReal.ofReal_mul (Real.rpow_nonneg (hfReal_nonneg _) p),
          ← ENNReal.ofReal_rpow_of_nonneg (hfReal_nonneg _) hp_pos.le,
          h_ofReal_fReal, hwReal_eq ht.1]
      · have h_not_mem : t ∉ Ioo (0 : ℝ) b := fun h ↦ htb h.2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h htb, ENNReal.ofReal_zero,
          indicator_of_notMem h_not_mem]
    have h_set_eq :
        ∫⁻ t in Ioo (0 : ℝ) r,
          (Ioo (0 : ℝ) b).indicator
            (fun t ↦ (posRealExtend f (t + r - b)) ^ p * ENNReal.ofReal (W t)) t = φ_enn b := by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, max_self, min_eq_left hb.2]
    rw [ofReal_integral_eq_lintegral_ofReal (hg_int b) h_nonneg_ae, h_ind_eq, h_set_eq]
  have h_φ_lt : ∀ b ∈ Icc (0 : ℝ) r, φ_enn b < ⊤ := fun b hb ↦ by
    rw [h_φ_eq_int b hb]
    exact ENNReal.ofReal_lt_top
  have h_φ_real_eq : ∀ b ∈ Icc (0 : ℝ) r, φ_real b = ∫ t in Ioo (0 : ℝ) r, g b t := fun b hb ↦ by
    dsimp only [φ_real]
    rw [h_φ_eq_int b hb, ENNReal.toReal_ofReal]
    refine integral_nonneg fun t ↦ ?_
    dsimp only [g]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hfReal_nonneg _) p) (hwReal_nonneg t)
    · exact le_rfl
  have h_cont : ContinuousOn φ_real (Icc (0 : ℝ) r) := by
    intro b₀ hb₀
    let bad : Set ℝ := {b₀} ∪ ((fun x ↦ x - (r - b₀)) '' D)
    have hbad_zero : volume bad = 0 :=
      ((countable_singleton b₀).union (hD_count.image _)).measure_zero volume
    have h_ae_lim : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) r)),
        Tendsto (fun b ↦ g b t) (𝓝[Icc (0 : ℝ) r] b₀) (𝓝 (g b₀ t)) := by
      have h_not_bad : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) r)), t ∉ bad :=
        ae_restrict_of_ae (compl_mem_ae_iff.2 hbad_zero)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_not_bad] with t ht ht_bad
      have ht_ne : t ≠ b₀ := fun h ↦ ht_bad (Or.inl h)
      rcases lt_or_gt_of_ne ht_ne with htb | hbt
      · have h_x0_mem : t + r - b₀ ∈ Ioo 0 r := ⟨by linarith [ht.1, hb₀.2], by linarith⟩
        have h_x0_cont : ContinuousAt F_clamp (t + r - b₀) := by
          by_contra hc
          exact ht_bad (Or.inr ⟨t + r - b₀, hc, by ring⟩)
        have h_ev_lt : ∀ᶠ b in 𝓝[Icc (0 : ℝ) r] b₀, t < b :=
          nhdsWithin_le_nhds (Ioi_mem_nhds htb)
        have h_ev_Ioo : ∀ᶠ b in 𝓝[Icc (0 : ℝ) r] b₀, t + r - b ∈ Ioo 0 r :=
          nhdsWithin_le_nhds ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
            (isOpen_Ioo.mem_nhds h_x0_mem))
        have h_tend_F :
            Tendsto (fun b ↦ F_clamp (t + r - b)) (𝓝[Icc (0 : ℝ) r] b₀)
              (𝓝 (fReal (t + r - b₀))) := by
          rw [← hF_eq h_x0_mem]
          exact (h_x0_cont.comp (continuous_const.sub continuous_id).continuousAt).mono_left
            nhdsWithin_le_nhds
        have h_tend_rpow :
            Tendsto (fun b ↦ F_clamp (t + r - b) ^ p * wReal t) (𝓝[Icc (0 : ℝ) r] b₀)
              (𝓝 (fReal (t + r - b₀) ^ p * wReal t)) :=
          ((Real.continuousAt_rpow_const _ p (Or.inr hp_pos.le)).tendsto.comp h_tend_F).mul_const
            (wReal t)
        have hg_b0 : g b₀ t = fReal (t + r - b₀) ^ p * wReal t := by
          dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h]
        rw [hg_b0]
        refine h_tend_rpow.congr' ?_
        filter_upwards [h_ev_lt, h_ev_Ioo] with b hb1 hb2
        dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hb1 h, hF_eq hb2]
      · have h_ev_gt : ∀ᶠ b in 𝓝[Icc (0 : ℝ) r] b₀, b < t :=
          nhdsWithin_le_nhds (Iio_mem_nhds hbt)
        have hg_b0 : g b₀ t = 0 := by
          dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hbt.le)]
        rw [hg_b0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h_ev_gt] with b hb
        dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hb.le)]
    have h_tend :=
      MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
        (Eventually.of_forall hg_meas) (Eventually.of_forall hg_bound) h_bound_int h_ae_lim
    change Tendsto φ_real (𝓝[Icc (0 : ℝ) r] b₀) (𝓝 (φ_real b₀))
    rw [h_φ_real_eq b₀ hb₀]
    exact h_tend.congr'
      (by filter_upwards [self_mem_nhdsWithin] with b hb; exact (h_φ_real_eq b hb).symm)
  obtain ⟨s, hs_mem, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hr.le⟩ h_cont
  refine ⟨s, hs_mem, ?_⟩
  rw [garling_monotone_support_eq_iSup hW.isGarlingPreWeight hp hr hf hf_mono hf_zero]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun b hb ↦ ENNReal.rpow_le_rpow ?_ (by positivity)
    have h_le_real : φ_real b ≤ φ_real s := hs_max hb
    have h_le_enn : ENNReal.ofReal (φ_real b) ≤ ENNReal.ofReal (φ_real s) :=
      ENNReal.ofReal_le_ofReal h_le_real
    rwa [ENNReal.ofReal_toReal (h_φ_lt b hb).ne, ENNReal.ofReal_toReal (h_φ_lt s hs_mem).ne]
      at h_le_enn
  · exact le_iSup₂ (f := fun c (_ : c ∈ Icc (0 : ℝ) r) ↦
      (∫⁻ t in Ioo (0 : ℝ) c,
        (posRealExtend f (t + r - c)) ^ p * ENNReal.ofReal (W t)) ^ (1 / p)) s hs_mem

/-! ### Formalization Note 3: Unbounded Functions May Fail Attainment -/

/-- The Garling weight `W(t) = (√t + t)⁻¹` used in the unboundedness counterexample. -/
noncomputable def erratum3Weight (t : ℝ) : ℝ :=
  (Real.sqrt t + t)⁻¹

/-- Definitional unfolding of `erratum3Weight`. -/
theorem erratum3Weight_def :
    erratum3Weight = fun t ↦ (Real.sqrt t + t)⁻¹ := by
  unfold erratum3Weight; rfl

/-- Pointwise evaluation of `erratum3Weight`. -/
@[simp] theorem erratum3Weight_apply (t : ℝ) :
    erratum3Weight t = (Real.sqrt t + t)⁻¹ := by
  unfold erratum3Weight; rfl

/-- `erratum3Weight` is a valid Garling weight (`IsGarlingWeight`). -/
theorem isGarlingWeight_erratum3Weight : IsGarlingWeight erratum3Weight := by
  refine (isGarlingWeight_iff erratum3Weight).2
    ⟨(isGarlingPreWeight_iff erratum3Weight).2 ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hm : Measurable erratum3Weight := by
      rw [erratum3Weight_def]
      exact (Real.continuous_sqrt.add continuous_id).measurable.inv
    exact hm.comp measurable_posRealLeb_val
  · intro t ht
    rw [erratum3Weight_apply, inv_pos]
    exact add_pos (Real.sqrt_pos.2 ht) ht
  · intro x hx y hy hxy
    simp only [erratum3Weight_apply]
    have hx_pos : 0 < Real.sqrt x + x := add_pos (Real.sqrt_pos.2 hx) hx
    exact inv_anti₀ hx_pos (add_le_add (Real.sqrt_le_sqrt hxy) hxy)
  · have h_tend : Tendsto (fun t : ℝ ↦ Real.sqrt t + t) atTop atTop :=
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_left (Real.sqrt_nonneg t)) tendsto_id
    rw [erratum3Weight_def]
    exact tendsto_inv_atTop_zero.comp h_tend
  · have h_inf_tail : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) = ⊤ := by
      by_contra hne
      have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ ↦ t ^ (-1 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (zero_lt_one.trans ht).le (-1)
      have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi 1) :=
        (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne
      exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) le_rfl hint
    have h_half_inf :
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((2 : ℝ)⁻¹ * t ^ (-1 : ℝ)) = ⊤ := by
      have h_eq :
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal ((2 : ℝ)⁻¹ * t ^ (-1 : ℝ)) =
            ENNReal.ofReal (2 : ℝ)⁻¹ * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-1 : ℝ)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [h_eq, h_inf_tail, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    refine top_le_iff.1 (h_half_inf.symm.le.trans ?_)
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi zero_le_one))
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t ht ↦ ?_)
    have ht1 : 1 < t := ht
    have hsqrt : Real.sqrt t ≤ t := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hle : Real.sqrt t + t ≤ t * 2 := by linarith
    have hpos : 0 < Real.sqrt t + t :=
      add_pos (Real.sqrt_pos.2 (zero_lt_one.trans ht1)) (by linarith)
    rw [erratum3Weight_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg_one, mul_comm (2 : ℝ)⁻¹ t⁻¹, ← mul_inv]
    exact inv_anti₀ hpos hle
  · have h_rpow :
        ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal 2 := by
      rw [TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) zero_le_one]
      norm_num
    have h_le :
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (erratum3Weight t) ≤
          ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦ ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have h_sq_pos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
      rw [erratum3Weight_apply, Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
      exact inv_anti₀ h_sq_pos (le_add_of_nonneg_right ht.1.le)
    exact h_le.trans_lt (h_rpow.symm ▸ ENNReal.ofReal_lt_top)

/-- Extended-real unbounded monotone-support test function `(1 - t)^{-1/2} 1_{(0, 1)}(t)`. -/
noncomputable def erratum3Fun (t : PosRealLeb) : ℝ≥0∞ :=
  if t.val < 1 then ENNReal.ofReal ((1 - t.val) ^ (-(1 / 2 : ℝ))) else 0

/-- Definitional unfolding of `erratum3Fun`. -/
theorem erratum3Fun_def :
    erratum3Fun = fun t : PosRealLeb ↦
      if t.val < 1 then ENNReal.ofReal ((1 - t.val) ^ (-(1 / 2 : ℝ))) else 0 := by
  unfold erratum3Fun; rfl

/-- Pointwise evaluation of `erratum3Fun`. -/
@[simp] theorem erratum3Fun_apply (t : PosRealLeb) :
    erratum3Fun t = if t.val < 1 then ENNReal.ofReal ((1 - t.val) ^ (-(1 / 2 : ℝ))) else 0 := by
  unfold erratum3Fun; rfl

/-- Real-valued representative `(1 - t)^{-1/2} 1_{(0, 1)}(t)` in `G_{W,1}(0, ∞)`. -/
noncomputable def erratum3FunReal (t : PosRealLeb) : ℝ :=
  if t.val < 1 then (1 - t.val) ^ (-(1 / 2 : ℝ)) else 0

/-- Definitional unfolding of `erratum3FunReal`. -/
theorem erratum3FunReal_def :
    erratum3FunReal = fun t : PosRealLeb ↦
      if t.val < 1 then (1 - t.val) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold erratum3FunReal; rfl

/-- Pointwise evaluation of `erratum3FunReal`. -/
@[simp] theorem erratum3FunReal_apply (t : PosRealLeb) :
    erratum3FunReal t = if t.val < 1 then (1 - t.val) ^ (-(1 / 2 : ℝ)) else 0 := by
  unfold erratum3FunReal; rfl

private lemma measurable_erratum3FunReal : Measurable erratum3FunReal := by
  rw [erratum3FunReal_def]
  have hm_sub : Measurable fun t : PosRealLeb ↦ (1 - t.val) ^ (-(1 / 2 : ℝ)) :=
    ((measurable_const.sub measurable_posRealLeb_val).pow_const (-(1 / 2 : ℝ)))
  have hS : MeasurableSet {t : PosRealLeb | t.val < 1} :=
    measurableSet_lt measurable_posRealLeb_val measurable_const
  exact Measurable.ite hS hm_sub measurable_const

private lemma measurable_erratum3Fun : Measurable erratum3Fun := by
  rw [erratum3Fun_def]
  have hm_sub : Measurable fun t : PosRealLeb ↦ ENNReal.ofReal ((1 - t.val) ^ (-(1 / 2 : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.sub measurable_posRealLeb_val).pow_const (-(1 / 2 : ℝ)))
  have hS : MeasurableSet {t : PosRealLeb | t.val < 1} :=
    measurableSet_lt measurable_posRealLeb_val measurable_const
  exact Measurable.ite hS hm_sub measurable_const

private lemma enorm_erratum3FunReal (t : PosRealLeb) : ‖erratum3FunReal t‖ₑ = erratum3Fun t := by
  rw [erratum3FunReal_apply, erratum3Fun_apply]
  split_ifs with h
  · rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  · simp

private lemma monotoneOn_erratum3Fun : MonotoneOn erratum3Fun {t : PosRealLeb | t.val < 1} := by
  intro x hx y hy hxy
  have hx' : x.val < 1 := hx
  have hy' : y.val < 1 := hy
  simp only [erratum3Fun_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx' h,
    ite_eq_left_iff.mpr fun h ↦ absurd hy' h]
  refine ENNReal.ofReal_le_ofReal ?_
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [LebesgueSub.coe_le_coe.2 hxy])
    (by norm_num)

private lemma erratum3Fun_zero_of_le (t : PosRealLeb) (ht : 1 ≤ t.val) : erratum3Fun t = 0 := by
  rw [erratum3Fun_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht)]

private noncomputable def erratum3Phi (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo (0 : ℝ) b, posRealExtend erratum3Fun (t + 1 - b) * ENNReal.ofReal (erratum3Weight t)

private lemma erratum3Phi_eq_of_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    erratum3Phi b =
      ∫⁻ u in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦
    posRealExtend erratum3Fun (t + 1 - b) * ENNReal.ofReal (erratum3Weight t)
  have hsub := TauCeti.setLIntegral_comp_mul_left_mul_rpow g hb0 measurableSet_Ioo
    (S := Ioo (0 : ℝ) b) (T := Ioo (0 : ℝ) 1)
    (fun u ↦ by
      simp only [mem_Ioo]
      constructor
      · rintro ⟨hu0, hu1⟩
        exact ⟨mul_pos hb0 hu0, by nlinarith⟩
      · rintro ⟨hbu0, hbub⟩
        exact ⟨(mul_pos_iff_of_pos_left hb0).1 hbu0,
          ((lt_div_iff₀' hb0).2 hbub).trans_eq (div_self hb0.ne')⟩)
    (fun _ hu ↦ hu.1.le) 0
  have h_one : ∀ t : ℝ, ENNReal.ofReal (t ^ (0 : ℝ)) = 1 := fun t ↦ by
    rw [Real.rpow_zero, ENNReal.ofReal_one]
  simp_rw [h_one, mul_one, zero_add, Real.rpow_neg_one] at hsub
  have h_inv : ENNReal.ofReal b * ENNReal.ofReal b⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hb0.le, mul_inv_cancel₀ hb0.ne', ENNReal.ofReal_one]
  have h_phi : erratum3Phi b = ENNReal.ofReal b * ∫⁻ u in Ioo (0 : ℝ) 1, g (b * u) := by
    change ∫⁻ t in Ioo (0 : ℝ) b, g t = ENNReal.ofReal b * ∫⁻ u in Ioo (0 : ℝ) 1, g (b * u)
    rw [hsub, ← mul_assoc, h_inv, one_mul]
  rw [h_phi, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hbu_pos : 0 < b * u + 1 - b := by nlinarith
  have hbu_lt1 : b * u + 1 - b < 1 := by nlinarith
  have hf_val : posRealExtend erratum3Fun (b * u + 1 - b) =
      ENNReal.ofReal (b ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ))) := by
    rw [posRealExtend_of_pos erratum3Fun hbu_pos, erratum3Fun_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hbu_lt1 h]
    have h_eq : 1 - (b * u + 1 - b) = b * (1 - u) := by ring
    rw [h_eq, Real.mul_rpow hb0.le (by linarith)]
  have hW_val : ENNReal.ofReal (erratum3Weight (b * u)) =
      ENNReal.ofReal (b ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹) := by
    rw [erratum3Weight_apply]
    congr 1
    have h_sq_b : b ^ (-(1 / 2 : ℝ)) = (Real.sqrt b)⁻¹ := by
      rw [Real.rpow_neg hb0.le, Real.sqrt_eq_rpow]
    have h_eq : Real.sqrt (b * u) + b * u = Real.sqrt b * (Real.sqrt u + Real.sqrt b * u) := by
      rw [Real.sqrt_mul hb0.le, mul_add, ← mul_assoc, Real.mul_self_sqrt hb0.le]
    rw [h_eq, mul_inv, h_sq_b]
  dsimp only [g]
  rw [hf_val, hW_val, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb0.le]
  congr 1
  have hb_cancel : b * (b ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [← Real.rpow_add hb0]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hb0.ne']
  calc b * (b ^ (-(1 / 2 : ℝ)) * (1 - u) ^ (-(1 / 2 : ℝ)) *
      (b ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹))
    _ = (b * (b ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)))) *
          ((1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹) := by ring
    _ = (1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹ := by rw [hb_cancel, one_mul]

private noncomputable def erratum3Upper (u : ℝ) : ℝ :=
  (1 - u) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ))

private lemma lintegral_erratum3Upper_le_four :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) ≤ 4 := by
  have h_sub : Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) (1 / 2) ∪ Ico (1 / 2 : ℝ) 1 := fun u ⟨hu0, hu1⟩ ↦ by
    rcases lt_or_ge u (1 / 2) with h | h <;> [exact Or.inl ⟨hu0, h⟩; exact Or.inr ⟨h, hu1⟩]
  have h_half_nonneg : 0 ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (by norm_num) _
  have h_calc : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
      ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) = 2 := by
    have h_pow : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
      norm_num
    rw [← mul_div_assoc, h_pow]
    norm_num
  have h1 : ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (erratum3Upper u) ≤ 2 := by
    have h_le :
        ∫⁻ u in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (erratum3Upper u) ≤
          ∫⁻ u in Ioo (0 : ℝ) (1 / 2),
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) *
              ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by
      refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hu.1.le _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hu.2]) (by norm_num)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)] at h_le
    refine h_le.trans_eq ?_
    rw [← ENNReal.ofReal_mul h_half_nonneg, h_calc]
    norm_num
  have h2 : ∫⁻ u in Ico (1 / 2 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) ≤ 2 := by
    have h_le :
        ∫⁻ u in Ico (1 / 2 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) *
            ∫⁻ u in Ico (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-(1 / 2 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ico (.of_forall fun u hu ↦ ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), mul_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith [hu.2]) _)
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hu.1 (by norm_num)
    have h_mp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
      have h_comp := (measurePreserving_add_left volume (1 : ℝ)).comp
        (Measure.measurePreserving_neg volume)
      simpa only [Function.comp_def, ← sub_eq_add_neg] using h_comp
    have h_pre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioc (0 : ℝ) (1 / 2) = Ico (1 / 2 : ℝ) 1 := by
      ext u; simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> intro ⟨ha, hb⟩ <;> constructor <;> linarith
    have h_shift :
        ∫⁻ u in Ico (1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - u) ^ (-(1 / 2 : ℝ))) =
          ∫⁻ v in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (v ^ (-(1 / 2 : ℝ))) := by
      rw [← h_pre]
      exact h_mp.setLIntegral_comp_preimage measurableSet_Ioc
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    rw [h_shift, ← setLIntegral_congr Ioo_ae_eq_Ioc,
      TauCeti.lintegral_ofReal_rpow_Ioo (s := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)] at h_le
    refine h_le.trans_eq ?_
    rw [← ENNReal.ofReal_mul h_half_nonneg, h_calc]
    norm_num
  refine (lintegral_mono_set h_sub).trans ((lintegral_union_le _ _ _).trans ?_)
  calc (∫⁻ u in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (erratum3Upper u)) +
        ∫⁻ u in Ico (1 / 2 : ℝ) 1, ENNReal.ofReal (erratum3Upper u)
    _ ≤ 2 + 2 := add_le_add h1 h2
    _ = 4 := by norm_num

private lemma lintegral_erratum3Upper_pos :
    0 < ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) := by
  have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (erratum3Upper u) := fun u hu ↦ by
    have h1u : 1 ≤ (1 - u) ^ (-(1 / 2 : ℝ)) := by
      have : (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 - u) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.2]) (by linarith [hu.1]) (by norm_num)
      simpa using this
    have hu_rpow : 1 ≤ u ^ (-(1 / 2 : ℝ)) := by
      have : (1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hu.1 hu.2.le (by norm_num)
      simpa using this
    rw [← ENNReal.ofReal_one]
    dsimp only [erratum3Upper]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h_le : (1 : ℝ≥0∞) ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) := by
    calc (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) := by simp [Real.volume_Ioo]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) :=
          setLIntegral_mono_ae' measurableSet_Ioo (.of_forall h1)
  exact zero_lt_one.trans_le h_le

private lemma erratum3Phi_lt_upper {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    erratum3Phi b < ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) := by
  rcases eq_or_lt_of_le hb.1 with rfl | hb0
  · have h0 : erratum3Phi 0 = 0 := by simp [erratum3Phi]
    rw [h0]; exact lintegral_erratum3Upper_pos
  · rw [erratum3Phi_eq_of_pos hb0 hb.2]
    let f_b : ℝ → ℝ≥0∞ := fun u ↦
      ENNReal.ofReal ((1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt b * u)⁻¹)
    let G : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (erratum3Upper u)
    have h_lt : ∀ u ∈ Ioo (0 : ℝ) 1, f_b u < G u := fun u hu ↦ by
      have hsq_u : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
      have h_add : Real.sqrt u < Real.sqrt u + Real.sqrt b * u :=
        lt_add_of_pos_right _ (mul_pos (Real.sqrt_pos.2 hb0) hu.1)
      have h_inv : (Real.sqrt u + Real.sqrt b * u)⁻¹ < u ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
        exact inv_strictAnti₀ hsq_u h_add
      have h_pos_f : 0 < (1 - u) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith [hu.2]) _
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos h_pos_f (Real.rpow_pos_of_pos hu.1 _))).2
        (mul_lt_mul_of_pos_left h_inv h_pos_f)
    have h_le : ∫⁻ u in Ioo (0 : ℝ) 1, f_b u ≤ ∫⁻ u in Ioo (0 : ℝ) 1, G u :=
      setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu ↦ (h_lt u hu).le)
    refine lt_of_le_of_ne h_le fun h_eq ↦ ?_
    have hf_meas : Measurable f_b := by
      dsimp only [f_b]
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_id).pow_const _).mul
          ((Real.continuous_sqrt.measurable.add
            (measurable_const.mul measurable_id)).inv))
    have hG_meas : Measurable G := by
      dsimp only [G, erratum3Upper]
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_id).pow_const _).mul (measurable_id.pow_const _))
    have h_sum :
        (∫⁻ u in Ioo (0 : ℝ) 1, f_b u) + ∫⁻ u in Ioo (0 : ℝ) 1, (G u - f_b u) =
          ∫⁻ u in Ioo (0 : ℝ) 1, G u := by
      rw [← lintegral_add_left hf_meas]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      exact add_tsub_cancel_of_le (h_lt u hu).le
    change ∫⁻ u in Ioo (0 : ℝ) 1, f_b u = ∫⁻ u in Ioo (0 : ℝ) 1, G u at h_eq
    rw [h_eq] at h_sum
    have hG_lt : ∫⁻ u in Ioo (0 : ℝ) 1, G u < ⊤ :=
      lintegral_erratum3Upper_le_four.trans_lt (by norm_num)
    have h_diff_lt : ∫⁻ u in Ioo (0 : ℝ) 1, (G u - f_b u) < ⊤ :=
      (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun _ _ ↦ tsub_le_self)).trans_lt hG_lt
    have h_real := congrArg ENNReal.toReal h_sum
    rw [ENNReal.toReal_add hG_lt.ne h_diff_lt.ne] at h_real
    have h_diff_toReal : (∫⁻ u in Ioo (0 : ℝ) 1, (G u - f_b u)).toReal = 0 := by linarith
    have h_diff_zero : ∫⁻ u in Ioo (0 : ℝ) 1, (G u - f_b u) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 h_diff_toReal |>.resolve_right h_diff_lt.ne
    have h_ae0 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), G u - f_b u = 0 :=
      (lintegral_eq_zero_iff' (hG_meas.sub hf_meas).aemeasurable).1 h_diff_zero
    have h_false : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, h_ae0] with u hu h0
      exact (tsub_pos_of_lt (h_lt u hu)).ne' h0
    have h_vol : volume (Ioo (0 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply_univ (s := Ioo (0 : ℝ) 1)]
      exact measure_mono_null (fun _ _ ↦ by simp) (ae_iff.1 h_false)
    simp [Real.volume_Ioo] at h_vol

private lemma erratum3_norm_eq_upper :
    garlingFunctionNorm erratum3Weight isGarlingWeight_erratum3Weight.isGarlingPreWeight 1 le_rfl
        erratum3Fun =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) := by
  have h_sup := garling_monotone_support_eq_iSup
    isGarlingWeight_erratum3Weight.isGarlingPreWeight le_rfl one_pos
    measurable_erratum3Fun monotoneOn_erratum3Fun erratum3Fun_zero_of_le
  simp only [ENNReal.rpow_one, one_div, inv_one] at h_sup
  rw [h_sup]
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun b hb ↦ (erratum3Phi_lt_upper hb).le
  · let H : ℕ → ℝ → ℝ≥0∞ := fun n u ↦
      if u ∈ Ioo (0 : ℝ) 1 then
        ENNReal.ofReal
          ((1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt ((n + 1 : ℝ)⁻¹) * u)⁻¹)
      else 0
    have hH_meas : ∀ n : ℕ, Measurable (H n) := fun n ↦
      Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const
    have hH_mono : Monotone H := fun n m hnm u ↦ by
      dsimp only [H]
      split_ifs with hu
      · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (by linarith [hu.2]) _))
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h_inv : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
        have h_den_pos : 0 < Real.sqrt u + Real.sqrt ((m + 1 : ℝ)⁻¹) * u :=
          add_pos (Real.sqrt_pos.2 hu.1) (mul_pos (Real.sqrt_pos.2 (by positivity)) hu.1)
        exact inv_anti₀ h_den_pos (add_le_add
          (le_refl (Real.sqrt u))
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h_inv) hu.1.le))
      · exact le_rfl
    have h_iSup_eq : ∀ u ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (erratum3Upper u) = ⨆ n : ℕ, H n u := fun u hu ↦ by
      have h_le : ∀ n : ℕ, H n u ≤ ENNReal.ofReal (erratum3Upper u) := fun n ↦ by
        dsimp only [H]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
          (Real.rpow_nonneg (by linarith [hu.2]) _))
        have h_sq_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu.1
        rw [Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ h_sq_pos (le_add_of_nonneg_right
          (mul_nonneg (Real.sqrt_nonneg _) hu.1.le))
      have h_tend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h_tend_sq : Tendsto (fun n : ℕ ↦ Real.sqrt (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]
        exact Real.continuous_sqrt.continuousAt.tendsto.comp h_tend_inv
      have h_tend_den :
          Tendsto (fun n : ℕ ↦ Real.sqrt u + Real.sqrt (((n : ℝ) + 1)⁻¹) * u) atTop
            (𝓝 (Real.sqrt u)) := by
        simpa using tendsto_const_nhds.add (h_tend_sq.mul_const u)
      have h_tend_H :
          Tendsto (fun n : ℕ ↦ H n u) atTop (𝓝 (ENNReal.ofReal (erratum3Upper u))) := by
        have h_eq_fn : (fun n : ℕ ↦ H n u) = fun n : ℕ ↦
            ENNReal.ofReal
              ((1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt (((n : ℝ) + 1)⁻¹) * u)⁻¹) := by
          ext n; dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
        rw [h_eq_fn]
        have h_lim_real :
            Tendsto
              (fun n : ℕ ↦
                (1 - u) ^ (-(1 / 2 : ℝ)) * (Real.sqrt u + Real.sqrt (((n : ℝ) + 1)⁻¹) * u)⁻¹)
              atTop (𝓝 (erratum3Upper u)) := by
          have h_inv_t := h_tend_den.inv₀ (Real.sqrt_pos.2 hu.1).ne'
          have h_mul := h_inv_t.const_mul ((1 - u) ^ (-(1 / 2 : ℝ)))
          simpa [erratum3Upper, Real.rpow_neg hu.1.le, Real.sqrt_eq_rpow] using h_mul
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_lim_real
      refine le_antisymm ?_ (iSup_le h_le)
      exact le_of_tendsto_of_tendsto h_tend_H tendsto_const_nhds
        (Eventually.of_forall fun n ↦ le_iSup (fun m ↦ H m u) n)
    have h_int_eq :
        ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (erratum3Upper u) =
          ⨆ n : ℕ, ∫⁻ u in Ioo (0 : ℝ) 1, H n u := by
      rw [setLIntegral_congr_fun measurableSet_Ioo h_iSup_eq,
        lintegral_iSup hH_meas hH_mono]
    rw [h_int_eq]
    refine iSup_le fun n ↦ ?_
    have hb_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hb_le1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h_phi_n : ∫⁻ u in Ioo (0 : ℝ) 1, H n u = erratum3Phi ((n + 1 : ℝ)⁻¹) := by
      rw [erratum3Phi_eq_of_pos hb_pos hb_le1]
      exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        dsimp only [H]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    rw [h_phi_n]
    exact le_iSup₂ (f := fun b (_ : b ∈ Icc (0 : ℝ) 1) ↦ erratum3Phi b)
      ((n + 1 : ℝ)⁻¹) ⟨hb_pos.le, hb_le1⟩

/-- Element of `GarlingSpace erratum3Weight _ 1` witnessing finite Garling norm for the
unboundedness counterexample. -/
noncomputable def erratum3GarlingFun :
    GarlingSpace erratum3Weight isGarlingWeight_erratum3Weight.isGarlingPreWeight 1 le_rfl :=
  FunctionSpace.ofMeasurable measurable_erratum3FunReal (by
    have h_eq : (fun t : PosRealLeb ↦ ‖erratum3FunReal t‖ₑ) = erratum3Fun :=
      funext enorm_erratum3FunReal
    rw [h_eq, erratum3_norm_eq_upper]
    exact lintegral_erratum3Upper_le_four.trans_lt (by norm_num))

/-- Unboundedness counterexample to unamended monotone-support attainment: `erratum3Weight` is a
valid Garling weight and `erratum3Fun` is a measurable nonnegative function on `(0, ∞)`,
nondecreasing on `(0, 1)` and vanishing on `[1, ∞)`, with finite `G_{W,1}(0, ∞)` norm (`< ⊤`), yet
no `s ∈ [0, 1]` attains `‖erratum3Fun‖_G`. -/
theorem erratum3_garling_attainment_counterexample :
    IsGarlingWeight erratum3Weight ∧
      Measurable erratum3Fun ∧
      MonotoneOn erratum3Fun {t : PosRealLeb | t.val < 1} ∧
      (∀ t : PosRealLeb, 1 ≤ t.val → erratum3Fun t = 0) ∧
      garlingFunctionNorm erratum3Weight
        isGarlingWeight_erratum3Weight.isGarlingPreWeight 1 le_rfl erratum3Fun < ⊤ ∧
      ¬ ∃ s ∈ Set.Icc (0 : ℝ) 1,
        garlingFunctionNorm erratum3Weight
          isGarlingWeight_erratum3Weight.isGarlingPreWeight 1 le_rfl erratum3Fun =
          (∫⁻ t in Set.Ioo (0 : ℝ) s,
            (posRealExtend erratum3Fun (t + 1 - s)) ^ (1 : ℝ) *
              ENNReal.ofReal (erratum3Weight t)) ^ (1 / (1 : ℝ)) := by
  refine ⟨isGarlingWeight_erratum3Weight, measurable_erratum3Fun, monotoneOn_erratum3Fun,
    erratum3Fun_zero_of_le, ?_, ?_⟩
  · rw [erratum3_norm_eq_upper]
    exact lintegral_erratum3Upper_le_four.trans_lt (by norm_num)
  · rintro ⟨s, hs_mem, hs_eq⟩
    simp only [ENNReal.rpow_one, one_div, inv_one] at hs_eq
    rw [erratum3_norm_eq_upper] at hs_eq
    exact (erratum3Phi_lt_upper hs_mem).ne' hs_eq

end Papers.arxiv_1903_04009
