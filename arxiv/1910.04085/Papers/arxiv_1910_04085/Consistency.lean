module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Staerman, Pavlo Mozharovskyi, and Stephan Clémençon, "The Area of the Convex Hull of
Sampled Curves: a Robust Functional Statistical Depth Measure", arXiv:1910.04085 (v1, 2019),
https://arxiv.org/abs/1910.04085v2. Original paper copyright (c) 2019 Guillaume Staerman, Pavlo
Mozharovskyi, and Stephan Clémençon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/


public import Papers.arxiv_1910_04085.PiecewiseLinear

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Strong Consistency of Empirical and Sampled ACH Functional Depths

This module establishes the almost-sure strong consistency theorems for the empirical ACH depth
estimators `empAchDepth` (`D_{J, n}`), `avgEmpAchDepth` (`\bar{D}_{J, n}`), and their
piecewise-linear discrete-sampling counterparts `sampledAchDepth` (`D'_{J, n}`) and
`avgSampledAchDepth` (`\bar{D}'_{J, n}`) from Staerman, Mozharovskyi, and Clémençon
(`arXiv:1910.04085v2`):

- **Strong consistency of empirical ACH depths (Theorem 3.1,
  `Robust_FSD_arxiv.tex:234-239`)**: `empAchDepth_tendsto_ae` and `avgEmpAchDepth_tendsto_ae`,
  proved via Hoeffding's strong law of large numbers for bounded $U$-statistics
  (`ProbabilityTheory.tendsto_empiricalUStat_ae`).
- **Strong consistency of piecewise-linear sampled ACH depths (Theorem 3.2,
  `Robust_FSD_arxiv.tex:249-254`)**: `sampledAchDepth_tendsto_ae`,
  `avgSampledAchDepth_tendsto_ae`, `sampledAchDepthArray_tendsto_ae`, and
  `avgSampledAchDepthArray_tendsto_ae` for every probability measure `P` on `Curve`, proved via
  Prokhorov tightness on the Polish space `Curve`, exact affine reproduction on degenerate query
  curves, uniform continuity of truncated ACH kernels on compact product sets, and $U$-statistic
  consistency.

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Section 3.1, Theorem 3.1, Appendix A.3:
  `empAchDepth_tendsto_ae`, `avgEmpAchDepth_tendsto_ae`.
- Section 3.2, Theorem 3.2, Appendix A.4:
  `sampledAchDepth_tendsto_ae`, `avgSampledAchDepth_tendsto_ae`,
  `sampledAchDepthArray_tendsto_ae`, `avgSampledAchDepthArray_tendsto_ae`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1910_04085

/-! ### Strong Consistency of Empirical ACH Depths (Theorem 3.1) -/

/-- **Strong Consistency of Empirical Degree-`J` ACH Depth (Theorem 3.1,
`Robust_FSD_arxiv.tex:234-239`)**: for i.i.d. random curves `X : ℕ → Ω → Curve` with law `P`
and `1 ≤ J`, `empAchDepth J n x (fun i ↦ X i ω) → achDepth J x P` almost surely as `n → ∞`. -/
theorem empAchDepth_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empAchDepth J n x (fun i ↦ X i ω)) atTop
      (𝓝 (achDepth J x P)) := by
  simp_rw [empAchDepth_def, achDepth_def, piProb_def]
  exact PaperLib.ProbabilityTheory.tendsto_empiricalUStat_ae hJ hIndep hMeas hIdent
    (measurable_achKernel J x) (abs_achKernel_le_one J x)

private lemma sum_Icc_top_eq {J : ℕ} (hJ : 1 ≤ J) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 J, f j = f J + ∑ j ∈ Finset.Icc 1 (J - 1), f j := by
  have hins : insert J (Finset.Icc 1 (J - 1)) = Finset.Icc 1 J := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnmem : J ∉ Finset.Icc 1 (J - 1) := by
    simp only [Finset.mem_Icc, not_and, not_le]
    intro _
    omega
  rw [← hins, Finset.sum_insert hnmem]

/-- **Strong Consistency of Empirical Average ACH Depth (Theorem 3.1,
`Robust_FSD_arxiv.tex:234-239`)**: for i.i.d. random curves `X : ℕ → Ω → Curve` with law `P`
and `1 ≤ J`, `avgEmpAchDepth J n x (fun i ↦ X i ω) → avgAchDepth J x P` almost surely as
`n → ∞`. -/
theorem avgEmpAchDepth_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ avgEmpAchDepth J n x (fun i ↦ X i ω)) atTop
      (𝓝 (avgAchDepth J x P)) := by
  have hall : ∀ j ∈ Finset.Icc 1 (J - 1), ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ empAchDepth j n x (fun i ↦ X i ω)) atTop (𝓝 (achDepth j x P)) :=
    fun j hj ↦ empAchDepth_tendsto_ae (Finset.mem_Icc.mp hj).1 x hIndep hMeas hIdent
  filter_upwards [empAchDepth_tendsto_ae hJ x hIndep hMeas hIdent,
    (ae_ball_iff (Finset.Icc 1 (J - 1)).countable_toSet).mpr hall] with ω hJω hω
  have hfun : (fun n : ℕ ↦ avgEmpAchDepth J n x (fun i ↦ X i ω)) =
      fun n : ℕ ↦ (J : ℝ)⁻¹ * (empAchDepth J n x (fun i ↦ X i ω) +
        ∑ j ∈ Finset.Icc 1 (J - 1), empAchDepth j n x (fun i ↦ X i ω)) := by
    ext n
    rw [avgEmpAchDepth_def, sum_Icc_top_eq hJ]
  rw [hfun, avgAchDepth_def, sum_Icc_top_eq hJ]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (J - 1), empAchDepth j n x (fun i ↦ X i ω))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 (J - 1), achDepth j x P)) :=
    tendsto_finsetSum (Finset.Icc 1 (J - 1)) fun j hj ↦ hω j hj
  exact tendsto_const_nhds.mul (hJω.add hsum)

/-! ### Strong Consistency of Piecewise-Linear Sampled ACH Depths (Theorem 3.2) -/

private lemma hullGraphBody_single_le_append {j : ℕ} (x : Curve) (zs : Fin j → Curve) :
    hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) ≤
      hullGraphBody (Nat.succ_pos j) (appendCurve zs x) := by
  change (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    (hullGraphBody (Nat.succ_pos j) (appendCurve zs x) : Set (EuclideanSpace ℝ (Fin 2)))
  rw [coe_hullGraphBody, coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_def]
  refine convexHull_mono (Set.iUnion_subset fun _ ↦ Set.subset_union_right)

private lemma achKernel_const_self_of_volumeReal_hull_eq_zero (j : ℕ) (x : Curve)
    (hvol : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
      Set (EuclideanSpace ℝ (Fin 2))) = 0) :
    achKernel j x (fun _ : Fin j ↦ x) = 0 := by
  rw [achKernel_def]
  split_ifs with hj
  · have hden_eq : hullGraphBody (Nat.succ_pos j) (appendCurve (fun _ : Fin j ↦ x) x) =
        hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) := by
      apply ConvexBody.ext
      rw [coe_hullGraphBody, coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_def,
        hullGraphSet_def]
      congr 1
      ext p
      simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_one]
      exact ⟨by rintro (⟨_, hp⟩ | hp) <;> exact hp, fun hp ↦ Or.inr hp⟩
    rw [hden_eq, hvol, div_zero]
  · rfl

private lemma exists_achKernel_compact_approximation {j : ℕ} (hj : 1 ≤ j) (x : Curve)
    (P : ProbabilityMeasure Curve) {η : ℝ} (hη : 0 < η) :
    ∃ (K : Set Curve) (δ : ℝ) (h : (Fin j → Curve) → ℝ),
      IsCompact K ∧ 0 < δ ∧ Measurable h ∧ (∀ zs, 0 ≤ h zs) ∧ (∀ zs, h zs ≤ 1) ∧
      (P : Measure Curve).real Kᶜ < η / (2 * j) ∧
      (∫ zs, h zs ∂piProb P < η) ∧
      (∀ zs : Fin j → Curve, (∀ m : Fin j, zs m ∈ K) → ∀ ys : Fin j → Curve,
        dist ys zs < δ →
        (volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
          Set (EuclideanSpace ℝ (Fin 2))) = 0 → ∀ m : Fin j, zs m = x → ys m = x) →
        |achKernel j x ys - achKernel j x zs| ≤ 2 * h zs + 2 * η) := by
  classical
  obtain ⟨K, hK_cpt, hK_meas⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (P : Measure Curve))))
      (ENNReal.ofReal (η / (4 * j))) (ENNReal.ofReal_pos.mpr (by positivity))
  have hK_compl : (P : Measure Curve).real Kᶜ < η / (2 * j) := by
    have hle : (P : Measure Curve).real Kᶜ ≤ η / (4 * j) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hK_meas _ rfl)
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    linarith [show η / (4 * j) < η / (2 * j) from
      div_lt_div_of_pos_left hη (by positivity) (by linarith)]
  let KJ : Set (Fin j → Curve) := Set.univ.pi (fun _ : Fin j ↦ K)
  have hKJ_cpt : IsCompact KJ := isCompact_univ_pi fun _ ↦ hK_cpt
  by_cases hvol :
      0 < volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
        Set (EuclideanSpace ℝ (Fin 2)))
  · have hcont_k : Continuous (achKernel j x) := by
      have hfun : achKernel j x = fun ys : Fin j → Curve ↦
          volume.real (hullGraphBody hj ys : Set (EuclideanSpace ℝ (Fin 2))) /
            volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve ys x) :
              Set (EuclideanSpace ℝ (Fin 2))) := by
        ext ys
        rw [achKernel_def]
        exact dite_eq_left hj
      rw [hfun]
      have hcont_den : Continuous (fun ys : Fin j → Curve ↦
          volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve ys x) :
            Set (EuclideanSpace ℝ (Fin 2)))) :=
        (continuous_volumeReal_hullGraphBody (Nat.succ_pos j)).comp
          (continuous_pi fun k ↦ by
            rcases eq_or_ne k (Fin.last j) with rfl | hne
            · simp [appendCurve_def, continuous_const]
            · let i : Fin j := ⟨k.1, Fin.val_lt_last hne⟩
              have hk_eq : k = i.castSucc := Fin.ext rfl
              simpa [appendCurve_def, hk_eq] using continuous_apply i)
      refine (continuous_volumeReal_hullGraphBody hj).div hcont_den fun ys ↦ ?_
      exact (hvol.trans_le (ConvexBody.volumeReal_mono (hullGraphBody_single_le_append x ys))).ne'
    have hloc : ∀ w : Fin j → Curve, ∃ r > 0, ∀ u : Fin j → Curve,
        dist u w < r → |achKernel j x u - achKernel j x w| < η := fun w ↦ by
      simpa only [Real.dist_eq] using Metric.continuousAt_iff.mp hcont_k.continuousAt η hη
    choose r hr_pos hr using hloc
    obtain ⟨T, hT_cov⟩ := hKJ_cpt.elim_finite_subcover
      (fun w : Fin j → Curve ↦ Metric.ball w (r w / 2))
      (fun _ ↦ isOpen_ball)
      (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (half_pos (hr_pos w))⟩)
    let δ : ℝ := if hT : T.Nonempty then T.inf' hT (fun w ↦ r w / 2) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hT
      · exact (Finset.lt_inf'_iff hT).mpr fun w _ ↦ half_pos (hr_pos w)
      · exact zero_lt_one
    refine ⟨K, δ, fun _ ↦ 0, hK_cpt, hδ_pos, measurable_const, fun _ ↦ le_rfl,
      fun _ ↦ zero_le_one, hK_compl, by simp [hη], fun zs hzs_K ys hys _ ↦ ?_⟩
    have hzs_KJ : zs ∈ KJ := fun m _ ↦ hzs_K m
    have hy_mem := hT_cov hzs_KJ
    rw [Set.mem_iUnion₂] at hy_mem
    obtain ⟨w, hw_fin, hzw⟩ := hy_mem
    rw [Metric.mem_ball] at hzw
    have hT_ne : T.Nonempty := ⟨w, hw_fin⟩
    have hδ_le : δ ≤ r w / 2 := by
      dsimp [δ]
      rw [dite_eq_left hT_ne]
      exact Finset.inf'_le (fun u ↦ r u / 2) hw_fin
    have hzw' : dist zs w < r w := hzw.trans (half_lt_self (hr_pos w))
    have hyw : dist ys w < r w := by
      calc dist ys w
          ≤ dist ys zs + dist zs w := dist_triangle ys zs w
        _ < δ + r w / 2 := add_lt_add hys hzw
        _ ≤ r w / 2 + r w / 2 := by gcongr
        _ = r w := add_halves (r w)
    have h1 := hr w ys hyw
    have h2 := hr w zs hzw'
    have htri := abs_sub_le (achKernel j x ys) (achKernel j x w) (achKernel j x zs)
    rw [abs_sub_comm (achKernel j x w) (achKernel j x zs)] at htri
    linarith
  · have hvol0 : volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 :=
      le_antisymm (not_lt.mp hvol) measureReal_nonneg
    have hk_z₀ : achKernel j x (fun _ : Fin j ↦ x) = 0 :=
      achKernel_const_self_of_volumeReal_hull_eq_zero j x hvol0
    let z₀ : Fin j → Curve := fun _ ↦ x
    let gCut : ℕ → (Fin j → Curve) → ℝ := fun m zs ↦
      min 1 (max 0 (2 * ((m + 1 : ℕ) : ℝ) * dist zs z₀ - 1))
    have hgCut_cont : ∀ m : ℕ, Continuous (gCut m) := fun m ↦
      continuous_const.min (continuous_const.max
        ((continuous_const.mul (continuous_id.dist continuous_const)).sub continuous_const))
    have hgCut_nonneg : ∀ m zs, 0 ≤ gCut m zs := fun _ _ ↦ le_min zero_le_one (le_max_left 0 _)
    have hgCut_le_one : ∀ m zs, gCut m zs ≤ 1 := fun _ _ ↦ min_le_left 1 _
    let hSeq : ℕ → (Fin j → Curve) → ℝ := fun m zs ↦
      if zs = z₀ then 0 else 1 - gCut m zs
    have hhSeq_meas : ∀ m, Measurable (hSeq m) := fun m ↦
      Measurable.ite (measurableSet_singleton z₀) measurable_const
        (measurable_const.sub (hgCut_cont m).measurable)
    have hhSeq_nonneg : ∀ m zs, 0 ≤ hSeq m zs := fun m zs ↦ by
      dsimp [hSeq]
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.mpr (hgCut_le_one m zs)
    have hhSeq_le_one : ∀ m zs, hSeq m zs ≤ 1 := fun m zs ↦ by
      dsimp [hSeq]
      split_ifs
      · exact zero_le_one
      · exact sub_le_self 1 (hgCut_nonneg m zs)
    have hhSeq_lim : ∀ zs : Fin j → Curve, Tendsto (fun m : ℕ ↦ hSeq m zs) atTop (𝓝 0) := by
      intro zs
      by_cases hzs : zs = z₀
      · subst hzs
        simp [hSeq]
      · have hdist_pos : 0 < dist zs z₀ := dist_pos.mpr hzs
        obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hdist_pos
        refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun m hm ↦ ?_
        have hM_le : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) < dist zs z₀ := by
          refine lt_of_le_of_lt ?_ hM₀
          push_cast
          exact one_div_le_one_div_of_le (by positivity) (by gcongr)
        have hc_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
        have hmul : 1 < ((m + 1 : ℕ) : ℝ) * dist zs z₀ := by
          calc (1 : ℝ) = ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) := by
                field_simp [hc_pos.ne']
            _ < ((m + 1 : ℕ) : ℝ) * dist zs z₀ := mul_lt_mul_of_pos_left hM_le hc_pos
        have hg1 : gCut m zs = 1 := min_eq_left (le_max_of_le_right (by linarith))
        simp [hSeq, hzs, hg1]
    have hint_lim : Tendsto (fun m : ℕ ↦ ∫ zs, hSeq m zs ∂piProb P) atTop (𝓝 0) := by
      have hzero : (𝓝 (0 : ℝ)) = 𝓝 (∫ _zs : Fin j → Curve, (0 : ℝ) ∂piProb P) := by simp
      rw [hzero]
      exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun m ↦ (hhSeq_meas m).aestronglyMeasurable)
        (Eventually.of_forall fun m ↦ ae_of_all _ fun zs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hhSeq_nonneg m zs)]
          exact hhSeq_le_one m zs)
        (integrable_const 1)
        (ae_of_all _ hhSeq_lim)
    obtain ⟨m, hm_at⟩ := eventually_atTop.mp (hint_lim (Iio_mem_nhds hη))
    have hm_int : ∫ zs, hSeq m zs ∂piProb P < η := hm_at m le_rfl
    let c : ℝ := (m + 1 : ℕ)
    have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos m)
    let h : (Fin j → Curve) → ℝ := hSeq m
    let f : (Fin j → Curve) → ℝ := fun zs ↦ gCut m zs * achKernel j x zs
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro zs
      by_cases hzs : zs = z₀
      · subst hzs
        have hnhds : {ys : Fin j → Curve | dist ys z₀ < 1 / (2 * c)} ∈ 𝓝 z₀ :=
          IsOpen.mem_nhds (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
            (by simp [hc_pos])
        refine (continuousAt_const : ContinuousAt (fun _ : Fin j → Curve ↦ (0 : ℝ)) z₀).congr
          (Eventually.mono hnhds fun ys hys ↦ ?_)
        have harg : 2 * ((m + 1 : ℕ) : ℝ) * dist ys z₀ - 1 ≤ 0 := by
          have hmul : 2 * c * dist ys z₀ < 2 * c * (1 / (2 * c)) :=
            mul_lt_mul_of_pos_left hys (by positivity)
          have hcancel : 2 * c * (1 / (2 * c)) = 1 := by field_simp [hc_pos.ne']
          change 2 * c * dist ys z₀ - 1 ≤ 0
          linarith
        have hg0 : gCut m ys = 0 := by
          dsimp [gCut]
          rw [max_eq_left harg]
          norm_num
        simp [f, hg0]
      · exact (hgCut_cont m).continuousAt.mul (continuousAt_achKernel_of_ne hj x hzs)
    have hk_sub_f_le : ∀ zs, |achKernel j x zs - f zs| ≤ h zs := by
      intro zs
      by_cases hzs : zs = z₀
      · subst hzs
        have hg0 : gCut m z₀ = 0 := by
          dsimp [gCut]
          norm_num
        have hf0 : f z₀ = 0 := by simp [f, hg0]
        have hh0 : h z₀ = 0 := by simp [h, hSeq]
        rw [hf0, hh0, hk_z₀]
        norm_num
      · have heq : achKernel j x zs - f zs = h zs * achKernel j x zs := by
          simp only [f, h, hSeq, hzs, ↓reduceIte]
          ring
        rw [heq, abs_mul, abs_of_nonneg (hhSeq_nonneg m zs),
          abs_of_nonneg (achKernel_nonneg j x zs)]
        exact mul_le_of_le_one_right (hhSeq_nonneg m zs) (achKernel_le_one j x zs)
    let r₀ : ℝ := 1 / (2 * c)
    have hr₀_pos : 0 < r₀ := by positivity
    let KJ' : Set (Fin j → Curve) := KJ ∩ {zs : Fin j → Curve | r₀ ≤ dist zs z₀}
    have hKJ'_cpt : IsCompact KJ' :=
      hKJ_cpt.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    let U₀ : Set (Fin j → Curve) := {zs : Fin j → Curve | r₀ / 2 < dist zs z₀}
    have hU₀_open : IsOpen U₀ :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hh_cont_on : ContinuousOn h U₀ := by
      refine ((continuous_const (y := (1 : ℝ))).sub (hgCut_cont m)).continuousOn.congr
        fun zs hzs ↦ ?_
      have hne : zs ≠ z₀ := by
        intro heq
        subst heq
        have h1 : r₀ / 2 < 0 := by simpa [U₀] using hzs
        linarith
      simp [h, hSeq, hne]
    have hloc : ∀ w : Fin j → Curve, ∃ r > 0, ∀ u : Fin j → Curve,
        dist u w < r → w ∈ KJ' → |f u - f w| < η / 2 ∧ |h u - h w| < η / 2 := by
      intro w
      by_cases hw : w ∈ KJ'
      · have hwU₀ : w ∈ U₀ := by
          have hle : r₀ ≤ dist w z₀ := hw.2
          change r₀ / 2 < dist w z₀
          linarith
        have hh_at : ContinuousAt h w := (hh_cont_on w hwU₀).continuousAt (hU₀_open.mem_nhds hwU₀)
        obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
          (hf_cont.continuousAt.prodMk hh_at) (η / 2) (half_pos hη)
        refine ⟨r, hr_pos, fun u hu _ ↦ ?_⟩
        have hdist := hr hu
        rwa [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
      · exact ⟨1, zero_lt_one, fun u _ hw' ↦ absurd hw' hw⟩
    choose r hr_pos hr using hloc
    let Ucov : (Fin j → Curve) → Set (Fin j → Curve) := fun w ↦
      if w ∈ KJ' then Metric.ball w (min (r w / 2) (r₀ / 4)) else ∅
    have hUcov_open : ∀ w, IsOpen (Ucov w) := fun w ↦ by
      dsimp [Ucov]
      split_ifs
      · exact isOpen_ball
      · exact isOpen_empty
    have hUcov_sub : KJ' ⊆ ⋃ w : Fin j → Curve, Ucov w := fun w hw ↦
      Set.mem_iUnion.mpr ⟨w, by
        simp only [Ucov, hw, ↓reduceIte, Metric.mem_ball, dist_self]
        exact lt_min (half_pos (hr_pos w)) (by positivity)⟩
    obtain ⟨T, hT_cov⟩ := hKJ'_cpt.elim_finite_subcover Ucov hUcov_open hUcov_sub
    let δ : ℝ := if hT : T.Nonempty then T.inf' hT (fun w ↦ min (r w / 2) (r₀ / 4)) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hT
      · exact (Finset.lt_inf'_iff hT).mpr fun w _ ↦ lt_min (half_pos (hr_pos w)) (by positivity)
      · exact zero_lt_one
    refine ⟨K, δ, h, hK_cpt, hδ_pos, hhSeq_meas m, hhSeq_nonneg m, hhSeq_le_one m,
      hK_compl, hm_int, fun zs hzs_K ys hys hfix ↦ ?_⟩
    by_cases hzs_eq : zs = z₀
    · have hys_eq : ys = z₀ := funext fun k ↦ hfix hvol0 k (congrFun hzs_eq k)
      rw [hzs_eq, hys_eq, sub_self, abs_zero]
      have hnn := hhSeq_nonneg m z₀
      linarith
    · by_cases hzs_small : dist zs z₀ < r₀
      · have harg : 2 * ((m + 1 : ℕ) : ℝ) * dist zs z₀ - 1 ≤ 0 := by
          have hmul : 2 * c * dist zs z₀ < 2 * c * r₀ :=
            mul_lt_mul_of_pos_left hzs_small (by positivity)
          have hcancel : 2 * c * r₀ = 1 := by
            dsimp [r₀]
            field_simp [hc_pos.ne']
          change 2 * c * dist zs z₀ - 1 ≤ 0
          linarith
        have hg0 : gCut m zs = 0 := by
          dsimp [gCut]
          rw [max_eq_left harg]
          norm_num
        have hzs1 : h zs = 1 := by simp [h, hSeq, hzs_eq, hg0]
        have hk2 : |achKernel j x ys - achKernel j x zs| ≤ 2 :=
          calc |achKernel j x ys - achKernel j x zs|
              ≤ |achKernel j x ys| + |achKernel j x zs| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (abs_achKernel_le_one _ _ _) (abs_achKernel_le_one _ _ _)
            _ = 2 := by norm_num
        linarith
      · have hzs_ge : r₀ ≤ dist zs z₀ := not_lt.mp hzs_small
        have hzs_KJ' : zs ∈ KJ' := ⟨fun k _ ↦ hzs_K k, hzs_ge⟩
        have hy_mem := hT_cov hzs_KJ'
        rw [Set.mem_iUnion₂] at hy_mem
        obtain ⟨w, hw_fin, hzw_U⟩ := hy_mem
        have hw_KJ' : w ∈ KJ' := by
          by_contra hnot
          simp [Ucov, hnot] at hzw_U
        have hzw : dist zs w < min (r w / 2) (r₀ / 4) := by
          simpa [Ucov, hw_KJ'] using hzw_U
        have hT_ne : T.Nonempty := ⟨w, hw_fin⟩
        have hδ_le : δ ≤ min (r w / 2) (r₀ / 4) := by
          dsimp [δ]
          rw [dite_eq_left hT_ne]
          exact Finset.inf'_le (fun u ↦ min (r u / 2) (r₀ / 4)) hw_fin
        have hzw' : dist zs w < r w := (lt_of_lt_of_le hzw (min_le_left _ _)).trans
          (half_lt_self (hr_pos w))
        have hyw : dist ys w < r w := by
          calc dist ys w
              ≤ dist ys zs + dist zs w := dist_triangle ys zs w
            _ < δ + min (r w / 2) (r₀ / 4) := add_lt_add hys hzw
            _ ≤ r w / 2 + r w / 2 := add_le_add (hδ_le.trans (min_le_left _ _)) (min_le_left _ _)
            _ = r w := add_halves (r w)
        obtain ⟨hf_ys, hh_ys⟩ := hr w ys hyw hw_KJ'
        obtain ⟨hf_zs, hh_zs⟩ := hr w zs hzw' hw_KJ'
        have hf_diff : |f ys - f zs| ≤ η := by
          have h1 := abs_sub_le (f ys) (f w) (f zs)
          rw [abs_sub_comm (f w) (f zs)] at h1
          linarith
        have hh_le : h ys ≤ h zs + η := by
          have h1 := abs_sub_le (h ys) (h w) (h zs)
          rw [abs_sub_comm (h w) (h zs)] at h1
          have h2 : |h ys - h zs| ≤ η := by linarith
          exact sub_le_iff_le_add'.mp (abs_le.mp h2).2
        have hk_ys := hk_sub_f_le ys
        have hk_zs := hk_sub_f_le zs
        have htri : |achKernel j x ys - achKernel j x zs| ≤
            |achKernel j x ys - f ys| + |f ys - f zs| + |achKernel j x zs - f zs| := by
          have h1 := abs_sub_le (achKernel j x ys) (f ys) (achKernel j x zs)
          have h2 := abs_sub_le (f ys) (f zs) (achKernel j x zs)
          rw [abs_sub_comm (f zs) (achKernel j x zs)] at h2
          linarith
        linarith

private lemma sampledAchDepth_sub_empAchDepth_le {j n N₀ : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (x : Curve)
    {K : Set Curve} {δ : ℝ} (hδ : 0 < δ) {h : (Fin j → Curve) → ℝ} (hh_nonneg : ∀ zs, 0 ≤ h zs)
    {η : ℝ} (hη : 0 < η)
    (happrox : ∀ zs : Fin j → Curve, (∀ m : Fin j, zs m ∈ K) → ∀ ys : Fin j → Curve,
      dist ys zs < δ →
      (volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
        Set (EuclideanSpace ℝ (Fin 2))) = 0 → ∀ m : Fin j, zs m = x → ys m = x) →
      |achKernel j x ys - achKernel j x zs| ≤ 2 * h zs + 2 * η)
    (g : ℕ → TimeGrid)
    (hg : ∀ i ∈ Finset.range n, N₀ ≤ i → ∀ u ∈ K, dist (piecewiseLinearInterp (g i) u) u < δ)
    (z : ℕ → Curve) :
    |sampledAchDepth j n x g z - empAchDepth j n x z| ≤
      2 * N₀ * (j : ℝ) / n +
        (2 * ProbabilityTheory.empiricalUStat j h (fun i : Fin n ↦ z i) + 2 * η +
          ProbabilityTheory.empiricalUStat j
            (fun zs : Fin j → Curve ↦ ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
            (fun i : Fin n ↦ z i)) := by
  let b : (Fin j → Curve) → ℝ := fun zs ↦
    (2 * h zs + 2 * η) + ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)
  let yFin : Fin n → Curve := fun i ↦ piecewiseLinearInterp (g i) (z i)
  let zFin : Fin n → Curve := fun i ↦ z i
  have hb_nonneg : ∀ zs, 0 ≤ b zs := fun zs ↦
    add_nonneg (by linarith [hh_nonneg zs])
      (Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _)
  have hdiff : ∀ e : Fin j ↪o Fin n,
      (∀ m : Fin j, N₀ ≤ (e m : ℕ)) →
      |achKernel j x (yFin ∘ e) - achKernel j x (zFin ∘ e)| ≤ b (zFin ∘ e) := by
    intro e hs_ge
    let zs : Fin j → Curve := zFin ∘ e
    let ys : Fin j → Curve := yFin ∘ e
    have hsum_nn : 0 ≤ ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m) :=
      Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _
    by_cases hall : ∀ m : Fin j, zs m ∈ K
    · have hdist : dist ys zs < δ := by
        rw [dist_pi_lt_iff hδ]
        intro m
        exact hg (e m) (Finset.mem_range.mpr (e m).2) (hs_ge m) (zs m) (hall m)
      have hfix_s :
          volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
            Set (EuclideanSpace ℝ (Fin 2))) = 0 →
          ∀ m : Fin j, zs m = x → ys m = x := fun hvol0 m hm ↦ by
        change piecewiseLinearInterp (g (e m)) (zs m) = x
        rw [hm]
        exact piecewiseLinearInterp_eq_self_of_volumeReal_hull_eq_zero x hvol0 (g (e m))
      exact (happrox zs hall ys hdist hfix_s).trans (le_add_of_nonneg_right hsum_nn)
    · push Not at hall
      obtain ⟨m₀, hm₀⟩ := hall
      have hsingle : (2 : ℝ) ≤ ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m) := by
        have h1 := Finset.single_le_sum
          (f := fun m : Fin j ↦ Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
          (fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _) (Finset.mem_univ m₀)
        simpa [Set.indicator_of_mem (Set.mem_compl hm₀)] using h1
      have hk2 : |achKernel j x ys - achKernel j x zs| ≤ 2 := by
        calc |achKernel j x ys - achKernel j x zs|
            ≤ |achKernel j x ys| + |achKernel j x zs| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (abs_achKernel_le_one _ _ _) (abs_achKernel_le_one _ _ _)
          _ = 2 := by norm_num
      have hnonneg : 0 ≤ 2 * h zs + 2 * η := by linarith [hh_nonneg zs]
      exact hk2.trans (le_add_of_nonneg_of_le hnonneg hsingle)
  have hustat_bd :
      |sampledAchDepth j n x g z - empAchDepth j n x z| ≤
        2 * N₀ * (j : ℝ) / n + ProbabilityTheory.empiricalUStat j b zFin := by
    rw [sampledAchDepth_def, empAchDepth_def, empAchDepth_def]
    simpa only [mul_one] using
      PaperLib.ProbabilityTheory.abs_empiricalUStat_sub_le_of_tail hj hn zero_le_one
        (achKernel j x) (achKernel j x) b
        (abs_achKernel_le_one j x) (abs_achKernel_le_one j x) hb_nonneg yFin zFin hdiff
  have hb_ustat :
      ProbabilityTheory.empiricalUStat j b zFin =
        2 * ProbabilityTheory.empiricalUStat j h zFin + 2 * η +
        ProbabilityTheory.empiricalUStat j
          (fun zs : Fin j → Curve ↦ ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)) zFin := by
    dsimp only [b]
    rw [ProbabilityTheory.empiricalUStat_add, ProbabilityTheory.empiricalUStat_add,
      ProbabilityTheory.empiricalUStat_smul, ProbabilityTheory.empiricalUStat_const hn]
  linarith

private lemma measurable_sum_indicator_compl {j : ℕ} {K : Set Curve} (hK : IsCompact K) :
    Measurable (fun zs : Fin j → Curve ↦ ∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)) :=
  Finset.measurable_sum _ fun m _ ↦
    (measurable_const.indicator hK.measurableSet.compl).comp (measurable_pi_apply m)

private lemma integral_sum_indicator_compl (j : ℕ) (P : ProbabilityMeasure Curve)
    {K : Set Curve} (hK : IsCompact K) :
    ∫ zs : Fin j → Curve, (∑ m : Fin j, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
      ∂(Measure.pi fun _ : Fin j ↦ (P : Measure Curve)) =
      2 * j * (P : Measure Curve).real Kᶜ := by
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin j)),
      Integrable (fun zs : Fin j → Curve ↦ Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
        (Measure.pi fun _ : Fin j ↦ (P : Measure Curve)) := fun m _ ↦ by
    refine Integrable.of_bound
      ((measurable_const.indicator hK.measurableSet.compl).comp
        (measurable_pi_apply m)).aestronglyMeasurable 2
      (ae_of_all _ fun zs ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_two) _
  rw [integral_finsetSum Finset.univ hint]
  have hterm : ∀ m : Fin j,
      ∫ zs : Fin j → Curve, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)
        ∂(Measure.pi fun _ : Fin j ↦ (P : Measure Curve)) =
      2 * (P : Measure Curve).real Kᶜ := fun m ↦ by
    have hmp : MeasurePreserving (Function.eval m)
        (Measure.pi fun _ : Fin j ↦ (P : Measure Curve)) (P : Measure Curve) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin j ↦ (P : Measure Curve)) m
    have heq : (∫ zs : Fin j → Curve, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)
          ∂(Measure.pi fun _ : Fin j ↦ (P : Measure Curve))) =
        ∫ y : Curve, Kᶜ.indicator (fun _ ↦ (2 : ℝ)) y
          ∂((Measure.pi fun _ : Fin j ↦ (P : Measure Curve)).map (Function.eval m)) :=
      (MeasureTheory.integral_map (measurable_pi_apply m).aemeasurable
        (measurable_const.indicator hK.measurableSet.compl).aestronglyMeasurable).symm
    rw [heq, hmp.map_eq, integral_indicator hK.measurableSet.compl, integral_const]
    simp [mul_comm]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sampledAchDepth_tendsto_ae_of_single_j {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {j : ℕ} (hj : 1 ≤ j) (x : Curve)
    {X : ℕ → Ω → Curve} (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ empAchDepth j n x (fun i ↦ X i ω)) atTop (𝓝 (achDepth j x P)) ∧
      (∀ g : ℕ → TimeGrid, Tendsto (fun i : ℕ ↦ (g i).mesh) atTop (𝓝 0) →
        Tendsto (fun n : ℕ ↦ sampledAchDepth j n x g (fun i ↦ X i ω)) atTop
          (𝓝 (achDepth j x P))) ∧
      (∀ g : ℕ → ℕ → TimeGrid,
        (∀ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i < n, (g n i).mesh < ρ) →
        Tendsto (fun n : ℕ ↦ sampledAchDepth j n x (g n) (fun i ↦ X i ω)) atTop
          (𝓝 (achDepth j x P))) := by
  have hlevel : ∀ q : ℕ,
      ∃ (K : Set Curve) (δ : ℝ) (h : (Fin j → Curve) → ℝ),
        IsCompact K ∧ 0 < δ ∧ Measurable h ∧ (∀ zs, 0 ≤ h zs) ∧ (∀ zs, h zs ≤ 1) ∧
        (P : Measure Curve).real Kᶜ < (1 / (6 * (q + 1 : ℕ) : ℝ)) / (2 * j) ∧
        (∫ zs, h zs ∂piProb P < 1 / (6 * (q + 1 : ℕ) : ℝ)) ∧
        (∀ zs : Fin j → Curve, (∀ m : Fin j, zs m ∈ K) → ∀ ys : Fin j → Curve,
          dist ys zs < δ →
          (volume.real (hullGraphBody (le_refl 1) (fun _ : Fin 1 ↦ x) :
            Set (EuclideanSpace ℝ (Fin 2))) = 0 → ∀ m : Fin j, zs m = x → ys m = x) →
          |achKernel j x ys - achKernel j x zs| ≤
            2 * h zs + 2 * (1 / (6 * (q + 1 : ℕ) : ℝ))) := fun q ↦
    exists_achKernel_compact_approximation hj x P (by positivity)
  choose K δ h hK_cpt hδ_pos hh_meas hh_nonneg hh_le_one hK_compl hh_int happrox using hlevel
  have hae_q : ∀ q : ℕ, ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.empiricalUStat j (h q) (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (∫ zs, h q zs ∂piProb P)) ∧
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.empiricalUStat j
        (fun zs : Fin j → Curve ↦ ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
        (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (2 * j * (P : Measure Curve).real (K q)ᶜ)) := by
    intro q
    have h1 := PaperLib.ProbabilityTheory.tendsto_empiricalUStat_ae hj hIndep hMeas hIdent
      (hh_meas q) (fun zs ↦ abs_le.mpr ⟨by linarith [hh_nonneg q zs], hh_le_one q zs⟩)
    have h2_raw := PaperLib.ProbabilityTheory.tendsto_empiricalUStat_ae hj hIndep hMeas hIdent
      (measurable_sum_indicator_compl (hK_cpt q))
      (fun zs ↦ by
        have hnn : 0 ≤ ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m) :=
          Finset.sum_nonneg fun m _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _
        have hle : ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m) ≤ 2 * j := by
          calc ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m)
              ≤ ∑ _m : Fin j, (2 : ℝ) :=
                Finset.sum_le_sum fun m _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_two) _
            _ = 2 * j := by simp [mul_comm]
        exact abs_le.mpr ⟨by linarith, hle⟩)
    have h2 : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ProbabilityTheory.empiricalUStat j
        (fun zs : Fin j → Curve ↦ ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
        (fun i : Fin n ↦ X i ω))
        atTop (𝓝 (2 * j * (P : Measure Curve).real (K q)ᶜ)) := by
      refine h2_raw.mono fun ω hω ↦ ?_
      have hint_eq := integral_sum_indicator_compl j P (hK_cpt q)
      rwa [hint_eq] at hω
    exact h1.and h2
  filter_upwards [empAchDepth_tendsto_ae hj x hIndep hMeas hIdent,
    ae_all_iff.mpr hae_q] with ω hemp hω
  have htail : ∀ {ε : ℝ}, 0 < ε → ∃ (K₀ : Set Curve) (δ₀ : ℝ) (N₁ : ℕ),
      IsCompact K₀ ∧ 0 < δ₀ ∧
      ∀ (n N₀ : ℕ) (g : ℕ → TimeGrid), j ≤ n →
        (∀ i ∈ Finset.range n, N₀ ≤ i → ∀ u ∈ K₀, dist (piecewiseLinearInterp (g i) u) u < δ₀) →
        N₁ ≤ n →
        |sampledAchDepth j n x g (fun i ↦ X i ω) - empAchDepth j n x (fun i ↦ X i ω)| <
          2 * N₀ * (j : ℝ) / n + ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    let η : ℝ := 1 / (6 * (q + 1 : ℕ) : ℝ)
    have hη_pos : 0 < η := by positivity
    rcases hω q with ⟨hu_h, hu_ind⟩
    have hev_h : ∀ᶠ n : ℕ in atTop,
        ProbabilityTheory.empiricalUStat j (h q) (fun i : Fin n ↦ X i ω) < η :=
      hu_h (gt_mem_nhds (hh_int q))
    have h2jK_lt : 2 * (j : ℝ) * (P : Measure Curve).real (K q)ᶜ < η := by
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      calc 2 * (j : ℝ) * (P : Measure Curve).real (K q)ᶜ
          < 2 * (j : ℝ) * (η / (2 * j)) := by gcongr; exact hK_compl q
        _ = η := by field_simp [hj_pos.ne']
    have hev_ind : ∀ᶠ n : ℕ in atTop,
        ProbabilityTheory.empiricalUStat j
          (fun zs : Fin j → Curve ↦ ∑ m : Fin j, (K q)ᶜ.indicator (fun _ ↦ (2 : ℝ)) (zs m))
          (fun i : Fin n ↦ X i ω) < η :=
      hu_ind (gt_mem_nhds h2jK_lt)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_h.and hev_ind)
    refine ⟨K q, δ q, N₁, hK_cpt q, hδ_pos q, fun n N₀ g hj_le_n hg hn1 ↦ ?_⟩
    rcases hN₁ n hn1 with ⟨h_lt, ind_lt⟩
    have hbd := sampledAchDepth_sub_empAchDepth_le hj hj_le_n x (hδ_pos q) (hh_nonneg q)
      hη_pos (happrox q) g hg (fun i ↦ X i ω)
    have h5eta : 5 * η < ε := by
      dsimp [η]
      have hq_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hlt5 : 5 * (1 / (6 * ((q + 1 : ℕ) : ℝ))) < 1 / ((q : ℝ) + 1) := by
        push_cast
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) hq_pos]
        linarith
      exact hlt5.trans hq
    linarith
  refine ⟨hemp, ?_, ?_⟩
  · intro g hg
    have hdiff : Tendsto
        (fun n : ℕ ↦ sampledAchDepth j n x g (fun i ↦ X i ω) -
          empAchDepth j n x (fun i ↦ X i ω))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, δ₀, N₁, hK₀_cpt, hδ₀_pos, hbd⟩ := htail (half_pos hε)
      obtain ⟨N₀, hN₀⟩ := exists_forall_mem_dist_piecewiseLinearInterp_lt hK₀_cpt hg hδ₀_pos
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((2 * (N₀ : ℝ) * (j : ℝ) + 1) / (ε / 2))
      refine ⟨max j (max N₁ (max N₂ 1)), fun n hn ↦ ?_⟩
      have hj_le_n : j ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn2 : N₂ ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hj hj_le_n)
      have htail_n := hbd n N₀ g hj_le_n
        (fun i _ hi u hu ↦ hN₀ i hi u hu) hn1
      have hfirst : 2 * (N₀ : ℝ) * (j : ℝ) / n < ε / 2 := by
        have hmul_le : (2 * (N₀ : ℝ) * (j : ℝ) + 1) / (ε / 2) ≤ n :=
          hN₂.trans (Nat.cast_le.mpr hn2)
        have hmul1 : 2 * (N₀ : ℝ) * (j : ℝ) + 1 ≤ (ε / 2) * n := by
          rw [div_le_iff₀ (half_pos hε)] at hmul_le
          linarith
        have hmul2 : 2 * (N₀ : ℝ) * (j : ℝ) < (ε / 2) * n := by linarith
        exact (div_lt_iff₀ hn_pos).mpr hmul2
      rw [Real.dist_eq, sub_zero]
      linarith
    have hsum := hdiff.add hemp
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
    ring
  · intro g hg
    have hdiff : Tendsto
        (fun n : ℕ ↦ sampledAchDepth j n x (g n) (fun i ↦ X i ω) -
          empAchDepth j n x (fun i ↦ X i ω))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₀, δ₀, N₁, hK₀_cpt, hδ₀_pos, hbd⟩ := htail (half_pos hε)
      obtain ⟨ρ, hρ_pos, hρ⟩ := exists_mesh_lt_dist_piecewiseLinearInterp_lt hK₀_cpt hδ₀_pos
      obtain ⟨N₀, hN₀⟩ := hg ρ hρ_pos
      refine ⟨max j (max N₁ N₀), fun n hn ↦ ?_⟩
      have hj_le_n : j ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have htail_n := hbd n 0 (g n) hj_le_n
        (fun i hi _ u hu ↦ hρ (g n i) (hN₀ n hn0 i (Finset.mem_range.mp hi)) u hu) hn1
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add] at htail_n
      rw [Real.dist_eq, sub_zero]
      linarith
    have hsum := hdiff.add hemp
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
    ring

/-- **Strong Consistency of Piecewise-Linear Sampled Degree-`J` ACH Depth (Theorem 3.2,
`Robust_FSD_arxiv.tex:249-254`)**: for i.i.d. random curves `X : ℕ → Ω → Curve`
with law `P`, `1 ≤ J`, and a sequence of sampling grids `g : ℕ → TimeGrid` whose mesh tends to
`0`, `sampledAchDepth J n x g (fun i ↦ X i ω) → achDepth J x P` almost surely as `n → ∞`. -/
theorem sampledAchDepth_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve))
    {g : ℕ → TimeGrid} (hg : Tendsto (fun i : ℕ ↦ (g i).mesh) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sampledAchDepth J n x g (fun i ↦ X i ω)) atTop
      (𝓝 (achDepth J x P)) :=
  (sampledAchDepth_tendsto_ae_of_single_j hJ x hIndep hMeas hIdent).mono
    fun _ hω ↦ hω.2.1 g hg

/-- **Strong Consistency of Piecewise-Linear Sampled Average ACH Depth (Theorem 3.2,
`Robust_FSD_arxiv.tex:249-254`)**: for i.i.d. random curves `X : ℕ → Ω → Curve`
with law `P`, `1 ≤ J`, and a sequence of sampling grids `g : ℕ → TimeGrid` whose mesh tends to
`0`, `avgSampledAchDepth J n x g (fun i ↦ X i ω) → avgAchDepth J x P` almost surely as `n → ∞`. -/
theorem avgSampledAchDepth_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve))
    {g : ℕ → TimeGrid} (hg : Tendsto (fun i : ℕ ↦ (g i).mesh) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ avgSampledAchDepth J n x g (fun i ↦ X i ω)) atTop
      (𝓝 (avgAchDepth J x P)) := by
  have hall : ∀ j ∈ Finset.Icc 1 (J - 1), ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ sampledAchDepth j n x g (fun i ↦ X i ω)) atTop
        (𝓝 (achDepth j x P)) :=
    fun j hj ↦ sampledAchDepth_tendsto_ae (Finset.mem_Icc.mp hj).1 x hIndep hMeas hIdent hg
  filter_upwards [sampledAchDepth_tendsto_ae hJ x hIndep hMeas hIdent hg,
    (ae_ball_iff (Finset.Icc 1 (J - 1)).countable_toSet).mpr hall] with ω hJω hω
  have hfun : (fun n : ℕ ↦ avgSampledAchDepth J n x g (fun i ↦ X i ω)) =
      fun n : ℕ ↦ (J : ℝ)⁻¹ * (sampledAchDepth J n x g (fun i ↦ X i ω) +
        ∑ j ∈ Finset.Icc 1 (J - 1), sampledAchDepth j n x g (fun i ↦ X i ω)) := by
    ext n
    rw [avgSampledAchDepth_def, avgEmpAchDepth_def, sum_Icc_top_eq hJ]
    simp_rw [← sampledAchDepth_def]
  rw [hfun, avgAchDepth_def, sum_Icc_top_eq hJ]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (J - 1), sampledAchDepth j n x g (fun i ↦ X i ω))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 (J - 1), achDepth j x P)) :=
    tendsto_finsetSum (Finset.Icc 1 (J - 1)) fun j hj ↦ hω j hj
  exact tendsto_const_nhds.mul (hJω.add hsum)

/-- **Strong Consistency of Triangular-Array Sampled Degree-`J` ACH Depth (Theorem 3.2,
`Robust_FSD_arxiv.tex:249-254`)**: for i.i.d. random curves `X : ℕ → Ω → Curve`
with law `P`, `1 ≤ J`, and a triangular array of sampling grids `g : ℕ → ℕ → TimeGrid` with
`\max_{0 ≤ i < n} (g n i).mesh → 0` as `n → ∞`,
`sampledAchDepth J n x (g n) (fun i ↦ X i ω) → achDepth J x P` almost surely as `n → ∞`. -/
theorem sampledAchDepthArray_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve))
    {g : ℕ → ℕ → TimeGrid}
    (hg : ∀ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i < n, (g n i).mesh < ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ sampledAchDepth J n x (g n) (fun i ↦ X i ω)) atTop
      (𝓝 (achDepth J x P)) :=
  (sampledAchDepth_tendsto_ae_of_single_j hJ x hIndep hMeas hIdent).mono
    fun _ hω ↦ hω.2.2 g hg

/-- **Strong Consistency of Triangular-Array Sampled Average ACH Depth (Theorem 3.2,
`Robust_FSD_arxiv.tex:249-254`)**: for i.i.d. random curves `X : ℕ → Ω → Curve`
with law `P`, `1 ≤ J`, and a triangular array of sampling grids `g : ℕ → ℕ → TimeGrid` with
`\max_{0 ≤ i < n} (g n i).mesh → 0` as `n → ∞`,
`avgSampledAchDepth J n x (g n) (fun i ↦ X i ω) → avgAchDepth J x P` almost surely as
`n → ∞`. -/
theorem avgSampledAchDepthArray_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : ProbabilityMeasure Curve}
    {J : ℕ} (hJ : 1 ≤ J) (x : Curve) {X : ℕ → Ω → Curve}
    (hIndep : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (hIdent : ∀ i, μ.map (X i) = (P : Measure Curve))
    {g : ℕ → ℕ → TimeGrid}
    (hg : ∀ ρ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i < n, (g n i).mesh < ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ avgSampledAchDepth J n x (g n) (fun i ↦ X i ω)) atTop
      (𝓝 (avgAchDepth J x P)) := by
  have hall : ∀ j ∈ Finset.Icc 1 (J - 1), ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ sampledAchDepth j n x (g n) (fun i ↦ X i ω)) atTop
        (𝓝 (achDepth j x P)) :=
    fun j hj ↦ sampledAchDepthArray_tendsto_ae (Finset.mem_Icc.mp hj).1 x hIndep hMeas hIdent hg
  filter_upwards [sampledAchDepthArray_tendsto_ae hJ x hIndep hMeas hIdent hg,
    (ae_ball_iff (Finset.Icc 1 (J - 1)).countable_toSet).mpr hall] with ω hJω hω
  have hfun : (fun n : ℕ ↦ avgSampledAchDepth J n x (g n) (fun i ↦ X i ω)) =
      fun n : ℕ ↦ (J : ℝ)⁻¹ * (sampledAchDepth J n x (g n) (fun i ↦ X i ω) +
        ∑ j ∈ Finset.Icc 1 (J - 1), sampledAchDepth j n x (g n) (fun i ↦ X i ω)) := by
    ext n
    rw [avgSampledAchDepth_def, avgEmpAchDepth_def, sum_Icc_top_eq hJ]
    simp_rw [← sampledAchDepth_def]
  rw [hfun, avgAchDepth_def, sum_Icc_top_eq hJ]
  have hsum : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (J - 1), sampledAchDepth j n x (g n) (fun i ↦ X i ω))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 (J - 1), achDepth j x P)) :=
    tendsto_finsetSum (Finset.Icc 1 (J - 1)) fun j hj ↦ hω j hj
  exact tendsto_const_nhds.mul (hJω.add hsum)

end Papers.arxiv_1910_04085

end
