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

public import Papers.arxiv_1910_04085.Kernel

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Theoretical Properties of the Population ACH Functional Depth

This module establishes the analytical and topological properties of the degree-`J` population ACH
depth `achDepth` (`D_J`) and average ACH depth `avgAchDepth`
(`\bar{D}_J`) from Staerman, Mozharovskyi, and Clémençon (`arXiv:1910.04085v2`):

- **Vanishing at infinity** (`tendsto_achDepth_atTop_norm`,
  `tendsto_avgAchDepth_atTop_norm`,
  `vanishesAtInfinityDepth_achDepth`,
  `vanishesAtInfinityDepth_avgAchDepth`): convergence to `0 = \inf_x D(x, P)` as
  `‖z‖_∞ → ∞` (Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`).
- **Continuity in the query curve `x`** (`continuous_achDepth_curve`,
  `continuous_avgAchDepth_curve`, `isContinuousInCurveDepth_achDepth`,
  `isContinuousInCurveDepth_avgAchDepth`): uniform-norm continuity of `x ↦ D(x, P)`
  for all `J ≥ 1` (Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`).
- **Pointwise continuity in `P` at non-atomic measures**
  (`isContinuousAtMeasureDepth_achDepth`,
  `isContinuousAtMeasureDepth_avgAchDepth`): weak/Lévy-Prokhorov continuity at
  every non-atomic probability measure `P₀` for all `J ≥ 1`
  (Proposition 3.1 repaired, `Robust_FSD_arxiv.tex:227-228`).
- **Non-degeneracy for `J ≥ 2`** (`achDepth_pos_of_two_le`,
  `avgAchDepth_pos_of_two_le`, `isNonDegenerateDepth_achDepth`,
  `isNonDegenerateDepth_avgAchDepth`): strict inequality
  `\inf_x D(x, P) < \sup_x D(x, P)` for every non-atomic `P` when `2 ≤ J` (Proposition 3.1
  repaired, `Robust_FSD_arxiv.tex:227-228`).

## Source correspondence

Source: `Robust_FSD_arxiv.tex` (`arXiv:1910.04085v2`).

- Proposition 3.1, Appendix A.1.2 (`Vanishing at infinity`), Appendix A.2: all
  positive depth properties proved in this module.

## Formalization Notes

See `README.md#formalization-notes` for why non-degeneracy requires `2 ≤ J` and pointwise
Lévy-Prokhorov continuity in `P` requires non-atomicity `NullSingletonClass (P₀ : Measure Curve)`.
-/

public section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1910_04085

/-! ### Vanishing at Infinity (Proposition 3.1) -/

private lemma volumeReal_hullGraphBody_le_box {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve)
    {M : ℝ} (hM : 0 ≤ M) (hxs : ∀ k : Fin j, ‖xs k‖ ≤ M) :
    volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * M := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.finTwoMeasurableEquiv.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M)
  have hB_cpt : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_planePt
  have hB_conv : Convex ℝ B := by
    rintro p ⟨⟨t₁, y₁⟩, ⟨ht₁, hy₁⟩, rfl⟩ q ⟨⟨t₂, y₂⟩, ⟨ht₂, hy₂⟩, rfl⟩ a b ha hb hab
    refine ⟨(a * t₁ + b * t₂, a * y₁ + b * y₂), ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_Icc] at ht₁ ht₂ ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.mem_Icc] at hy₁ hy₂ ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    · ext i
      fin_cases i <;> simp
  have hsub : (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B := by
    rw [coe_hullGraphBody]
    refine convexHull_min ?_ hB_conv
    intro p hp
    rw [hullGraphSet_def, Set.mem_iUnion] at hp
    obtain ⟨k, hp_k⟩ := hp
    obtain ⟨t, h0, h1⟩ := (mem_curveGraph_iff (xs k) p).mp hp_k
    have hnorm : |xs k t| ≤ M := by
      simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (xs k) t).trans (hxs k)
    refine ⟨((t : ℝ), xs k t), ⟨t.2, abs_le.mp hnorm⟩, ?_⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  have hpre : B = EuclideanSpace.finTwoMeasurableEquiv ⁻¹'
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
    ext p
    simp only [B, Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨q, hq, hpq⟩ ↦ hpq ▸ by simpa using hq,
      fun hp ↦ ⟨EuclideanSpace.finTwoMeasurableEquiv p, hp,
        EuclideanSpace.finTwoMeasurableEquiv.symm_apply_apply p⟩⟩
  have hvol_B : volume.real B = 2 * M := by
    rw [Measure.real, hpre, EuclideanSpace.measurePreserving_finTwoMeasurableEquiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_mul, ENNReal.toReal_one, one_mul, ENNReal.toReal_ofReal (by linarith),
      sub_neg_eq_add, two_mul]
  exact (measureReal_mono hsub hB_cpt.measure_ne_top).trans_eq hvol_B

private lemma tendsto_achKernel_atTop_norm {j : ℕ} (hj : 1 ≤ j) (xs : Fin j → Curve) :
    Tendsto (fun z : Curve ↦ achKernel j z xs) (Filter.comap norm atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max 1 (Finset.univ.sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ (fun k : Fin j ↦ ‖xs k‖))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hxs_le : ∀ k : Fin j, ‖xs k‖ ≤ M := fun k ↦
    (Finset.le_sup' (fun i : Fin j ↦ ‖xs i‖) (Finset.mem_univ k)).trans (le_max_right _ _)
  have hnum_le : volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) ≤ 2 * M :=
    volumeReal_hullGraphBody_le_box hj xs hM_pos.le hxs_le
  refine Filter.mem_comap.mpr ⟨Set.Ici (3 * M + 4 * M / ε + 1), Filter.Ici_mem_atTop _, ?_⟩
  intro z hz
  rw [Set.mem_preimage, Set.mem_Ici] at hz
  change dist (achKernel j z xs) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (achKernel_nonneg j z xs)]
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, Set.mem_univ _⟩
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_univ.exists_isMaxOn hne (continuous_abs.comp z.continuous).continuousOn
  have hnorm_z : ‖z‖ ≤ |z t₀| := by
    rw [ContinuousMap.norm_le _ (abs_nonneg (z t₀))]
    intro t
    simpa [Real.norm_eq_abs] using ht₀_max (Set.mem_univ t)
  have hzt₀ : 3 * M + 4 * M / ε + 1 ≤ |z t₀| := hz.trans hnorm_z
  let tZero : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let tOne : Set.Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let k₀ : Fin j := ⟨0, hj⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := planePt 0 (xs k₀ tZero)
  let p₁ : EuclideanSpace ℝ (Fin 2) := planePt 1 (xs k₀ tOne)
  let p₂ : EuclideanSpace ℝ (Fin 2) := planePt (t₀ : ℝ) (z t₀)
  have htri_sub : convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      (hullGraphBody (Nat.succ_pos j) (appendCurve xs z) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_hullGraphBody, hullGraphSet_appendCurve, hullGraphSet_def]
    refine convexHull_mono ?_
    rintro q (rfl | rfl | rfl)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k₀, planePt_mem_curveGraph (xs k₀) tZero⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨k₀, planePt_mem_curveGraph (xs k₀) tOne⟩)
    · exact Or.inr (planePt_mem_curveGraph z t₀)
  have hp0_le : |xs k₀ tZero| ≤ M := by
    simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (xs k₀) tZero).trans (hxs_le k₀)
  have hp1_le : |xs k₀ tOne| ≤ M := by
    simpa [Real.norm_eq_abs] using (ContinuousMap.norm_coe_le_norm (xs k₀) tOne).trans (hxs_le k₀)
  have ht0_0 : 0 ≤ (t₀ : ℝ) := t₀.2.1
  have ht0_1 : (t₀ : ℝ) ≤ 1 := t₀.2.2
  have hdet_lb : 4 * M / ε + 1 ≤
      |(p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)| := by
    simp only [p₀, p₁, p₂, planePt_zero, planePt_one, sub_zero, one_mul]
    have hrem : |xs k₀ tZero + (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)| ≤ 3 * M := by
      calc |xs k₀ tZero + (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)|
          ≤ |xs k₀ tZero| + |(t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)| := abs_add_le _ _
        _ = |xs k₀ tZero| + |(t₀ : ℝ)| * |xs k₀ tOne - xs k₀ tZero| := by rw [abs_mul]
        _ ≤ M + 1 * (|xs k₀ tOne| + |xs k₀ tZero|) := by
            gcongr
            · rw [abs_of_nonneg ht0_0]
              exact ht0_1
            · exact abs_sub _ _
        _ ≤ M + 1 * (M + M) := by gcongr
        _ = 3 * M := by ring
    have hrev : |z t₀| - |xs k₀ tZero + (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)| ≤
        |z t₀ - xs k₀ tZero - (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)| := by
      have h := abs_sub_abs_le_abs_sub (z t₀) (xs k₀ tZero + (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero))
      rwa [show z t₀ - (xs k₀ tZero + (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero)) =
        z t₀ - xs k₀ tZero - (t₀ : ℝ) * (xs k₀ tOne - xs k₀ tZero) by ring] at h
    linarith
  have hden_lb : 2 * M / ε + 1 / 2 ≤
      volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs z) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    calc 2 * M / ε + 1 / 2
        = (4 * M / ε + 1) / 2 := by ring
      _ ≤ volume.real (convexHull ℝ ({p₀, p₁, p₂} : Set (EuclideanSpace ℝ (Fin 2)))) := by
          rw [EuclideanSpace.volumeReal_convexHull_triple]
          exact div_le_div_of_nonneg_right hdet_lb zero_le_two
      _ ≤ volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs z) :
            Set (EuclideanSpace ℝ (Fin 2))) :=
          measureReal_mono htri_sub
            (hullGraphBody (Nat.succ_pos j) (appendCurve xs z)).isCompact.measure_ne_top
  have hden_pos : 0 < 2 * M / ε + 1 / 2 := by positivity
  rw [achKernel_def, dite_eq_left hj]
  calc volume.real (hullGraphBody hj xs : Set (EuclideanSpace ℝ (Fin 2))) /
        volume.real (hullGraphBody (Nat.succ_pos j) (appendCurve xs z) :
          Set (EuclideanSpace ℝ (Fin 2)))
      ≤ (2 * M) / (2 * M / ε + 1 / 2) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_lb
    _ < (2 * M) / (2 * M / ε) := by
        gcongr
        linarith
    _ = ε := by
        field_simp [hM_pos.ne', hε.ne']

/-- For `1 ≤ J`, `achDepth J z P → 0` as `‖z‖ → ∞`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem tendsto_achDepth_atTop_norm {J : ℕ} (hJ : 1 ≤ J) (P : ProbabilityMeasure Curve) :
    Tendsto (fun z : Curve ↦ achDepth J z P) (Filter.comap norm atTop) (𝓝 0) := by
  have hzero : (𝓝 (0 : ℝ)) = 𝓝 (∫ _xs : Fin J → Curve, (0 : ℝ) ∂piProb P) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun z ↦ (measurable_achKernel J z).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ae_of_all _ fun xs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_achKernel_le_one J z xs)
    (integrable_const 1)
    (ae_of_all _ fun xs ↦ tendsto_achKernel_atTop_norm hJ xs)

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

/-- For `1 ≤ J`, `avgAchDepth J z P → 0` as `‖z‖ → ∞`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem tendsto_avgAchDepth_atTop_norm {J : ℕ} (hJ : 1 ≤ J) (P : ProbabilityMeasure Curve) :
    Tendsto (fun z : Curve ↦ avgAchDepth J z P) (Filter.comap norm atTop) (𝓝 0) := by
  have hfun : (fun z : Curve ↦ avgAchDepth J z P) =
      fun z : Curve ↦
        (J : ℝ)⁻¹ * (achDepth J z P + ∑ j ∈ Finset.Icc 1 (J - 1), achDepth j z P) := by
    ext z
    rw [avgAchDepth_def, sum_Icc_top_eq hJ]
  rw [hfun]
  have hsum : Tendsto (fun z : Curve ↦ ∑ j ∈ Finset.Icc 1 (J - 1), achDepth j z P)
      (Filter.comap norm atTop) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Icc 1 (J - 1)) fun j hj ↦
      tendsto_achDepth_atTop_norm (Finset.mem_Icc.mp hj).1 P
  simpa using tendsto_const_nhds.mul ((tendsto_achDepth_atTop_norm hJ P).add hsum)

private lemma neBot_comap_norm_atTop_curve :
    (Filter.comap (norm : Curve → ℝ) atTop).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
  let z : Curve := ContinuousMap.const (Set.Icc (0 : ℝ) 1) (max R 0)
  have hnorm : R ≤ ‖z‖ := by
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have hle : |z ⟨0, h0⟩| ≤ ‖z‖ := ContinuousMap.norm_coe_le_norm z ⟨0, h0⟩
    simp only [z, ContinuousMap.const_apply] at hle
    exact (le_max_left R 0).trans ((le_abs_self _).trans hle)
  exact ⟨z, hR ‖z‖ hnorm⟩

/-- For `1 ≤ J`, the infimum of `achDepth J · P` over `Curve` is `0`. -/
theorem sInf_range_achDepth {J : ℕ} (hJ : 1 ≤ J) (P : ProbabilityMeasure Curve) :
    sInf (Set.range fun x : Curve ↦ achDepth J x P) = 0 := by
  have hne : (Set.range fun x : Curve ↦ achDepth J x P).Nonempty := ⟨achDepth J 0 P, 0, rfl⟩
  have hbdd : BddBelow (Set.range fun x : Curve ↦ achDepth J x P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact achDepth_nonneg J x P
  refine le_antisymm ?_ (le_csInf hne fun y hy ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have : (Filter.comap (norm : Curve → ℝ) atTop).NeBot := neBot_comap_norm_atTop_curve
    have hev : ∀ᶠ z : Curve in Filter.comap norm atTop, achDepth J z P < ε :=
      (tendsto_achDepth_atTop_norm hJ P) (Iio_mem_nhds hε)
    obtain ⟨z, hz⟩ := hev.exists
    exact (csInf_le hbdd (Set.mem_range_self z)).trans hz.le
  · rcases hy with ⟨x, rfl⟩
    exact achDepth_nonneg J x P

/-- For `1 ≤ J`, the infimum of `avgAchDepth J · P` over `Curve` is `0`. -/
theorem sInf_range_avgAchDepth {J : ℕ} (hJ : 1 ≤ J) (P : ProbabilityMeasure Curve) :
    sInf (Set.range fun x : Curve ↦ avgAchDepth J x P) = 0 := by
  have hne : (Set.range fun x : Curve ↦ avgAchDepth J x P).Nonempty :=
    ⟨avgAchDepth J 0 P, 0, rfl⟩
  have hbdd : BddBelow (Set.range fun x : Curve ↦ avgAchDepth J x P) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact avgAchDepth_nonneg J x P
  refine le_antisymm ?_ (le_csInf hne fun y hy ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have : (Filter.comap (norm : Curve → ℝ) atTop).NeBot := neBot_comap_norm_atTop_curve
    have hev : ∀ᶠ z : Curve in Filter.comap norm atTop, avgAchDepth J z P < ε :=
      (tendsto_avgAchDepth_atTop_norm hJ P) (Iio_mem_nhds hε)
    obtain ⟨z, hz⟩ := hev.exists
    exact (csInf_le hbdd (Set.mem_range_self z)).trans hz.le
  · rcases hy with ⟨x, rfl⟩
    exact avgAchDepth_nonneg J x P

/-- `achDepth J` satisfies `VanishesAtInfinityDepth` for all `1 ≤ J`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem vanishesAtInfinityDepth_achDepth {J : ℕ} (hJ : 1 ≤ J) :
    VanishesAtInfinityDepth (achDepth J) := by
  rw [vanishesAtInfinityDepth_def]
  intro P _
  rw [sInf_range_achDepth hJ P]
  exact tendsto_achDepth_atTop_norm hJ P

/-- `avgAchDepth J` satisfies `VanishesAtInfinityDepth` for all `1 ≤ J`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem vanishesAtInfinityDepth_avgAchDepth {J : ℕ} (hJ : 1 ≤ J) :
    VanishesAtInfinityDepth (avgAchDepth J) := by
  rw [vanishesAtInfinityDepth_def]
  intro P _
  rw [sInf_range_avgAchDepth hJ P]
  exact tendsto_avgAchDepth_atTop_norm hJ P

/-! ### Continuity in the Query Curve `x` (Proposition 3.1) -/

/-- Continuity of `x ↦ achDepth J x P` with respect to `‖·‖_∞`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem continuous_achDepth_curve (J : ℕ) (P : ProbabilityMeasure Curve) :
    Continuous (fun x : Curve ↦ achDepth J x P) := by
  simp_rw [achDepth_def]
  refine MeasureTheory.continuous_of_dominated
    (fun x ↦ (measurable_achKernel J x).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun xs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_achKernel_le_one J x xs)
    (integrable_const 1)
    (ae_of_all _ fun xs ↦ continuous_achKernel_curve J xs)

/-- Continuity of `x ↦ avgAchDepth J x P` with respect to `‖·‖_∞`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem continuous_avgAchDepth_curve (J : ℕ) (P : ProbabilityMeasure Curve) :
    Continuous (fun x : Curve ↦ avgAchDepth J x P) := by
  have hfun : (fun x : Curve ↦ avgAchDepth J x P) =
      fun x : Curve ↦ (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j x P := by
    ext x
    exact avgAchDepth_def J x P
  rw [hfun]
  refine continuous_const.mul ?_
  have hsum : (fun x : Curve ↦ ∑ j ∈ Finset.Icc 1 J, achDepth j x P) =
      ∑ j ∈ Finset.Icc 1 J, (fun x : Curve ↦ achDepth j x P) := by
    ext x
    simp
  rw [hsum]
  exact Finset.sum_induction _ (fun f : Curve → ℝ ↦ Continuous f)
    (fun _ _ ha hb ↦ ha.add hb) continuous_const fun j _ ↦ continuous_achDepth_curve j P

/-- `achDepth J` satisfies `IsContinuousInCurveDepth` for every `J : ℕ`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isContinuousInCurveDepth_achDepth (J : ℕ) :
    IsContinuousInCurveDepth (achDepth J) := by
  rw [isContinuousInCurveDepth_def]
  intro P _
  exact continuous_achDepth_curve J P

/-- `avgAchDepth J` satisfies `IsContinuousInCurveDepth` for every `J : ℕ`
(Proposition 3.1, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isContinuousInCurveDepth_avgAchDepth (J : ℕ) :
    IsContinuousInCurveDepth (avgAchDepth J) := by
  rw [isContinuousInCurveDepth_def]
  intro P _
  exact continuous_avgAchDepth_curve J P

/-! ### Pointwise Continuity in `P` at Non-Atomic Measures (Proposition 3.1) -/

private lemma piProb_compl_pi_le {j : ℕ} (P : ProbabilityMeasure Curve)
    {K : Set Curve} (hK : IsCompact K) {δ : ℝ} (hδ : (P : Measure Curve).real Kᶜ ≤ δ) :
    (piProb P : Measure (Fin j → Curve)).real (Set.univ.pi (fun _ : Fin j ↦ K))ᶜ ≤ j * δ := by
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hsub : (Set.univ.pi (fun _ : Fin j ↦ K))ᶜ ⊆
      ⋃ i : Fin j, {zs : Fin j → Curve | zs i ∈ Kᶜ} := by
    intro zs hzs
    rw [Set.mem_compl_iff, Set.mem_pi] at hzs
    push Not at hzs
    obtain ⟨i, _, hi⟩ := hzs
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hmeasure_cyl : ∀ i : Fin j,
      (piProb P : Measure (Fin j → Curve)).real {zs : Fin j → Curve | zs i ∈ Kᶜ} =
        (P : Measure Curve).real Kᶜ := by
    intro i
    have hpre : {zs : Fin j → Curve | zs i ∈ Kᶜ} =
        Set.univ.pi (Function.update (fun _ : Fin j ↦ Set.univ) i Kᶜ) := by
      ext zs
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · intro h k
        by_cases hk : k = i
        · subst hk
          simpa using h
        · simp [Function.update_of_ne hk]
      · intro h
        have hi := h i
        simpa using hi
    rw [Measure.real, hpre, piProb_def, Measure.pi_pi]
    have hprod : ∏ k : Fin j, (P : Measure Curve)
        (Function.update (fun _ : Fin j ↦ Set.univ) i Kᶜ k) =
        (P : Measure Curve) Kᶜ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          (P : Measure Curve) (Function.update (fun _ : Fin j ↦ Set.univ) i Kᶜ k) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1, measure_univ]
      rw [hrest, mul_one]
    rw [hprod, ← Measure.real]
  calc (piProb P : Measure (Fin j → Curve)).real (Set.univ.pi (fun _ : Fin j ↦ K))ᶜ
      ≤ (piProb P : Measure (Fin j → Curve)).real
          (⋃ i : Fin j, {zs : Fin j → Curve | zs i ∈ Kᶜ}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i : Fin j, (piProb P : Measure (Fin j → Curve)).real
          {zs : Fin j → Curve | zs i ∈ Kᶜ} :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin j, (P : Measure Curve).real Kᶜ :=
        Finset.sum_congr rfl fun i _ ↦ hmeasure_cyl i
    _ ≤ ∑ _i : Fin j, δ := Finset.sum_le_sum fun _ _ ↦ hδ
    _ = j * δ := by simp

private noncomputable def consCurve {j : ℕ} (y : Curve) (ys : Fin j → Curve) :
    Fin (j + 1) → Curve :=
  Fin.insertNth 0 y ys

private lemma continuous_consCurve (j : ℕ) :
    Continuous (fun q : Curve × (Fin j → Curve) ↦ consCurve q.1 q.2) := by
  refine continuous_pi fun k ↦ ?_
  refine Fin.cases ?_ ?_ k
  · exact continuous_fst
  · intro i
    exact (continuous_apply i).comp continuous_snd

private lemma integral_piProb_succ {j : ℕ} (P : ProbabilityMeasure Curve)
    {φ : (Fin (j + 1) → Curve) → ℝ} (hφ_cont : Continuous φ) {M : ℝ}
    (hφ_bdd : ∀ zs, |φ zs| ≤ M) :
    ∫ zs : Fin (j + 1) → Curve, φ zs ∂piProb P =
      ∫ y : Curve, (∫ ys : Fin j → Curve, φ (consCurve y ys) ∂piProb P)
        ∂(P : Measure Curve) := by
  let μ : Fin (j + 1) → Measure Curve := fun _ ↦ (P : Measure Curve)
  have heq : ∫ zs : Fin (j + 1) → Curve, φ zs ∂piProb P =
      ∫ q : Curve × (Fin j → Curve), φ (consCurve q.1 q.2)
        ∂((P : Measure Curve).prod (piProb P : Measure (Fin j → Curve))) := by
    rw [piProb_def, ← ((measurePreserving_piFinSuccAbove μ 0).symm).integral_comp']
    rfl
  rw [heq]
  have hint : Integrable (fun q : Curve × (Fin j → Curve) ↦ φ (consCurve q.1 q.2))
      ((P : Measure Curve).prod (piProb P : Measure (Fin j → Curve))) :=
    Integrable.of_bound
      (hφ_cont.comp (continuous_consCurve j)).aestronglyMeasurable
      M (ae_of_all _ fun q ↦ hφ_bdd _)
  exact integral_prod _ hint

private lemma tendsto_integral_piProb_of_tendsto :
    ∀ {j : ℕ} {Qs : ℕ → ProbabilityMeasure Curve} {P₀ : ProbabilityMeasure Curve},
      Tendsto Qs atTop (𝓝 P₀) →
      ∀ {φ : (Fin j → Curve) → ℝ}, Continuous φ → (∃ C : ℝ, ∀ zs, |φ zs| ≤ C) →
      Tendsto (fun n ↦ ∫ zs, φ zs ∂piProb (Qs n)) atTop (𝓝 (∫ zs, φ zs ∂piProb P₀))
  | 0, Qs, P₀, _, φ, _, _ => by
      have hconst : ∀ P : ProbabilityMeasure Curve,
          ∫ zs : Fin 0 → Curve, φ zs ∂piProb P = φ (fun i ↦ i.elim0) := fun P ↦ by
        have heq : φ = fun _ : Fin 0 → Curve ↦ φ (fun i ↦ i.elim0) :=
          funext fun zs ↦ congrArg φ (Subsingleton.elim _ _)
        rw [heq]
        simp
      simp_rw [hconst]
      exact tendsto_const_nhds
  | j + 1, Qs, P₀, hQs, φ, hφ_cont, ⟨C, hφ_bdd⟩ => by
      let M : ℝ := max C 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have hφ_M : ∀ zs, |φ zs| ≤ M := fun zs ↦ (hφ_bdd zs).trans (le_max_left C 1)
      let ψ : ProbabilityMeasure Curve → Curve → ℝ := fun P y ↦
        ∫ ys : Fin j → Curve, φ (consCurve y ys) ∂piProb P
      have hψ_cont : ∀ P : ProbabilityMeasure Curve, Continuous (ψ P) := fun P ↦
        MeasureTheory.continuous_of_dominated
          (fun y ↦ (hφ_cont.comp ((continuous_consCurve j).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          (fun y ↦ ae_of_all _ fun ys ↦ hφ_M _)
          (integrable_const M)
          (ae_of_all _ fun ys ↦ hφ_cont.comp ((continuous_consCurve j).comp
            (continuous_id.prodMk continuous_const)))
      have hψ_bdd : ∀ (P : ProbabilityMeasure Curve) (y : Curve), |ψ P y| ≤ M := fun P y ↦
        calc |ψ P y|
            ≤ ∫ ys, |φ (consCurve y ys)| ∂piProb P := abs_integral_le_integral_abs
          _ ≤ ∫ _ys, M ∂piProb P := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const M) (ae_of_all _ fun ys ↦ hφ_M _)
          _ = M := by simp
      let ψ₀_bcf : BoundedContinuousFunction Curve ℝ :=
        { toFun := ψ P₀
          continuous_toFun := hψ_cont P₀
          map_bounded' := ⟨2 * M, fun y₁ y₂ ↦ by
            have h1 := abs_le.mp (hψ_bdd P₀ y₁)
            have h2 := abs_le.mp (hψ_bdd P₀ y₂)
            rw [Real.dist_eq, abs_le]
            exact ⟨by linarith, by linarith⟩⟩ }
      have hweak : Tendsto (fun n ↦ ∫ y, ψ P₀ y ∂(Qs n : Measure Curve)) atTop
          (𝓝 (∫ y, ψ P₀ y ∂(P₀ : Measure Curve))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQs ψ₀_bcf
      have hdiff_tendsto :
          Tendsto (fun n ↦ ∫ y, (ψ (Qs n) y - ψ P₀ y) ∂(Qs n : Measure Curve)) atTop (𝓝 0) := by
        classical
        rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := ε / (30 * M * (j + 1))
        have hδ_pos : 0 < δ := by positivity
        let S : Set (ProbabilityMeasure Curve) := insert P₀ (Set.range Qs)
        have hS_cpt : IsCompact S := hQs.isCompact_insert_range
        have hS_cl : closure S = S := hS_cpt.isClosed.closure_eq
        have hS_tight : IsTightMeasureSet
            {((μ : ProbabilityMeasure Curve) : Measure Curve) | μ ∈ S} :=
          isTightMeasureSet_of_isCompact_closure (by rwa [hS_cl])
        obtain ⟨K, hK_cpt, hK_meas⟩ :=
          (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hS_tight)
            (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
        have hP₀_compl : (P₀ : Measure Curve).real Kᶜ ≤ δ := by
          have h := hK_meas (P₀ : Measure Curve) ⟨P₀, Set.mem_insert P₀ _, rfl⟩
          exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le h
        have hQs_compl : ∀ n : ℕ, (Qs n : Measure Curve).real Kᶜ ≤ δ := fun n ↦ by
          have h := hK_meas (Qs n : Measure Curve)
            ⟨Qs n, Set.mem_insert_of_mem P₀ (Set.mem_range_self n), rfl⟩
          exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le h
        let KJ : Set (Fin j → Curve) := Set.univ.pi (fun _ : Fin j ↦ K)
        have hKJ_cpt : IsCompact KJ := isCompact_univ_pi fun _ ↦ hK_cpt
        have hP₀_pi : (piProb P₀ : Measure (Fin j → Curve)).real KJᶜ ≤ j * δ :=
          piProb_compl_pi_le P₀ hK_cpt hP₀_compl
        have hQs_pi : ∀ n : ℕ, (piProb (Qs n) : Measure (Fin j → Curve)).real KJᶜ ≤ j * δ :=
          fun n ↦ piProb_compl_pi_le (Qs n) hK_cpt (hQs_compl n)
        have huc : UniformContinuousOn
            (fun q : Curve × (Fin j → Curve) ↦ φ (consCurve q.1 q.2)) (K ×ˢ KJ) :=
          (hK_cpt.prod hKJ_cpt).uniformContinuousOn_of_continuous
            (hφ_cont.comp (continuous_consCurve j)).continuousOn
        obtain ⟨r, hr_pos, hr⟩ :=
          Metric.uniformContinuousOn_iff.mp huc (ε / 15) (by positivity)
        obtain ⟨T_set, hT_fin, hT_cov⟩ :=
          Metric.totallyBounded_iff.mp hK_cpt.totallyBounded (r / 2) (by positivity)
        let pick : Curve → Curve := fun y' ↦
          if h : (K ∩ Metric.ball y' (r / 2)).Nonempty then h.some else y'
        let T : Finset Curve :=
          (hT_fin.toFinset.filter (fun y' ↦ (K ∩ Metric.ball y' (r / 2)).Nonempty)).image pick
        have hT_sub : ∀ {y : Curve}, y ∈ T → y ∈ K := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨y', hy', rfl⟩
          have hne : (K ∩ Metric.ball y' (r / 2)).Nonempty := (Finset.mem_filter.mp hy').2
          simp only [pick, dite_eq_left hne]
          exact hne.some_mem.1
        have hT_cov' : ∀ y ∈ K, ∃ y' ∈ T, dist y y' < r := by
          intro y hyK
          have hy_mem := hT_cov hyK
          simp only [Set.mem_iUnion, exists_prop] at hy_mem
          rcases hy_mem with ⟨y', hy'T, hyy'⟩
          have hne : (K ∩ Metric.ball y' (r / 2)).Nonempty := ⟨y, hyK, hyy'⟩
          refine ⟨pick y', Finset.mem_image.mpr
            ⟨y', Finset.mem_filter.mpr ⟨hT_fin.mem_toFinset.mpr hy'T, hne⟩, rfl⟩, ?_⟩
          simp only [pick, dite_eq_left hne]
          have hball : dist hne.some y' < r / 2 := hne.some_mem.2
          have hyy'' : dist y y' < r / 2 := hyy'
          calc dist y hne.some
              ≤ dist y y' + dist y' hne.some := dist_triangle y y' hne.some
            _ = dist y y' + dist hne.some y' := by rw [dist_comm y' hne.some]
            _ < r / 2 + r / 2 := add_lt_add hyy'' hball
            _ = r := add_halves r
        have hcenter : ∀ y ∈ T, Tendsto (fun n ↦ ψ (Qs n) y) atTop (𝓝 (ψ P₀ y)) := fun y _ ↦
          tendsto_integral_piProb_of_tendsto hQs
            (hφ_cont.comp ((continuous_consCurve j).comp
              (continuous_const.prodMk continuous_id)))
            ⟨M, fun ys ↦ hφ_M _⟩
        have hcenter_ev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ T, |ψ (Qs n) y - ψ P₀ y| < ε / 15 := by
          have hall : ∀ y ∈ T, ∀ᶠ n : ℕ in atTop, |ψ (Qs n) y - ψ P₀ y| < ε / 15 :=
            fun y hy ↦ by
              simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hcenter y hy) (ε / 15)
                (by positivity)
          exact (eventually_all_finset T).mpr hall
        obtain ⟨N, hN⟩ := eventually_atTop.mp hcenter_ev
        have hmod : ∀ (P : ProbabilityMeasure Curve),
            (piProb P : Measure (Fin j → Curve)).real KJᶜ ≤ j * δ →
            ∀ {y y' : Curve}, y ∈ K → y' ∈ K → dist y y' < r →
            |ψ P y - ψ P y'| ≤ ε / 15 + 2 * M * (j * δ) := by
          intro P hP_pi y y' hyK hy'K hyy'
          have hint_y : Integrable (fun ys : Fin j → Curve ↦ φ (consCurve y ys))
              (piProb P) :=
            Integrable.of_bound
              (hφ_cont.comp ((continuous_consCurve j).comp
                (continuous_const.prodMk continuous_id))).aestronglyMeasurable
              M (ae_of_all _ fun ys ↦ hφ_M _)
          have hint_y' : Integrable (fun ys : Fin j → Curve ↦ φ (consCurve y' ys))
              (piProb P) :=
            Integrable.of_bound
              (hφ_cont.comp ((continuous_consCurve j).comp
                (continuous_const.prodMk continuous_id))).aestronglyMeasurable
              M (ae_of_all _ fun ys ↦ hφ_M _)
          have hint_ind : Integrable (KJᶜ.indicator (fun _ : Fin j → Curve ↦ (2 * M : ℝ)))
              (piProb P) :=
            (integrable_indicator_iff hKJ_cpt.measurableSet.compl).mpr
              (integrable_const (2 * M)).integrableOn
          calc |ψ P y - ψ P y'|
              = |∫ ys, (φ (consCurve y ys) - φ (consCurve y' ys)) ∂piProb P| := by
                rw [← integral_sub hint_y hint_y']
            _ ≤ ∫ ys, |φ (consCurve y ys) - φ (consCurve y' ys)| ∂piProb P :=
                abs_integral_le_integral_abs
            _ ≤ ∫ ys, (ε / 15 + KJᶜ.indicator (fun _ ↦ (2 * M : ℝ)) ys) ∂piProb P := by
                refine integral_mono (hint_y.sub hint_y').abs
                  ((integrable_const (ε / 15)).add hint_ind) fun ys ↦ ?_
                by_cases hys : ys ∈ KJ
                · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hys), add_zero]
                  have hdist_prod : dist (y, ys) (y', ys) < r := by
                    rw [Prod.dist_eq]
                    exact max_lt hyy' (by simp [hr_pos])
                  have h1 : (y, ys) ∈ K ×ˢ KJ := ⟨hyK, hys⟩
                  have h2 : (y', ys) ∈ K ×ˢ KJ := ⟨hy'K, hys⟩
                  exact (by simpa [Real.dist_eq] using hr (y, ys) h1 (y', ys) h2 hdist_prod :
                    |φ (consCurve y ys) - φ (consCurve y' ys)| < ε / 15).le
                · rw [Set.indicator_of_mem hys]
                  have hdiff2 : |φ (consCurve y ys) - φ (consCurve y' ys)| ≤ 2 * M :=
                    calc |φ (consCurve y ys) - φ (consCurve y' ys)|
                        ≤ |φ (consCurve y ys)| + |φ (consCurve y' ys)| :=
                          abs_sub _ _
                      _ ≤ M + M := add_le_add (hφ_M _) (hφ_M _)
                      _ = 2 * M := (two_mul M).symm
                  linarith
            _ = ε / 15 + 2 * M * (piProb P : Measure (Fin j → Curve)).real KJᶜ := by
                rw [integral_add (integrable_const (ε / 15)) hint_ind, integral_const,
                  integral_indicator hKJ_cpt.measurableSet.compl, integral_const]
                simp [mul_comm]
            _ ≤ ε / 15 + 2 * M * (j * δ) := by gcongr
        refine ⟨N, fun n hn ↦ ?_⟩
        have hunif_K : ∀ y ∈ K, |ψ (Qs n) y - ψ P₀ y| ≤ ε / 3 := by
          intro y hyK
          obtain ⟨y', hy'T, hyy'⟩ := hT_cov' y hyK
          have hy'K : y' ∈ K := hT_sub hy'T
          have hm1 := hmod (Qs n) (hQs_pi n) hyK hy'K hyy'
          have hm2 := hmod P₀ hP₀_pi hyK hy'K hyy'
          have hc := hN n hn y' hy'T
          have hj_le : (j : ℝ) ≤ j + 1 := by linarith
          have h2Mjδ : 2 * M * (j * δ) ≤ ε / 15 := by
            calc 2 * M * (j * δ)
                ≤ 2 * M * ((j + 1 : ℝ) * (ε / (30 * M * (j + 1)))) := by gcongr
              _ = ε / 15 := by
                  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
                  field_simp [hM_pos.ne', hj1]
                  ring
          have htri : |ψ (Qs n) y - ψ P₀ y| ≤
              |ψ (Qs n) y - ψ (Qs n) y'| + |ψ (Qs n) y' - ψ P₀ y'| + |ψ P₀ y - ψ P₀ y'| := by
            have h1 := abs_sub_le (ψ (Qs n) y) (ψ (Qs n) y') (ψ P₀ y)
            have h2 := abs_sub_le (ψ (Qs n) y') (ψ P₀ y') (ψ P₀ y)
            rw [abs_sub_comm (ψ P₀ y') (ψ P₀ y)] at h2
            linarith
          linarith
        have hint1 : Integrable (ψ (Qs n)) (Qs n : Measure Curve) :=
          Integrable.of_bound (hψ_cont (Qs n)).aestronglyMeasurable M
            (ae_of_all _ (hψ_bdd (Qs n)))
        have hint2 : Integrable (ψ P₀) (Qs n : Measure Curve) :=
          Integrable.of_bound (hψ_cont P₀).aestronglyMeasurable M (ae_of_all _ (hψ_bdd P₀))
        have hint_ind : Integrable (Kᶜ.indicator (fun _ : Curve ↦ (2 * M : ℝ)))
            (Qs n : Measure Curve) :=
          (integrable_indicator_iff hK_cpt.measurableSet.compl).mpr
            (integrable_const (2 * M)).integrableOn
        rw [Real.dist_eq, sub_zero]
        calc |∫ y, (ψ (Qs n) y - ψ P₀ y) ∂(Qs n : Measure Curve)|
            ≤ ∫ y, |ψ (Qs n) y - ψ P₀ y| ∂(Qs n : Measure Curve) := abs_integral_le_integral_abs
          _ ≤ ∫ y, (ε / 3 + Kᶜ.indicator (fun _ ↦ (2 * M : ℝ)) y) ∂(Qs n : Measure Curve) := by
              refine integral_mono (hint1.sub hint2).abs
                ((integrable_const (ε / 3)).add hint_ind) fun y ↦ ?_
              by_cases hy : y ∈ K
              · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
                exact hunif_K y hy
              · rw [Set.indicator_of_mem hy]
                have hdiff2 : |ψ (Qs n) y - ψ P₀ y| ≤ 2 * M :=
                  calc |ψ (Qs n) y - ψ P₀ y|
                      ≤ |ψ (Qs n) y| + |ψ P₀ y| := abs_sub _ _
                    _ ≤ M + M := add_le_add (hψ_bdd (Qs n) y) (hψ_bdd P₀ y)
                    _ = 2 * M := (two_mul M).symm
                linarith
          _ = ε / 3 + 2 * M * (Qs n : Measure Curve).real Kᶜ := by
              rw [integral_add (integrable_const (ε / 3)) hint_ind, integral_const,
                integral_indicator hK_cpt.measurableSet.compl, integral_const]
              simp [mul_comm]
          _ ≤ ε / 3 + 2 * M * δ := by gcongr; exact hQs_compl n
          _ < ε := by
              have h2Mδ : 2 * M * δ ≤ ε / 15 := by
                calc 2 * M * δ
                    = 2 * M * (ε / (30 * M * (j + 1))) := rfl
                  _ = ε / (15 * (j + 1)) := by
                      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
                      field_simp [hM_pos.ne', hj1]
                      ring
                  _ ≤ ε / 15 := by
                      have h15 : (15 : ℝ) ≤ 15 * (j + 1) := by linarith
                      exact div_le_div_of_nonneg_left hε.le (by positivity) h15
              linarith
      have hsum_lim : Tendsto
          (fun n ↦ ∫ y, (ψ (Qs n) y - ψ P₀ y) ∂(Qs n : Measure Curve) +
            ∫ y, ψ P₀ y ∂(Qs n : Measure Curve))
          atTop (𝓝 (0 + ∫ y, ψ P₀ y ∂(P₀ : Measure Curve))) :=
        hdiff_tendsto.add hweak
      rw [zero_add, ← integral_piProb_succ P₀ hφ_cont hφ_M] at hsum_lim
      refine hsum_lim.congr' (Eventually.of_forall fun n ↦ ?_)
      have hint1 : Integrable (ψ (Qs n)) (Qs n : Measure Curve) :=
        Integrable.of_bound (hψ_cont (Qs n)).aestronglyMeasurable M (ae_of_all _ (hψ_bdd (Qs n)))
      have hint2 : Integrable (ψ P₀) (Qs n : Measure Curve) :=
        Integrable.of_bound (hψ_cont P₀).aestronglyMeasurable M (ae_of_all _ (hψ_bdd P₀))
      rw [integral_sub hint1 hint2, sub_add_cancel, ← integral_piProb_succ (Qs n) hφ_cont hφ_M]

private lemma tendsto_achDepth_of_tendsto_measure {j : ℕ} (hj : 1 ≤ j) (x : Curve)
    (P₀ : ProbabilityMeasure Curve) (hP₀ : NullSingletonClass (P₀ : Measure Curve))
    (Qs : ℕ → ProbabilityMeasure Curve) (hQs : Tendsto Qs atTop (𝓝 P₀)) :
    Tendsto (fun n ↦ achDepth j x (Qs n)) atTop (𝓝 (achDepth j x P₀)) := by
  let z₀ : Fin j → Curve := fun _ ↦ x
  let F : ℕ → Set (Fin j → Curve) := fun m ↦ Metric.closedBall z₀ (1 / ((m + 1 : ℕ) : ℝ))
  have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun _ ↦ isClosed_closedBall
  have hF_anti : Antitone F := fun m n hmn ↦
    Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity)
      (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1)))
  have hF_inter : (⋂ m : ℕ, F m) = {z₀} := by
    ext zs
    simp only [Set.mem_iInter, F, Metric.mem_closedBall, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← dist_eq_zero]
      refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) dist_nonneg
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      exact (h m).trans (by simpa using hm.le)
    · rintro rfl m
      simp only [dist_self]
      positivity
  have hz₀_null : (piProb P₀ : Measure (Fin j → Curve)) {z₀} = 0 := by
    have hrect : ({z₀} : Set (Fin j → Curve)) =
        Set.univ.pi (fun _ : Fin j ↦ ({x} : Set Curve)) := by
      ext zs
      simp [z₀, funext_iff]
    rw [hrect, piProb_def, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hj⟩) (hP₀.measure_singleton x)
  have hF_lim : Tendsto (fun m : ℕ ↦ (piProb P₀ : Measure (Fin j → Curve)) (F m))
      atTop (𝓝 0) := by
    rw [← hz₀_null, ← hF_inter]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hF_closed m).measurableSet.nullMeasurableSet)
      hF_anti ⟨0, measure_ne_top _ _⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
  have hev_m : ∀ᶠ m : ℕ in atTop,
      (piProb P₀ : Measure (Fin j → Curve)) (F m) < ENNReal.ofReal (ε / 4) :=
    hF_lim (Iio_mem_nhds hε4)
  obtain ⟨m, hm⟩ := hev_m.exists
  let c : ℝ := (m + 1 : ℕ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.succ_pos m)
  let g : (Fin j → Curve) → ℝ := fun zs ↦ min 1 (max 0 (2 * c * dist zs z₀ - 1))
  have hg_cont : Continuous g :=
    continuous_const.min (continuous_const.max
      ((continuous_const.mul (continuous_id.dist continuous_const)).sub continuous_const))
  have hg_nonneg : ∀ zs, 0 ≤ g zs := fun zs ↦ le_min zero_le_one (le_max_left 0 _)
  have hg_le_one : ∀ zs, g zs ≤ 1 := fun zs ↦ min_le_left 1 _
  let h : (Fin j → Curve) → ℝ := fun zs ↦ 1 - g zs
  have hh_cont : Continuous h := continuous_const.sub hg_cont
  have hh_nonneg : ∀ zs, 0 ≤ h zs := fun zs ↦ sub_nonneg.mpr (hg_le_one zs)
  have hh_le_one : ∀ zs, h zs ≤ 1 := fun zs ↦ sub_le_self 1 (hg_nonneg zs)
  let f : (Fin j → Curve) → ℝ := fun zs ↦ g zs * achKernel j x zs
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
      have harg : 2 * c * dist ys z₀ - 1 ≤ 0 := by
        have hmul : 2 * c * dist ys z₀ < 2 * c * (1 / (2 * c)) :=
          mul_lt_mul_of_pos_left hys (by positivity)
        have hcancel : 2 * c * (1 / (2 * c)) = 1 := by field_simp [hc_pos.ne']
        linarith
      simp [f, g, max_eq_left harg]
    · exact hg_cont.continuousAt.mul (continuousAt_achKernel_of_ne hj x hzs)
  have hf_lim : Tendsto (fun n ↦ ∫ zs, f zs ∂piProb (Qs n)) atTop
      (𝓝 (∫ zs, f zs ∂piProb P₀)) :=
    tendsto_integral_piProb_of_tendsto hQs hf_cont ⟨1, fun zs ↦ by
      have hf0 : 0 ≤ f zs := mul_nonneg (hg_nonneg zs) (achKernel_nonneg j x zs)
      have hf1 : f zs ≤ 1 :=
        (mul_le_mul (hg_le_one zs) (achKernel_le_one j x zs) (achKernel_nonneg j x zs)
          zero_le_one).trans_eq (one_mul 1)
      exact abs_le.mpr ⟨by linarith, hf1⟩⟩
  have hh_lim : Tendsto (fun n ↦ ∫ zs, h zs ∂piProb (Qs n)) atTop
      (𝓝 (∫ zs, h zs ∂piProb P₀)) :=
    tendsto_integral_piProb_of_tendsto hQs hh_cont ⟨1, fun zs ↦
      abs_le.mpr ⟨by linarith [hh_nonneg zs], hh_le_one zs⟩⟩
  have hk_sub_f_le : ∀ zs, |achKernel j x zs - f zs| ≤ h zs := fun zs ↦ by
    have heq : achKernel j x zs - f zs = h zs * achKernel j x zs := by
      simp only [f, h]
      ring
    rw [heq, abs_mul, abs_of_nonneg (hh_nonneg zs), abs_of_nonneg (achKernel_nonneg j x zs)]
    exact mul_le_of_le_one_right (hh_nonneg zs) (achKernel_le_one j x zs)
  have hh_le_ind : ∀ zs, h zs ≤ (F m).indicator (fun _ ↦ (1 : ℝ)) zs := fun zs ↦ by
    by_cases hzs : zs ∈ F m
    · rw [Set.indicator_of_mem hzs]
      exact hh_le_one zs
    · rw [Set.indicator_of_notMem hzs]
      simp only [F, Metric.mem_closedBall, not_le] at hzs
      have hge : 1 ≤ 2 * c * dist zs z₀ - 1 := by
        have hmul : 2 * c * (1 / c) < 2 * c * dist zs z₀ :=
          mul_lt_mul_of_pos_left hzs (by positivity)
        have hcancel : 2 * c * (1 / c) = 2 := by field_simp [hc_pos.ne']
        linarith
      have hg1 : g zs = 1 := min_eq_left (le_max_of_le_right hge)
      simp [h, hg1]
  have hh₀_lt : ∫ zs, h zs ∂piProb P₀ < ε / 4 := by
    have hint_h : Integrable h (piProb P₀) :=
      Integrable.of_bound hh_cont.aestronglyMeasurable 1
        (ae_of_all _ fun zs ↦ abs_le.mpr ⟨by linarith [hh_nonneg zs], hh_le_one zs⟩)
    have hint_ind : Integrable ((F m).indicator (fun _ ↦ (1 : ℝ))) (piProb P₀) :=
      (integrable_indicator_iff (hF_closed m).measurableSet).mpr
        (integrable_const 1).integrableOn
    calc ∫ zs, h zs ∂piProb P₀
        ≤ ∫ zs, (F m).indicator (fun _ ↦ (1 : ℝ)) zs ∂piProb P₀ :=
          integral_mono hint_h hint_ind hh_le_ind
      _ = (piProb P₀ : Measure (Fin j → Curve)).real (F m) := by
          simp [integral_indicator (hF_closed m).measurableSet]
      _ < ε / 4 := ENNReal.toReal_lt_of_lt_ofReal hm
  have hev_f : ∀ᶠ n in atTop,
      |∫ zs, f zs ∂piProb (Qs n) - ∫ zs, f zs ∂piProb P₀| < ε / 4 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hf_lim (ε / 4) (by linarith)
  have hev_h : ∀ᶠ n in atTop,
      |∫ zs, h zs ∂piProb (Qs n) - ∫ zs, h zs ∂piProb P₀| < ε / 4 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hh_lim (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_f.and hev_h)
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hf_n, hh_n⟩
  have hdepth_diff : ∀ P : ProbabilityMeasure Curve,
      |achDepth j x P - ∫ zs, f zs ∂piProb P| ≤ ∫ zs, h zs ∂piProb P := by
    intro P
    have hint_k : Integrable (achKernel j x) (piProb P) :=
      Integrable.of_bound (measurable_achKernel j x).aestronglyMeasurable 1
        (ae_of_all _ fun zs ↦ by rw [Real.norm_eq_abs]; exact abs_achKernel_le_one j x zs)
    have hint_f : Integrable f (piProb P) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun zs ↦ by
        rw [Real.norm_eq_abs]
        have hf0 : 0 ≤ f zs := mul_nonneg (hg_nonneg zs) (achKernel_nonneg j x zs)
        have hf1 : f zs ≤ 1 :=
          (mul_le_mul (hg_le_one zs) (achKernel_le_one j x zs) (achKernel_nonneg j x zs)
            zero_le_one).trans_eq (one_mul 1)
        exact abs_le.mpr ⟨by linarith, hf1⟩)
    have hint_h : Integrable h (piProb P) :=
      Integrable.of_bound hh_cont.aestronglyMeasurable 1 (ae_of_all _ fun zs ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hh_nonneg zs], hh_le_one zs⟩)
    rw [achDepth_def, ← integral_sub hint_k hint_f]
    calc |∫ zs, (achKernel j x zs - f zs) ∂piProb P|
        ≤ ∫ zs, |achKernel j x zs - f zs| ∂piProb P := abs_integral_le_integral_abs
      _ ≤ ∫ zs, h zs ∂piProb P :=
          integral_mono (hint_k.sub hint_f).abs hint_h hk_sub_f_le
  have hd_n := hdepth_diff (Qs n)
  have hd_0 := hdepth_diff P₀
  rw [Real.dist_eq]
  linarith [abs_sub_le (achDepth j x (Qs n)) (∫ zs, f zs ∂piProb (Qs n)) (achDepth j x P₀),
    abs_sub_le (∫ zs, f zs ∂piProb (Qs n)) (∫ zs, f zs ∂piProb P₀) (achDepth j x P₀),
    abs_sub_comm (achDepth j x P₀) (∫ zs, f zs ∂piProb P₀),
    abs_sub_lt_iff.mp hh_n]

/-- Pointwise continuity of `P ↦ achDepth J x P` with respect to the Lévy-Prokhorov distance at
every non-atomic probability measure `P₀`
(Proposition 3.1 repaired, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isContinuousAtMeasureDepth_achDepth (J : ℕ) (P₀ : ProbabilityMeasure Curve)
    (hP₀ : NullSingletonClass (P₀ : Measure Curve)) :
    IsContinuousAtMeasureDepth (achDepth J) P₀ := by
  rw [isContinuousAtMeasureDepth_def]
  intro x
  by_cases hJ : 1 ≤ J
  · refine tendsto_of_seq_tendsto fun Qs hQs ↦ ?_
    have hQs' : Tendsto (fun n ↦ (Qs n).toMeasure) atTop (𝓝 P₀) :=
      (LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto).comp hQs
    exact tendsto_achDepth_of_tendsto_measure hJ x P₀ hP₀ (fun n ↦ (Qs n).toMeasure) hQs'
  · have hJ0 : J = 0 := by omega
    subst hJ0
    have hconst : (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦ achDepth 0 x Q.toMeasure) =
        fun _ ↦ 0 := by
      ext Q
      simp [achDepth_def, achKernel_def]
    rw [hconst]
    exact continuousAt_const

/-- Pointwise continuity of `P ↦ avgAchDepth J x P` with respect to the Lévy-Prokhorov distance at
every non-atomic probability measure `P₀`
(Proposition 3.1 repaired, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isContinuousAtMeasureDepth_avgAchDepth (J : ℕ) (P₀ : ProbabilityMeasure Curve)
    (hP₀ : NullSingletonClass (P₀ : Measure Curve)) :
    IsContinuousAtMeasureDepth (avgAchDepth J) P₀ := by
  rw [isContinuousAtMeasureDepth_def]
  intro x
  have hfun : (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦ avgAchDepth J x Q.toMeasure) =
      fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦
        (J : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 J, achDepth j x Q.toMeasure := by
    ext Q
    exact avgAchDepth_def J x Q.toMeasure
  rw [hfun]
  refine continuousAt_const.mul ?_
  have hsum : (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦
        ∑ j ∈ Finset.Icc 1 J, achDepth j x Q.toMeasure) =
      ∑ j ∈ Finset.Icc 1 J,
        (fun Q : LevyProkhorov (ProbabilityMeasure Curve) ↦ achDepth j x Q.toMeasure) := by
    ext Q
    simp
  rw [hsum]
  exact Finset.sum_induction _
    (fun f : LevyProkhorov (ProbabilityMeasure Curve) → ℝ ↦
      ContinuousAt f (LevyProkhorov.ofMeasure P₀))
    (fun _ _ ha hb ↦ ha.add hb) continuousAt_const fun j _ ↦
      isContinuousAtMeasureDepth_achDepth j P₀ hP₀ x

/-! ### Non-Degeneracy for `J ≥ 2` (Proposition 3.1 Repaired) -/

private lemma piProb_diag_eq_zero {J : ℕ} (P : ProbabilityMeasure Curve)
    (hP : NullSingletonClass (P : Measure Curve)) {i₀ i₁ : Fin J} (hne : i₀ ≠ i₁) :
    (piProb P : Measure (Fin J → Curve)) {xs : Fin J → Curve | xs i₀ = xs i₁} = 0 := by
  let φ : (Fin J → Curve) → Curve × Curve := fun xs ↦ (xs i₀, xs i₁)
  have hφ_meas : Measurable φ := (measurable_pi_apply i₀).prodMk (measurable_pi_apply i₁)
  have hmap : (piProb P : Measure (Fin J → Curve)).map φ =
      (P : Measure Curve).prod (P : Measure Curve) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hφ_meas (hs.prod ht)]
    have hpre : φ ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun i : Fin J ↦ if i = i₀ then s else if i = i₁ then t else Set.univ) := by
      ext xs
      simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const]
      constructor
      · rintro ⟨h0, h1⟩ i
        split_ifs with hi0 hi1
        · exact hi0 ▸ h0
        · exact hi1 ▸ h1
        · trivial
      · intro h
        have h0 := h i₀
        have h1 := h i₁
        rw [ite_eq_left rfl] at h0
        rw [ite_eq_right hne.symm, ite_eq_left rfl] at h1
        exact ⟨h0, h1⟩
    rw [hpre, piProb_def, Measure.pi_pi]
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hi1_mem,
      ite_eq_left rfl, ite_eq_right hne.symm, ite_eq_left rfl]
    have hrest : ∏ i ∈ (Finset.univ.erase i₀).erase i₁,
        (P : Measure Curve) (if i = i₀ then s else if i = i₁ then t else Set.univ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi1' : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi0' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [ite_eq_right hi0', ite_eq_right hi1']
      exact measure_univ
    rw [hrest, mul_one]
  let Δ : Set (Curve × Curve) := {q | q.1 = q.2}
  have hΔ_meas : MeasurableSet Δ := isClosed_diagonal.measurableSet
  have hpre_Δ : {xs : Fin J → Curve | xs i₀ = xs i₁} = φ ⁻¹' Δ := rfl
  rw [hpre_Δ, ← Measure.map_apply hφ_meas hΔ_meas, hmap, Measure.prod_apply hΔ_meas]
  have hslice : ∀ a : Curve, (P : Measure Curve) (Prod.mk a ⁻¹' Δ) = 0 := by
    intro a
    have heq : Prod.mk a ⁻¹' Δ = {a} := by
      ext b
      simp [Δ, eq_comm]
    rw [heq]
    exact hP.measure_singleton a
  simp [hslice]

/-- For every `2 ≤ J`, every non-atomic probability measure `P` on `Curve`, and every query curve
`x : Curve`, the population ACH depth `achDepth J x P` is strictly positive. -/
theorem achDepth_pos_of_two_le {J : ℕ} (hJ : 2 ≤ J) (P : ProbabilityMeasure Curve)
    (hP : NullSingletonClass (P : Measure Curve)) (x : Curve) :
    0 < achDepth J x P := by
  have hJ1 : 1 ≤ J := by omega
  let i₀ : Fin J := ⟨0, by omega⟩
  let i₁ : Fin J := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i₀, i₁] at hv
  let U : Set (Fin J → Curve) := {xs : Fin J → Curve | xs i₀ ≠ xs i₁}
  have hU_eq : U = {xs : Fin J → Curve | 0 < dist (xs i₀) (xs i₁)} := by
    ext xs
    simp [U, dist_pos]
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact isOpen_lt continuous_const ((continuous_apply i₀).dist (continuous_apply i₁))
  have hU_pos : ∀ xs ∈ U, 0 < achKernel J x xs := by
    intro xs hxs
    rw [achKernel_def, dite_eq_left hJ1]
    have hsub : convexHull ℝ
        ({p : EuclideanSpace ℝ (Fin 2) |
            ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = xs i₀ t} ∪
         {p : EuclideanSpace ℝ (Fin 2) |
            ∃ t : Set.Icc (0 : ℝ) 1, p 0 = (t : ℝ) ∧ p 1 = xs i₁ t}) ⊆
        (hullGraphBody hJ1 xs : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [coe_hullGraphBody, hullGraphSet_def]
      refine convexHull_mono (Set.union_subset ?_ ?_)
      · exact Set.subset_iUnion (fun k : Fin J ↦ curveGraph (xs k)) i₀
      · exact Set.subset_iUnion (fun k : Fin J ↦ curveGraph (xs k)) i₁
    have hnum_pos : 0 < volume.real (hullGraphBody hJ1 xs : Set (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.volumeReal_convexHull_graph_union_pos (xs i₀) (xs i₁) hxs).trans_le
        (measureReal_mono hsub (hullGraphBody hJ1 xs).isCompact.measure_ne_top)
    have hden_pos : 0 < volume.real (hullGraphBody (Nat.succ_pos J) (appendCurve xs x) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
      hnum_pos.trans_le (ConvexBody.volumeReal_mono (hullGraphBody_le_appendCurve hJ1 xs x))
    exact div_pos hnum_pos hden_pos
  have hUc : (piProb P : Measure (Fin J → Curve)) Uᶜ = 0 := by
    have heq : Uᶜ = {xs : Fin J → Curve | xs i₀ = xs i₁} := by
      ext xs
      simp [U]
    rw [heq]
    exact piProb_diag_eq_zero P hP hne
  have hU_meas_univ : (piProb P : Measure (Fin J → Curve)) U = 1 := by
    rw [← compl_compl U, prob_compl_eq_one_sub hU_open.measurableSet.compl, hUc, tsub_zero]
  have hint : Integrable (achKernel J x) (piProb P) :=
    Integrable.of_bound (measurable_achKernel J x).aestronglyMeasurable 1
      (ae_of_all _ fun xs ↦ by
        rw [Real.norm_eq_abs]
        exact abs_achKernel_le_one J x xs)
  rw [achDepth_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun xs ↦ achKernel_nonneg J x xs) hint]
  have hsub_supp : U ⊆ Function.support (achKernel J x) :=
    fun xs hxs ↦ (hU_pos xs hxs).ne'
  exact lt_of_lt_of_le (by rw [hU_meas_univ]; exact zero_lt_one) (measure_mono hsub_supp)

/-- For every `2 ≤ J`, every non-atomic probability measure `P` on `Curve`, and every query curve
`x : Curve`, the average ACH depth `avgAchDepth J x P` is strictly positive. -/
theorem avgAchDepth_pos_of_two_le {J : ℕ} (hJ : 2 ≤ J) (P : ProbabilityMeasure Curve)
    (hP : NullSingletonClass (P : Measure Curve)) (x : Curve) :
    0 < avgAchDepth J x P := by
  rw [avgAchDepth_def]
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hJ_mem : J ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsum : achDepth J x P ≤ ∑ j ∈ Finset.Icc 1 J, achDepth j x P :=
    Finset.single_le_sum (fun j _ ↦ achDepth_nonneg j x P) hJ_mem
  exact mul_pos (inv_pos.mpr hJ_pos) ((achDepth_pos_of_two_le hJ P hP x).trans_le hsum)

/-- For every `2 ≤ J`, `achDepth J` satisfies `IsNonDegenerateDepth`
(Proposition 3.1 repaired, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isNonDegenerateDepth_achDepth {J : ℕ} (hJ : 2 ≤ J) :
    IsNonDegenerateDepth (achDepth J) := by
  rw [isNonDegenerateDepth_def]
  intro P hP
  rw [sInf_range_achDepth (by omega) P]
  have hbdd : BddAbove (Set.range fun x : Curve ↦ achDepth J x P) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact achDepth_le_one J x P
  exact (achDepth_pos_of_two_le hJ P hP 0).trans_le (le_csSup hbdd (Set.mem_range_self 0))

/-- For every `2 ≤ J`, `avgAchDepth J` satisfies `IsNonDegenerateDepth`
(Proposition 3.1 repaired, `Robust_FSD_arxiv.tex:227-228`). -/
theorem isNonDegenerateDepth_avgAchDepth {J : ℕ} (hJ : 2 ≤ J) :
    IsNonDegenerateDepth (avgAchDepth J) := by
  rw [isNonDegenerateDepth_def]
  intro P hP
  rw [sInf_range_avgAchDepth (by omega) P]
  have hbdd : BddAbove (Set.range fun x : Curve ↦ avgAchDepth J x P) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact avgAchDepth_le_one J x P
  exact (avgAchDepth_pos_of_two_le hJ P hP 0).trans_le (le_csSup hbdd (Set.mem_range_self 0))

end Papers.arxiv_1910_04085

end
