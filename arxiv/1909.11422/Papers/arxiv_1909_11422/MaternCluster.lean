module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushlendra Pandey, Harpreet S. Dhillon,
   Abhishek K. Gupta, "On the Contact and Nearest-Neighbor Distance Distributions for the
   n-Dimensional Matern Cluster Process", arXiv:1909.11422 (v3),
   https://arxiv.org/abs/1909.11422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticGeometry.PoissonCluster.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonCluster.Capacity
public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import PaperLib.Probability.StochasticGeometry.PalmCalculus
public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Geometry.Sphere.CapVolume

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Matérn Cluster Process: Intensity, Stationarity, Capacity, and Reduced Palm Kernel

Formalizes the $n$-dimensional Matérn cluster process on `EuclideanSpace ℝ (Fin n)` as a
Neyman–Scott process: mean daughter count, stationarity, intensity, contact-ball Boolean
capacity identity, explicit reduced Palm kernel with nearest-neighbor void probability, and a
2-D witness. -/

public section
noncomputable section
namespace Papers.arxiv_1909_11422

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
  TauCeti.Probability
open scoped ENNReal NNReal Pointwise Topology

/-! ### Matérn Cluster Process Definitions and Mean Daughter Count -/
private lemma volume_ball_lt_top {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.ball x r) < ∞ :=
  (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top
private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by simpa using congrArg (· ⟨0, hn⟩) h⟩⟩
/-- Homogeneous parent intensity `(lamP : ℝ≥0∞) • volume` on `EuclideanSpace ℝ (Fin n)`. -/
def maternParentIntensity (n : ℕ) (lamP : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (lamP : ℝ≥0∞) • volume
theorem maternParentIntensity_def (n : ℕ) (lamP : ℝ≥0) :
    maternParentIntensity n lamP = (lamP : ℝ≥0∞) • volume := (rfl)
@[simp, grind =] theorem maternParentIntensity_apply (n : ℕ) (lamP : ℝ≥0)
    (A : Set (EuclideanSpace ℝ (Fin n))) : maternParentIntensity n lamP A =
    (lamP : ℝ≥0∞) * volume A := by rw [maternParentIntensity_def, smul_apply, smul_eq_mul]
/-- `maternParentIntensity n lamP` is sigma-finite. -/
instance instSigmaFiniteMaternParentIntensity (n : ℕ) (lamP : ℝ≥0) :
    SigmaFinite (maternParentIntensity n lamP) := by
  rw [maternParentIntensity_def]; let := IsFiniteMeasureOnCompacts.smul (volume :
    Measure (EuclideanSpace ℝ (Fin n))) (c := (lamP : ℝ≥0∞)) ENNReal.coe_ne_top; infer_instance
/-- `maternParentIntensity n lamP` is right-translation-invariant. -/
instance instIsAddRightInvariantMaternParentIntensity (n : ℕ) (lamP : ℝ≥0) :
    (maternParentIntensity n lamP).IsAddRightInvariant := ⟨fun g ↦ by
  rw [maternParentIntensity_def, Measure.map_smul _ (measurable_add_const g).aemeasurable,
    map_add_right_eq_self]⟩
/-- `maternParentIntensity n lamP` is left-translation-invariant. -/
instance instIsAddLeftInvariantMaternParentIntensity (n : ℕ) (lamP : ℝ≥0) :
    (maternParentIntensity n lamP).IsAddLeftInvariant := ⟨fun g ↦ by
  simpa only [add_comm g] using map_add_right_eq_self (maternParentIntensity n lamP) g⟩
/-- Daughter intensity `(lamD : ℝ≥0∞) • volume.restrict (Metric.ball 0 rd)`. -/
def maternDaughterIntensity (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) := (lamD : ℝ≥0∞) • volume.restrict (Metric.ball 0 rd)
theorem maternDaughterIntensity_def (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) :
    maternDaughterIntensity n lamD rd =
      (lamD : ℝ≥0∞) • volume.restrict (Metric.ball 0 rd) := (rfl)
@[simp, grind =] theorem maternDaughterIntensity_apply (n : ℕ) (lamD : ℝ≥0) (rd : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : maternDaughterIntensity n lamD rd A =
    (lamD : ℝ≥0∞) * volume.restrict (Metric.ball 0 rd) A := by
  rw [maternDaughterIntensity_def, smul_apply, smul_eq_mul]
/-- Evaluation of `maternDaughterIntensity n lamD rd` on a measurable set `A`. -/
theorem maternDaughterIntensity_apply_of_measurable (n : ℕ) (lamD : ℝ≥0) (rd : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) : maternDaughterIntensity n lamD
    rd A = (lamD : ℝ≥0∞) * volume (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd) := by
  rw [maternDaughterIntensity_apply, Measure.restrict_apply hA]
/-- When `1 ≤ n`, `maternDaughterIntensity` equals the restriction to `Metric.closedBall 0 rd`. -/
theorem maternDaughterIntensity_eq_closedBall {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ≥0) (rd : ℝ) :
    maternDaughterIntensity n lamD rd =
      (lamD : ℝ≥0∞) • volume.restrict (Metric.closedBall 0 rd) := by
  let := nontrivial_euclideanSpace_of_one_le hn; rw [maternDaughterIntensity_def]; congr 1
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr
    Metric.ball_subset_closedBall, measure_empty], ?_⟩)
  rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 rd
/-- `maternDaughterIntensity n lamD rd` always has finite total mass. -/
theorem maternDaughterIntensity_univ_lt_top (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) :
    maternDaughterIntensity n lamD rd Set.univ < ∞ := by
  rw [maternDaughterIntensity_apply, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (volume_ball_lt_top 0 rd)
/-- `maternDaughterIntensity n lamD rd` is a finite measure. -/
instance instIsFiniteMeasureMaternDaughterIntensity (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) :
    IsFiniteMeasure (maternDaughterIntensity n lamD rd) :=
  ⟨maternDaughterIntensity_univ_lt_top n lamD rd⟩
/-- The `n`-dimensional mean daughter count `lamD * Metric.unitBallVolume n * rd ^ n`. -/
def meanDaughterCount (n : ℕ) (lamD rd : ℝ) : ℝ := lamD * Metric.unitBallVolume n * rd ^ n
theorem meanDaughterCount_def (n : ℕ) (lamD rd : ℝ) :
    meanDaughterCount n lamD rd = lamD * Metric.unitBallVolume n * rd ^ n := (rfl)
@[simp, grind =] theorem meanDaughterCount_zero_left (n : ℕ) (rd : ℝ) :
    meanDaughterCount n 0 rd = 0 := by simp [meanDaughterCount_def]
@[simp, grind =] theorem meanDaughterCount_zero_radius {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ) :
    meanDaughterCount n lamD 0 = 0 := by simp [meanDaughterCount_def, zero_pow (by omega : n ≠ 0)]
/-- Nonnegativity of `meanDaughterCount` for `0 ≤ lamD` and `0 ≤ rd`. -/
theorem meanDaughterCount_nonneg (n : ℕ) {lamD rd : ℝ} (hlamD : 0 ≤ lamD) (hrd : 0 ≤ rd) :
    0 ≤ meanDaughterCount n lamD rd :=
  mul_nonneg (mul_nonneg hlamD (Metric.unitBallVolume_pos n).le) (pow_nonneg hrd n)
/-- For `1 ≤ n` and `0 ≤ rd`, total daughter intensity `.toReal` equals `meanDaughterCount`. -/
theorem toReal_maternDaughterIntensity_univ {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ≥0) {rd : ℝ}
    (hrd : 0 ≤ rd) :
    (maternDaughterIntensity n lamD rd Set.univ).toReal = meanDaughterCount n (lamD : ℝ) rd := by
  rw [maternDaughterIntensity_apply, Measure.restrict_apply_univ, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ← Measure.real_def]
  rcases eq_or_lt_of_le hrd with rfl | hpos
  · simp [meanDaughterCount_zero_radius hn]
  · rw [Metric.volume_real_ball_euclideanSpace_of_pos n hpos, meanDaughterCount_def, mul_assoc]
/-- For `1 ≤ n` and `0 ≤ rd`, total daughter intensity equals `ENNReal.ofReal` of the mean. -/
theorem maternDaughterIntensity_univ_eq_ofReal {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ≥0) {rd : ℝ}
    (hrd : 0 ≤ rd) : maternDaughterIntensity n lamD rd Set.univ =
    ENNReal.ofReal (meanDaughterCount n (lamD : ℝ) rd) := by
  rw [← toReal_maternDaughterIntensity_univ hn lamD hrd,
    ENNReal.ofReal_toReal (maternDaughterIntensity_univ_lt_top n lamD rd).ne]
/-- **Mean daughter count counterexample (Section II, `Arxiv_version_1.tex:205`).** At `n = 3`,
`lamD = 1`, `rd = 1`, the true mean daughter count is `4 * π / 3`, disproving the 2-D formula
`lamD * π * rd^2` stated in the source setup. -/
theorem erratum_meanDaughterCount_two_dim_formula_false :
    (maternDaughterIntensity 3 1 1 Set.univ).toReal = 4 * Real.pi / 3 ∧ ((1 : ℝ≥0) : ℝ) *
      Real.pi * (1 : ℝ) ^ 2 = Real.pi ∧ (maternDaughterIntensity 3 1 1 Set.univ).toReal ≠
      ((1 : ℝ≥0) : ℝ) * Real.pi * (1 : ℝ) ^ 2 := by
  have hvol : (maternDaughterIntensity 3 1 1 Set.univ).toReal = 4 * Real.pi / 3 := by
    rw [maternDaughterIntensity_apply, Measure.restrict_apply_univ,
      EuclideanSpace.volume_ball_fin_three, ENNReal.coe_one, one_mul, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]; ring
  exact ⟨hvol, by simp, by rw [hvol]; simp only [NNReal.coe_one]; linarith [Real.pi_pos]⟩
/-- Germ–cluster intensity measure for the `n`-dimensional Matérn cluster process. -/
def maternGermIntensity (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))) :=
  neymanScottGermIntensity (maternParentIntensity n lamP) (maternDaughterIntensity n lamD rd)
theorem maternGermIntensity_def (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    maternGermIntensity n lamP lamD rd = neymanScottGermIntensity
      (maternParentIntensity n lamP) (maternDaughterIntensity n lamD rd) := (rfl)
/-- `maternGermIntensity n lamP lamD rd` is sigma-finite. -/
instance instSigmaFiniteMaternGermIntensity (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    SigmaFinite (maternGermIntensity n lamP lamD rd) := by
  rw [maternGermIntensity_def]; infer_instance
/-- Canonical Giry probability law of the `n`-dimensional Matérn cluster process. -/
def maternLaw (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    Measure (Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))) :=
  neymanScottLaw (maternParentIntensity n lamP) (maternDaughterIntensity n lamD rd)
theorem maternLaw_def (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) : maternLaw n lamP lamD rd =
    neymanScottLaw (maternParentIntensity n lamP) (maternDaughterIntensity n lamD rd) := (rfl)
/-- `maternLaw n lamP lamD rd` is a probability measure. -/
instance instIsProbabilityMeasureMaternLaw (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    IsProbabilityMeasure (maternLaw n lamP lamD rd) := by rw [maternLaw_def]; infer_instance
/-- Predicate stating that `M` under `P` is a Matérn cluster germ–cluster realization. -/
def IsMaternClusterProcess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))))
    (lamP lamD : ℝ≥0) (rd : ℝ) : Prop :=
  IsPoissonRandomMeasure P M (maternGermIntensity n lamP lamD rd)
theorem isMaternClusterProcess_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))))
    (lamP lamD : ℝ≥0) (rd : ℝ) : IsMaternClusterProcess P M lamP lamD rd =
    IsPoissonRandomMeasure P M (maternGermIntensity n lamP lamD rd) := (rfl)
@[simp, grind =] theorem isMaternClusterProcess_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure (EuclideanSpace ℝ (Fin n) ×
      Measure (EuclideanSpace ℝ (Fin n)))) (lamP lamD : ℝ≥0) (rd : ℝ) :
    IsMaternClusterProcess P M lamP lamD rd ↔
      IsPoissonRandomMeasure P M (maternGermIntensity n lamP lamD rd) := Iff.rfl
/-- The canonical realization under `maternLaw n lamP lamD rd` is a Matérn cluster process. -/
theorem isMaternClusterProcess_maternLaw (n : ℕ) (lamP lamD : ℝ≥0) (rd : ℝ) :
    IsMaternClusterProcess (maternLaw n lamP lamD rd) id lamP lamD rd := by
  rw [isMaternClusterProcess_def, maternLaw_def, maternGermIntensity_def]
  exact isPoissonRandomMeasure_neymanScottLaw _ _

section
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
  {lamP lamD : ℝ≥0} {rd : ℝ}
/-- Unwrap `IsMaternClusterProcess` as an `IsPoissonRandomMeasure` with explicit intensity. -/
theorem IsMaternClusterProcess.isPoissonRandomMeasure
    (hM : IsMaternClusterProcess P M lamP lamD rd) : IsPoissonRandomMeasure P M
      (((lamP : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin n)))).prod
        (maternDaughterIntensity n lamD rd).poissonLaw) := by
  simpa only [isMaternClusterProcess_def, maternGermIntensity_def,
    neymanScottGermIntensity_def, maternParentIntensity_def] using hM
/-- Sample-space probability property of a Matérn cluster process. -/
theorem IsMaternClusterProcess.isProbabilityMeasure
    (hM : IsMaternClusterProcess P M lamP lamD rd) : IsProbabilityMeasure P :=
  hM.isPoissonRandomMeasure.isProbabilityMeasure
/-- Measurability of the underlying germ–cluster configuration `M`. -/
@[fun_prop] theorem IsMaternClusterProcess.measurable
    (hM : IsMaternClusterProcess P M lamP lamD rd) : Measurable M :=
  hM.isPoissonRandomMeasure.measurable
/-- Giry measurability of `neymanScottProcess M`. -/
@[fun_prop] theorem IsMaternClusterProcess.measurable_process
    (hM : IsMaternClusterProcess P M lamP lamD rd) : Measurable (neymanScottProcess M) :=
  measurable_neymanScottProcess hM.measurable
/-- Almost-sure local finiteness of `neymanScottProcess M`. -/
theorem IsMaternClusterProcess.ae_isLocallyFiniteMeasure
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (neymanScottProcess M ω) := by
  open PaperLib.ProbabilityTheory.IsPoissonRandomMeasure in
  exact ae_isLocallyFiniteMeasure_neymanScottProcess hM.isPoissonRandomMeasure
    (maternDaughterIntensity_univ_lt_top n lamD rd)
/-- Almost-sure pathwise integrality of `neymanScottProcess M`. -/
theorem IsMaternClusterProcess.ae_isIntegerValued
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    ∀ᵐ ω ∂P, (neymanScottProcess M ω).IsIntegerValued := by
  open PaperLib.ProbabilityTheory.IsPoissonRandomMeasure in
  exact ae_isIntegerValued_neymanScottProcess hM.isPoissonRandomMeasure
    (maternDaughterIntensity_univ_lt_top n lamD rd)
end
/-! ### Stationarity, Intensity, and Contact Probability -/
private lemma clusterPointMap_markedShift_pair {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (x : E) (p : E × Measure E) :
    clusterPointMap (p.1 - x, p.2) = (clusterPointMap p).shift x := by
  by_cases hp : p.2 Set.univ < ∞
  · rw [clusterPointMap_of_lt_top (p := (p.1 - x, p.2)) hp, clusterPointMap_of_lt_top hp,
      Measure.shift_def, Measure.map_map (measurable_sub_const' x) (measurable_const_add p.1)]
    exact congrArg (p.2.map ·) (funext fun y ↦ (add_sub_right_comm p.1 y x).symm)
  · simp [clusterPointMap_of_not_lt_top (p := (p.1 - x, p.2)) hp,
      clusterPointMap_of_not_lt_top hp]
private lemma neymanScottProcess_markedShift {Ω E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (M : Ω → Measure (E × Measure E)) (x : E) (ω : Ω) :
    (neymanScottProcess M ω).shift x = neymanScottProcess (fun ω' ↦ (M ω').markedShift x) ω := by
  have hm : Measurable fun p : E × Measure E ↦ (p.1 - x, p.2) :=
    ((measurable_sub_const' x).comp measurable_fst).prodMk measurable_snd
  rw [neymanScottProcess_def, neymanScottProcess_def, Measure.shift_def, Measure.markedShift_def,
    Measure.map_bind measurable_clusterPointMap.aemeasurable
      (measurable_sub_const' x).aemeasurable,
    Measure.bind_map hm.aemeasurable measurable_clusterPointMap.aemeasurable]
  exact congrArg ((M ω).bind ·) (funext fun p ↦ by
    rw [← Measure.shift_def, clusterPointMap_markedShift_pair])
/-- For `1 ≤ n`, `(maternDaughterIntensity n lamD rd (Metric.closedBall x r)).toReal` equals
`(lamD : ℝ) * volume.real (Metric.ball 0 rd ∩ Metric.ball x r)`. -/
theorem toReal_maternDaughterIntensity_closedBall {n : ℕ} (hn : 1 ≤ n) (lamD : ℝ≥0) (rd : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ((maternDaughterIntensity n lamD rd) (Metric.closedBall x r)).toReal = (lamD : ℝ) *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd ∩ Metric.ball x r) := by
  let := nontrivial_euclideanSpace_of_one_le hn; let E := EuclideanSpace ℝ (Fin n)
  have hvol : volume (Metric.closedBall x r ∩ Metric.ball (0 : E) rd) =
      volume (Metric.ball (0 : E) rd ∩ Metric.ball x r) := by
    rw [inter_comm (Metric.ball (0 : E) rd), ← Metric.ball_union_sphere,
      union_inter_distrib_right]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [measure_mono_null inter_subset_left
      (Measure.addHaar_sphere volume x r), add_zero])) (measure_mono subset_union_left)
  rw [maternDaughterIntensity_apply_of_measurable n lamD rd measurableSet_closedBall,
    ENNReal.toReal_mul, ENNReal.coe_toReal, hvol, Measure.real_def]
section
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
  {lamP lamD : ℝ≥0} {rd : ℝ}
/-- Every Matérn cluster process `neymanScottProcess M` is a stationary random measure. -/
theorem isStationaryRandomMeasure_of_isMaternClusterProcess
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    IsStationaryRandomMeasure P (neymanScottProcess M) := by
  have hmarked := hM.isPoissonRandomMeasure.isStationaryMarkedRandomMeasure_smul_prod
  let := hmarked.isProbabilityMeasure
  refine isStationaryRandomMeasure_iff.mpr ⟨inferInstance, hM.measurable_process, fun x ↦ ?_⟩
  have h1 : (fun ω ↦ (neymanScottProcess M ω).shift x) = neymanScottProcess id ∘
      (fun ω ↦ (M ω).markedShift x) := funext fun ω ↦ by
    rw [neymanScottProcess_markedShift, neymanScottProcess_def]
    dsimp only [Function.comp_apply]; rw [neymanScottProcess_def]; rfl
  have h2 : neymanScottProcess M = neymanScottProcess id ∘ M := funext fun ω ↦ by
    dsimp only [Function.comp_apply]; rw [neymanScottProcess_def, neymanScottProcess_def]; rfl
  rw [h1, h2]
  exact (hmarked.identDistrib_markedShift x).comp (measurable_neymanScottProcess measurable_id)
/-- First-moment homogeneous intensity formula for a Matérn cluster process. -/
theorem lintegral_matern_apply (hn : 1 ≤ n) {rd : ℝ} (hrd : 0 ≤ rd)
    (hM : IsMaternClusterProcess P M lamP lamD rd) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : MeasurableSet A) : ∫⁻ ω, neymanScottProcess M ω A ∂P =
      ENNReal.ofReal ((lamP : ℝ) * meanDaughterCount n (lamD : ℝ) rd) * volume A := by
  open PaperLib.ProbabilityTheory.IsPoissonRandomMeasure in
  rw [lintegral_neymanScottProcess_apply_smul_volume hM.isPoissonRandomMeasure
    (maternDaughterIntensity_univ_lt_top n lamD rd) hA, maternDaughterIntensity_univ_eq_ofReal hn
    lamD hrd, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg lamP)]
/-- When `1 ≤ n`, open-ball and closed-ball void probabilities coincide. -/
theorem voidProb_ball_eq_voidProb_closedBall (hn : 1 ≤ n)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    P.voidProb (neymanScottProcess M) (Metric.ball x r) =
      P.voidProb (neymanScottProcess M) (Metric.closedBall x r) := by
  let := nontrivial_euclideanSpace_of_one_le hn
  have hlint : ∫⁻ ω, neymanScottProcess M ω (Metric.sphere x r) ∂P = 0 := by
    open PaperLib.ProbabilityTheory.IsPoissonRandomMeasure in
    rw [lintegral_neymanScottProcess_apply_smul_volume hM.isPoissonRandomMeasure
      (maternDaughterIntensity_univ_lt_top n lamD rd) Metric.isClosed_sphere.measurableSet,
      Measure.addHaar_sphere volume x r, mul_zero]
  rw [Measure.voidProb_def, Measure.voidProb_def]
  refine measure_congr (((lintegral_eq_zero_iff ((Measure.measurable_coe
    Metric.isClosed_sphere.measurableSet).comp hM.measurable_process)).mp hlint).mono fun ω hω ↦
      ⟨fun hb ↦ by rw [← Metric.ball_union_sphere]; exact measure_union_null hb hω,
        fun hc ↦ measure_mono_null Metric.ball_subset_closedBall hc⟩)
/-- The spherical contact distribution at the origin equals the Boolean capacity functional of
closed-ball grains hitting `{0}`. -/
theorem sphericalContact_matern_eq_capacity (hM : IsMaternClusterProcess P M lamP lamD rd)
    (r : ℝ) : P.sphericalContact (neymanScottProcess M) 0 r = P.capacityFunctional (fun ω ↦
      germGrainSet (fun z : EuclideanSpace ℝ (Fin n) ↦
        z +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) (neymanScottProcess M ω))
      ({(0 : EuclideanSpace ℝ (Fin n))} : Set (EuclideanSpace ℝ (Fin n))) := by
  let E := EuclideanSpace ℝ (Fin n); let G : E → Set E := fun z ↦ z +ᵥ Metric.closedBall (0 : E) r
  have hhit : hittingLocus G ({0} : Set E) = Metric.closedBall 0 r := by
    ext z; simp only [G, hittingLocus_def, mem_ofPred_eq, inter_singleton_nonempty,
      Set.mem_vadd_set, vadd_eq_add, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by rwa [eq_neg_of_add_eq_zero_right hyz, norm_neg] at hy,
      fun hz ↦ ⟨-z, by simpa using hz, add_neg_cancel z⟩⟩
  rw [Measure.sphericalContact_def, Measure.capacityFunctional_def]; refine measure_congr ?_
  filter_upwards [hM.ae_isLocallyFiniteMeasure, hM.ae_isIntegerValued] with ω hloc hint
  let := hloc; have hiff := hint.germGrainSet_inter_nonempty_iff (G := G) (K := ({0} : Set E))
    (hhit ▸ measurableSet_closedBall); rw [hhit] at hiff; exact hiff.symm
/-- Real-valued contact probability on open balls agrees with `sphericalContact` for `1 ≤ n`. -/
theorem toReal_sphericalContact_matern_eq_one_sub_voidProb_ball (hn : 1 ≤ n)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (r : ℝ) :
    (P.sphericalContact (neymanScottProcess M) 0 r).toReal =
      1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal := by
  let := hM.isProbabilityMeasure; rw [P.sphericalContact_eq_one_sub_voidProb hM.measurable_process
    0 r, ENNReal.toReal_sub_of_le (by rw [Measure.voidProb_def]; exact prob_le_one)
    ENNReal.one_ne_top, ENNReal.toReal_one, voidProb_ball_eq_voidProb_closedBall hn hM 0 r]
/-- Contact probability on `Metric.ball 0 r` expressed via the Boolean capacity integral. -/
theorem toReal_contactProb_ball_eq_capacity (hn : 1 ≤ n)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (r : ℝ) :
    1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal =
      1 - Real.exp (-(lamP : ℝ) * ∫ x : EuclideanSpace ℝ (Fin n), (1 - Real.exp
        (-((maternDaughterIntensity n lamD rd) (Metric.closedBall x r)).toReal)) ∂volume) := by
  rw [← toReal_sphericalContact_matern_eq_one_sub_voidProb_ball hn hM r,
    sphericalContact_matern_eq_capacity hM r]
  open PaperLib.ProbabilityTheory.IsPoissonRandomMeasure in
  simpa only [show ∀ x : EuclideanSpace ℝ (Fin n), Metric.closedBall x r +
    ({(0 : EuclideanSpace ℝ (Fin n))} : Set _) = Metric.closedBall x r from fun _ ↦ by simp]
    using toReal_capacityFunctional_neymanScottProcess_closedBall hM.isPoissonRandomMeasure
      (maternDaughterIntensity_univ_lt_top n lamD rd) (R := r)
      (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))
/-- Contact probability on `Metric.ball 0 r` via
`volume.real (Metric.ball 0 rd ∩ Metric.ball x r)`. -/
theorem toReal_contactProb_ball_eq_exp_integral_inter (hn : 1 ≤ n)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (r : ℝ) :
    1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal =
      1 - Real.exp (-(lamP : ℝ) * ∫ x : EuclideanSpace ℝ (Fin n), (1 - Real.exp (-(lamD : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd ∩ Metric.ball x r)))
          ∂volume) := by
  rw [toReal_contactProb_ball_eq_capacity hn hM r]
  simp_rw [toReal_maternDaughterIntensity_closedBall hn lamD rd _ r, neg_mul]
end

/-! ### Reduced Palm Kernel of the Matérn Cluster Process -/
@[fun_prop] private lemma measurable_add_measure_fun {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] {f g : α → Measure X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x + g x := Measure.measurable_add_measure.comp (hf.prodMk hg)
@[fun_prop] private lemma measurable_dirac_fun {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] {f : α → X} (hf : Measurable f) :
    Measurable fun x ↦ Measure.dirac (f x) := Measure.measurable_dirac.comp hf
@[fun_prop] private lemma measurable_clusterPointMap_fun {E α : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSpace α] {f : α → E × Measure E}
    (hf : Measurable f) : Measurable fun x ↦ clusterPointMap (f x) :=
  measurable_clusterPointMap.comp hf
/-- Normalized parent-offset probability distribution `(νd Set.univ)⁻¹ • νd`. -/
def maternOffsetProb (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (maternDaughterIntensity n lamD rd Set.univ)⁻¹ • maternDaughterIntensity n lamD rd
theorem maternOffsetProb_def (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) : maternOffsetProb n lamD rd =
    (maternDaughterIntensity n lamD rd Set.univ)⁻¹ • maternDaughterIntensity n lamD rd := (rfl)
@[simp, grind =] theorem maternOffsetProb_apply (n : ℕ) (lamD : ℝ≥0) (rd : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : maternOffsetProb n lamD rd A =
    (maternDaughterIntensity n lamD rd Set.univ)⁻¹ * maternDaughterIntensity n lamD rd A := by
  rw [maternOffsetProb_def, smul_apply, smul_eq_mul]
/-- `maternOffsetProb n lamD rd` is always a finite measure. -/
instance instIsFiniteMeasureMaternOffsetProb (n : ℕ) (lamD : ℝ≥0) (rd : ℝ) :
    IsFiniteMeasure (maternOffsetProb n lamD rd) :=
  ⟨by rw [maternOffsetProb_apply, mul_comm]; exact (ENNReal.mul_inv_le_one _).trans_lt (by simp)⟩
/-- When `0 < lamD`, `maternOffsetProb n lamD rd` equals the uniform probability measure on
`Metric.ball 0 rd`, independent of `lamD`. -/
theorem maternOffsetProb_eq_inv_volume_smul_restrict {n : ℕ} {lamD : ℝ≥0} {rd : ℝ}
    (hlamD : 0 < lamD) : maternOffsetProb n lamD rd =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd))⁻¹ •
        volume.restrict (Metric.ball 0 rd) := by
  have h0 : (lamD : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hlamD.ne'
  rw [maternOffsetProb_def, maternDaughterIntensity_def, smul_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.mul_inv (Or.inl h0) (Or.inl ENNReal.coe_ne_top),
    mul_right_comm, ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top, one_mul]
/-- When `0 < lamD` and `0 < rd`, `maternOffsetProb n lamD rd` is a probability measure. -/
theorem isProbabilityMeasure_maternOffsetProb {n : ℕ} {lamD : ℝ≥0} {rd : ℝ}
    (hlamD : 0 < lamD) (hrd : 0 < rd) : IsProbabilityMeasure (maternOffsetProb n lamD rd) := by
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hrd)
  exact ⟨by rw [maternOffsetProb_eq_inv_volume_smul_restrict hlamD, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hpos.ne' (volume_ball_lt_top _ _).ne]⟩
/-- Translates a finite daughter configuration `p.2` relative to target `z` with offset `p.1`. -/
def maternPalmClusterMap {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) := clusterPointMap (z - p.1, p.2)
theorem maternPalmClusterMap_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))) :
    maternPalmClusterMap z p = clusterPointMap (z - p.1, p.2) := (rfl)
/-- Joint Giry–Borel measurability of `maternPalmClusterMap`. -/
@[fun_prop] theorem measurable_maternPalmClusterMap {n : ℕ} :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) ×
      Measure (EuclideanSpace ℝ (Fin n))) ↦ maternPalmClusterMap q.1 q.2) :=
  measurable_clusterPointMap.comp ((measurable_fst.sub
    (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
@[fun_prop] private lemma measurable_maternPalmClusterMap_fun {n : ℕ} {α : Type*}
    [MeasurableSpace α] {f : α → EuclideanSpace ℝ (Fin n)} {g : α → EuclideanSpace ℝ (Fin n) ×
      Measure (EuclideanSpace ℝ (Fin n))} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ maternPalmClusterMap (f x) (g x) :=
  measurable_maternPalmClusterMap.comp (hf.prodMk hg)
@[simp, grind =] theorem maternPalmClusterMap_of_lt_top {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))} (hp : p.2 Set.univ < ∞) :
    maternPalmClusterMap z p = p.2.map (fun y ↦ (z - p.1) + y) :=
  clusterPointMap_of_lt_top (p := (z - p.1, p.2)) hp
@[simp, grind =] theorem maternPalmClusterMap_of_not_lt_top {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {p : EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))}
    (hp : ¬ p.2 Set.univ < ∞) :
    maternPalmClusterMap z p = 0 := clusterPointMap_of_not_lt_top (p := (z - p.1, p.2)) hp
private lemma measurable_palmAdd {n : ℕ} :
    Measurable fun q : EuclideanSpace ℝ (Fin n) × (Measure (EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))) ↦
      maternPalmClusterMap q.1 q.2.2 + q.2.1 := by fun_prop
/-- Explicit reduced Palm kernel of the `n`-dimensional Matérn cluster process. -/
def maternReducedPalmKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))))
    (lamD : ℝ≥0) (rd : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (Measure (EuclideanSpace ℝ (Fin n))) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n)) ((P.map (neymanScottProcess M)).prod
      ((maternOffsetProb n lamD rd).prod (maternDaughterIntensity n lamD rd).poissonLaw))).map
    fun q ↦ maternPalmClusterMap q.1 q.2.2 + q.2.1
theorem maternReducedPalmKernel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))))
    (lamD : ℝ≥0) (rd : ℝ) : maternReducedPalmKernel P M lamD rd =
      (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin n)) ((P.map (neymanScottProcess M)).prod
        ((maternOffsetProb n lamD rd).prod (maternDaughterIntensity n lamD rd).poissonLaw))).map
          fun q ↦ maternPalmClusterMap q.1 q.2.2 + q.2.1 := (rfl)
/-- Fiber evaluation of `maternReducedPalmKernel P M lamD rd z` when `P` is a finite measure. -/
theorem maternReducedPalmKernel_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n))))
    (lamD : ℝ≥0) (rd : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    maternReducedPalmKernel P M lamD rd z = ((P.map (neymanScottProcess M)).prod
        ((maternOffsetProb n lamD rd).prod (maternDaughterIntensity n lamD rd).poissonLaw)).map
        fun q ↦ maternPalmClusterMap z q.2 + q.1 := by
  let E := EuclideanSpace ℝ (Fin n); let _ := Measure.isFiniteMeasure_map P (neymanScottProcess M)
  have hm : Measurable fun q : Measure E × (E × Measure E) ↦
      maternPalmClusterMap z q.2 + q.1 := by dsimp only [E]; fun_prop
  ext s hs; rw [maternReducedPalmKernel_def, Kernel.map_apply' _ measurable_palmAdd z hs,
    Kernel.id_prod_apply' _ z (measurable_palmAdd hs), Measure.map_apply hm hs]; rfl
/-- `maternReducedPalmKernel P M lamD rd` is a Markov kernel when `P` is a probability measure,
`M` is measurable, `0 < lamD`, and `0 < rd`. -/
theorem isMarkovKernel_maternReducedPalmKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
    (hM : Measurable M) {lamD : ℝ≥0} {rd : ℝ} (hlamD : 0 < lamD) (hrd : 0 < rd) :
    IsMarkovKernel (maternReducedPalmKernel P M lamD rd) := by
  let := isProbabilityMeasure_maternOffsetProb (n := n) hlamD hrd
  have : IsProbabilityMeasure (P.map (neymanScottProcess M)) := ⟨by rw [Measure.map_apply
    (measurable_neymanScottProcess hM) .univ, preimage_univ, measure_univ]⟩
  rw [maternReducedPalmKernel_def]; exact Kernel.IsMarkovKernel.map _ measurable_palmAdd
/-- Lebesgue integration against a fiber `maternReducedPalmKernel P M lamD rd z`. -/
theorem lintegral_maternReducedPalmKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
    (hM : Measurable M) (lamD : ℝ≥0) (rd : ℝ) (z : EuclideanSpace ℝ (Fin n))
    {f : Measure (EuclideanSpace ℝ (Fin n)) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ν, f ν ∂maternReducedPalmKernel P M lamD rd z =
      ∫⁻ ω, ∫⁻ y, ∫⁻ μ, f (maternPalmClusterMap z (y, μ) + neymanScottProcess M ω)
        ∂(maternDaughterIntensity n lamD rd).poissonLaw ∂maternOffsetProb n lamD rd ∂P := by
  let E := EuclideanSpace ℝ (Fin n); have hm : Measurable fun q : Measure E × (E × Measure E) ↦
      maternPalmClusterMap z q.2 + q.1 := by dsimp only [E]; fun_prop
  have hfm : Measurable fun q : Measure E × (E × Measure E) ↦
      f (maternPalmClusterMap z q.2 + q.1) := hf.comp hm
  rw [maternReducedPalmKernel_apply M lamD rd z, MeasureTheory.lintegral_map hf hm,
    lintegral_prod _ hfm.aemeasurable,
    MeasureTheory.lintegral_map hfm.lintegral_prod_right' (measurable_neymanScottProcess hM)]
  exact lintegral_congr fun ω ↦ lintegral_prod _
    (hf.comp (by dsimp only [E]; fun_prop)).aemeasurable
private lemma bind_add_measure_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) {f : α → Measure β} (hf : Measurable f) :
    (μ + ν).bind f = μ.bind f + ν.bind f := by
  ext s hs; simp only [add_apply, Measure.bind_apply hs hf.aemeasurable, lintegral_add_measure]
private lemma sub_dirac_cluster_eq {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {x y : E} {μ ν : Measure E} (hμ_lt : μ Set.univ < ∞)
    (hμ_eq : μ - Measure.dirac y + Measure.dirac y = μ) :
    (ν + clusterPointMap (x, μ)) - Measure.dirac (x + y) =
      clusterPointMap (x, μ - Measure.dirac y) + ν := by
  have hmap : clusterPointMap (x, μ) =
      clusterPointMap (x, μ - Measure.dirac y) + Measure.dirac (x + y) := by
    rw [clusterPointMap_of_lt_top (p := (x, μ)) hμ_lt]; conv_lhs => rw [← hμ_eq]
    rw [Measure.map_add _ _ (measurable_const_add x),
      Measure.map_dirac' (measurable_const_add x) y, ← clusterPointMap_of_lt_top
        (p := (x, μ - Measure.dirac y)) ((Measure.sub_le Set.univ).trans_lt hμ_lt)]
  rw [hmap, ← add_assoc, Measure.add_dirac_sub_dirac, add_comm]
private lemma clusterPointMap_univ_lt_top {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (p : E × Measure E) : clusterPointMap p Set.univ < ∞ := by
  by_cases h : p.2 Set.univ < ∞
  · rw [clusterPointMap_of_lt_top h, Measure.map_apply (measurable_const_add p.1) .univ]; simpa
  · simp [clusterPointMap_of_not_lt_top h]
private lemma measurableSet_ball_eq_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin n)) | μ (Metric.ball x r) = 0} :=
  (measurableSet_singleton 0).preimage (Measure.measurable_coe Metric.isOpen_ball.measurableSet)
section
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : Ω → Measure (EuclideanSpace ℝ (Fin n) × Measure (EuclideanSpace ℝ (Fin n)))}
  {lamP lamD : ℝ≥0} {rd : ℝ}
/-- **Reduced Palm kernel of the `n`-dimensional Matérn cluster process.** -/
theorem isReducedPalmKernel_matern (hlamD : 0 < lamD) (hrd : 0 < rd)
    (hM : IsMaternClusterProcess P M lamP lamD rd) :
    IsReducedPalmKernel P (neymanScottProcess M)
      (((lamP : ℝ≥0∞) * maternDaughterIntensity n lamD rd Set.univ) • volume)
      (maternReducedPalmKernel P M lamD rd) := by
  let := hM.isProbabilityMeasure; let E := EuclideanSpace ℝ (Fin n)
  let νd := maternDaughterIntensity n lamD rd; let Q_d := νd.poissonLaw
  have hQ_prm := isPoissonRandomMeasure_poissonLaw νd
  have hνd_lt := maternDaughterIntensity_univ_lt_top n lamD rd
  have hνd_pos : 0 < νd Set.univ := by
    rw [maternDaughterIntensity_apply, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hlamD.ne')
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hrd)).ne'
  refine isReducedPalmKernel_iff.mpr
    ⟨isMarkovKernel_maternReducedPalmKernel hM.measurable hlamD hrd, fun g hg ↦ ?_⟩
  let D : ℕ → Set E := fun k ↦ Metric.closedBall 0 k
  let subTrunc : E × Measure E → Measure E :=
    {p | ∀ k, p.2 (D k) < ∞}.indicator fun p ↦ p.2 - Measure.dirac p.1
  let G : E × Measure E → ℝ≥0∞ := fun q ↦ g (q.1, subTrunc q)
  have hG : Measurable G := hg.comp (measurable_fst.prodMk
    (Measure.measurable_indicator_forall_lt_top_sub_dirac (fun _ ↦ measurableSet_closedBall)
      (by ext z; simp [D])))
  have hae_fin : ∀ᵐ ω ∂P, ∀ k, neymanScottProcess M ω (D k) < ∞ :=
    hM.ae_isLocallyFiniteMeasure.mono fun ω hloc k ↦
      (by let := hloc; exact (isCompact_closedBall (0 : E) k).measure_lt_top)
  let H : (E × Measure E) × Measure (E × Measure E) → ℝ≥0∞ :=
    fun q ↦ ∫⁻ z, G (z, q.2.bind clusterPointMap) ∂clusterPointMap q.1
  have hH_meas : Measurable H := by
    convert (Measure.measurable_indicator_lt_top_setLIntegral_param .univ (hG.comp
      ((measurable_fst.comp measurable_snd).prodMk ((Measure.measurable_bind'
        measurable_clusterPointMap).comp measurable_fst)))).comp
      (measurable_snd.prodMk (measurable_clusterPointMap.comp measurable_fst)) using 1
    ext ⟨p, ξ⟩; simp [H, clusterPointMap_univ_lt_top p]
  have h1 : (∫⁻ ω, ∫⁻ z, g (z, neymanScottProcess M ω - Measure.dirac z) ∂neymanScottProcess M ω
      ∂P) = ∫⁻ ω, ∫⁻ z, G (z, neymanScottProcess M ω) ∂neymanScottProcess M ω ∂P :=
    lintegral_congr_ae (hae_fin.mono fun ω hω ↦ lintegral_congr fun z ↦ by simp [G, subTrunc, hω])
  have hbind (ω : Ω) : ∫⁻ z, G (z, neymanScottProcess M ω) ∂neymanScottProcess M ω =
      ∫⁻ p, H (p, M ω) ∂M ω := by
    rw [lintegral_neymanScottProcess M ω (show Measurable fun z : E ↦
        G (z, neymanScottProcess M ω) from hG.comp (measurable_id'.prodMk measurable_const)),
      neymanScottProcess_def]
  have hHm : Measurable fun q : (E × Measure E) × Ω ↦ H (q.1, M q.2 + Measure.dirac q.1) := by
    refine hH_meas.comp ?_; dsimp only [E]; fun_prop
  have hM_prm : IsPoissonRandomMeasure P M ((maternParentIntensity n lamP).prod Q_d) := by
    simpa only [isMaternClusterProcess_def, maternGermIntensity_def,
      neymanScottGermIntensity_def] using hM
  have hae_Q := (hQ_prm.ae_lt_top .univ hνd_lt).and hQ_prm.ae_isIntegerValued
  let K (x y : E) (ω : Ω) :=
    ∫⁻ μ, g (x + y, clusterPointMap (x, μ) + neymanScottProcess M ω) ∂Q_d
  have hred_step (x : E) : (∫⁻ μ, ∫⁻ ω, H ((x, μ), M ω + Measure.dirac (x, μ)) ∂P ∂Q_d) =
      ∫⁻ ω, ∫⁻ y, K x y ω ∂νd ∂P := by
    have hHm : Measurable fun q : Measure E × Ω ↦
        H ((x, q.1), M q.2 + Measure.dirac (x, q.1)) := by
      refine hH_meas.comp ?_; dsimp only [E]; fun_prop
    rw [lintegral_lintegral_swap hHm.aemeasurable]
    refine lintegral_congr_ae (hae_fin.mono fun ω hω ↦ ?_)
    have hg_red : Measurable fun q : E × Measure E ↦
        g (x + q.1, clusterPointMap (x, q.2) + neymanScottProcess M ω) := by
      refine hg.comp ?_; dsimp only [E]; fun_prop
    refine (lintegral_congr_ae (hae_Q.mono fun μ ⟨hμ_lt, hμ_int⟩ ↦ ?_)).trans
      (hQ_prm.lintegral_reduced_mecke hg_red)
    dsimp only [id_eq] at hμ_lt hμ_int
    dsimp only [H]; rw [clusterPointMap_of_lt_top (p := (x, μ)) hμ_lt,
      MeasureTheory.lintegral_map (show Measurable fun z : E ↦
        G (z, (M ω + Measure.dirac (x, μ)).bind clusterPointMap) from
          hG.comp (measurable_id'.prodMk measurable_const)) (measurable_const_add x)]
    have : IsFiniteMeasure μ := ⟨hμ_lt⟩
    refine lintegral_congr_ae (hμ_int.ae_sub_dirac_add_dirac.mono fun y hy ↦ ?_)
    dsimp only [Function.comp_apply, G, subTrunc]
    rw [bind_add_measure_eq _ _ measurable_clusterPointMap, Measure.dirac_bind
      measurable_clusterPointMap, ← neymanScottProcess_def, Set.indicator_of_mem fun k ↦ by
        rw [add_apply]; exact ENNReal.add_lt_top.mpr
          ⟨hω k, (measure_mono (subset_univ _)).trans_lt (clusterPointMap_univ_lt_top _)⟩]
    dsimp only [id_eq]; rw [sub_dirac_cluster_eq hμ_lt hy]
  have hK_raw : Measurable fun q : ((E × E) × Ω) × Measure E ↦ g (q.1.1.1 + q.1.1.2,
      clusterPointMap (q.1.1.1, q.2) + neymanScottProcess M q.1.2) := by
    refine hg.comp ?_; dsimp only [E]; fun_prop
  have hK_meas : Measurable fun q : (E × E) × Ω ↦ K q.1.1 q.1.2 q.2 :=
    hK_raw.lintegral_prod_right'
  have hKx_meas : Measurable fun q : E × E ↦ ∫⁻ ω, K q.1 q.2 ω ∂P := hK_meas.lintegral_prod_right'
  have hL_meas : Measurable fun q : E × E ↦ ∫⁻ ω, K (q.2 - q.1) q.1 ω ∂P :=
    hKx_meas.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)
  have hνd_eq : νd = (νd Set.univ) • maternOffsetProb n lamD rd := by
    rw [maternOffsetProb_def, smul_smul, ENNReal.mul_inv_cancel hνd_pos.ne' hνd_lt.ne, one_smul]
  rw [h1]; simp_rw [hbind]; rw [hM_prm.lintegral_mecke hH_meas,
    lintegral_prod _ hHm.lintegral_prod_right'.aemeasurable, lintegral_congr hred_step,
    lintegral_congr fun x ↦ lintegral_lintegral_swap (show Measurable
      (Function.uncurry fun ω y ↦ K x y ω) from hK_meas.comp (((measurable_const (a := x)).prodMk
        measurable_snd).prodMk measurable_fst)).aemeasurable,
    lintegral_lintegral_swap hKx_meas.aemeasurable]
  simp_rw [maternParentIntensity_def, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul _ hKx_meas.lintegral_prod_left', lintegral_congr fun y ↦ by
    simpa only [add_sub_cancel_right] using MeasureTheory.lintegral_add_right_eq_self
      (fun z ↦ ∫⁻ ω, K (z - y) y ω ∂P) y, lintegral_lintegral_swap hL_meas.aemeasurable]
  rw [lintegral_congr fun z ↦ show (∫⁻ y, ∫⁻ ω, K (z - y) y ω ∂P ∂νd) =
      νd Set.univ * ∫⁻ y, ∫⁻ ω, K (z - y) y ω ∂P ∂maternOffsetProb n lamD rd from by
        conv_lhs => rw [hνd_eq, lintegral_smul_measure, smul_eq_mul]]
  rw [lintegral_const_mul _ hL_meas.lintegral_prod_left']; dsimp only
  rw [← mul_assoc]; refine congrArg _ (lintegral_congr fun z ↦ ?_)
  simp only [K, sub_add_cancel]
  have hyω : Measurable fun q : (E × Ω) × Measure E ↦ g (z,
      maternPalmClusterMap z (q.1.1, q.2) + neymanScottProcess M q.1.2) := by
    refine hg.comp ?_; dsimp only [E]; fun_prop
  rw [lintegral_lintegral_swap hyω.lintegral_prod_right'.aemeasurable]
  exact (lintegral_maternReducedPalmKernel hM.measurable lamD rd z
    (hg.comp (measurable_const.prodMk measurable_id))).symm
/-- **Reduced Palm void probability of an open ball around the origin.** -/
theorem maternReducedPalm_voidProb_ball (hlamD : 0 < lamD)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (r : ℝ) :
    (maternReducedPalmKernel P M lamD rd 0).voidProb id (Metric.ball 0 r) =
      P.voidProb (neymanScottProcess M) (Metric.ball 0 r) *
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd,
          (ENNReal.expNeg ((lamD : ℝ≥0∞) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd ∩ Metric.ball y r)) : ℝ≥0∞)
          ∂((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd))⁻¹ • volume) := by
  let := hM.isProbabilityMeasure; let E := EuclideanSpace ℝ (Fin n)
  let B := Metric.ball (0 : E) r; let B_rd := Metric.ball (0 : E) rd
  let νd := maternDaughterIntensity n lamD rd; let Q_d := νd.poissonLaw
  have hQ_prm := isPoissonRandomMeasure_poissonLaw νd
  let S : Set (Measure E) := {ν | ν B = 0}; let fS : Measure E → ℝ≥0∞ := S.indicator 1
  have hS : MeasurableSet S := measurableSet_ball_eq_zero 0 r
  have hfS : Measurable fS := measurable_one.indicator hS
  have hS_add (ν₁ ν₂ : Measure E) : fS (ν₁ + ν₂) = fS ν₁ * fS ν₂ := by
    by_cases h1 : ν₁ B = 0 <;> by_cases h2 : ν₂ B = 0 <;>
      simp [fS, S, add_apply, add_eq_zero, h1, h2]
  have hμ_eval (y : E) : (∫⁻ μ, fS (maternPalmClusterMap 0 (y, μ)) ∂Q_d) =
      (ENNReal.expNeg ((lamD : ℝ≥0∞) * volume (B_rd ∩ Metric.ball y r)) : ℝ≥0∞) := by
    have hae : (fun μ ↦ fS (maternPalmClusterMap 0 (y, μ))) =ᵐ[Q_d]
        {μ | μ (Metric.ball y r) = 0}.indicator 1 := by
      filter_upwards [hQ_prm.ae_lt_top .univ (maternDaughterIntensity_univ_lt_top n lamD rd)]
        with μ hμ
      have hmap : (maternPalmClusterMap 0 (y, μ)) B = μ (Metric.ball y r) := by
        rw [maternPalmClusterMap_of_lt_top 0 hμ, Measure.map_apply (measurable_const_add (0 - y))
          Metric.isOpen_ball.measurableSet]
        congr 1; ext u; simp [Metric.mem_ball, dist_eq_norm, zero_sub, neg_add_eq_sub]
      by_cases h0 : μ (Metric.ball y r) = 0 <;> simp [fS, S, hmap, h0]
    rw [lintegral_congr_ae hae, lintegral_indicator_one (measurableSet_ball_eq_zero y r),
      show Q_d {μ | μ (Metric.ball y r) = 0} = Q_d.voidProb id (Metric.ball y r) from
        (Measure.voidProb_def _ _ _).symm, hQ_prm.voidProb_eq Metric.isOpen_ball.measurableSet,
      maternDaughterIntensity_apply_of_measurable n lamD rd Metric.isOpen_ball.measurableSet,
      inter_comm]
  have hC_raw : Measurable fun q : E × Measure E ↦ fS (maternPalmClusterMap 0 q) := by
    refine hfS.comp ?_; dsimp only [E]; fun_prop
  have hS_N : Measurable fun ω ↦ fS (neymanScottProcess M ω) := hfS.comp hM.measurable_process
  rw [Measure.voidProb_def]; change (maternReducedPalmKernel P M lamD rd 0) S = _
  rw [← lintegral_indicator_one hS]
  change (∫⁻ ν, fS ν ∂maternReducedPalmKernel P M lamD rd 0) = _
  rw [lintegral_maternReducedPalmKernel hM.measurable lamD rd 0 hfS, lintegral_congr fun ω ↦ by
      simp_rw [hS_add]; exact (lintegral_congr fun y ↦ lintegral_mul_const _
        (hC_raw.comp (measurable_const.prodMk measurable_id'))).trans
        (lintegral_mul_const _ hC_raw.lintegral_prod_right'),
    lintegral_const_mul _ hS_N, show (fun ω ↦ fS (neymanScottProcess M ω)) =
      (neymanScottProcess M ⁻¹' S).indicator 1 from rfl,
    lintegral_indicator_one (hS.preimage hM.measurable_process),
    show P (neymanScottProcess M ⁻¹' S) = P.voidProb (neymanScottProcess M) B from
      (Measure.voidProb_def _ _ _).symm, mul_comm]
  congr 1; rw [maternOffsetProb_eq_inv_volume_smul_restrict hlamD, ← Measure.restrict_smul]
  exact lintegral_congr hμ_eval
/-- Real-valued nearest-neighbor non-void probability at radius `r`. -/
theorem toReal_one_sub_maternReducedPalm_voidProb_ball (hlamD : 0 < lamD)
    (hM : IsMaternClusterProcess P M lamP lamD rd) (r : ℝ) :
    1 - ((maternReducedPalmKernel P M lamD rd 0).voidProb id (Metric.ball 0 r)).toReal =
      1 - (P.voidProb (neymanScottProcess M) (Metric.ball 0 r)).toReal *
        ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd))⁻¹ *
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd, Real.exp (-(lamD : ℝ) *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) rd ∩ Metric.ball y r))
          ∂volume) := by
  let E := EuclideanSpace ℝ (Fin n); let B_rd := Metric.ball (0 : E) rd
  have hvol_lt : volume B_rd < ∞ := volume_ball_lt_top (0 : E) rd
  let g : E → ℝ := fun y ↦ Real.exp (-(lamD : ℝ) * volume.real (B_rd ∩ Metric.ball y r))
  have hT : MeasurableSet {q : E × E | q.2 ∈ B_rd ∧ dist q.2 q.1 < r} :=
    ((Metric.isOpen_ball.preimage continuous_snd).inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const)).measurableSet
  have hg_meas : Measurable g := Real.measurable_exp.comp (measurable_const.mul
    ((show (fun y : E ↦ volume (B_rd ∩ Metric.ball y r)) = _ from funext fun y ↦
      (lintegral_indicator_one (measurable_prodMk_left hT)).symm) ▸
        (measurable_one.indicator hT).lintegral_prod_right').ennreal_toReal)
  have hg_int : IntegrableOn g B_rd volume := by
    let : IsFiniteMeasure ((volume : Measure E).restrict B_rd) := ⟨by simpa using hvol_lt⟩
    exact Integrable.of_mem_Icc 0 1 hg_meas.aemeasurable (ae_of_all _ fun _ ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lamD.2) ENNReal.toReal_nonneg)⟩)
  have hofReal_g (y : E) : (ENNReal.expNeg ((lamD : ℝ≥0∞) * volume (B_rd ∩ Metric.ball y r)) :
      ℝ≥0∞) = ENNReal.ofReal (g y) := by
    rw [← ENNReal.coe_toNNReal ((measure_mono inter_subset_left).trans_lt hvol_lt).ne,
      ← ENNReal.coe_mul, ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hv : ((volume (B_rd ∩ Metric.ball y r)).toNNReal : ℝ) =
        volume.real (B_rd ∩ Metric.ball y r) := rfl; simp [g, hv]
  rw [maternReducedPalm_voidProb_ball hlamD hM r, ENNReal.toReal_mul, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, show (∫⁻ y in B_rd, (ENNReal.expNeg ((lamD : ℝ≥0∞) *
      volume (B_rd ∩ Metric.ball y r)) : ℝ≥0∞) ∂volume) = ENNReal.ofReal (∫ y in B_rd, g y
        ∂volume) by simp_rw [hofReal_g]; exact (ofReal_integral_eq_lintegral_ofReal hg_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Measure.real_def, ENNReal.toReal_ofReal
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ (Real.exp_pos _).le)]
end
/-! ### Non-Vacuity Witness -/
/-- **Non-vacuity witness.** The canonical 2-D unit-parameter Matérn cluster process is a
stationary Matérn cluster process with mean daughter count `π` and contact probability strictly
between `0` and `1` on the unit ball. -/
theorem maternLaw_nonvacuity_witness :
    IsMaternClusterProcess (maternLaw 2 1 1 1) id 1 1 1 ∧
      IsStationaryRandomMeasure (maternLaw 2 1 1 1) (neymanScottProcess id) ∧
      meanDaughterCount 2 1 1 = Real.pi ∧
      0 < 1 - ((maternLaw 2 1 1 1).voidProb (neymanScottProcess id)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal ∧
      1 - ((maternLaw 2 1 1 1).voidProb (neymanScottProcess id)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal < 1 := by
  let E := EuclideanSpace ℝ (Fin 2); have hM := isMaternClusterProcess_maternLaw 2 1 1 1
  have hmean : meanDaughterCount 2 1 1 = Real.pi := by
    rw [meanDaughterCount_def, Metric.unitBallVolume_two]; ring
  rw [toReal_contactProb_ball_eq_exp_integral_inter (by norm_num) hM 1]
  let f : E → ℝ := fun x ↦ 1 - Real.exp (-volume.real (Metric.ball 0 1 ∩ Metric.ball x 1))
  have hf_int : Integrable f volume := by
    convert integrable_one_sub_exp_measure_closedBall_add (E := E)
      (maternDaughterIntensity_univ_lt_top 2 1 1) 1 (isCompact_singleton (x := 0)) using 1
    ext x; rw [show Metric.closedBall x 1 + ({(0 : E)} : Set E) = Metric.closedBall x 1 by simp,
      toReal_maternDaughterIntensity_closedBall (by norm_num : 1 ≤ 2) 1 1 x 1]; simp [f]
  let B_half := Metric.ball (0 : E) (1 / 2); let c : ℝ := 1 - Real.exp (-(Real.pi / 4))
  have hhalf_vol : volume.real B_half = Real.pi / 4 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal Real.pi_pos.le]; ring
  have hmono : ∀ x, B_half.indicator (fun _ ↦ c) x ≤ f x := fun x ↦ by
    by_cases hx : x ∈ B_half
    · rw [indicator_of_mem hx]; refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (by
        rw [← hhalf_vol]; exact ENNReal.toReal_mono ((measure_mono inter_subset_left).trans_lt
          (volume_ball_lt_top (0 : E) 1)).ne (measure_mono fun y hy ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hx hy
            simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
            exact ⟨by linarith, (norm_sub_le y x).trans_lt (by linarith)⟩)))) 1
    · rw [indicator_of_notMem hx]
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
  have hind_int : Integrable (B_half.indicator fun _ ↦ c) volume := (integrableOn_const (C := c)
    (hs := (volume_ball_lt_top _ _).ne)).integrable_indicator Metric.isOpen_ball.measurableSet
  have hI_pos : 0 < ∫ x, f x ∂volume := (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by linarith [Real.pi_pos]))) (by linarith [Real.pi_pos])).trans_le ((by
      rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
        hhalf_vol, mul_comm] : ∫ x, B_half.indicator (fun _ ↦ c) x ∂volume =
          c * (Real.pi / 4)) ▸ integral_mono hind_int hf_int hmono)
  refine ⟨hM, isStationaryRandomMeasure_of_isMaternClusterProcess hM, hmean, ?_, ?_⟩
  · simpa only [f, NNReal.coe_one, neg_mul, one_mul, sub_pos, Real.exp_lt_one_iff,
      neg_lt_zero] using hI_pos
  · exact sub_lt_self 1 (Real.exp_pos _)
end Papers.arxiv_1909_11422
