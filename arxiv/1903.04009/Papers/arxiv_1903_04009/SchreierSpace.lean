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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1903_04009.FunctionSpaces
public import Papers.arxiv_1903_04009.MeasureIso

/-!
# The Schreier Function Space on $(0, \infty)$

Formalization of the Schreier-type function space example in Section 2 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms:

- **Schreier family and function norm**: `schreierFamily` consists of all Lebesgue-measurable
  subsets `A ⊆ (0, ∞)` satisfying `λ(A) ≤ √(inf A)`. `schreierFunctionNorm` sets
  `ρ_Y(f) = ⨆ A : schreierFamily, ∫⁻ t in A, f t` on `PosRealLeb`, and
  `instCompleteSpaceSchreierFunctionSpace` establishes completeness of
  `FunctionSpace schreierFunctionNorm` (so `KoetheFunctionSpace` applies automatically).
- **Interval indicator estimates**: `norm_schreierIocIndicator_le` proves `‖1_{(a, b]}‖_Y ≤ √b`
  (in particular `‖1_{(0, b]}‖_Y ≤ √b`), and `norm_schreierIocIndicator_add_eq` proves the
  repaired exact identity `‖1_{(c, c + b]}‖_Y = b` for `b > 0` and `c ≥ b ^ 2`.
- **Failure of subrearrangement-invariance**:
  `not_isEssentiallySubrearrangementInvariantNorm_schreierFunctionNorm` and
  `not_isSubrearrangementInvariant_schreierFunctionNorm` show that the Schreier space is neither
  subrearrangement-invariant nor essentially subrearrangement-invariant.
- **Formalization Note 2 counterexample**: `erratum2_counterexample_schreier` witnesses at `b = 4`,
  `c = 2` that `√b ≤ c` does not imply `‖1_{(c, c + b]}‖_Y = b`, since `‖1_{(2, 6]}‖_Y ≤ √6 < 4`.

## Main declarations

- `schreierFamily`, `mem_schreierFamily`,
  `empty_mem_schreierFamily`, `posRealIoc`, `measurableSet_posRealIoc`, `posRealIoc_zero`,
  `posRealLebMeasure_posRealIoc_of_nonneg`, `posRealLebMeasure_posRealIoc_le`.
- `schreierFunctionNorm`, `schreierFunctionNorm_apply`,
  `instCompleteSpaceSchreierFunctionSpace`.
- `schreierIocIndicator`, `val_schreierIocIndicator`, `norm_schreierIocIndicator_eq`,
  `norm_schreierIocIndicator_le`, `norm_schreierIocIndicator_add_eq`.
- `FunctionNorm.IsSubrearrangementInvariant.isEssentiallySubrearrangementInvariantNorm`,
  `not_isEssentiallySubrearrangementInvariantNorm_schreierFunctionNorm`,
  `not_isSubrearrangementInvariant_schreierFunctionNorm`, `erratum2_counterexample_schreier`.

## Source correspondence

Corresponds to `Example 2.11` of `arXiv:1903.04009v2`.
-/

public section

namespace Papers.arxiv_1903_04009

open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Schreier Family and Interval Subsets on `(0, ∞)` -/

private lemma bddBelow_image_val (A : Set PosRealLeb) : BddBelow (LebesgueSub.val '' A) :=
  ⟨0, by rintro _ ⟨x, _, rfl⟩; exact x.mem.le⟩

private lemma sInf_image_val_le {A : Set PosRealLeb} {x : PosRealLeb} (hx : x ∈ A) :
    sInf (LebesgueSub.val '' A) ≤ x.val :=
  csInf_le (bddBelow_image_val A) ⟨x, hx, rfl⟩

private lemma measurable_posRealLeb_val : Measurable (LebesgueSub.val : PosRealLeb → ℝ) := by
  intro B hB
  rw [measurableSet_lebesgueSub_iff measurableSet_Ioi.nullMeasurableSet,
    Set.image_preimage_eq_inter_range, LebesgueSub.range_val]
  exact hB.nullMeasurableSet.inter measurableSet_Ioi.nullMeasurableSet

/-- The Schreier family of Lebesgue-measurable subsets `A ⊆ (0, ∞)` satisfying
`λ(A) ≤ √(sInf (val '' A))`. -/
def schreierFamily : Set (Set PosRealLeb) :=
  {A : Set PosRealLeb | MeasurableSet A ∧
    posRealLebMeasure A ≤ ENNReal.ofReal (Real.sqrt (sInf (LebesgueSub.val '' A)))}

/-- Membership characterization for `schreierFamily`. -/
theorem mem_schreierFamily {A : Set PosRealLeb} :
    A ∈ schreierFamily ↔ MeasurableSet A ∧
      posRealLebMeasure A ≤ ENNReal.ofReal (Real.sqrt (sInf (LebesgueSub.val '' A))) :=
  Iff.rfl

/-- The empty set belongs to `schreierFamily`. -/
@[simp] theorem empty_mem_schreierFamily : (∅ : Set PosRealLeb) ∈ schreierFamily :=
  ⟨MeasurableSet.empty, by simp⟩

/-- The half-open interval `(a, b] ∩ (0, ∞)` inside `PosRealLeb`. -/
def posRealIoc (a b : ℝ) : Set PosRealLeb :=
  LebesgueSub.val ⁻¹' Ioc a b

@[simp] theorem mem_posRealIoc {a b : ℝ} {t : PosRealLeb} :
    t ∈ posRealIoc a b ↔ a < t.val ∧ t.val ≤ b :=
  Iff.rfl

/-- Every half-open interval `posRealIoc a b` is measurable in `PosRealLeb`. -/
theorem measurableSet_posRealIoc (a b : ℝ) : MeasurableSet (posRealIoc a b) :=
  measurable_posRealLeb_val measurableSet_Ioc

/-- On `PosRealLeb`, `posRealIoc 0 b` coincides with `{t | t.val ≤ b}`. -/
theorem posRealIoc_zero (b : ℝ) : posRealIoc 0 b = {t : PosRealLeb | t.val ≤ b} := by
  ext t
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨t.mem, h⟩⟩

/-- Measure of `posRealIoc a b` when `0 ≤ a`. -/
theorem posRealLebMeasure_posRealIoc_of_nonneg {a b : ℝ} (ha : 0 ≤ a) :
    posRealLebMeasure (posRealIoc a b) = ENNReal.ofReal (b - a) := by
  have h_sub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  rw [posRealIoc, lebesgueSubMeasure_apply measurableSet_Ioi.nullMeasurableSet,
    Set.image_preimage_eq_inter_range, LebesgueSub.range_val, Set.inter_eq_left.2 h_sub,
    Real.volume_Ioc]

/-- Upper bound `posRealLebMeasure (posRealIoc a b) ≤ ENNReal.ofReal (b - a)` for all `a, b`. -/
theorem posRealLebMeasure_posRealIoc_le (a b : ℝ) :
    posRealLebMeasure (posRealIoc a b) ≤ ENNReal.ofReal (b - a) := by
  rw [posRealIoc, lebesgueSubMeasure_apply measurableSet_Ioi.nullMeasurableSet,
    Set.image_preimage_eq_inter_range, LebesgueSub.range_val, ← Real.volume_Ioc]
  exact measure_mono inter_subset_left

private lemma posRealLebMeasure_posRealIoc_lt_top (a b : ℝ) :
    posRealLebMeasure (posRealIoc a b) < ⊤ :=
  (posRealLebMeasure_posRealIoc_le a b).trans_lt ENNReal.ofReal_lt_top

/-! ### Countable Cover and Schreier Function Norm -/

private noncomputable def smallPiece (k : ℕ) : Set PosRealLeb :=
  posRealIoc (1 / (k + 2 : ℝ)) (1 / (k + 1 : ℝ))

private noncomputable def largePiece (k : ℕ) : Set PosRealLeb :=
  posRealIoc (k + 1 : ℝ) (k + 2 : ℝ)

private lemma subset_smallPiece_mem_schreierFamily (k : ℕ) {B : Set PosRealLeb}
    (hB_mble : MeasurableSet B) (hB_sub : B ⊆ smallPiece k) : B ∈ schreierFamily := by
  rcases eq_empty_or_nonempty B with rfl | hB_ne
  · exact empty_mem_schreierFamily
  · have h_inf : 1 / ((k : ℝ) + 2) ≤ sInf (LebesgueSub.val '' B) := by
      refine le_csInf (hB_ne.image _) ?_
      rintro r ⟨t, ht, rfl⟩
      exact (mem_posRealIoc.1 (hB_sub ht)).1.le
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hk2 : (0 : ℝ) < k + 2 := by positivity
    have hk2_inv : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
    have h_diff_eq : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
        1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    have h_denom_le : (k : ℝ) + 2 ≤ (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := by
      have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) := by nlinarith
      calc (k : ℝ) + 2
        _ = ((k : ℝ) + 2) * 1 := (mul_one _).symm
        _ ≤ ((k : ℝ) + 2) * (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left h1 hk2.le
        _ = (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := by ring
    have h_sq_le : (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ^ 2 ≤ 1 / ((k : ℝ) + 2) := by
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_left zero_le_one hk2 h_denom_le
    have h_le_sqrt : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) ≤
        Real.sqrt (sInf (LebesgueSub.val '' B)) := by
      rw [h_diff_eq]
      exact ((Real.le_sqrt (by positivity) hk2_inv).2 h_sq_le).trans (Real.sqrt_le_sqrt h_inf)
    refine ⟨hB_mble, ?_⟩
    calc posRealLebMeasure B
      _ ≤ posRealLebMeasure (smallPiece k) := measure_mono hB_sub
      _ = ENNReal.ofReal (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) :=
          posRealLebMeasure_posRealIoc_of_nonneg (by positivity)
      _ ≤ ENNReal.ofReal (Real.sqrt (sInf (LebesgueSub.val '' B))) :=
          ENNReal.ofReal_le_ofReal h_le_sqrt

private lemma subset_largePiece_mem_schreierFamily (k : ℕ) {B : Set PosRealLeb}
    (hB_mble : MeasurableSet B) (hB_sub : B ⊆ largePiece k) : B ∈ schreierFamily := by
  rcases eq_empty_or_nonempty B with rfl | hB_ne
  · exact empty_mem_schreierFamily
  · have h_inf : (1 : ℝ) ≤ sInf (LebesgueSub.val '' B) := by
      refine le_csInf (hB_ne.image _) ?_
      rintro r ⟨t, ht, rfl⟩
      have h_lt := (mem_posRealIoc.1 (hB_sub ht)).1
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hk1.trans h_lt.le
    have h_le_sqrt : (1 : ℝ) ≤ Real.sqrt (sInf (LebesgueSub.val '' B)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h_inf
    refine ⟨hB_mble, ?_⟩
    calc posRealLebMeasure B
      _ ≤ posRealLebMeasure (largePiece k) := measure_mono hB_sub
      _ = ENNReal.ofReal (((k : ℝ) + 2) - ((k : ℝ) + 1)) :=
          posRealLebMeasure_posRealIoc_of_nonneg (by positivity)
      _ = ENNReal.ofReal 1 := by ring_nf
      _ ≤ ENNReal.ofReal (Real.sqrt (sInf (LebesgueSub.val '' B))) :=
          ENNReal.ofReal_le_ofReal h_le_sqrt

private lemma mem_iUnion_pieces (t : PosRealLeb) :
    t ∈ (⋃ k : ℕ, smallPiece k) ∪ ⋃ k : ℕ, largePiece k := by
  rcases le_or_gt t.val 1 with ht1 | ht1
  · refine Or.inl (mem_iUnion.2 ?_)
    let n : ℕ := ⌊1 / t.val⌋₊
    have h_inv_ge : 1 ≤ 1 / t.val := one_le_one_div t.mem ht1
    have hn_pos : 1 ≤ n := Nat.floor_pos.2 h_inv_ge
    refine ⟨n - 1, mem_posRealIoc.2 ⟨?_, ?_⟩⟩
    · have hk_eq : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hn_pos)
        push_cast at h
        linarith
      rw [hk_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      rw [← div_lt_iff₀' t.mem]
      exact Nat.lt_floor_add_one (1 / t.val)
    · have hk_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hn_pos)
        push_cast at h
        exact h
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      rw [hk_eq, le_div_iff₀ hn_real, mul_comm, ← le_div_iff₀ t.mem]
      exact Nat.floor_le (by positivity)
  · refine Or.inr (mem_iUnion.2 ?_)
    let m : ℕ := ⌈t.val⌉₊
    have hm_gt : 1 < m := Nat.lt_ceil.2 (by simpa using ht1)
    have hm_ge : 2 ≤ m := hm_gt
    refine ⟨m - 2, mem_posRealIoc.2 ⟨?_, ?_⟩⟩
    · have hk_lt : m - 2 + 1 < m := by omega
      have h_ceil := (Nat.lt_ceil).1 hk_lt
      push_cast at h_ceil
      exact h_ceil
    · have hk_eq : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sub_add_cancel hm_ge)
        push_cast at h
        exact h
      rw [hk_eq]
      exact Nat.le_ceil t.val

/-- The Schreier function norm `ρ_Y(f) = ⨆ A ∈ schreierFamily, ∫⁻ t in A, f t` on
`(PosRealLeb, posRealLebMeasure)`. -/
noncomputable def schreierFunctionNorm : FunctionNorm posRealLebMeasure where
  toFun f := ⨆ A : schreierFamily, ∫⁻ t in A.1, f t ∂posRealLebMeasure
  add_le' {f g} hf _ := iSup_le fun A ↦ by
    simp only [Pi.add_apply]
    rw [lintegral_add_left hf]
    exact add_le_add
      (le_iSup (fun B : schreierFamily ↦ ∫⁻ t in B.1, f t ∂posRealLebMeasure) A)
      (le_iSup (fun B : schreierFamily ↦ ∫⁻ t in B.1, g t ∂posRealLebMeasure) A)
  smul' {a} _ {f} hf := by
    have hne : Nonempty schreierFamily := ⟨⟨∅, empty_mem_schreierFamily⟩⟩
    have h_each : (fun A : schreierFamily ↦
        ∫⁻ t in A.1, ENNReal.ofReal a * f t ∂posRealLebMeasure) =
        fun A : schreierFamily ↦
          ENNReal.ofReal a * ∫⁻ t in A.1, f t ∂posRealLebMeasure := by
      ext A
      exact lintegral_const_mul _ hf
    rw [h_each, ENNReal.mul_iSup]
  eq_zero_iff' {f} hf := by
    constructor
    · intro hzero
      have h_piece_null : ∀ P : Set PosRealLeb, MeasurableSet P →
          (∀ B : Set PosRealLeb, MeasurableSet B → B ⊆ P → B ∈ schreierFamily) →
          posRealLebMeasure (P ∩ {t : PosRealLeb | 0 < f t}) = 0 := by
        intro P hP h_sub
        let B : Set PosRealLeb := P ∩ {t : PosRealLeb | 0 < f t}
        have hB_mble : MeasurableSet B := hP.inter (measurableSet_lt measurable_const hf)
        have hB_mem : B ∈ schreierFamily := h_sub B hB_mble inter_subset_left
        have h_int_zero : ∫⁻ t in B, f t ∂posRealLebMeasure = 0 :=
          le_antisymm
            ((le_iSup (fun A : schreierFamily ↦
              ∫⁻ t in A.1, f t ∂posRealLebMeasure) ⟨B, hB_mem⟩).trans_eq hzero)
            bot_le
        have hae : ∀ᵐ t ∂posRealLebMeasure.restrict B, f t = 0 :=
          (lintegral_eq_zero_iff hf).1 h_int_zero
        rw [ae_restrict_iff' hB_mble] at hae
        rw [ae_iff] at hae
        have h_eq_B : {t : PosRealLeb | ¬ (t ∈ B → f t = 0)} = B := by
          ext t
          simp [B, pos_iff_ne_zero]
        rwa [h_eq_B] at hae
      have h_small_null : ∀ k : ℕ,
          posRealLebMeasure (smallPiece k ∩ {t : PosRealLeb | 0 < f t}) = 0 := fun k ↦
        h_piece_null (smallPiece k) (measurableSet_posRealIoc _ _)
          (fun _ hB_mble hB_sub ↦ subset_smallPiece_mem_schreierFamily k hB_mble hB_sub)
      have h_large_null : ∀ k : ℕ,
          posRealLebMeasure (largePiece k ∩ {t : PosRealLeb | 0 < f t}) = 0 := fun k ↦
        h_piece_null (largePiece k) (measurableSet_posRealIoc _ _)
          (fun _ hB_mble hB_sub ↦ subset_largePiece_mem_schreierFamily k hB_mble hB_sub)
      have h_supp_sub : {t : PosRealLeb | f t ≠ 0} ⊆
          (⋃ k : ℕ, smallPiece k ∩ {t : PosRealLeb | 0 < f t}) ∪
            ⋃ k : ℕ, largePiece k ∩ {t : PosRealLeb | 0 < f t} := by
        intro t ht
        have hft : 0 < f t := pos_iff_ne_zero.2 ht
        rcases mem_iUnion_pieces t with ht_s | ht_l
        · rcases mem_iUnion.1 ht_s with ⟨k, htk⟩
          exact Or.inl (mem_iUnion.2 ⟨k, htk, hft⟩)
        · rcases mem_iUnion.1 ht_l with ⟨k, htk⟩
          exact Or.inr (mem_iUnion.2 ⟨k, htk, hft⟩)
      have h_null : posRealLebMeasure {t : PosRealLeb | f t ≠ 0} = 0 :=
        measure_mono_null h_supp_sub
          (measure_union_null (measure_iUnion_null h_small_null) (measure_iUnion_null h_large_null))
      rw [Filter.EventuallyEq, ae_iff]
      simpa using h_null
    · intro hae
      refine le_antisymm (iSup_le fun A ↦ ?_) bot_le
      have hae_A : f =ᵐ[posRealLebMeasure.restrict A.1] 0 := ae_restrict_of_ae hae
      simp only [lintegral_congr_ae hae_A, Pi.zero_apply, lintegral_zero, le_rfl]
  mono' _ _ hfg := iSup_mono fun _ ↦ lintegral_mono hfg

/-- Explicit supremum formula for `schreierFunctionNorm`. -/
theorem schreierFunctionNorm_apply (f : PosRealLeb → ℝ≥0∞) :
    schreierFunctionNorm f = ⨆ A : schreierFamily, ∫⁻ t in A.1, f t ∂posRealLebMeasure := by
  unfold schreierFunctionNorm
  rfl

/-- Completeness of `FunctionSpace schreierFunctionNorm` (so `KoetheFunctionSpace` applies
automatically). -/
instance instCompleteSpaceSchreierFunctionSpace :
    CompleteSpace (FunctionSpace schreierFunctionNorm) := by
  refine FunctionSpace.completeSpace_of_tsum_le fun g hg ↦ ?_
  rw [schreierFunctionNorm_apply]
  refine iSup_le fun A ↦ ?_
  rw [lintegral_tsum fun k ↦ (hg k).aemeasurable]
  exact tsum_le_tsum (fun k ↦
    (le_iSup (fun B : schreierFamily ↦ ∫⁻ t in B.1, g k t ∂posRealLebMeasure) A).trans_eq
      (schreierFunctionNorm_apply (g k)).symm)

/-! ### Interval Indicators and Norm Estimates -/

private lemma setLIntegral_indicator_one {S : Set PosRealLeb} (hS : MeasurableSet S)
    (A : Set PosRealLeb) :
    ∫⁻ t in A, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂posRealLebMeasure =
      posRealLebMeasure (S ∩ A) := by
  rw [show (fun _ : PosRealLeb ↦ (1 : ℝ≥0∞)) = 1 from rfl,
    lintegral_indicator_one hS, Measure.restrict_apply hS]

private lemma schreierFunctionNorm_indicator_one_le {S : Set PosRealLeb} (hS : MeasurableSet S) :
    schreierFunctionNorm (S.indicator fun _ ↦ (1 : ℝ≥0∞)) ≤ posRealLebMeasure S := by
  rw [schreierFunctionNorm_apply]
  refine iSup_le fun A ↦ ?_
  rw [setLIntegral_indicator_one hS A.1]
  exact measure_mono inter_subset_left

private lemma enorm_indicator_one_eq (S : Set PosRealLeb) :
    (fun ω ↦ ‖S.indicator (fun _ ↦ (1 : ℝ)) ω‖ₑ) = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
  ext ω
  by_cases hω : ω ∈ S <;> simp [hω]

/-- The indicator function `1_{(a, b]}` as an element of `FunctionSpace schreierFunctionNorm`. -/
noncomputable def schreierIocIndicator (a b : ℝ) :
    FunctionSpace schreierFunctionNorm :=
  FunctionSpace.ofMeasurable
    ((measurable_const : Measurable (fun _ : PosRealLeb ↦ (1 : ℝ))).indicator
      (measurableSet_posRealIoc a b))
    (by
      rw [enorm_indicator_one_eq]
      exact (schreierFunctionNorm_indicator_one_le (measurableSet_posRealIoc a b)).trans_lt
        (posRealLebMeasure_posRealIoc_lt_top a b))

/-- Underlying `L⁰` class of `schreierIocIndicator a b`. -/
theorem val_schreierIocIndicator (a b : ℝ) :
    (schreierIocIndicator a b).val =
      AEEqFun.mk ((posRealIoc a b).indicator fun _ ↦ (1 : ℝ))
        ((measurable_const.indicator (measurableSet_posRealIoc a b)).aestronglyMeasurable) := by
  unfold schreierIocIndicator
  exact FunctionSpace.val_ofMeasurable _ _

/-- Exact `schreierFunctionNorm` representation of `‖schreierIocIndicator a b‖`. -/
theorem norm_schreierIocIndicator_eq (a b : ℝ) :
    ‖schreierIocIndicator a b‖ =
      (schreierFunctionNorm ((posRealIoc a b).indicator fun _ ↦ (1 : ℝ≥0∞))).toReal := by
  unfold schreierIocIndicator
  rw [FunctionSpace.norm_ofMeasurable, enorm_indicator_one_eq]

/-- Upper bound `‖1_{(a, b]}‖_Y ≤ √b` for any interval `(a, b]` on `(0, ∞)` (including `a = 0`,
giving `‖1_{(0, b]}‖_Y ≤ √b`). -/
theorem norm_schreierIocIndicator_le (a b : ℝ) :
    ‖schreierIocIndicator a b‖ ≤ Real.sqrt b := by
  rw [norm_schreierIocIndicator_eq]
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg b) ?_
  rw [schreierFunctionNorm_apply]
  refine iSup_le fun A ↦ ?_
  rw [setLIntegral_indicator_one (measurableSet_posRealIoc a b) A.1]
  by_cases hne : (posRealIoc a b ∩ A.1).Nonempty
  · obtain ⟨x, hxS, hxA⟩ := hne
    have h_inf : sInf (LebesgueSub.val '' A.1) ≤ b :=
      (sInf_image_val_le hxA).trans (mem_posRealIoc.1 hxS).2
    exact (measure_mono inter_subset_right).trans
      (A.2.2.trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt h_inf)))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
    exact bot_le

/-- Repaired exact norm identity for shifted intervals: for `b > 0` and `c ≥ b ^ 2`,
`‖1_{(c, c + b]}‖_Y = b`. -/
theorem norm_schreierIocIndicator_add_eq {b c : ℝ} (hb : 0 < b) (hc : b ^ 2 ≤ c) :
    ‖schreierIocIndicator c (c + b)‖ = b := by
  have hc0 : 0 ≤ c := (sq_nonneg b).trans hc
  let A : Set PosRealLeb := posRealIoc c (c + b)
  have hA_mble : MeasurableSet A := measurableSet_posRealIoc c (c + b)
  have hA_meas : posRealLebMeasure A = ENNReal.ofReal b := by
    simpa [A, add_sub_cancel_left] using posRealLebMeasure_posRealIoc_of_nonneg (b := c + b) hc0
  have hA_ne : A.Nonempty := ⟨⟨c + b, add_pos_of_nonneg_of_pos hc0 hb⟩, by simp [A, hb]⟩
  have hc_le_inf : c ≤ sInf (LebesgueSub.val '' A) := by
    refine le_csInf (hA_ne.image _) ?_
    rintro r ⟨t, ht, rfl⟩
    exact (mem_posRealIoc.1 ht).1.le
  have hb_le_sqrt : b ≤ Real.sqrt (sInf (LebesgueSub.val '' A)) :=
    ((Real.le_sqrt hb.le hc0).2 hc).trans (Real.sqrt_le_sqrt hc_le_inf)
  have hA_mem : A ∈ schreierFamily :=
    ⟨hA_mble, hA_meas.symm ▸ ENNReal.ofReal_le_ofReal hb_le_sqrt⟩
  have h_norm_eq :
      schreierFunctionNorm (A.indicator fun _ ↦ (1 : ℝ≥0∞)) = ENNReal.ofReal b := by
    refine le_antisymm ((schreierFunctionNorm_indicator_one_le hA_mble).trans_eq hA_meas) ?_
    rw [schreierFunctionNorm_apply]
    refine le_trans ?_ (le_iSup (fun B : schreierFamily ↦
      ∫⁻ t in B.1, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂posRealLebMeasure) ⟨A, hA_mem⟩)
    rw [setLIntegral_indicator_one hA_mble A, inter_self, hA_meas]
  rw [norm_schreierIocIndicator_eq, show posRealIoc c (c + b) = A from rfl, h_norm_eq,
    ENNReal.toReal_ofReal hb.le]

/-! ### Failure of (Essential) Subrearrangement-Invariance and Formalization Note 2 -/

private lemma measurableSet_Ioi_gt (d : ℝ) : MeasurableSet {x : PosRealLeb | d < x.val} :=
  measurable_posRealLeb_val measurableSet_Ioi

private lemma image_val_Ioi_gt (d : ℝ) (hd : 0 ≤ d) :
    LebesgueSub.val '' {x : PosRealLeb | d < x.val} = Ioi d := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hr; exact ⟨⟨r, hd.trans_lt hr⟩, hr, rfl⟩

private noncomputable def lebesgueSubMOIsoOfEq {E₁ E₂ : Set ℝ} (h : E₁ = E₂) :
    MOIso (lebesgueSubMeasure E₁) (lebesgueSubMeasure E₂) := by
  subst h
  exact MOIso.refl _

private lemma lebesgueSubMOIsoOfEq_apply {E₁ E₂ : Set ℝ} (h : E₁ = E₂) (x : LebesgueSub E₁) :
    (lebesgueSubMOIsoOfEq h x).val = x.val := by
  subst h
  rfl

private noncomputable def shiftPosRealToGtMOIso (d : ℝ) (hd : 0 ≤ d) :
    MOIso posRealLebMeasure
      (posRealLebMeasure.comap Subtype.val : Measure {x : PosRealLeb | d < x.val}) :=
  ((shiftMOIso d).trans (lebesgueSubMOIsoOfEq (image_val_Ioi_gt d hd).symm)).trans
    (lebesgueSubSubtypeMOIso measurableSet_Ioi.nullMeasurableSet
      {x : PosRealLeb | d < x.val} (measurableSet_Ioi_gt d)).symm

private lemma shiftPosRealToGtMOIso_apply_val (d : ℝ) (hd : 0 ≤ d) (t : PosRealLeb) :
    (shiftPosRealToGtMOIso d hd t).1.val = t.val + d := by
  unfold shiftPosRealToGtMOIso
  rw [MOIso.trans_apply, MOIso.trans_apply]
  change ((lebesgueSubSubtypeMOIso measurableSet_Ioi.nullMeasurableSet
    {x : PosRealLeb | d < x.val} (measurableSet_Ioi_gt d)).symm _ : ℝ) = _
  rw [lebesgueSubSubtypeMOIso_symm_apply, lebesgueSubMOIsoOfEq_apply, shiftMOIso_apply]

/-- Every subrearrangement-invariant function norm is essentially subrearrangement-invariant. -/
theorem FunctionNorm.IsSubrearrangementInvariant.isEssentiallySubrearrangementInvariantNorm
    {Ω : Type*} [MeasurableSpace Ω] [LinearOrder Ω] {μ : Measure Ω} {ρ : FunctionNorm μ}
    (hρ : ρ.IsSubrearrangementInvariant) : IsEssentiallySubrearrangementInvariantNorm ρ := by
  rw [isEssentiallySubrearrangementInvariantNorm_iff]
  refine ⟨fun f ↦ ‖f‖, isEquivBanachNorm_norm ρ, ?_⟩
  rw [isSubrearrangementInvariantNorm_iff]
  intro f f_comp F hF m hf
  have h := (FunctionNorm.isSubrearrangementInvariant_iff ρ).1 hρ f F hF m
  rw [← hf] at h
  simp only [FunctionSpace.norm_def, h]

/-- The Schreier function space `FunctionSpace schreierFunctionNorm` is not essentially
subrearrangement-invariant. -/
theorem not_isEssentiallySubrearrangementInvariantNorm_schreierFunctionNorm :
    ¬ IsEssentiallySubrearrangementInvariantNorm schreierFunctionNorm := by
  rw [isEssentiallySubrearrangementInvariantNorm_iff]
  rintro ⟨N, hN_eq, hN_sri⟩
  rw [isEquivBanachNorm_iff] at hN_eq
  rw [isSubrearrangementInvariantNorm_iff] at hN_sri
  rcases hN_eq with ⟨_, _, _, c, hc, C, hC, hcC⟩
  let b : ℝ := (C / c) ^ 2 + 1
  have hb_pos : 0 < b := by positivity
  have h_sqrt_gt : C / c < Real.sqrt b :=
    (Real.lt_sqrt (div_nonneg hC.le hc.le)).2 (lt_add_one _)
  let f := schreierIocIndicator (b ^ 2) (b ^ 2 + b)
  let g := schreierIocIndicator 0 b
  let F : Set PosRealLeb := {x : PosRealLeb | b ^ 2 < x.val}
  have hF : MeasurableSet F := measurableSet_Ioi_gt (b ^ 2)
  let m := shiftPosRealToGtMOIso (b ^ 2) (sq_nonneg b)
  have hf_mble : Measurable ((posRealIoc (b ^ 2) (b ^ 2 + b)).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_posRealIoc (b ^ 2) (b ^ 2 + b))
  have hg_mble : Measurable ((posRealIoc 0 b).indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator (measurableSet_posRealIoc 0 b)
  have h_ind_eq : f.indicator hF = f := by
    refine FunctionSpace.ext (AEEqFun.ext ?_)
    filter_upwards [AEEqFun.coeFn_mk (F.indicator f.val)
        (f.val.aestronglyMeasurable.indicator hF),
      AEEqFun.coeFn_mk ((posRealIoc (b ^ 2) (b ^ 2 + b)).indicator fun _ ↦ (1 : ℝ))
        hf_mble.aestronglyMeasurable] with t ht1 ht2
    rw [FunctionSpace.val_indicator, ht1]
    by_cases htF : t ∈ F
    · rw [Set.indicator_of_mem htF]
    · have htS : t ∉ posRealIoc (b ^ 2) (b ^ 2 + b) := fun h ↦ htF h.1
      rw [Set.indicator_of_notMem htF]
      have hft : f.val t = 0 := by
        rw [val_schreierIocIndicator]
        rw [ht2, Set.indicator_of_notMem htS]
      exact hft.symm
  have hg_eq : g.val = moPrecomp hF m f.val := by
    refine AEEqFun.ext ?_
    have hae_f : (fun t : PosRealLeb ↦ f.val (m t).1) =ᵐ[posRealLebMeasure]
        fun t : PosRealLeb ↦
          (posRealIoc (b ^ 2) (b ^ 2 + b)).indicator (fun _ ↦ (1 : ℝ)) (m t).1 := by
      refine (moIso_coe_quasiMeasurePreserving hF m).ae
        (p := fun x : PosRealLeb ↦
          f.val x = (posRealIoc (b ^ 2) (b ^ 2 + b)).indicator (fun _ ↦ (1 : ℝ)) x) ?_
      filter_upwards [AEEqFun.coeFn_mk ((posRealIoc (b ^ 2) (b ^ 2 + b)).indicator
        fun _ ↦ (1 : ℝ)) hf_mble.aestronglyMeasurable] with x hx
      rw [val_schreierIocIndicator]
      exact hx
    filter_upwards [AEEqFun.coeFn_mk ((posRealIoc 0 b).indicator fun _ ↦ (1 : ℝ))
        hg_mble.aestronglyMeasurable,
      moPrecomp_eq_mk hF m f.val, hae_f] with t hgt hm_eq hf_shift
    rw [val_schreierIocIndicator, hgt, hm_eq, hf_shift]
    have hm_val : (m t).1.val = t.val + b ^ 2 :=
      shiftPosRealToGtMOIso_apply_val (b ^ 2) (sq_nonneg b) t
    have h_mem_iff : (m t).1 ∈ posRealIoc (b ^ 2) (b ^ 2 + b) ↔ t ∈ posRealIoc 0 b := by
      rw [mem_posRealIoc, mem_posRealIoc, hm_val]
      constructor
      · rintro ⟨_, h2⟩
        exact ⟨t.mem, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    by_cases ht : t ∈ posRealIoc 0 b
    · have hmt : (m t).1 ∈ posRealIoc (b ^ 2) (b ^ 2 + b) := h_mem_iff.2 ht
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hmt]
    · have hmt : (m t).1 ∉ posRealIoc (b ^ 2) (b ^ 2 + b) := fun h ↦ ht (h_mem_iff.1 h)
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem hmt]
  have hN_eq : N g = N f := by
    simpa only [h_ind_eq] using hN_sri f g F hF m hg_eq
  have hf_norm : ‖f‖ = b := norm_schreierIocIndicator_add_eq hb_pos le_rfl
  have hg_norm : ‖g‖ ≤ Real.sqrt b := norm_schreierIocIndicator_le 0 b
  have h_ineq : c * b ≤ C * Real.sqrt b := by
    calc c * b
      _ = c * ‖f‖ := by rw [hf_norm]
      _ ≤ N f := (hcC f).1
      _ = N g := hN_eq.symm
      _ ≤ C * ‖g‖ := (hcC g).2
      _ ≤ C * Real.sqrt b := mul_le_mul_of_nonneg_left hg_norm hC.le
  have h_strict : C * Real.sqrt b < c * b := by
    have h1 : C < c * Real.sqrt b := by
      simpa [mul_comm] using (div_lt_iff₀ hc).1 h_sqrt_gt
    calc C * Real.sqrt b
      _ < (c * Real.sqrt b) * Real.sqrt b :=
          mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.2 hb_pos)
      _ = c * (Real.sqrt b * Real.sqrt b) := by ring
      _ = c * b := by rw [Real.mul_self_sqrt hb_pos.le]
  exact (h_ineq.trans_lt h_strict).false

/-- The Schreier function norm `schreierFunctionNorm` is not subrearrangement-invariant. -/
theorem not_isSubrearrangementInvariant_schreierFunctionNorm :
    ¬ schreierFunctionNorm.IsSubrearrangementInvariant :=
  fun h ↦ not_isEssentiallySubrearrangementInvariantNorm_schreierFunctionNorm
    h.isEssentiallySubrearrangementInvariantNorm

/-- Counterexample showing that `√b ≤ c` is insufficient for `‖1_{(c, c + b]}‖_Y = b`: at
`b = 4` and `c = 2`, one has `√4 ≤ 2`, yet `‖1_{(2, 6]}‖_Y ≤ √6 < 4` (and hence
`‖1_{(2, 6]}‖_Y ≠ 4`). -/
theorem erratum2_counterexample_schreier :
    0 < (4 : ℝ) ∧ Real.sqrt 4 ≤ (2 : ℝ) ∧
      ‖schreierIocIndicator 2 6‖ ≤ Real.sqrt 6 ∧
      Real.sqrt 6 < (4 : ℝ) ∧
      ‖schreierIocIndicator 2 (2 + 4)‖ ≠ (4 : ℝ) ∧
      ¬ (∀ b c : ℝ, 0 < b → Real.sqrt b ≤ c → ‖schreierIocIndicator c (c + b)‖ = b) := by
  have h_sqrt4 : Real.sqrt 4 ≤ (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_le : ‖schreierIocIndicator 2 6‖ ≤ Real.sqrt 6 := norm_schreierIocIndicator_le 2 6
  have h_lt : Real.sqrt 6 < (4 : ℝ) :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 4)).2 (by norm_num)
  have h_ne : ‖schreierIocIndicator 2 (2 + 4)‖ ≠ (4 : ℝ) := by
    rw [show (2 + 4 : ℝ) = 6 by norm_num]
    exact (h_le.trans_lt h_lt).ne
  refine ⟨by norm_num, h_sqrt4, h_le, h_lt, h_ne, fun h ↦ ?_⟩
  exact h_ne (h 4 2 (by norm_num) h_sqrt4)

end Papers.arxiv_1903_04009
