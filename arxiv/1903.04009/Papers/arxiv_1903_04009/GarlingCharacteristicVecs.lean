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

public import Mathlib.Topology.Algebra.Module.Basic
public import Papers.arxiv_1903_04009.GarlingSeqSpace
public import Papers.arxiv_1903_04009.GarlingSpaces

import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Characteristic Vectors and Induced Weights in Garling Function Spaces

Normalization constants, induced Garling sequence weights, piecewise-shift gluing
$\mathbb{MO}$-isomorphisms, and normalized characteristic vectors supporting `Lemma 4.2` in
Section 4 of Ben Wallis, *"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`),
proved under standard Lean axioms:

- **Normalization constant and induced sequence weight**: `garlingWeightConst`,
  `garlingWeightConst_pos`, `garlingIntervalWeight`, `garlingIntervalWeight_zero`, and
  `isGarlingSeqWeight_garlingIntervalWeight`.
- **Piecewise-shift gluing $\mathbb{MO}$-isomorphism**: `glueUnitShiftMOIso` and
  `lintegral_W_preimage_le_Ioc`.
- **Normalized characteristic vectors and closed span**: `posRealSubExtend`, `garlingCharVec`,
  `garlingCharUnit`, and `garlingCharSubspace`.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

/-! ### Weight Normalization Constant and Induced Sequence Weight -/

/-- Normalization constant `K = ∫₀¹ W(t) dt` for a Garling weight `W`. -/
noncomputable def garlingWeightConst (W : ℝ → ℝ) : ℝ :=
  (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t)).toReal

theorem garlingWeightConst_def (W : ℝ → ℝ) :
    garlingWeightConst W = (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t)).toReal := by
  unfold garlingWeightConst; rfl

theorem ennreal_ofReal_garlingWeightConst {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    ENNReal.ofReal (garlingWeightConst W) = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) := by
  rw [garlingWeightConst_def, ENNReal.ofReal_toReal hW.lintegral_Ioc_lt_top.ne]

theorem garlingWeightConst_pos {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    0 < garlingWeightConst W := by
  rw [garlingWeightConst_def]
  refine ENNReal.toReal_pos ?_ hW.lintegral_Ioc_lt_top.ne
  have h1 : ENNReal.ofReal (W 1) = ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W 1) := by
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h_le : ENNReal.ofReal (W 1) ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) := by
    rw [h1]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    exact hW.isGarlingPreWeight.antitoneOn (mem_Ioi.2 ht.1) (mem_Ioi.2 zero_lt_one) ht.2
  exact ((ENNReal.ofReal_pos.2 (hW.isGarlingPreWeight.pos zero_lt_one)).trans_le h_le).ne'

/-- Sequence weight `w(k) = K⁻¹ ∫_k^{k+1} W(t) dt` induced by a Garling weight `W`. -/
noncomputable def garlingIntervalWeight (W : ℝ → ℝ) (k : ℕ) : ℝ :=
  (garlingWeightConst W)⁻¹ *
    (∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t)).toReal

theorem garlingIntervalWeight_def (W : ℝ → ℝ) (k : ℕ) :
    garlingIntervalWeight W k =
      (garlingWeightConst W)⁻¹ *
        (∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t)).toReal := by
  unfold garlingIntervalWeight; rfl

@[simp] theorem garlingIntervalWeight_zero {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    garlingIntervalWeight W 0 = 1 := by
  rw [garlingIntervalWeight_def, Nat.cast_zero, zero_add, ← garlingWeightConst_def]
  exact inv_mul_cancel₀ (garlingWeightConst_pos hW).ne'

private lemma lintegral_Ioc_nat_W_lt_top {W : ℝ → ℝ} (hW : IsGarlingWeight W) (k : ℕ) :
    ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t) < ⊤ :=
  (lintegral_mono_set fun t ht ↦ by
    have ht' : (k : ℝ) < t ∧ t ≤ (k : ℝ) + 1 := ht
    exact show (0 : ℝ) < t ∧ t < (k + 2 : ℝ) from
      ⟨lt_of_le_of_lt (Nat.cast_nonneg k) ht'.1, by linarith [ht'.2]⟩).trans_lt
    (hW.lintegral_Ioo_lt_top (k + 2 : ℝ))

private lemma sum_lintegral_Ioc_W (W : ℝ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t) =
      ∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ,
      ← lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      Set.Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg N) (by linarith)]

private lemma sum_garlingIntervalWeight {W : ℝ → ℝ} (hW : IsGarlingWeight W) (N : ℕ) :
    ∑ k ∈ Finset.range N, garlingIntervalWeight W k =
      (garlingWeightConst W)⁻¹ *
        (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t)).toReal := by
  simp_rw [garlingIntervalWeight_def, ← Finset.mul_sum]
  rw [← ENNReal.toReal_sum (fun k _ ↦ (lintegral_Ioc_nat_W_lt_top hW k).ne), sum_lintegral_Ioc_W]

/-- The interval-averaged weight `garlingIntervalWeight W` is a valid Garling sequence weight. -/
theorem isGarlingSeqWeight_garlingIntervalWeight {W : ℝ → ℝ} (hW : IsGarlingWeight W) :
    IsGarlingSeqWeight (garlingIntervalWeight W) := by
  have hK_pos : 0 < garlingWeightConst W := garlingWeightConst_pos hW
  have h_nn : ∀ k : ℕ, 0 ≤ garlingIntervalWeight W k := fun k ↦ by
    rw [garlingIntervalWeight_def]
    exact mul_nonneg (inv_nonneg.2 hK_pos.le) ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    rw [garlingIntervalWeight_def]
    refine mul_pos (inv_pos.2 hK_pos) (ENNReal.toReal_pos ?_ (lintegral_Ioc_nat_W_lt_top hW k).ne)
    have hconst : ENNReal.ofReal (W (k + 1 : ℝ)) =
        ∫⁻ _ in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W (k + 1 : ℝ)) := by
      rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
    have h_low : ENNReal.ofReal (W (k + 1 : ℝ)) ≤
        ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t) := by
      rw [hconst]
      refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
      exact hW.isGarlingPreWeight.antitoneOn (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)
        (mem_Ioi.2 (by positivity)) ht.2
    exact ((ENNReal.ofReal_pos.2 (hW.isGarlingPreWeight.pos (by positivity))).trans_le h_low).ne'
  · intro m n hmn
    rw [garlingIntervalWeight_def, garlingIntervalWeight_def]
    refine mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (lintegral_Ioc_nat_W_lt_top hW m).ne ?_) (inv_nonneg.2 hK_pos.le)
    let d : ℝ := (n : ℝ) - (m : ℝ)
    have hd : 0 ≤ d := sub_nonneg.2 (Nat.cast_le.2 hmn)
    let wExt := posRealExtend (fun t : PosRealLeb ↦ ENNReal.ofReal (W t.val))
    have hw_ae : AEMeasurable wExt volume :=
      aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.isGarlingPreWeight.measurable)
    have h_eq_n : ∫⁻ t in Set.Ioc (n : ℝ) (n + 1 : ℝ), ENNReal.ofReal (W t) =
        ∫⁻ t, (Set.Ioc (n : ℝ) (n + 1 : ℝ)).indicator wExt t := by
      rw [lintegral_indicator measurableSet_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      dsimp only [wExt]
      exact (posRealExtend_of_pos (fun s : PosRealLeb ↦ ENNReal.ofReal (W s.val))
        (lt_of_le_of_lt (Nat.cast_nonneg n) ht.1)).symm
    have h_shift : ∫⁻ t, (Set.Ioc (n : ℝ) (n + 1 : ℝ)).indicator wExt t =
        ∫⁻ t, (Set.Ioc (n : ℝ) (n + 1 : ℝ)).indicator wExt (t + d) :=
      ((measurePreserving_add_right volume d).lintegral_comp'
        (hw_ae.indicator measurableSet_Ioc)).symm
    have h_ind : (fun t : ℝ ↦ (Set.Ioc (n : ℝ) (n + 1 : ℝ)).indicator wExt (t + d)) =
        (Set.Ioc (m : ℝ) (m + 1 : ℝ)).indicator (fun t ↦ wExt (t + d)) := by
      ext t
      by_cases ht : t ∈ Set.Ioc (m : ℝ) (m + 1 : ℝ)
      · have htd : t + d ∈ Set.Ioc (n : ℝ) (n + 1 : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [ht, htd]
      · have htd : t + d ∉ Set.Ioc (n : ℝ) (n + 1 : ℝ) := fun h ↦
          ht ⟨by linarith [h.1], by linarith [h.2]⟩
        simp [ht, htd]
    rw [h_eq_n, h_shift, h_ind, lintegral_indicator measurableSet_Ioc]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg m) ht.1
    have htd0 : 0 < t + d := by linarith
    dsimp only [wExt]
    rw [posRealExtend_of_pos _ htd0]
    exact ENNReal.ofReal_le_ofReal (hW.isGarlingPreWeight.antitoneOn ht0 htd0 (by linarith))
  · have h_le : ∀ k : ℕ, 1 ≤ k →
        garlingIntervalWeight W k ≤ (garlingWeightConst W)⁻¹ * W k := fun k hk ↦ by
      rw [garlingIntervalWeight_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hK_pos.le)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
      have h_int : ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t) ≤
          ENNReal.ofReal (W k) := by
        calc ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W t)
          _ ≤ ∫⁻ _ in Set.Ioc (k : ℝ) (k + 1 : ℝ), ENNReal.ofReal (W k) :=
              setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal
                (hW.isGarlingPreWeight.antitoneOn hk0 (hk0.trans ht.1) ht.1.le)
          _ = ENNReal.ofReal (W k) := by
              rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
                ENNReal.ofReal_one, mul_one]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_int).trans_eq
        (ENNReal.toReal_ofReal (hW.isGarlingPreWeight.pos hk0).le)
    have h_lim : Tendsto (fun k : ℕ ↦ (garlingWeightConst W)⁻¹ * W k) atTop (𝓝 0) := by
      simpa using (hW.isGarlingPreWeight.tendsto_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (garlingWeightConst W)⁻¹
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
      (Filter.Eventually.of_forall h_nn) (eventually_atTop.2 ⟨1, h_le⟩)
  · intro hsum
    let S : ℝ := ∑' k : ℕ, garlingIntervalWeight W k
    have h_bd : ∀ N : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t) ≤
        ENNReal.ofReal (garlingWeightConst W * S) := fun N ↦ by
      have h_sum_le := hsum.sum_le_tsum (Finset.range N) (fun k _ ↦ h_nn k)
      rw [sum_garlingIntervalWeight hW N] at h_sum_le
      have h_real : (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t)).toReal ≤
          garlingWeightConst W * S := by
        calc (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t)).toReal
          _ = garlingWeightConst W * ((garlingWeightConst W)⁻¹ *
                (∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t)).toReal) := by
              rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
          _ ≤ garlingWeightConst W * S := mul_le_mul_of_nonneg_left h_sum_le hK_pos.le
      have h_fin : ∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t) ≠ ⊤ := by
        rw [← sum_lintegral_Ioc_W]
        exact (ENNReal.sum_lt_top.2 fun k _ ↦ lintegral_Ioc_nat_W_lt_top hW k).ne
      rw [← ENNReal.ofReal_toReal h_fin]
      exact ENNReal.ofReal_le_ofReal h_real
    have h_union : (⋃ N : ℕ, Set.Ioc (0 : ℝ) (N : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      exact ⟨fun ⟨_, ht0, _⟩ ↦ ht0, fun ht0 ↦ let ⟨N, hN⟩ := exists_nat_ge t; ⟨N, ht0, hN⟩⟩
    have h_dir : Directed (· ⊆ ·) (fun N : ℕ ↦ Set.Ioc (0 : ℝ) (N : ℝ)) := fun m n ↦
      ⟨max m n, Set.Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_left m n)),
        Set.Ioc_subset_Ioc_right (Nat.cast_le.2 (le_max_right m n))⟩
    have h_top : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (W t) ≤
        ENNReal.ofReal (garlingWeightConst W * S) := by
      rw [← h_union, setLIntegral_iUnion_of_directed _ h_dir]; exact iSup_le h_bd
    rw [hW.isGarlingPreWeight.lintegral_Ioi_eq_top] at h_top
    exact absurd h_top (not_le_of_gt ENNReal.ofReal_lt_top)

/-! ### Unit Block Intervals and Piecewise-Shift Gluing $\mathbb{MO}$-Isomorphism -/

private lemma pairwise_disjoint_Ioc_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc (φ k : ℝ) ((φ k : ℝ) + 1)) := by
  intro i j hij
  change Disjoint (Set.Ioc (φ i : ℝ) ((φ i : ℝ) + 1)) (Set.Ioc (φ j : ℝ) ((φ j : ℝ) + 1))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact Set.Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt (hφ hlt))
  · exact (Set.Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt (hφ hlt))).symm

private lemma pairwise_disjoint_Ioc_nat :
    Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := fun i j hij ↦ by
  simpa only [id_eq] using pairwise_disjoint_Ioc_strictMono strictMono_id hij

private def unitBlock (k : ℕ) : Set PosRealLeb :=
  {t : PosRealLeb | (k : ℝ) < t.val ∧ t.val ≤ (k : ℝ) + 1}

private lemma measurableSet_unitBlock (k : ℕ) : MeasurableSet (unitBlock k) :=
  (measurableSet_lt measurable_const measurable_posRealLeb_val).inter
    (measurableSet_le measurable_posRealLeb_val measurable_const)

private lemma posRealLebMeasure_unitBlock (k : ℕ) : posRealLebMeasure (unitBlock k) = 1 := by
  have himg : LebesgueSub.val '' unitBlock k = Set.Ioc (k : ℝ) (k + 1 : ℝ) := by
    ext t
    exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun ⟨ht1, ht2⟩ ↦
      ⟨⟨t, lt_of_le_of_lt (Nat.cast_nonneg k) ht1⟩, ⟨ht1, ht2⟩, rfl⟩⟩
  rw [posRealLebMeasure_image_eq_volume, himg, Real.volume_Ioc, add_sub_cancel_left,
    ENNReal.ofReal_one]

private lemma pairwise_disjoint_unitBlock : Pairwise (Disjoint on unitBlock) := fun i j hij ↦ by
  change Disjoint (unitBlock i) (unitBlock j)
  rw [disjoint_left]
  exact fun _ hi hj ↦ disjoint_left.1 (pairwise_disjoint_Ioc_nat hij) hi hj

private noncomputable def unitBlockIdx (t : PosRealLeb) : ℕ := Nat.ceil t.val - 1

private lemma mem_unitBlock_unitBlockIdx (t : PosRealLeb) : t ∈ unitBlock (unitBlockIdx t) := by
  have hpos : 0 < Nat.ceil t.val := Nat.ceil_pos.2 t.mem
  have hceil_cast : (Nat.ceil t.val : ℝ) = (unitBlockIdx t : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  have hlt : (Nat.ceil t.val : ℝ) < t.val + 1 := Nat.ceil_lt_add_one t.mem.le
  exact ⟨by linarith, (Nat.le_ceil t.val).trans_eq hceil_cast⟩

private lemma unitBlockIdx_eq_iff {t : PosRealLeb} {k : ℕ} :
    unitBlockIdx t = k ↔ t ∈ unitBlock k := by
  refine ⟨fun h ↦ h ▸ mem_unitBlock_unitBlockIdx t, fun hk ↦ ?_⟩
  by_contra hne
  exact (disjoint_left.1 (pairwise_disjoint_unitBlock hne)) (mem_unitBlock_unitBlockIdx t) hk

private lemma unitBlockIdx_mono {t₁ t₂ : PosRealLeb} (h : t₁ ≤ t₂) :
    unitBlockIdx t₁ ≤ unitBlockIdx t₂ :=
  Nat.sub_le_sub_right (Nat.ceil_mono (LebesgueSub.coe_le_coe.2 h)) 1

private lemma unique_block_of_strictMono {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : PosRealLeb}
    {k₁ k₂ : ℕ} (h₁ : x ∈ unitBlock (φ k₁)) (h₂ : x ∈ unitBlock (φ k₂)) : k₁ = k₂ := by
  by_contra hne
  exact (disjoint_left.1 (pairwise_disjoint_unitBlock (hφ.injective.ne hne))) h₁ h₂

private lemma volume_shift_pieces_eq {a b : ℕ → ℝ} {X Y : Set ℝ}
    (hX_m : NullMeasurableSet X volume)
    (hX_eq : X = ⋃ k : ℕ, X ∩ Set.Ioc (a k) (a k + 1))
    (hY_eq : Y = ⋃ k : ℕ, (· + (a k - b k)) ⁻¹' (X ∩ Set.Ioc (a k) (a k + 1)))
    (ha_disj : Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc (a k) (a k + 1)))
    (hb_disj : Pairwise (Disjoint on fun k : ℕ ↦ Set.Ioc (b k) (b k + 1))) :
    NullMeasurableSet Y volume ∧ volume Y = volume X := by
  let U_k : ℕ → Set ℝ := fun k ↦ X ∩ Set.Ioc (a k) (a k + 1)
  let P_k : ℕ → Set ℝ := fun k ↦ (· + (a k - b k)) ⁻¹' U_k k
  have hUk_m : ∀ k : ℕ, NullMeasurableSet (U_k k) volume := fun k ↦
    hX_m.inter measurableSet_Ioc.nullMeasurableSet
  have hPk_m : ∀ k : ℕ, NullMeasurableSet (P_k k) volume := fun k ↦
    (hUk_m k).preimage (measurePreserving_add_right volume _).quasiMeasurePreserving
  have hUk_disj : Pairwise (Disjoint on U_k) := fun i j hij ↦
    (ha_disj hij).mono inter_subset_right inter_subset_right
  have hPk_disj : Pairwise (Disjoint on P_k) := fun i j hij ↦
    (hb_disj hij).mono
      (fun _ hx ↦ show (b i : ℝ) < _ ∧ _ ≤ (b i : ℝ) + 1 from
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
      (fun _ hx ↦ show (b j : ℝ) < _ ∧ _ ≤ (b j : ℝ) + 1 from
        ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
  have hY_sum : volume (⋃ k, P_k k) = ∑' k, volume (P_k k) :=
    measure_iUnion₀ (fun i j hij ↦ (hPk_disj hij).aedisjoint) hPk_m
  have hX_sum : volume (⋃ k, U_k k) = ∑' k, volume (U_k k) :=
    measure_iUnion₀ (fun i j hij ↦ (hUk_disj hij).aedisjoint) hUk_m
  refine ⟨hY_eq ▸ NullMeasurableSet.iUnion hPk_m, ?_⟩
  rw [hY_eq, hY_sum, hX_eq, hX_sum]
  exact tsum_congr fun k ↦ measure_preimage_add_right _ _ _

private lemma mp_posReal_comap_equiv {S : Set PosRealLeb} (hS : MeasurableSet S)
    (e : PosRealLeb ≃ S)
    (h_fwd : ∀ U : Set S, MeasurableSet U →
      MeasurableSet (e ⁻¹' U) ∧ posRealLebMeasure (e ⁻¹' U) = posRealLebMeasure (Subtype.val '' U))
    (h_bwd : ∀ V : Set PosRealLeb, MeasurableSet V →
      MeasurableSet (e.symm ⁻¹' V) ∧
        posRealLebMeasure (Subtype.val '' (e.symm ⁻¹' V)) = posRealLebMeasure V) :
    MeasurePreserving e posRealLebMeasure (posRealLebMeasure.comap Subtype.val : Measure S) ∧
      MeasurePreserving e.symm (posRealLebMeasure.comap Subtype.val : Measure S)
        posRealLebMeasure := by
  refine ⟨⟨fun U hU ↦ (h_fwd U hU).1, Measure.ext fun U hU ↦ ?_⟩,
      ⟨fun V hV ↦ (h_bwd V hV).1, Measure.ext fun V hV ↦ ?_⟩⟩
  · rw [Measure.map_apply (fun W hW ↦ (h_fwd W hW).1) hU, (h_fwd U hU).2,
      posReal_comap_measure_eq hS hU, posRealLebMeasure_image_eq_volume]
  · rw [Measure.map_apply (fun W hW ↦ (h_bwd W hW).1) hV,
      posReal_comap_measure_eq hS (h_bwd V hV).1,
      ← posRealLebMeasure_image_eq_volume, (h_bwd V hV).2]

/-- Piecewise-shift $\mathbb{MO}$-isomorphism gluing `(k, k + 1] ↦ (φ k, φ k + 1]` for any
strictly increasing subsequence `φ : ℕ → ℕ`. -/
noncomputable def glueUnitShiftMOIso {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MOIso posRealLebMeasure
      (posRealLebMeasure.comap Subtype.val :
        Measure ↥(⋃ k : ℕ, {t : PosRealLeb | (φ k : ℝ) < t.val ∧ t.val ≤ (φ k : ℝ) + 1})) :=
  let S : Set PosRealLeb := ⋃ k : ℕ, unitBlock (φ k)
  let hS : MeasurableSet S := MeasurableSet.iUnion fun k ↦ measurableSet_unitBlock (φ k)
  let hIoi : NullMeasurableSet (Set.Ioi (0 : ℝ)) volume := measurableSet_Ioi.nullMeasurableSet
  let fwd : PosRealLeb → S := fun t ↦ by
    let k := unitBlockIdx t
    have hk := mem_unitBlock_unitBlockIdx t
    have hk1 : (k : ℝ) < t.val := hk.1
    have hk2 : t.val ≤ (k : ℝ) + 1 := hk.2
    have hφ0 : (0 : ℝ) ≤ (φ k : ℝ) := Nat.cast_nonneg (φ k)
    exact ⟨⟨t.val - (k : ℝ) + (φ k : ℝ),
        show (0 : ℝ) < t.val - (k : ℝ) + (φ k : ℝ) from by linarith⟩,
      mem_iUnion.2 ⟨k, show (φ k : ℝ) < _ ∧ _ ≤ (φ k : ℝ) + 1 from
        ⟨by linarith, by linarith⟩⟩⟩
  let bwd : S → PosRealLeb := fun y ↦ by
    classical
    let k := Classical.choose (mem_iUnion.1 y.2)
    have hk : y.1 ∈ unitBlock (φ k) := Classical.choose_spec (mem_iUnion.1 y.2)
    have hk1 : (φ k : ℝ) < y.1.val := hk.1
    have hk2 : y.1.val ≤ (φ k : ℝ) + 1 := hk.2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact ⟨y.1.val - (φ k : ℝ) + (k : ℝ),
      show (0 : ℝ) < y.1.val - (φ k : ℝ) + (k : ℝ) from by linarith⟩
  let e : PosRealLeb ≃ S :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun t ↦ by
        classical
        let k := unitBlockIdx t
        have hk := mem_unitBlock_unitBlockIdx t
        change (k : ℝ) < t.val ∧ t.val ≤ (k : ℝ) + 1 at hk
        let k' := Classical.choose (mem_iUnion.1 (fwd t).2)
        have hk' : (fwd t).1 ∈ unitBlock (φ k') := Classical.choose_spec (mem_iUnion.1 (fwd t).2)
        have hft : (fwd t).1 ∈ unitBlock (φ k) :=
          ⟨by change (φ k : ℝ) < t.val - k + φ k; linarith [hk.1],
           by change t.val - k + φ k ≤ (φ k : ℝ) + 1; linarith [hk.2]⟩
        have hkk' : k' = k := unique_block_of_strictMono hφ hk' hft
        refine LebesgueSub.ext ?_
        change (t.val - (k : ℝ) + (φ k : ℝ)) - (φ k' : ℝ) + (k' : ℝ) = t.val
        rw [hkk']; ring
      right_inv := fun y ↦ by
        classical
        let k := Classical.choose (mem_iUnion.1 y.2)
        have hk : y.1 ∈ unitBlock (φ k) := Classical.choose_spec (mem_iUnion.1 y.2)
        change (φ k : ℝ) < y.1.val ∧ y.1.val ≤ (φ k : ℝ) + 1 at hk
        have hb : bwd y ∈ unitBlock k :=
          ⟨by change (k : ℝ) < y.1.val - (φ k : ℝ) + (k : ℝ); linarith [hk.1],
           by change y.1.val - (φ k : ℝ) + (k : ℝ) ≤ (k : ℝ) + 1; linarith [hk.2]⟩
        have hidx : unitBlockIdx (bwd y) = k := unitBlockIdx_eq_iff.2 hb
        refine Subtype.ext (LebesgueSub.ext ?_)
        change (bwd y).val - (unitBlockIdx (bwd y) : ℝ) + (φ (unitBlockIdx (bwd y)) : ℝ) = y.1.val
        rw [hidx]
        change (y.1.val - (φ k : ℝ) + (k : ℝ)) - (k : ℝ) + (φ k : ℝ) = y.1.val; ring }
  have h_mp := mp_posReal_comap_equiv hS e
    (fun U hU ↦ by
      have hU_null : NullMeasurableSet (LebesgueSub.val '' (Subtype.val '' U)) volume :=
        (measurableSet_lebesgueSub_iff hIoi).1
          ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.2 hU)
      have hU_eq : LebesgueSub.val '' (Subtype.val '' U) =
          ⋃ k : ℕ, (LebesgueSub.val '' (Subtype.val '' U)) ∩
            Set.Ioc (φ k : ℝ) ((φ k : ℝ) + 1) := by
        ext x; constructor
        · rintro ⟨_, ⟨y, hyU, rfl⟩, rfl⟩
          obtain ⟨k, hk⟩ := mem_iUnion.1 y.2
          exact mem_iUnion.2 ⟨k, ⟨y.1, ⟨y, hyU, rfl⟩, rfl⟩, hk⟩
        · intro hx; obtain ⟨k, hxU, _⟩ := mem_iUnion.1 hx; exact hxU
      have h_pre_eq : LebesgueSub.val '' (e ⁻¹' U) =
          ⋃ k : ℕ, (· + ((φ k : ℝ) - k)) ⁻¹'
            ((LebesgueSub.val '' (Subtype.val '' U)) ∩ Set.Ioc (φ k : ℝ) ((φ k : ℝ) + 1)) := by
        ext x; constructor
        · rintro ⟨t, htU, rfl⟩
          refine mem_iUnion.2 ⟨unitBlockIdx t, ?_⟩
          have hk := mem_unitBlock_unitBlockIdx t
          change (unitBlockIdx t : ℝ) < t.val ∧ t.val ≤ (unitBlockIdx t : ℝ) + 1 at hk
          have hfx : (e t).1.val = t.val + ((φ (unitBlockIdx t) : ℝ) - unitBlockIdx t) := by
            change t.val - (unitBlockIdx t : ℝ) + (φ (unitBlockIdx t) : ℝ) = _; ring
          refine ⟨⟨(e t).1, ⟨e t, htU, rfl⟩, hfx⟩, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
        · intro hx
          obtain ⟨k, ⟨_, ⟨y, hyU, rfl⟩, hyx⟩, hx2⟩ := mem_iUnion.1 hx
          let t : PosRealLeb := ⟨x, lt_of_le_of_lt (Nat.cast_nonneg k) (by linarith [hx2.1])⟩
          have hidx : unitBlockIdx t = k :=
            unitBlockIdx_eq_iff.2 ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
          have hey : e t = y := by
            refine Subtype.ext (LebesgueSub.ext ?_)
            change t.val - (unitBlockIdx t : ℝ) + (φ (unitBlockIdx t) : ℝ) = y.1.val
            rw [hidx]; linarith
          exact ⟨t, show e t ∈ U by rw [hey]; exact hyU, rfl⟩
      have h_vol := volume_shift_pieces_eq hU_null hU_eq h_pre_eq
        (pairwise_disjoint_Ioc_strictMono hφ) pairwise_disjoint_Ioc_nat
      refine ⟨(measurableSet_lebesgueSub_iff hIoi).2 h_vol.1, ?_⟩
      rw [posRealLebMeasure_image_eq_volume, posRealLebMeasure_image_eq_volume, h_vol.2])
    (fun V hV ↦ by
      have hV_null : NullMeasurableSet (LebesgueSub.val '' V) volume :=
        (measurableSet_lebesgueSub_iff hIoi).1 hV
      have hV_eq : LebesgueSub.val '' V =
          ⋃ k : ℕ, (LebesgueSub.val '' V) ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := by
        ext x; constructor
        · rintro ⟨t, htV, rfl⟩
          exact mem_iUnion.2 ⟨unitBlockIdx t, ⟨t, htV, rfl⟩, mem_unitBlock_unitBlockIdx t⟩
        · intro hx; obtain ⟨k, hxV, _⟩ := mem_iUnion.1 hx; exact hxV
      have h_pre_eq : LebesgueSub.val '' (Subtype.val '' (e.symm ⁻¹' V)) =
          ⋃ k : ℕ, (· + ((k : ℝ) - φ k)) ⁻¹'
            ((LebesgueSub.val '' V) ∩ Set.Ioc (k : ℝ) ((k : ℝ) + 1)) := by
        ext x; constructor
        · rintro ⟨_, ⟨y, hyV, rfl⟩, rfl⟩
          classical
          let k := Classical.choose (mem_iUnion.1 y.2)
          have hk : y.1 ∈ unitBlock (φ k) := Classical.choose_spec (mem_iUnion.1 y.2)
          change (φ k : ℝ) < y.1.val ∧ y.1.val ≤ (φ k : ℝ) + 1 at hk
          have hby : (e.symm y).val = y.1.val + ((k : ℝ) - φ k) := by
            change y.1.val - (φ k : ℝ) + (k : ℝ) = _; ring
          refine mem_iUnion.2 ⟨k, ⟨e.symm y, hyV, hby⟩, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
        · intro hx
          obtain ⟨k, ⟨t, htV, htx⟩, hx2⟩ := mem_iUnion.1 hx
          let yS : PosRealLeb := ⟨x, lt_of_le_of_lt (Nat.cast_nonneg (φ k)) (by linarith [hx2.1])⟩
          have hy_mem : yS ∈ unitBlock (φ k) := ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
          let y : S := ⟨yS, mem_iUnion.2 ⟨k, hy_mem⟩⟩
          have hesy : e.symm y = t := by
            classical
            let k' := Classical.choose (mem_iUnion.1 y.2)
            have hk' : y.1 ∈ unitBlock (φ k') := Classical.choose_spec (mem_iUnion.1 y.2)
            have hkk' : k' = k := unique_block_of_strictMono hφ hk' hy_mem
            refine LebesgueSub.ext ?_
            change y.1.val - (φ k' : ℝ) + (k' : ℝ) = t.val
            rw [hkk']; change x - (φ k : ℝ) + (k : ℝ) = t.val; linarith
          exact ⟨y.1, ⟨y, show e.symm y ∈ V by rw [hesy]; exact htV, rfl⟩, rfl⟩
      have h_vol := volume_shift_pieces_eq hV_null hV_eq h_pre_eq
        pairwise_disjoint_Ioc_nat (pairwise_disjoint_Ioc_strictMono hφ)
      refine ⟨(MeasurableEmbedding.subtype_coe hS).measurableSet_image.1
        ((measurableSet_lebesgueSub_iff hIoi).2 h_vol.1), ?_⟩
      rw [posRealLebMeasure_image_eq_volume, posRealLebMeasure_image_eq_volume, h_vol.2])
  { toEquiv := e
    measurePreserving_toFun := h_mp.1
    measurePreserving_symm := h_mp.2
    strictMono_toFun := fun t₁ t₂ hlt ↦ by
      have hk1 := mem_unitBlock_unitBlockIdx t₁
      have hk2 := mem_unitBlock_unitBlockIdx t₂
      change (unitBlockIdx t₁ : ℝ) < t₁.val ∧ t₁.val ≤ (unitBlockIdx t₁ : ℝ) + 1 at hk1
      change (unitBlockIdx t₂ : ℝ) < t₂.val ∧ t₂.val ≤ (unitBlockIdx t₂ : ℝ) + 1 at hk2
      have hle : unitBlockIdx t₁ ≤ unitBlockIdx t₂ := unitBlockIdx_mono hlt.le
      change ((e t₁).1.val : ℝ) < (e t₂).1.val
      change t₁.val - (unitBlockIdx t₁ : ℝ) + (φ (unitBlockIdx t₁) : ℝ) <
        t₂.val - (unitBlockIdx t₂ : ℝ) + (φ (unitBlockIdx t₂) : ℝ)
      rcases eq_or_lt_of_le hle with heq | hlt_k
      · rw [heq]; have : t₁.val < t₂.val := hlt; linarith
      · have hφ_succ : (φ (unitBlockIdx t₁) : ℝ) + 1 ≤ (φ (unitBlockIdx t₂) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (hφ hlt_k)
        linarith [hk1.2, hk2.1] }

theorem glueUnitShiftMOIso_apply_of_mem {φ : ℕ → ℕ} (hφ : StrictMono φ) {k : ℕ}
    {t : PosRealLeb} (ht1 : (k : ℝ) < t.val) (ht2 : t.val ≤ (k : ℝ) + 1) :
    (glueUnitShiftMOIso hφ t : PosRealLeb).val = t.val - (k : ℝ) + (φ k : ℝ) := by
  have hidx : unitBlockIdx t = k := unitBlockIdx_eq_iff.2 ⟨ht1, ht2⟩
  unfold glueUnitShiftMOIso
  change t.val - (unitBlockIdx t : ℝ) + (φ (unitBlockIdx t) : ℝ) = t.val - (k : ℝ) + (φ k : ℝ)
  rw [hidx]

private noncomputable def posRealUnivMOIso :
    MOIso (posRealLebMeasure.comap Subtype.val : Measure (Set.univ : Set PosRealLeb))
      posRealLebMeasure :=
  let e : (Set.univ : Set PosRealLeb) ≃ PosRealLeb :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Set.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hm1 : Measurable ⇑e := measurable_subtype_coe
  have hm2 : Measurable ⇑e.symm := Measurable.subtype_mk measurable_id
  { toEquiv := e
    measurePreserving_toFun := ⟨hm1, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hm1 hs, posReal_comap_measure_eq MeasurableSet.univ (hm1 hs),
        posRealLebMeasure_image_eq_volume]
      congr 1; ext r
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, hx, rfl⟩,
        fun ⟨x, hx, hxr⟩ ↦ ⟨x, ⟨⟨x, Set.mem_univ x⟩, hx, rfl⟩, hxr⟩⟩⟩
    measurePreserving_symm := ⟨hm2, Measure.ext fun s hs ↦ by
      rw [Measure.map_apply hm2 hs, posReal_comap_measure_eq MeasurableSet.univ hs,
        posRealLebMeasure_image_eq_volume]
      congr 1; ext r
      exact ⟨fun ⟨x, hx, hxr⟩ ↦ ⟨x, ⟨⟨x, Set.mem_univ x⟩, hx, rfl⟩, hxr⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.1, hx, rfl⟩⟩⟩
    strictMono_toFun := fun _ _ h ↦ h }

private lemma posRealUnivMOIso_apply (t : (Set.univ : Set PosRealLeb)) :
    posRealUnivMOIso t = t.1 := rfl

/-! ### Characteristic Functions, Normalization, and Bounded Coordinate Functionals -/

/-- Extend `f : GarlingSpace W hW p hp` to `ℝ` by `0` outside `(0, ∞)`. -/
noncomputable def posRealSubExtend {W : ℝ → ℝ} {hW : IsGarlingPreWeight W} {p : ℝ} {hp : 1 ≤ p}
    (f : GarlingSpace W hW p hp) (t : ℝ) : ℝ :=
  if ht : 0 < t then f.val ⟨t, ht⟩ else 0

theorem posRealSubExtend_of_pos {W : ℝ → ℝ} {hW : IsGarlingPreWeight W} {p : ℝ} {hp : 1 ≤ p}
    (f : GarlingSpace W hW p hp) {t : ℝ} (ht : 0 < t) :
    posRealSubExtend f t = f.val ⟨t, ht⟩ := by
  simp [posRealSubExtend, ht]

theorem posRealSubExtend_of_nonpos {W : ℝ → ℝ} {hW : IsGarlingPreWeight W} {p : ℝ} {hp : 1 ≤ p}
    (f : GarlingSpace W hW p hp) {t : ℝ} (ht : t ≤ 0) :
    posRealSubExtend f t = 0 := by
  simp [posRealSubExtend, not_lt.2 ht]

private noncomputable def posRealRealExtend (g : PosRealLeb → ℝ) (t : ℝ) : ℝ :=
  if ht : 0 < t then g ⟨t, ht⟩ else 0

private lemma aemeasurable_posRealRealExtend {g : PosRealLeb → ℝ} (hg : Measurable g) :
    AEMeasurable (posRealRealExtend g) volume := by
  classical
  refine NullMeasurable.aemeasurable fun s hs ↦ ?_
  have hpre : NullMeasurableSet (LebesgueSub.val '' (g ⁻¹' s)) volume :=
    (measurableSet_lebesgueSub_iff measurableSet_Ioi.nullMeasurableSet).1 (hg hs)
  have heq : posRealRealExtend g ⁻¹' s =
      (LebesgueSub.val '' (g ⁻¹' s)) ∪ if (0 : ℝ) ∈ s then Set.Iic (0 : ℝ) else ∅ := by
    ext t; by_cases ht : 0 < t
    · simp only [mem_preimage, posRealRealExtend, ht, ↓reduceDIte, mem_union, mem_image]
      refine ⟨fun h ↦ Or.inl ⟨⟨t, ht⟩, h, rfl⟩, ?_⟩
      rintro (⟨y, hy, hyt⟩ | h)
      · exact (LebesgueSub.ext hyt : y = ⟨t, ht⟩) ▸ hy
      · split_ifs at h with h0 <;> [exact absurd h (not_le.2 ht); exact False.elim h]
    · have hle : t ≤ 0 := not_lt.1 ht
      have hnot : t ∉ (LebesgueSub.val '' (g ⁻¹' s) : Set ℝ) := by
        rintro ⟨y, _, rfl⟩; exact ht y.mem
      simp only [mem_preimage, posRealRealExtend, ht, ↓reduceDIte, mem_union, hnot, false_or]
      split_ifs with h0 <;> simp [h0, hle]
  rw [heq]; split_ifs with h0
  · exact hpre.union measurableSet_Iic.nullMeasurableSet
  · simpa using hpre

private lemma posRealSubExtend_ae_eq_mk {W : ℝ → ℝ} {hW : IsGarlingPreWeight W}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSpace W hW p hp) :
    posRealSubExtend f =ᵐ[volume] posRealRealExtend (f.val.aestronglyMeasurable.mk f.val) := by
  let g_rep : PosRealLeb → ℝ := f.val.aestronglyMeasurable.mk f.val
  have hae : (f.val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure] g_rep :=
    f.val.aestronglyMeasurable.ae_eq_mk
  rw [Filter.EventuallyEq, ae_iff] at hae ⊢
  have hS : volume (LebesgueSub.val '' {t : PosRealLeb | ¬ f.val t = g_rep t}) = 0 := by
    rw [← posRealLebMeasure_image_eq_volume]; exact hae
  refine measure_mono_null (fun t ht ↦ ?_) hS
  by_cases ht0 : 0 < t
  · exact ⟨⟨t, ht0⟩, by simpa [posRealSubExtend, posRealRealExtend, ht0] using ht, rfl⟩
  · simp [posRealSubExtend, posRealRealExtend, ht0] at ht

private lemma aestronglyMeasurable_posRealSubExtend {W : ℝ → ℝ} {hW : IsGarlingPreWeight W}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSpace W hW p hp) :
    AEStronglyMeasurable (posRealSubExtend f) volume :=
  (aemeasurable_posRealRealExtend
    f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
    (posRealSubExtend_ae_eq_mk f).symm

private lemma aemeasurable_enorm_posRealSubExtend {W : ℝ → ℝ} {hW : IsGarlingPreWeight W}
    {p : ℝ} {hp : 1 ≤ p} (f : GarlingSpace W hW p hp) :
    AEMeasurable (fun t : ℝ ↦ ‖posRealSubExtend f t‖ₑ) volume := by
  refine (aemeasurable_posRealRealExtend
    f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable).eNorm.congr ?_
  filter_upwards [posRealSubExtend_ae_eq_mk f] with t ht; rw [ht]

private lemma lintegral_W_le_Ioc_of_measure_le {W : ℝ → ℝ} (hW : IsGarlingWeight W) (N : ℕ)
    {A : Set PosRealLeb} (hA : MeasurableSet A) (hA_le : posRealLebMeasure A ≤ (N : ℝ≥0∞)) :
    ∫⁻ t : A, ENNReal.ofReal (W t.1.val) ∂(posRealLebMeasure.comap Subtype.val) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t) := by
  have hA_fin : posRealLebMeasure A < ⊤ := hA_le.trans_lt (ENNReal.natCast_lt_top N)
  let b : ℝ := (posRealLebMeasure A).toReal
  have hb_le : b ≤ N := by
    simpa [b] using ENNReal.toReal_mono (ENNReal.natCast_lt_top N).ne hA_le
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ b) with hb0 | _
  · have hA0 : posRealLebMeasure A = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hb0.symm).resolve_right hA_fin.ne
    have h_univ : (posRealLebMeasure.comap Subtype.val : Measure A) Set.univ = 0 := by
      rw [posReal_comap_measure_eq hA MeasurableSet.univ, image_univ, Subtype.range_coe,
        ← posRealLebMeasure_image_eq_volume, hA0]
    rw [← setLIntegral_univ, Measure.restrict_eq_zero.2 h_univ, lintegral_zero_measure]
    exact zero_le
  · obtain ⟨E₀, _, hE₀_m, hE₀_null, D₀, _, hD₀_m, hD₀_null, ⟨n⟩⟩ :=
      exists_null_moIso_posReal hA hA_fin
    let B_b : Set PosRealLeb := {x : PosRealLeb | x.val < b}
    have hBb_m : MeasurableSet B_b := measurableSet_lt measurable_posRealLeb_val measurable_const
    have hBD_m : MeasurableSet (B_b \ D₀) := hBb_m.diff hD₀_m
    have hAE_m : MeasurableSet (A \ E₀) := hA.diff hE₀_m
    have hD₀_vol : volume (LebesgueSub.val '' D₀) = 0 := by
      rwa [← posRealLebMeasure_image_eq_volume]
    have h_low : ∀ t : ↥(B_b \ D₀), t.1.val ≤ (n t).1.val := fun t ↦ by
      let Lt : Set ↥(B_b \ D₀) := {y | y.1.val < t.1.val}
      have hLt_m : MeasurableSet Lt :=
        measurableSet_lt (measurable_posRealLeb_val.comp measurable_subtype_coe) measurable_const
      have hLt_img : LebesgueSub.val '' (Subtype.val '' Lt : Set PosRealLeb) =
          Set.Ioo 0 t.1.val \ LebesgueSub.val '' D₀ := by
        ext z; constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨⟨y.1.mem, hy⟩, fun ⟨d, hd, hdz⟩ ↦ y.2.2 ((LebesgueSub.ext hdz : d = y.1) ▸ hd)⟩
        · rintro ⟨⟨hz0, hzb⟩, hzD₀⟩
          exact ⟨⟨z, hz0⟩, ⟨⟨⟨z, hz0⟩, ⟨hzb.trans t.2.1, fun h ↦ hzD₀ ⟨⟨z, hz0⟩, h, rfl⟩⟩⟩,
            hzb, rfl⟩, rfl⟩
      have hnLt_m : MeasurableSet (n '' Lt) := by
        change MeasurableSet (n.toEquiv '' Lt)
        rw [n.toEquiv.image_eq_preimage_symm]; exact n.toMeasureIso.measurable_symm hLt_m
      have hnLt_sub : LebesgueSub.val '' (Subtype.val '' (n '' Lt : Set ↥(A \ E₀)) :
          Set PosRealLeb) ⊆ Set.Ioo 0 (n t).1.val := by
        rintro _ ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨(n y).1.mem, n.strictMono_toFun hy⟩
      have h_le : ENNReal.ofReal t.1.val ≤ ENNReal.ofReal (n t).1.val := by
        calc ENNReal.ofReal t.1.val
          _ = (posRealLebMeasure.comap Subtype.val : Measure ↥(B_b \ D₀)) Lt := by
              rw [posReal_comap_measure_eq hBD_m hLt_m, hLt_img, measure_sdiff_null hD₀_vol,
                Real.volume_Ioo, sub_zero]
          _ = (posRealLebMeasure.comap Subtype.val : Measure ↥(A \ E₀)) (n '' Lt) := by
              simpa only [MOIso.coe_toMeasureIso] using
                (n.toMeasureIso.measure_image hLt_m.nullMeasurableSet).symm
          _ ≤ ENNReal.ofReal (n t).1.val := by
              rw [posReal_comap_measure_eq hAE_m hnLt_m]
              exact (measure_mono hnLt_sub).trans (by simp [Real.volume_Ioo])
      exact (ENNReal.ofReal_le_ofReal_iff (n t).1.mem.le).1 h_le
    rw [lintegral_comap_diff_null hA hE₀_m hE₀_null]
    have hm_w : AEMeasurable (fun u : ↥(A \ E₀) ↦ ENNReal.ofReal (W u.1.val))
        (posRealLebMeasure.comap Subtype.val) :=
      (ENNReal.measurable_ofReal.comp
        (hW.isGarlingPreWeight.measurable.comp measurable_subtype_coe)).aemeasurable
    rw [(n.toMeasureIso.lintegral_comp hm_w).symm]
    have h_mono : ∫⁻ t : ↥(B_b \ D₀), ENNReal.ofReal (W (n t).1.val)
          ∂(posRealLebMeasure.comap Subtype.val) ≤
        ∫⁻ t : ↥(B_b \ D₀), ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) :=
      lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal
        (hW.isGarlingPreWeight.antitoneOn t.1.mem (n t).1.mem (h_low t))
    refine h_mono.trans ?_
    rw [← lintegral_comap_diff_null hBb_m hD₀_m hD₀_null (fun t : B_b ↦ ENNReal.ofReal (W t.1.val))]
    have hwExt_ae : AEMeasurable
        (posRealExtend (fun t : PosRealLeb ↦ ENNReal.ofReal (W t.val))) volume :=
      aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.isGarlingPreWeight.measurable)
    have himgBb : LebesgueSub.val '' B_b = Set.Ioo (0 : ℝ) b := by
      ext u; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x.mem, hx⟩,
        fun ⟨hu0, hub⟩ ↦ ⟨⟨u, hu0⟩, hub, rfl⟩⟩
    have h_eq1 : ∫⁻ t : B_b, ENNReal.ofReal (W t.1.val) ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : B_b, posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t.1.val
          ∂(posRealLebMeasure.comap Subtype.val) :=
      lintegral_congr fun t ↦
        (posRealExtend_of_pos (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t.1.mem).symm
    rw [h_eq1, lintegral_posReal_subtype_eq_setLIntegral hBb_m hwExt_ae, himgBb]
    have h_eq2 : ∫⁻ t in Set.Ioo (0 : ℝ) b,
          posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t =
        ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (W t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ posRealExtend_of_pos _ ht.1
    rw [h_eq2]
    exact lintegral_mono_set (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hb_le))

/-- Upper bound on the `W`-weighted integral over the preimage of a finite-measure set under
an `MOIso` by the integral of `W` over `(0, N]`. -/
theorem lintegral_W_preimage_le_Ioc {W : ℝ → ℝ} (hW : IsGarlingWeight W) (N : ℕ)
    {E F : {S : Set PosRealLeb // MeasurableSet S}}
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E.1)
      (posRealLebMeasure.comap Subtype.val : Measure F.1))
    {B : Set PosRealLeb} (hB : MeasurableSet B) (hB_le : posRealLebMeasure B ≤ (N : ℝ≥0∞)) :
    ∫⁻ t in (m ⁻¹' (Subtype.val ⁻¹' B : Set F.1)), ENNReal.ofReal (W t.1.val)
        ∂(posRealLebMeasure.comap Subtype.val) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (W t) := by
  let S_E : Set E.1 := m ⁻¹' (Subtype.val ⁻¹' B : Set F.1)
  have hSE : MeasurableSet S_E := m.toMeasureIso.measurable (measurable_subtype_coe hB)
  let A : Set PosRealLeb := Subtype.val '' S_E
  have hA : MeasurableSet A := (MeasurableEmbedding.subtype_coe E.2).measurableSet_image.2 hSE
  have hA_le : posRealLebMeasure A ≤ (N : ℝ≥0∞) := by
    dsimp only [A]
    rw [posRealLebMeasure_image_eq_volume, ← posReal_comap_measure_eq E.2 hSE]
    have h_mp_eq : (posRealLebMeasure.comap Subtype.val : Measure E.1) S_E =
        (posRealLebMeasure.comap Subtype.val : Measure F.1) (Subtype.val ⁻¹' B) := by
      change (posRealLebMeasure.comap Subtype.val : Measure E.1)
        (m.toMeasureIso ⁻¹' (Subtype.val ⁻¹' B : Set F.1)) = _
      exact m.toMeasureIso.measure_preimage (measurable_subtype_coe hB).nullMeasurableSet
    rw [h_mp_eq, posReal_comap_measure_eq F.2 (measurable_subtype_coe hB),
      ← posRealLebMeasure_image_eq_volume]
    exact (measure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw)).trans hB_le
  rw [← lintegral_subtype_comap hSE]
  let isoE := moIsoComapSubtype posRealLebMeasure E.2 hSE
  have hm_w : AEMeasurable (fun t : S_E ↦ ENNReal.ofReal (W t.1.1.val))
      ((posRealLebMeasure.comap Subtype.val : Measure E.1).comap Subtype.val : Measure S_E) :=
    (ENNReal.measurable_ofReal.comp (hW.isGarlingPreWeight.measurable.comp
      (measurable_subtype_coe.comp measurable_subtype_coe))).aemeasurable
  have h_comap : ∫⁻ t : S_E, ENNReal.ofReal (W t.1.1.val)
        ∂((posRealLebMeasure.comap Subtype.val : Measure E.1).comap Subtype.val) =
      ∫⁻ t : A, ENNReal.ofReal (W t.1.val) ∂(posRealLebMeasure.comap Subtype.val : Measure A) := by
    refine (isoE.toMeasureIso.lintegral_comp hm_w).symm.trans (lintegral_congr fun t ↦ ?_)
    dsimp only [isoE]
    congr 2
    exact congrArg LebesgueSub.val (moIsoComapSubtype_apply posRealLebMeasure E.2 hSE t)
  rw [h_comap]
  exact lintegral_W_le_Ioc_of_measure_le hW N hA hA_le

private noncomputable def charIntervalFn (k : ℕ) (t : PosRealLeb) : ℝ :=
  if (k : ℝ) < t.val ∧ t.val ≤ (k : ℝ) + 1 then 1 else 0

private lemma measurable_charIntervalFn (k : ℕ) : Measurable (charIntervalFn k) := by
  have h : charIntervalFn k = (unitBlock k).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    by_cases hmem : (k : ℝ) < t.val ∧ t.val ≤ (k : ℝ) + 1
    · have hb : t ∈ unitBlock k := hmem
      simp [charIntervalFn, hmem, hb]
    · have hb : t ∉ unitBlock k := hmem
      simp [charIntervalFn, hmem, hb]
  rw [h]; exact measurable_const.indicator (measurableSet_unitBlock k)

private lemma charIntervalFn_eq_ite_of_mem_unitBlock {t : PosRealLeb} {k : ℕ}
    (ht : t ∈ unitBlock k) (i : ℕ) :
    charIntervalFn i t = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik; simp [charIntervalFn, ht.1, ht.2]
  · have hnot : t ∉ unitBlock i := disjoint_left.1 (pairwise_disjoint_unitBlock (Ne.symm hik)) ht
    change ¬ ((i : ℝ) < t.val ∧ t.val ≤ (i : ℝ) + 1) at hnot
    simp [charIntervalFn, hik, hnot]

private lemma garlingFunctionNorm_charIntervalFn (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    garlingFunctionNorm W hW.isGarlingPreWeight p hp (fun t ↦ ‖charIntervalFn k t‖ₑ) =
      ENNReal.ofReal (garlingWeightConst W ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  rw [garlingFunctionNorm_apply, ← ENNReal.ofReal_rpow_of_nonneg (garlingWeightConst_pos hW).le
    hp_inv, ennreal_ofReal_garlingWeightConst hW]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ENNReal.rpow_le_rpow ?_ hp_inv
    let S_E : Set E.1 := m ⁻¹' (Subtype.val ⁻¹' unitBlock k : Set F.1)
    have hSE : MeasurableSet S_E := m.toMeasureIso.measurable
      (measurable_subtype_coe (measurableSet_unitBlock k))
    have h_ind : (fun t : E.1 ↦ ‖charIntervalFn k (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) =
        S_E.indicator (fun t : E.1 ↦ ENNReal.ofReal (W t.1.val)) := by
      ext t; by_cases ht : t ∈ S_E
      · have hmk : (m t).1 ∈ unitBlock k := ht
        simp [ht, charIntervalFn, hmk.1, hmk.2]
      · have hmk : (m t).1 ∉ unitBlock k := ht
        change ¬ ((k : ℝ) < (m t).1.val ∧ (m t).1.val ≤ (k : ℝ) + 1) at hmk
        simp [ht, charIntervalFn, hmk, ENNReal.zero_rpow_of_pos hp_pos]
    rw [h_ind, lintegral_indicator hSE]
    simpa [Nat.cast_one] using lintegral_W_preimage_le_Ioc hW 1 m (measurableSet_unitBlock k)
      (by rw [posRealLebMeasure_unitBlock, Nat.cast_one])
  · let φ : ℕ → ℕ := fun j ↦ j + k
    have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right hab k
    let S : Set PosRealLeb := ⋃ j : ℕ, unitBlock (φ j)
    have hS : MeasurableSet S := MeasurableSet.iUnion fun j ↦ measurableSet_unitBlock (φ j)
    let m : MOIso (posRealLebMeasure.comap Subtype.val : Measure (Set.univ : Set PosRealLeb))
        (posRealLebMeasure.comap Subtype.val : Measure S) :=
      posRealUnivMOIso.trans (glueUnitShiftMOIso hφ)
    have h_ind_eq : (fun t : (Set.univ : Set PosRealLeb) ↦
          ‖charIntervalFn k (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) =
        fun t : (Set.univ : Set PosRealLeb) ↦
          ((unitBlock 0).indicator (fun x ↦ ENNReal.ofReal (W x.val))) t.1 := by
      ext t
      let j := unitBlockIdx t.1
      have hj := mem_unitBlock_unitBlockIdx t.1
      have hmt : (m t).1.val = t.1.val - (j : ℝ) + (φ j : ℝ) := by
        change (glueUnitShiftMOIso hφ (posRealUnivMOIso t) : PosRealLeb).val = _
        rw [posRealUnivMOIso_apply]
        exact glueUnitShiftMOIso_apply_of_mem hφ hj.1 hj.2
      have h_mem : (m t).1 ∈ unitBlock (φ j) :=
        ⟨by rw [hmt]; linarith [hj.1], by rw [hmt]; linarith [hj.2]⟩
      by_cases ht0 : t.1 ∈ unitBlock 0
      · have hj0 : j = 0 := unitBlockIdx_eq_iff.2 ht0
        have hmk : (m t).1 ∈ unitBlock k := by simpa [hj0, φ] using h_mem
        change (k : ℝ) < (m t).1.val ∧ (m t).1.val ≤ (k : ℝ) + 1 at hmk
        simp [charIntervalFn, hmk.1, hmk.2, ht0]
      · have hj0 : j ≠ 0 := fun h ↦ ht0 (h ▸ hj)
        have hmk : (m t).1 ∉ unitBlock k :=
          disjoint_left.1 (pairwise_disjoint_unitBlock (by dsimp only [φ]; omega)) h_mem
        change ¬ ((k : ℝ) < (m t).1.val ∧ (m t).1.val ≤ (k : ℝ) + 1) at hmk
        simp [charIntervalFn, hmk, ht0, ENNReal.zero_rpow_of_pos hp_pos]
    have h_ae_sub : AEMeasurable (posRealExtend (fun x : PosRealLeb ↦
        (unitBlock 0).indicator (fun z ↦ ENNReal.ofReal (W z.val)) x)) volume :=
      aemeasurable_posRealExtend ((ENNReal.measurable_ofReal.comp
        hW.isGarlingPreWeight.measurable).indicator (measurableSet_unitBlock 0))
    have h_congr : ∫⁻ t : (Set.univ : Set PosRealLeb),
          ((unitBlock 0).indicator (fun x ↦ ENNReal.ofReal (W x.val))) t.1
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : (Set.univ : Set PosRealLeb),
          posRealExtend (fun x : PosRealLeb ↦
            (unitBlock 0).indicator (fun z ↦ ENNReal.ofReal (W z.val)) x) t.1.val
          ∂(posRealLebMeasure.comap Subtype.val) :=
      lintegral_congr fun t ↦ (posRealExtend_of_pos _ t.1.mem).symm
    have h_eq : ∫⁻ t : (Set.univ : Set PosRealLeb),
          ‖charIntervalFn k (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) := by
      rw [h_ind_eq, h_congr, lintegral_posReal_subtype_eq_setLIntegral MeasurableSet.univ h_ae_sub,
        image_univ, LebesgueSub.range_val, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht0 : 0 < t
      · rw [Set.indicator_of_mem ht0, posRealExtend_of_pos _ ht0]
        by_cases ht1 : t ≤ 1
        · have h1 : (⟨t, ht0⟩ : PosRealLeb) ∈ unitBlock 0 :=
            ⟨by simpa using ht0, by simpa using ht1⟩
          have h2 : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
          simp [h1, h2]
        · have h1 : (⟨t, ht0⟩ : PosRealLeb) ∉ unitBlock 0 := fun h ↦ ht1 (by simpa using h.2)
          have h2 : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht1 h.2
          simp [h1, h2]
      · have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ ht0 h.1
        rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht0),
          Set.indicator_of_notMem hnot]
    rw [← h_eq]
    exact le_iSup_of_le ⟨Set.univ, MeasurableSet.univ⟩
      (le_iSup_of_le ⟨S, hS⟩ (le_iSup_of_le m le_rfl))

/-- Indicator vector `1_{(k, k+1]}` in `G_{W,p}(0, ∞)`. -/
noncomputable def garlingCharVec (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) : GarlingSpace W hW.isGarlingPreWeight p hp :=
  FunctionSpace.ofMeasurable (measurable_charIntervalFn k) <| by
    rw [garlingFunctionNorm_charIntervalFn W hW p hp k]
    exact ENNReal.ofReal_lt_top

theorem garlingCharVec_val_ae (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) :
    ((garlingCharVec W hW p hp k).val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure]
      fun t ↦ if (k : ℝ) < t.val ∧ t.val ≤ (k : ℝ) + 1 then 1 else 0 := by
  change ((garlingCharVec W hW p hp k).val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure] charIntervalFn k
  unfold garlingCharVec
  rw [FunctionSpace.val_ofMeasurable]
  exact AEEqFun.coeFn_mk (charIntervalFn k) (measurable_charIntervalFn k).aestronglyMeasurable

theorem norm_garlingCharVec (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    ‖garlingCharVec W hW p hp k‖ = garlingWeightConst W ^ (1 / p) := by
  unfold garlingCharVec
  rw [FunctionSpace.norm_ofMeasurable, garlingFunctionNorm_charIntervalFn W hW p hp k,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (garlingWeightConst_pos hW).le _)]

/-- Normalized characteristic vector `K^{-(1/p)} • 1_{(k, k+1]}` in `G_{W,p}(0, ∞)`. -/
noncomputable def garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) : GarlingSpace W hW.isGarlingPreWeight p hp :=
  (garlingWeightConst W ^ (-(1 / p))) • garlingCharVec W hW p hp k

theorem garlingCharUnit_def (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    garlingCharUnit W hW p hp k =
      (garlingWeightConst W ^ (-(1 / p))) • garlingCharVec W hW p hp k := by
  unfold garlingCharUnit; rfl

theorem norm_garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p) (k : ℕ) :
    ‖garlingCharUnit W hW p hp k‖ = 1 := by
  have hK : 0 < garlingWeightConst W := garlingWeightConst_pos hW
  rw [garlingCharUnit_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hK.le _),
    norm_garlingCharVec, ← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero]

/-- Closed linear span `[1_{(k, k+1]}]_{k=0}^∞` in `G_{W,p}(0, ∞)`. -/
@[expose] noncomputable def garlingCharSubspace (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) :
    Submodule ℝ (GarlingSpace W hW.isGarlingPreWeight p hp) :=
  (Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp))).topologicalClosure

theorem mem_garlingCharSubspace (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) :
    garlingCharUnit W hW p hp k ∈ garlingCharSubspace W hW p hp :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)


end Papers.arxiv_1903_04009
