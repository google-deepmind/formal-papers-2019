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

public import Papers.arxiv_1903_04009.GarlingCharacteristicVecs
public import Papers.arxiv_1903_04009.GarlingSeqBasis
public import Papers.arxiv_1903_04009.SequenceBases

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Characteristic Basis Sequence in Garling Function Spaces

Formalization of `Lemma 4.2` from Section 4 of Ben Wallis, *"Subrearrangement-invariant function
spaces"* (`arXiv:1903.04009v2`), together with the Formalization Note 4 counterexample on the
rescaling factor, proved under standard Lean axioms:

- **Characteristic basic sequence**: `garlingCharCoord`, `garlingCharBasis`, proving
  normalization (`isNormalized_garlingCharBasis`), monotonicity (`isMonotone_garlingCharBasis`),
  `1`-unconditionality (`isOneUnconditional_garlingCharBasis`), `1`-subsymmetry
  (`isOneSubsymmetric_garlingCharBasis`), `1`-domination of the associated Garling sequence
  space `g(w, p)` (`norm_garlingSeqBasis_le_norm_sum_garlingCharUnit`), and isometric equivalence
  for constant coefficients (`norm_sum_const_garlingCharUnit`).
- **Formalization Note 4 counterexample (`erratum4_char_rescaling_counterexample`)**: the unamended
  formula $\mathbf{1}_i / K$ fails both normalization and `1`-domination when $p > 1$ and
  $K \neq 1$; the exact normalization is $K^{-1/p} \mathbf{1}_i$.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1903_04009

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

private noncomputable def posRealUnivMOIso :
    MOIso (posRealLebMeasure.comap Subtype.val : Measure (Set.univ : Set PosRealLeb))
      posRealLebMeasure :=
  let e : (Set.univ : Set PosRealLeb) ≃ PosRealLeb :=
    { toFun := Subtype.val
      invFun := fun t ↦ ⟨t, mem_univ t⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  { toEquiv := e
    measurePreserving_toFun :=
      ⟨measurable_subtype_coe, Measure.ext fun V hV ↦ by
        change Measure.map Subtype.val
          (posRealLebMeasure.comap Subtype.val : Measure (Set.univ : Set PosRealLeb)) V = _
        rw [Measure.map_apply measurable_subtype_coe hV,
          posReal_comap_measure_eq MeasurableSet.univ (measurable_subtype_coe hV),
          posRealLebMeasure_image_eq_volume,
          show LebesgueSub.val ''
              (Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.univ : Set PosRealLeb))) =
            LebesgueSub.val '' V by
              ext x; simp,
          ← posRealLebMeasure_image_eq_volume]⟩
    measurePreserving_symm := by
      have hm : Measurable
          (fun t : PosRealLeb ↦ (⟨t, mem_univ t⟩ : (Set.univ : Set PosRealLeb))) :=
        Measurable.subtype_mk measurable_id
      refine ⟨hm, Measure.ext fun U hU ↦ ?_⟩
      change Measure.map (fun t : PosRealLeb ↦ (⟨t, mem_univ t⟩ : (Set.univ : Set PosRealLeb)))
        posRealLebMeasure U = _
      rw [Measure.map_apply hm hU,
        posReal_comap_measure_eq MeasurableSet.univ hU,
        posRealLebMeasure_image_eq_volume,
        show LebesgueSub.val ''
            ((fun t : PosRealLeb ↦ (⟨t, mem_univ t⟩ : (Set.univ : Set PosRealLeb))) ⁻¹' U) =
          LebesgueSub.val '' (Subtype.val '' U) by
            ext x; simp,
        ← posRealLebMeasure_image_eq_volume]
    strictMono_toFun := fun _ _ h ↦ h }

private lemma posRealUnivMOIso_apply (t : (Set.univ : Set PosRealLeb)) :
    posRealUnivMOIso t = t.1 := rfl

private lemma mem_garlingCharSubspace_iff {W : ℝ → ℝ} {hW : IsGarlingWeight W} {p : ℝ}
    {hp : 1 ≤ p} {x : GarlingSpace W hW.isGarlingPreWeight p hp} :
    x ∈ garlingCharSubspace W hW p hp ↔
      x ∈ closure (Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp)) :
        Set (GarlingSpace W hW.isGarlingPreWeight p hp)) :=
  Iff.rfl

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
  · refine ⟨⟨t, ht0⟩, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, posRealSubExtend_of_pos _ ht0] at ht
    simp only [posRealRealExtend, ht0, ↓reduceDIte] at ht
    exact ht
  · simp [posRealSubExtend_of_nonpos _ (not_lt.1 ht0), posRealRealExtend, ht0] at ht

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

private lemma evalAEEqFun_eq_mk_enorm {W : ℝ → ℝ} (hW : IsGarlingPreWeight W) {p : ℝ}
    (hp : 1 ≤ p) (f : GarlingSpace W hW p hp) :
    (garlingFunctionNorm W hW p hp).evalAEEqFun f.val =
      garlingFunctionNorm W hW p hp (fun x ↦ ‖(f.val.aestronglyMeasurable.mk f.val) x‖ₑ) :=
  (garlingFunctionNorm W hW p hp).evalAEEqFun_eq_of_ae_eq
    f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm
    (by filter_upwards [f.val.aestronglyMeasurable.ae_eq_mk] with x hx; rw [hx])

private lemma garling_val_sum_ae {ι : Type*} {W : ℝ → ℝ} {hW : IsGarlingPreWeight W}
    {p : ℝ} {hp : 1 ≤ p} (s : Finset ι) (u : ι → GarlingSpace W hW p hp) :
    ((∑ i ∈ s, u i).val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure]
      fun t ↦ ∑ i ∈ s, (u i).val t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, FunctionSpace.val_zero]; exact AEEqFun.coeFn_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, FunctionSpace.val_add]
    filter_upwards [AEEqFun.coeFn_add (u a).val (∑ i ∈ s, u i).val, ih] with t hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma garlingCharUnit_sum_comp_val_ae {W : ℝ → ℝ} (hW : IsGarlingWeight W) {p : ℝ}
    (hp : 1 ≤ p) (A : Finset ℕ) (a : ℕ → ℝ) (φ : ℕ → ℕ) :
    ((∑ i ∈ A, a i • garlingCharUnit W hW p hp (φ i)).val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure]
      fun t ↦ ∑ i ∈ A, (a i * garlingWeightConst W ^ (-(1 / p))) * charIntervalFn (φ i) t := by
  let K' : ℝ := garlingWeightConst W ^ (-(1 / p))
  have hae : ∀ i : ℕ, (garlingCharUnit W hW p hp i).val =ᵐ[posRealLebMeasure]
      fun t ↦ K' * charIntervalFn i t := fun i ↦ by
    rw [garlingCharUnit_def, FunctionSpace.val_smul]
    filter_upwards [AEEqFun.coeFn_smul K' (garlingCharVec W hW p hp i).val,
      garlingCharVec_val_ae W hW p hp i] with t hsm hc
    rw [hsm, Pi.smul_apply, smul_eq_mul, hc]; rfl
  filter_upwards [garling_val_sum_ae A (fun i ↦ a i • garlingCharUnit W hW p hp (φ i)),
    ae_all_iff.2 fun i ↦ AEEqFun.coeFn_smul (a i) (garlingCharUnit W hW p hp (φ i)).val,
    ae_all_iff.2 fun i ↦ hae (φ i)] with t hsum hsm hch
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [FunctionSpace.val_smul, hsm i, Pi.smul_apply, smul_eq_mul, hch i, mul_assoc]

private lemma qmp_moIso_coe {E F : Set PosRealLeb} (hF : MeasurableSet F)
    (m : MOIso (posRealLebMeasure.comap Subtype.val : Measure E)
      (posRealLebMeasure.comap Subtype.val : Measure F)) :
    QuasiMeasurePreserving (fun t : E ↦ (m t).1)
      (posRealLebMeasure.comap Subtype.val : Measure E) posRealLebMeasure := by
  have h_val : QuasiMeasurePreserving (Subtype.val : F → PosRealLeb)
      (posRealLebMeasure.comap Subtype.val : Measure F) posRealLebMeasure := by
    refine ⟨measurable_subtype_coe.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hs,
      posReal_comap_measure_eq hF (measurable_subtype_coe hs),
      ← posRealLebMeasure_image_eq_volume]
    exact measure_mono_null (image_preimage_subset _ _) hs0
  exact h_val.comp m.toMeasureIso.quasiMeasurePreserving

private lemma linteg_enorm_rpow_Ioc_le {W : ℝ → ℝ} (hW : IsGarlingWeight W) {p : ℝ} (hp : 1 ≤ p)
    (k : ℕ) (f : GarlingSpace W hW.isGarlingPreWeight p hp) :
    ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ‖posRealSubExtend f t‖ₑ ^ p ≤
      ENNReal.ofReal ((W (k + 1 : ℝ))⁻¹ * ‖f‖ ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let g_rep : PosRealLeb → ℝ := f.val.aestronglyMeasurable.mk f.val
  have hg_m : Measurable g_rep := f.val.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_ae_sub : (fun t : ℝ ↦ ‖posRealSubExtend f t‖ₑ ^ p) =ᵐ[volume]
      fun t ↦ ‖posRealRealExtend g_rep t‖ₑ ^ p := by
    filter_upwards [posRealSubExtend_ae_eq_mk f] with t ht; rw [ht]
  rw [lintegral_congr_ae (ae_restrict_of_ae h_ae_sub)]
  let U : {S : Set PosRealLeb // MeasurableSet S} := ⟨Set.univ, MeasurableSet.univ⟩
  have h_norm : (∫⁻ t : U.1, ‖g_rep t.1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)
        ∂(posRealLebMeasure.comap Subtype.val)) ^ (1 / p) ≤ ENNReal.ofReal ‖f‖ := by
    rw [FunctionSpace.ennreal_ofReal_norm, evalAEEqFun_eq_mk_enorm, garlingFunctionNorm_apply]
    exact le_iSup_of_le U (le_iSup_of_le U (le_iSup_of_le (MOIso.refl _) le_rfl))
  have h_norm_pow : ∫⁻ t : U.1, ‖g_rep t.1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)
        ∂(posRealLebMeasure.comap Subtype.val) ≤ ENNReal.ofReal (‖f‖ ^ p) := by
    have h_rpow := ENNReal.rpow_le_rpow h_norm hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) hp_pos.le] at h_rpow
  have h_integrand_ae : AEMeasurable (fun t : ℝ ↦ ‖posRealRealExtend g_rep t‖ₑ ^ p *
      posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t) volume :=
    ((aemeasurable_posRealRealExtend hg_m).eNorm.pow_const p).mul
      (aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.isGarlingPreWeight.measurable))
  have h_Ioi : ∫⁻ t in Set.Ioi (0 : ℝ), ‖posRealRealExtend g_rep t‖ₑ ^ p * ENNReal.ofReal (W t) ≤
      ENNReal.ofReal (‖f‖ ^ p) := by
    have himg : LebesgueSub.val '' U.1 = Set.Ioi (0 : ℝ) := by
      dsimp only [U]; rw [image_univ, LebesgueSub.range_val]
    have h_eq_set : ∫⁻ t in Set.Ioi (0 : ℝ),
          ‖posRealRealExtend g_rep t‖ₑ ^ p * ENNReal.ofReal (W t) =
        ∫⁻ t in LebesgueSub.val '' U.1,
          ‖posRealRealExtend g_rep t‖ₑ ^ p *
            posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t := by
      rw [himg]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [posRealExtend_of_pos _ ht]
    rw [h_eq_set, ← lintegral_posReal_subtype_eq_setLIntegral U.2 h_integrand_ae]
    have h_eq_sub : ∫⁻ t : U.1, ‖posRealRealExtend g_rep t.1.val‖ₑ ^ p *
          posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val)) t.1.val
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t : U.1, ‖g_rep t.1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) :=
      lintegral_congr fun t ↦ by
        have ht0 : 0 < t.1.val := t.1.mem
        dsimp only [posRealRealExtend]
        simp [ht0]
    rw [h_eq_sub]
    exact h_norm_pow
  have hWk_pos : 0 < W (k + 1 : ℝ) := hW.isGarlingPreWeight.pos (by positivity)
  have h_mul : (∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ‖posRealRealExtend g_rep t‖ₑ ^ p) *
        ENNReal.ofReal (W (k + 1 : ℝ)) ≤ ENNReal.ofReal (‖f‖ ^ p) := by
    rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ),
          ENNReal.ofReal (W (k + 1 : ℝ)) * ‖posRealRealExtend g_rep t‖ₑ ^ p
      _ ≤ ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ),
            ‖posRealRealExtend g_rep t‖ₑ ^ p * ENNReal.ofReal (W t) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (hW.isGarlingPreWeight.antitoneOn (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)
              (mem_Ioi.2 (by positivity)) ht.2)) zero_le
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ‖posRealRealExtend g_rep t‖ₑ ^ p * ENNReal.ofReal (W t) :=
          lintegral_mono_set fun t ht ↦ lt_of_le_of_lt (Nat.cast_nonneg k) ht.1
      _ ≤ ENNReal.ofReal (‖f‖ ^ p) := h_Ioi
  rw [← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hWk_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)] at h_mul
  refine h_mul.trans_eq ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hWk_pos.le), inv_eq_one_div,
    ENNReal.ofReal_div_of_pos hWk_pos, ENNReal.ofReal_one, one_div, ENNReal.div_eq_inv_mul]

private lemma lintegral_enorm_Ioc_le {W : ℝ → ℝ} (hW : IsGarlingWeight W) {p : ℝ} (hp : 1 ≤ p)
    (k : ℕ) (f : GarlingSpace W hW.isGarlingPreWeight p hp) :
    ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ‖posRealSubExtend f t‖ₑ ≤
      ENNReal.ofReal ((W (k + 1 : ℝ)) ^ (-(1 / p)) * ‖f‖) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  have hWk_pos : 0 < W (k + 1 : ℝ) := hW.isGarlingPreWeight.pos (by positivity)
  have h_rpow : (∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), ‖posRealSubExtend f t‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal ((W (k + 1 : ℝ)) ^ (-(1 / p)) * ‖f‖) := by
    refine (ENNReal.rpow_le_rpow (linteg_enorm_rpow_Ioc_le hW hp k f) hp_inv).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (inv_nonneg.2 hWk_pos.le)
        (Real.rpow_nonneg (norm_nonneg f) p)) hp_inv,
      Real.mul_rpow (inv_nonneg.2 hWk_pos.le) (Real.rpow_nonneg (norm_nonneg f) p),
      ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      ← Real.rpow_neg_one, ← Real.rpow_mul hWk_pos.le, neg_one_mul]
  refine le_trans ?_ h_rpow
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp
  · let μk : Measure ℝ := volume.restrict (Set.Ioc (k : ℝ) (k + 1 : ℝ))
    have hμk_univ : μk Set.univ = 1 := by simp [μk, Real.volume_Ioc]
    have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp_gt
    have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq μk hpq
      (aemeasurable_enorm_posRealSubExtend f).restrict measurable_const.aemeasurable
      (g := fun _ ↦ (1 : ℝ≥0∞))
    simpa [μk, hμk_univ, ENNReal.one_rpow] using h_holder

theorem integrableOn_posRealSubExtend_Ioc {W : ℝ → ℝ} (hW : IsGarlingWeight W) {p : ℝ}
    (hp : 1 ≤ p) (k : ℕ) (f : GarlingSpace W hW.isGarlingPreWeight p hp) :
    IntegrableOn (posRealSubExtend f) (Set.Ioc (k : ℝ) (k + 1 : ℝ)) :=
  ⟨(aestronglyMeasurable_posRealSubExtend f).restrict,
    (lintegral_enorm_Ioc_le hW hp k f).trans_lt ENNReal.ofReal_lt_top⟩

/-- Bounded coordinate functional `f ↦ K^{1/p} ∫_k^{k+1} f(t) dt` on `G_{W,p}(0, ∞)`. -/
noncomputable def garlingCharCoord (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) : StrongDual ℝ (GarlingSpace W hW.isGarlingPreWeight p hp) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        garlingWeightConst W ^ (1 / p) *
          ∫ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), posRealSubExtend f t
      map_add' := fun f g ↦ by
        have h_ae : posRealSubExtend (f + g) =ᵐ[volume]
            fun t ↦ posRealSubExtend f t + posRealSubExtend g t := by
          have hae := AEEqFun.coeFn_add f.val g.val
          rw [Filter.EventuallyEq, ae_iff] at hae ⊢
          have hS : volume (LebesgueSub.val ''
              {t : PosRealLeb | ¬ (f.val + g.val) t = f.val t + g.val t}) = 0 := by
            rw [← posRealLebMeasure_image_eq_volume]; exact hae
          refine measure_mono_null (fun t ht ↦ ?_) hS
          by_cases ht0 : 0 < t
          · refine ⟨⟨t, ht0⟩, ?_, rfl⟩
            rw [Set.mem_ofPred_eq, posRealSubExtend_of_pos _ ht0, posRealSubExtend_of_pos _ ht0,
              posRealSubExtend_of_pos _ ht0, FunctionSpace.val_add] at ht
            exact ht
          · rw [Set.mem_ofPred_eq, posRealSubExtend_of_nonpos _ (not_lt.1 ht0),
              posRealSubExtend_of_nonpos _ (not_lt.1 ht0),
              posRealSubExtend_of_nonpos _ (not_lt.1 ht0), add_zero] at ht
            exact absurd rfl ht
        rw [integral_congr_ae (ae_restrict_of_ae h_ae),
          integral_add (integrableOn_posRealSubExtend_Ioc hW hp k f)
            (integrableOn_posRealSubExtend_Ioc hW hp k g),
          mul_add]
      map_smul' := fun c f ↦ by
        have h_ae : posRealSubExtend (c • f) =ᵐ[volume] fun t ↦ c * posRealSubExtend f t := by
          have hae := AEEqFun.coeFn_smul c f.val
          rw [Filter.EventuallyEq, ae_iff] at hae ⊢
          have hS : volume (LebesgueSub.val ''
              {t : PosRealLeb | ¬ (c • f.val) t = c * f.val t}) = 0 := by
            rw [← posRealLebMeasure_image_eq_volume]; exact hae
          refine measure_mono_null (fun t ht ↦ ?_) hS
          by_cases ht0 : 0 < t
          · refine ⟨⟨t, ht0⟩, ?_, rfl⟩
            rw [Set.mem_ofPred_eq, posRealSubExtend_of_pos _ ht0, posRealSubExtend_of_pos _ ht0,
              FunctionSpace.val_smul] at ht
            exact ht
          · rw [Set.mem_ofPred_eq, posRealSubExtend_of_nonpos _ (not_lt.1 ht0),
              posRealSubExtend_of_nonpos _ (not_lt.1 ht0), mul_zero] at ht
            exact absurd rfl ht
        rw [integral_congr_ae (ae_restrict_of_ae h_ae), integral_const_mul, RingHom.id_apply]
        ring }
    (garlingWeightConst W ^ (1 / p) * (W (k + 1 : ℝ)) ^ (-(1 / p))) fun f ↦ by
      have hK_pos : 0 < garlingWeightConst W := garlingWeightConst_pos hW
      have hWk_pos : 0 < W (k + 1 : ℝ) := hW.isGarlingPreWeight.pos (by positivity)
      have h_int : |∫ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), posRealSubExtend f t| ≤
          (W (k + 1 : ℝ)) ^ (-(1 / p)) * ‖f‖ := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans
            (lintegral_enorm_Ioc_le hW hp k f))
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
          ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hWk_pos.le _) (norm_nonneg f))] at h1
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hK_pos.le _)]
      calc garlingWeightConst W ^ (1 / p) *
            |∫ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), posRealSubExtend f t|
        _ ≤ garlingWeightConst W ^ (1 / p) * ((W (k + 1 : ℝ)) ^ (-(1 / p)) * ‖f‖) :=
            mul_le_mul_of_nonneg_left h_int (Real.rpow_nonneg hK_pos.le _)
        _ = (garlingWeightConst W ^ (1 / p) * (W (k + 1 : ℝ)) ^ (-(1 / p))) * ‖f‖ := by ring

@[simp] theorem garlingCharCoord_apply (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (k : ℕ) (f : GarlingSpace W hW.isGarlingPreWeight p hp) :
    garlingCharCoord W hW p hp k f =
      garlingWeightConst W ^ (1 / p) *
        ∫ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), posRealSubExtend f t := by
  unfold garlingCharCoord; rfl

theorem garlingCharCoord_garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) (i j : ℕ) :
    garlingCharCoord W hW p hp i (garlingCharUnit W hW p hp j) =
      (Pi.single j (1 : ℝ) : ℕ → ℝ) i := by
  have hK_pos : 0 < garlingWeightConst W := garlingWeightConst_pos hW
  rw [garlingCharUnit_def, map_smul, smul_eq_mul, garlingCharCoord_apply]
  have h_ae : posRealSubExtend (garlingCharVec W hW p hp j) =ᵐ[volume]
      (Set.Ioc (j : ℝ) (j + 1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
    have hae := garlingCharVec_val_ae W hW p hp j
    rw [Filter.EventuallyEq, ae_iff] at hae ⊢
    have hS : volume (LebesgueSub.val '' {t : PosRealLeb |
        ¬ (garlingCharVec W hW p hp j).val t = charIntervalFn j t}) = 0 := by
      rw [← posRealLebMeasure_image_eq_volume]; exact hae
    refine measure_mono_null (fun t ht ↦ ?_) hS
    by_cases ht0 : 0 < t
    · refine ⟨⟨t, ht0⟩, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, posRealSubExtend_of_pos _ ht0] at ht
      by_cases hmem : (j : ℝ) < t ∧ t ≤ (j : ℝ) + 1
      · have hI : t ∈ Set.Ioc (j : ℝ) (j + 1 : ℝ) := hmem
        have hch : charIntervalFn j ⟨t, ht0⟩ = 1 := by simp [charIntervalFn, hmem]
        rw [Set.indicator_of_mem hI, ← hch] at ht
        exact ht
      · have hI : t ∉ Set.Ioc (j : ℝ) (j + 1 : ℝ) := hmem
        have hch : charIntervalFn j ⟨t, ht0⟩ = 0 := by simp [charIntervalFn, hmem]
        rw [Set.indicator_of_notMem hI] at ht
        intro heq; rw [hch] at heq; exact ht heq
    · have hI : t ∉ Set.Ioc (j : ℝ) (j + 1 : ℝ) := fun h ↦
        ht0 (lt_of_le_of_lt (Nat.cast_nonneg j) h.1)
      simp [posRealSubExtend_of_nonpos _ (not_lt.1 ht0), hI] at ht
  rw [integral_congr_ae (ae_restrict_of_ae h_ae)]
  rcases eq_or_ne i j with rfl | hij
  · have h_int : ∫ t in Set.Ioc (i : ℝ) (i + 1 : ℝ),
        (Set.Ioc (i : ℝ) (i + 1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t = 1 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ Set.indicator_of_mem ht _),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]
      ring
    rw [h_int, mul_one, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
    simp
  · have hdisj : Disjoint (Set.Ioc (i : ℝ) (i + 1 : ℝ)) (Set.Ioc (j : ℝ) (j + 1 : ℝ)) :=
      pairwise_disjoint_Ioc_nat hij
    have h_int : ∫ t in Set.Ioc (i : ℝ) (i + 1 : ℝ),
        (Set.Ioc (j : ℝ) (j + 1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦
        Set.indicator_of_notMem (disjoint_left.1 hdisj ht) _), integral_zero]
    rw [h_int, mul_zero, mul_zero, Pi.single_eq_of_ne hij]

/-! ### Unconditional Basis Structure and Characteristic Sequence Properties -/

private lemma norm_sum_garlingCharUnit_le_of_abs_le (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    (p : ℝ) (hp : 1 ≤ p) (A : Finset ℕ) (a c : ℕ → ℝ) (hac : ∀ i ∈ A, |a i| ≤ |c i|) :
    ‖∑ i ∈ A, a i • garlingCharUnit W hW p hp i‖ ≤
      ‖∑ i ∈ A, c i • garlingCharUnit W hW p hp i‖ := by
  refine HasSolidNorm.solid ?_
  rw [← FunctionSpace.val_le_val, FunctionSpace.val_abs, FunctionSpace.val_abs,
    ← AEEqFun.coeFn_le]
  let K' : ℝ := garlingWeightConst W ^ (-(1 / p))
  have hK' : 0 ≤ K' := Real.rpow_nonneg (garlingWeightConst_pos hW).le _
  filter_upwards [AEEqFun.coeFn_abs (∑ i ∈ A, a i • garlingCharUnit W hW p hp i).val,
    AEEqFun.coeFn_abs (∑ i ∈ A, c i • garlingCharUnit W hW p hp i).val,
    garlingCharUnit_sum_comp_val_ae hW hp A a id,
    garlingCharUnit_sum_comp_val_ae hW hp A c id] with t h1 h2 ha hc
  rw [h1, h2]
  change |((∑ i ∈ A, a i • garlingCharUnit W hW p hp (id i)).val : PosRealLeb → ℝ) t| ≤
    |((∑ i ∈ A, c i • garlingCharUnit W hW p hp (id i)).val : PosRealLeb → ℝ) t|
  rw [ha, hc]
  have hk := mem_unitBlock_unitBlockIdx t
  simp_rw [id_eq, charIntervalFn_eq_ite_of_mem_unitBlock hk, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  by_cases hkA : unitBlockIdx t ∈ A
  · simp only [hkA, ↓reduceIte, abs_mul]
    rw [abs_of_nonneg (Real.rpow_nonneg (garlingWeightConst_pos hW).le _)]
    exact mul_le_mul_of_nonneg_right (hac _ hkA) hK'
  · simp [hkA]

private lemma norm_sum_garlingCharUnit_subset_le (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    (p : ℝ) (hp : 1 ≤ p) {B A : Finset ℕ} (hBA : B ⊆ A) (a : ℕ → ℝ) :
    ‖∑ i ∈ B, a i • garlingCharUnit W hW p hp i‖ ≤
      ‖∑ i ∈ A, a i • garlingCharUnit W hW p hp i‖ := by
  classical
  have h_eq : ∑ i ∈ B, a i • garlingCharUnit W hW p hp i =
      ∑ i ∈ A, (if i ∈ B then a i else 0) • garlingCharUnit W hW p hp i := by
    simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hBA]
  rw [h_eq]
  exact norm_sum_garlingCharUnit_le_of_abs_le W hW p hp A _ _ fun i _ ↦ by
    split_ifs <;> simp

private lemma coe_norm_garlingCharSubspace {W : ℝ → ℝ} {hW : IsGarlingWeight W} {p : ℝ}
    {hp : 1 ≤ p} (y : garlingCharSubspace W hW p hp) :
    ‖y‖ = ‖(y : GarlingSpace W hW.isGarlingPreWeight p hp)‖ :=
  rfl

/-- The characteristic vectors `garlingCharUnit W hW p hp` form an unconditional Schauder basis
of their closed linear span `garlingCharSubspace W hW p hp`. -/
noncomputable def garlingCharBasis (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p) :
    UnconditionalSchauderBasis ℕ ℝ (garlingCharSubspace W hW p hp) where
  basis k := ⟨garlingCharUnit W hW p hp k, mem_garlingCharSubspace W hW p hp k⟩
  coord k := (garlingCharCoord W hW p hp k).comp (garlingCharSubspace W hW p hp).subtypeL
  ortho i j := by
    change garlingCharCoord W hW p hp i (garlingCharUnit W hW p hp j) = _
    convert garlingCharCoord_garlingCharUnit W hW p hp i j
  expansion x := by
    classical
    let u : ℕ → garlingCharSubspace W hW p hp := fun k ↦
      ⟨garlingCharUnit W hW p hp k, mem_garlingCharSubspace W hW p hp k⟩
    let φ : ℕ → StrongDual ℝ (garlingCharSubspace W hW p hp) := fun k ↦
      (garlingCharCoord W hW p hp k).comp (garlingCharSubspace W hW p hp).subtypeL
    let P : Finset ℕ → garlingCharSubspace W hW p hp →L[ℝ] garlingCharSubspace W hW p hp :=
      fun s ↦ ∑ i ∈ s, (φ i).smulRight (u i)
    have hP_apply : ∀ (s : Finset ℕ) (z : garlingCharSubspace W hW p hp),
        P s z = ∑ i ∈ s, φ i z • u i := fun s z ↦ by
      simp [P, ContinuousLinearMap.smulRight_apply]
    have h_ortho : ∀ i j : ℕ, φ i (u j) = (Pi.single j (1 : ℝ) : ℕ → ℝ) i :=
      fun i j ↦ garlingCharCoord_garlingCharUnit W hW p hp i j
    have hP_sum : ∀ (s A : Finset ℕ) (c : ℕ → ℝ),
        P s (∑ i ∈ A, c i • u i) = ∑ i ∈ s.filter (· ∈ A), c i • u i := fun s A c ↦ by
      rw [hP_apply]
      simp only [map_sum, map_smul, smul_eq_mul, h_ortho, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, ite_smul, zero_smul]
      rw [← Finset.sum_filter]
    have hP_span : ∀ (s : Finset ℕ) (y : garlingCharSubspace W hW p hp),
        y.1 ∈ Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp)) → ‖P s y‖ ≤ ‖y‖ := by
      intro s y hy
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
      have hy_eq : y = ∑ i ∈ c.support, c i • u i := Subtype.ext <| by
        simpa [Finsupp.sum, u] using hc.symm
      have h_filt : s.filter (· ∈ c.support) = c.support ∩ s := by ext i; simp [and_comm]
      rw [hy_eq, hP_sum, h_filt, coe_norm_garlingCharSubspace, coe_norm_garlingCharSubspace]
      simp only [Submodule.coe_sum, Submodule.coe_smul, u]
      exact norm_sum_garlingCharUnit_subset_le W hW p hp Finset.inter_subset_left c
    have hP_norm : ∀ (s : Finset ℕ) (z : garlingCharSubspace W hW p hp), ‖P s z‖ ≤ ‖z‖ := by
      intro s z
      have hz_cl : z.1 ∈ closure (Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp)) :
          Set (GarlingSpace W hW.isGarlingPreWeight p hp)) :=
        mem_garlingCharSubspace_iff.1 z.2
      have hseq : ∀ n : ℕ, ∃ y : garlingCharSubspace W hW p hp,
          y.1 ∈ Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp)) ∧
            ‖z - y‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
        obtain ⟨y1, hy1, hdist⟩ :=
          Metric.mem_closure_iff.1 hz_cl (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨⟨y1, mem_garlingCharSubspace_iff.2 (Submodule.le_topologicalClosure _ hy1)⟩,
          hy1, by simpa [dist_eq_norm] using hdist⟩
      choose yn hyn_span hyn_dist using hseq
      have htend : Tendsto yn atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [dist_comm, dist_eq_norm]
        have h1 : (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        exact (hyn_dist n).trans_le (h1.trans hN.le)
      exact le_of_tendsto_of_tendsto (((P s).continuous.tendsto z).comp htend).norm htend.norm
        (Filter.Eventually.of_forall fun n ↦ hP_span s (yn n) (hyn_span n))
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hx_cl : x.1 ∈ closure (Submodule.span ℝ (Set.range (garlingCharUnit W hW p hp)) :
        Set (GarlingSpace W hW.isGarlingPreWeight p hp)) :=
      mem_garlingCharSubspace_iff.1 x.2
    obtain ⟨y1, hy1, hdist⟩ := Metric.mem_closure_iff.1 hx_cl (ε / 2) (half_pos hε)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy1
    let y : garlingCharSubspace W hW p hp :=
      ⟨y1, mem_garlingCharSubspace_iff.2 (Submodule.le_topologicalClosure _ hy1)⟩
    have hy_eq : y = ∑ i ∈ c.support, c i • u i := Subtype.ext <| by
      simpa [Finsupp.sum, u] using hc.symm
    refine ⟨c.support, fun s hs ↦ ?_⟩
    have hPy : P s y = y := by
      have h_filt : s.filter (· ∈ c.support) = c.support := by
        ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi ↦ hs hi
      rw [hy_eq, hP_sum, h_filt]
    have h_eq : (∑ i ∈ s, φ i x • u i) - x = P s (x - y) - (x - y) := by
      rw [← hP_apply s x, map_sub, hPy]; abel
    rw [dist_eq_norm, h_eq]
    calc ‖P s (x - y) - (x - y)‖
      _ ≤ ‖P s (x - y)‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hP_norm s (x - y)) le_rfl
      _ < ε / 2 + ε / 2 := by
          have hxy : ‖x - y‖ < ε / 2 := by rw [← dist_eq_norm]; exact hdist
          linarith
      _ = ε := add_halves ε

@[simp] theorem garlingCharBasis_coe_apply (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) (k : ℕ) :
    ((garlingCharBasis W hW p hp k : garlingCharSubspace W hW p hp) :
      GarlingSpace W hW.isGarlingPreWeight p hp) = garlingCharUnit W hW p hp k := by
  unfold garlingCharBasis; rfl

@[simp] theorem garlingCharBasis_coord_apply (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) (k : ℕ) (x : garlingCharSubspace W hW p hp) :
    (garlingCharBasis W hW p hp).coord k x = garlingCharCoord W hW p hp k x.1 := by
  unfold garlingCharBasis; rfl

theorem isNormalized_garlingCharBasis (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) :
    (garlingCharBasis W hW p hp).IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff]
  intro k
  rw [coe_norm_garlingCharSubspace, garlingCharBasis_coe_apply]
  exact norm_garlingCharUnit W hW p hp k

theorem isOneUnconditional_garlingCharBasis (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) :
    IsOneUnconditional (garlingCharBasis W hW p hp) := by
  rw [isOneUnconditional_iff]
  intro A a c hac
  rw [coe_norm_garlingCharSubspace, coe_norm_garlingCharSubspace]
  simp only [Submodule.coe_sum, Submodule.coe_smul, garlingCharBasis_coe_apply]
  exact norm_sum_garlingCharUnit_le_of_abs_le W hW p hp A a c hac

theorem isMonotone_garlingCharBasis (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p) :
    IsMonotoneBasis (garlingCharBasis W hW p hp) := by
  rw [isMonotoneBasis_iff]
  intro n
  exact (isOneUnconditional_garlingCharBasis W hW p hp).norm_proj_le_one (Finset.range n)

theorem isOneSubsymmetric_garlingCharBasis (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ)
    (hp : 1 ≤ p) :
    IsOneSubsymmetric (garlingCharBasis W hW p hp) := by
  rw [isOneSubsymmetric_iff]
  intro φ hφ A a
  rw [coe_norm_garlingCharSubspace, coe_norm_garlingCharSubspace]
  simp only [Submodule.coe_sum, Submodule.coe_smul, garlingCharBasis_coe_apply]
  let S : Set PosRealLeb :=
    ⋃ k : ℕ, {t : PosRealLeb | (φ k : ℝ) < t.val ∧ t.val ≤ (φ k : ℝ) + 1}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun k ↦ measurableSet_unitBlock (φ k)
  let ℓ := glueUnitShiftMOIso hφ
  let f_sub : GarlingSpace W hW.isGarlingPreWeight p hp :=
    ∑ i ∈ A, a i • garlingCharUnit W hW p hp (φ i)
  let f_id : GarlingSpace W hW.isGarlingPreWeight p hp :=
    ∑ i ∈ A, a i • garlingCharUnit W hW p hp i
  have hae_sub := garlingCharUnit_sum_comp_val_ae hW hp A a φ
  have hae_id := garlingCharUnit_sum_comp_val_ae hW hp A a id
  have h_ind_eq : f_sub.indicator hS = f_sub := by
    apply FunctionSpace.ext; apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_mk (S.indicator f_sub.val)
        (f_sub.val.aestronglyMeasurable.indicator hS), hae_sub] with t hmk hsub
    rw [FunctionSpace.val_indicator, hmk]
    by_cases htS : t ∈ S
    · exact Set.indicator_of_mem htS _
    · rw [Set.indicator_of_notMem htS, hsub]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : t ∉ unitBlock (φ i) := fun h ↦ htS (mem_iUnion.2 ⟨i, h⟩)
      change ¬ ((φ i : ℝ) < t.val ∧ t.val ≤ (φ i : ℝ) + 1) at hnot
      simp [charIntervalFn, hnot]
  have h_comp_eq : moPrecomp hS ℓ f_sub.val = f_id.val := by
    apply AEEqFun.ext
    have hqmp := (moIso_coe_quasiMeasurePreserving hS ℓ).ae hae_sub
    filter_upwards [moPrecomp_eq_mk hS ℓ f_sub.val, hqmp, hae_id] with t hpre hsub hid
    dsimp only [f_sub, f_id]
    rw [hpre]
    change ((∑ i ∈ A, a i • garlingCharUnit W hW p hp (φ i)).val : PosRealLeb → ℝ)
      ((Subtype.val ∘ ⇑ℓ) t) = _
    rw [hsub]
    change _ = ((∑ i ∈ A, a i • garlingCharUnit W hW p hp (id i)).val : PosRealLeb → ℝ) t
    rw [hid]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let j := unitBlockIdx t
    have hj := mem_unitBlock_unitBlockIdx t
    have hℓt : (ℓ t).1.val = t.val - (j : ℝ) + (φ j : ℝ) :=
      glueUnitShiftMOIso_apply_of_mem hφ hj.1 hj.2
    have hmem : (ℓ t).1 ∈ unitBlock (φ (unitBlockIdx t)) :=
      ⟨by change (φ j : ℝ) < (ℓ t).1.val; rw [hℓt]; linarith [hj.1],
       by change (ℓ t).1.val ≤ (φ j : ℝ) + 1; rw [hℓt]; linarith [hj.2]⟩
    dsimp only [Function.comp_apply]
    rw [charIntervalFn_eq_ite_of_mem_unitBlock hmem,
      charIntervalFn_eq_ite_of_mem_unitBlock hj, id_eq]
    simp only [hφ.injective.eq_iff]
  have hsri := (FunctionNorm.isSubrearrangementInvariant_iff _).1
    (garlingFunctionNorm_isSubrearrangementInvariant W hW.isGarlingPreWeight p hp) f_sub S hS ℓ
  rw [h_comp_eq, h_ind_eq] at hsri
  rw [FunctionSpace.norm_def, FunctionSpace.norm_def, hsri]

theorem norm_garlingSeqBasis_le_norm_sum_garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    (p : ℝ) (hp : 1 ≤ p) (A : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ i ∈ A, a i • garlingSeqBasis (garlingIntervalWeight W)
        (isGarlingSeqWeight_garlingIntervalWeight hW) p hp i‖ ≤
      ‖∑ i ∈ A, a i • garlingCharUnit W hW p hp i‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hK_pos : 0 < garlingWeightConst W := garlingWeightConst_pos hW
  let w := garlingIntervalWeight W
  let f : GarlingSpace W hW.isGarlingPreWeight p hp :=
    ∑ i ∈ A, a i • garlingCharUnit W hW p hp i
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg f),
    norm_sum_garlingSeqBasis_eq_ennreal, garlingSeqNorm_def]
  refine iSup_le fun φ ↦ ?_
  let S : Set PosRealLeb :=
    ⋃ k : ℕ, {t : PosRealLeb | (φ.1 k : ℝ) < t.val ∧ t.val ≤ (φ.1 k : ℝ) + 1}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun k ↦ measurableSet_unitBlock (φ.1 k)
  let ℓ := glueUnitShiftMOIso φ.2
  let m : MOIso (posRealLebMeasure.comap Subtype.val : Measure (Set.univ : Set PosRealLeb))
      (posRealLebMeasure.comap Subtype.val : Measure S) := posRealUnivMOIso.trans ℓ
  let K' : ℝ := garlingWeightConst W ^ (-(1 / p))
  have hK'_p : ENNReal.ofReal K' ^ p = ENNReal.ofReal (garlingWeightConst W)⁻¹ := by
    dsimp only [K']
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hK_pos _),
      ← Real.rpow_mul hK_pos.le, neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]
  let f_rep : PosRealLeb → ℝ := f.val.aestronglyMeasurable.mk f.val
  have hae_f : f_rep =ᵐ[posRealLebMeasure]
      fun t ↦ ∑ i ∈ A, (a i * K') * charIntervalFn i t :=
    f.val.aestronglyMeasurable.ae_eq_mk.symm.trans (garlingCharUnit_sum_comp_val_ae hW hp A a id)
  have h_eq_sum : ∑' k : ℕ, (if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k) =
      ∫⁻ t : (Set.univ : Set PosRealLeb), ‖f_rep (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)
        ∂(posRealLebMeasure.comap Subtype.val) := by
    let g_step : ℝ → ℝ≥0∞ := fun t ↦
      ∑' k : ℕ, (Set.Ioc (k : ℝ) (k + 1 : ℝ)).indicator
        (fun _ ↦ ((if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) * ENNReal.ofReal K') ^ p) t
    let wExt := posRealExtend (fun x : PosRealLeb ↦ ENNReal.ofReal (W x.val))
    have hg_step_m : Measurable g_step := by
      have h_eq : g_step = fun t ↦ ⨆ n : ℕ, ∑ k ∈ Finset.range n,
          (Set.Ioc (k : ℝ) (k + 1 : ℝ)).indicator
            (fun _ ↦ ((if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) * ENNReal.ofReal K') ^ p) t := by
        ext t; exact ENNReal.tsum_eq_iSup_nat
      rw [h_eq]
      exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun k _ ↦
        measurable_const.indicator measurableSet_Ioc
    have hw_ae : AEMeasurable wExt volume :=
      aemeasurable_posRealExtend (ENNReal.measurable_ofReal.comp hW.isGarlingPreWeight.measurable)
    have h_term_k : ∀ k : ℕ, (if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k) =
        ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ), g_step t * wExt t := fun k ↦ by
      have h_on_k : ∀ t ∈ Set.Ioc (k : ℝ) (k + 1 : ℝ),
          g_step t * wExt t =
            ((if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) * ENNReal.ofReal K') ^ p *
              ENNReal.ofReal (W t) := fun t ht ↦ by
        dsimp only [wExt]
        rw [posRealExtend_of_pos _ (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)]
        congr 1; dsimp only [g_step]
        rw [tsum_eq_single k]
        · exact Set.indicator_of_mem ht _
        · intro j hjk
          exact Set.indicator_of_notMem
            (disjoint_right.1 (pairwise_disjoint_Ioc_nat hjk) ht) _
      rw [setLIntegral_congr_fun measurableSet_Ioc h_on_k, lintegral_const_mul' _ _ (by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by split_ifs <;> simp))
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top))]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, hK'_p, mul_assoc]
      congr 1
      dsimp only [w]
      rw [garlingIntervalWeight_def, ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le),
        ENNReal.ofReal_toReal (lintegral_Ioc_nat_W_lt_top hW k).ne, mul_comm]
    have h_Ioi : ∑' k : ℕ, (if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) ^ p * ENNReal.ofReal (w k) =
        ∫⁻ t in Set.Ioi (0 : ℝ), g_step t * wExt t := by
      simp_rw [h_term_k]
      have h_u : (⋃ k : ℕ, Set.Ioc (k : ℝ) (k + 1 : ℝ)) = Set.Ioi (0 : ℝ) := by
        ext t; constructor
        · intro ht; obtain ⟨k, hk⟩ := mem_iUnion.1 ht
          exact lt_of_le_of_lt (Nat.cast_nonneg k) hk.1
        · intro ht; exact mem_iUnion.2 ⟨unitBlockIdx ⟨t, ht⟩, mem_unitBlock_unitBlockIdx ⟨t, ht⟩⟩
      rw [← h_u, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_nat]
    have himg : LebesgueSub.val '' (Set.univ : Set PosRealLeb) = Set.Ioi (0 : ℝ) := by
      rw [image_univ, LebesgueSub.range_val]
    have hgw : AEMeasurable (fun t : ℝ ↦ g_step t * wExt t) volume :=
      hg_step_m.aemeasurable.mul hw_ae
    have h_univ_Ioi : ∫⁻ t : (Set.univ : Set PosRealLeb), g_step t.1.val * wExt t.1.val
          ∂(posRealLebMeasure.comap Subtype.val) =
        ∫⁻ t in Set.Ioi (0 : ℝ), g_step t * wExt t :=
      (lintegral_posReal_subtype_eq_setLIntegral MeasurableSet.univ hgw).trans (by rw [himg])
    rw [h_Ioi, ← h_univ_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [(qmp_moIso_coe hS m).ae hae_f] with t ht
    rw [ht]
    let k := unitBlockIdx t.1
    have hk := mem_unitBlock_unitBlockIdx t.1
    have hmt : (m t).1.val = t.1.val - (k : ℝ) + (φ.1 k : ℝ) := by
      change (ℓ (posRealUnivMOIso t) : PosRealLeb).val = _
      rw [posRealUnivMOIso_apply]
      exact glueUnitShiftMOIso_apply_of_mem φ.2 hk.1 hk.2
    have hmem : (m t).1 ∈ unitBlock (φ.1 k) :=
      ⟨by rw [hmt]; linarith [hk.1], by rw [hmt]; linarith [hk.2]⟩
    have hg_val : g_step t.1.val =
        ((if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) * ENNReal.ofReal K') ^ p := by
      dsimp only [g_step]
      rw [tsum_eq_single k]
      · exact Set.indicator_of_mem (show t.1.val ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) from hk) _
      · intro j hjk
        exact Set.indicator_of_notMem
          (disjoint_right.1 (pairwise_disjoint_Ioc_nat hjk)
            (show t.1.val ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) from hk)) _
    have hf_val : ‖∑ i ∈ A, (a i * K') * charIntervalFn i (m t).1‖ₑ =
        (if φ.1 k ∈ A then ‖a (φ.1 k)‖ₑ else 0) * ENNReal.ofReal K' := by
      simp_rw [charIntervalFn_eq_ite_of_mem_unitBlock hmem, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq']
      by_cases hkA : φ.1 k ∈ A
      · have hK'_abs : |K'| = K' := abs_of_nonneg (Real.rpow_nonneg hK_pos.le _)
        simp only [hkA, ↓reduceIte, eNorm_mul, Real.eNorm_eq_ofReal_abs, hK'_abs]
      · simp only [hkA, ↓reduceIte, eNorm_zero, zero_mul]
    dsimp only [wExt]
    rw [hg_val, hf_val, posRealExtend_of_pos _ t.1.mem]
  rw [h_eq_sum]
  dsimp only [f]
  rw [FunctionSpace.ennreal_ofReal_norm (∑ i ∈ A, a i • garlingCharUnit W hW p hp i),
    evalAEEqFun_eq_mk_enorm, garlingFunctionNorm_apply]
  exact le_iSup_of_le ⟨Set.univ, MeasurableSet.univ⟩
    (le_iSup_of_le ⟨S, hS⟩ (le_iSup_of_le m le_rfl))

private lemma norm_sum_const_range_garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    (p : ℝ) (hp : 1 ≤ p) (N : ℕ) :
    ‖∑ i ∈ Finset.range N, garlingCharUnit W hW p hp i‖ =
      ‖∑ i ∈ Finset.range N, garlingSeqBasis (garlingIntervalWeight W)
        (isGarlingSeqWeight_garlingIntervalWeight hW) p hp i‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 ≤ 1 / p := (one_div_pos.2 hp_pos).le
  have hK_pos : 0 < garlingWeightConst W := garlingWeightConst_pos hW
  let w := garlingIntervalWeight W
  let hw := isGarlingSeqWeight_garlingIntervalWeight hW
  refine le_antisymm ?_ ?_
  · let f : GarlingSpace W hW.isGarlingPreWeight p hp :=
      ∑ i ∈ Finset.range N, garlingCharUnit W hW p hp i
    rw [norm_sum_range_garlingSeqBasis,
      ← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (garlingWeightSum_nonneg hw N) (1 / p))]
    change ENNReal.ofReal ‖f‖ ≤ _
    rw [FunctionSpace.ennreal_ofReal_norm f, evalAEEqFun_eq_mk_enorm, garlingFunctionNorm_apply]
    refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
    let K' : ℝ := garlingWeightConst W ^ (-(1 / p))
    have hK'_p : ENNReal.ofReal K' ^ p = ENNReal.ofReal (garlingWeightConst W)⁻¹ := by
      dsimp only [K']
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hK_pos _),
        ← Real.rpow_mul hK_pos.le, neg_mul, one_div_mul_cancel hp_pos.ne', Real.rpow_neg_one]
    let B : Set PosRealLeb := ⋃ i ∈ Finset.range N, unitBlock i
    have hB : MeasurableSet B := Finset.measurableSet_biUnion (Finset.range N) fun i _ ↦
      measurableSet_unitBlock i
    have hB_le : posRealLebMeasure B ≤ (N : ℝ≥0∞) :=
      (measure_biUnion_le _ (Finset.countable_toSet _) _).trans_eq
        (by simp [posRealLebMeasure_unitBlock])
    let S_E : Set E.1 := m ⁻¹' (Subtype.val ⁻¹' B : Set F.1)
    have hSE : MeasurableSet S_E := m.toMeasureIso.measurable (measurable_subtype_coe hB)
    let f_rep : PosRealLeb → ℝ := f.val.aestronglyMeasurable.mk f.val
    have hae_f : f_rep =ᵐ[posRealLebMeasure]
        fun t ↦ ∑ i ∈ Finset.range N, (1 * K') * charIntervalFn i t :=
      f.val.aestronglyMeasurable.ae_eq_mk.symm.trans
        (by simpa only [one_smul, id_eq] using
          garlingCharUnit_sum_comp_val_ae hW hp (Finset.range N) (fun _ ↦ 1) id)
    have h_ae_E : (fun t : E.1 ↦ ‖f_rep (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) =ᵐ[
        posRealLebMeasure.comap Subtype.val]
        S_E.indicator (fun t : E.1 ↦ ENNReal.ofReal (garlingWeightConst W)⁻¹ *
          ENNReal.ofReal (W t.1.val)) := by
      filter_upwards [(qmp_moIso_coe F.2 m).ae hae_f] with t ht
      rw [ht]
      by_cases htS : t ∈ S_E
      · obtain ⟨k, hkN, hmk⟩ := mem_iUnion₂.1 (show (m t).1 ∈ B from htS)
        simp_rw [charIntervalFn_eq_ite_of_mem_unitBlock hmk, one_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq']
        have hK'_abs : |K'| = K' := abs_of_nonneg (Real.rpow_nonneg hK_pos.le _)
        simp only [hkN, ↓reduceIte, Real.eNorm_eq_ofReal_abs, hK'_abs, hK'_p,
          Set.indicator_of_mem htS]
      · have h_sum0 : ∑ i ∈ Finset.range N, (1 * K') * charIntervalFn i (m t).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hnot : (m t).1 ∉ unitBlock i := fun h ↦
              (show (m t).1 ∉ B from htS) (mem_iUnion₂.2 ⟨i, hi, h⟩)
            change ¬ ((i : ℝ) < (m t).1.val ∧ (m t).1.val ≤ (i : ℝ) + 1) at hnot
            simp [charIntervalFn, hnot]
        rw [h_sum0, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos, zero_mul,
          Set.indicator_of_notMem htS]
    rw [lintegral_congr_ae h_ae_E, lintegral_indicator hSE,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h_le_int : ∫⁻ t in S_E, ENNReal.ofReal (W t.1.val)
          ∂(posRealLebMeasure.comap Subtype.val) ≤
        ENNReal.ofReal (garlingWeightConst W * garlingWeightSum w N) := by
      refine (lintegral_W_preimage_le_Ioc hW N m hB hB_le).trans_eq ?_
      rw [← sum_lintegral_Ioc_W, ← ENNReal.ofReal_toReal
        (ENNReal.sum_lt_top.2 fun k _ ↦ lintegral_Ioc_nat_W_lt_top hW k).ne,
        ENNReal.toReal_sum (fun k _ ↦ (lintegral_Ioc_nat_W_lt_top hW k).ne)]
      congr 1
      rw [garlingWeightSum_def, sum_garlingIntervalWeight hW N, ← sum_lintegral_Ioc_W,
        ENNReal.toReal_sum (fun k _ ↦ (lintegral_Ioc_nat_W_lt_top hW k).ne),
        ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
    have h_mul_le : ENNReal.ofReal (garlingWeightConst W)⁻¹ *
          ∫⁻ t in S_E, ENNReal.ofReal (W t.1.val) ∂(posRealLebMeasure.comap Subtype.val) ≤
        ENNReal.ofReal (garlingWeightSum w N) := by
      refine (mul_le_mul_of_nonneg_left h_le_int zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hK_pos.le), ← mul_assoc,
        inv_mul_cancel₀ hK_pos.ne', one_mul]
    exact (ENNReal.rpow_le_rpow h_mul_le hp_inv).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg (garlingWeightSum_nonneg hw N) hp_inv)
  · simpa only [one_smul] using
      norm_garlingSeqBasis_le_norm_sum_garlingCharUnit W hW p hp (Finset.range N) (fun _ ↦ 1)

theorem norm_sum_const_garlingCharUnit (W : ℝ → ℝ) (hW : IsGarlingWeight W) (p : ℝ) (hp : 1 ≤ p)
    (s : Finset ℕ) :
    ‖∑ i ∈ s, garlingCharUnit W hW p hp i‖ =
      ‖∑ i ∈ s, garlingSeqBasis (garlingIntervalWeight W)
        (isGarlingSeqWeight_garlingIntervalWeight hW) p hp i‖ := by
  let N : ℕ := s.card
  let e : Fin N ≃o s := s.orderIsoOfFin rfl
  let B : ℕ := s.sup id + 1
  let φ : ℕ → ℕ := fun j ↦ if hj : j < N then (e ⟨j, hj⟩).1 else B + j
  have hφ : StrictMono φ := fun i j hij ↦ by
    by_cases hj : j < N
    · have hi : i < N := hij.trans hj
      simp only [φ, hi, hj, ↓reduceDIte]
      exact Subtype.coe_lt_coe.2 (e.strictMono (Fin.mk_lt_mk.2 hij))
    · by_cases hi : i < N
      · simp only [φ, hi, hj, ↓reduceDIte]
        have hle : (e ⟨i, hi⟩).1 ≤ s.sup id := Finset.le_sup (f := id) (e ⟨i, hi⟩).2
        omega
      · simp only [φ, hi, hj, ↓reduceDIte]; omega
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
  have hsub := (isOneSubsymmetric_iff _).1 (isOneSubsymmetric_garlingCharBasis W hW p hp)
    φ hφ (Finset.range N) (fun _ ↦ 1)
  rw [coe_norm_garlingCharSubspace, coe_norm_garlingCharSubspace] at hsub
  simp only [Submodule.coe_sum, garlingCharBasis_coe_apply, one_smul] at hsub
  rw [← himg, Finset.sum_image (fun i _ j _ hij ↦ hφ.injective hij), hsub,
    norm_sum_const_range_garlingCharUnit W hW p hp N,
    norm_sum_const_garlingSeqBasis, norm_sum_const_garlingSeqBasis,
    Finset.card_image_of_injective _ hφ.injective]

/-! ### Formalization Note 4 Counterexample: `1_i / K` Fails Normalization and `1`-Domination -/

/-- For $W(t) = 2 t^{-1/2}$ (with $K = \int_0^1 W(t)\,dt = 4$) and $p = 2$, the rescaled
characteristic vector $\mathbf{1}_1 / K$ has norm $1/2 \neq 1$, failing both normalization and
$1$-domination of the associated Garling sequence space $g(w, 2)$. -/
theorem erratum4_char_rescaling_counterexample :
    ∃ (W : ℝ → ℝ) (hW : IsGarlingWeight W),
      garlingWeightConst W = 4 ∧
        let v₀ := (garlingWeightConst W)⁻¹ • garlingCharVec W hW 2 (by norm_num) 0
        ‖v₀‖ = 1 / 2 ∧ ‖v₀‖ ≠ 1 ∧
          ‖v₀‖ < ‖garlingSeqBasis (garlingIntervalWeight W)
            (isGarlingSeqWeight_garlingIntervalWeight hW) 2 (by norm_num) 0‖ := by
  let W : ℝ → ℝ := fun t ↦ 2 * t ^ (-(1 / 2 : ℝ))
  have hW_meas : Measurable (fun t : PosRealLeb ↦ W t.val) :=
    measurable_const.mul (measurable_posRealLeb_val.pow_const _)
  have hW_pos : ∀ t : ℝ, 0 < t → 0 < W t := fun t ht ↦
    mul_pos two_pos (Real.rpow_pos_of_pos ht _)
  have hW_anti : AntitoneOn W (Set.Ioi 0) := fun t₁ ht₁ t₂ _ h ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht₁ h (by norm_num)) two_pos.le
  have hW_tend : Tendsto W atTop (𝓝 0) := by
    have h_eq : W = fun t : ℝ ↦ 2 * t ^ (-(2⁻¹ : ℝ)) := by ext t; norm_num [W]
    rw [h_eq]
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2⁻¹)).const_mul 2
  have hW_Ioi : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (W t) = ⊤ := by
    have h_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (W t) =
        ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [ENNReal.ofReal_mul two_pos.le]
    rw [h_eq, TauCeti.lintegral_ofReal_rpow_Ioi,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 two_pos).ne']
  have hW_Ioc : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (W t) = 4 := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    have h_eq : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (W t) =
        ENNReal.ofReal 2 * ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [ENNReal.ofReal_mul two_pos.le]
    rw [h_eq, TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)) zero_le_one,
      ← ENNReal.ofReal_mul two_pos.le]
    norm_num
  have hW : IsGarlingWeight W :=
    (isGarlingWeight_iff W).2 ⟨(isGarlingPreWeight_iff W).2
      ⟨hW_meas, hW_pos, hW_anti, hW_tend, hW_Ioi⟩, hW_Ioc ▸ (by norm_num)⟩
  have hK : garlingWeightConst W = 4 := by
    rw [garlingWeightConst_def, hW_Ioc]; norm_num
  refine ⟨W, hW, hK, ?_⟩
  dsimp only
  have hv₀ : ‖(garlingWeightConst W)⁻¹ • garlingCharVec W hW 2 (by norm_num) 0‖ = 1 / 2 := by
    rw [norm_smul, norm_garlingCharVec, hK, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hg₀ : ‖garlingSeqBasis (garlingIntervalWeight W)
      (isGarlingSeqWeight_garlingIntervalWeight hW) 2 (by norm_num) 0‖ = 1 := by
    rw [norm_garlingSeqBasis_apply, garlingIntervalWeight_zero hW, Real.one_rpow]
  refine ⟨hv₀, ?_, ?_⟩ <;> linarith

end Papers.arxiv_1903_04009
