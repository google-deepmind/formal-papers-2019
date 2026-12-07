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

public import PaperLib.Analysis.UnconditionalBasisRigidity.PittGeneral
public import Papers.arxiv_1903_04009.GarlingCharacteristicBasis
public import Papers.arxiv_1903_04009.GarlingSeqBlocks
public import Papers.arxiv_1903_04009.SequenceBlockProj

/-!
# Geometric Properties of Garling Function Spaces

Formalization of `Theorem 4.3` and `Corollary 4.5` from Section 4 of Ben Wallis,
*"Subrearrangement-invariant function spaces"* (`arXiv:1903.04009v2`), proved under standard Lean
axioms:

- **Block `ℓ_p` subspace (`Theorem 4.3`)**: `exists_garlingChar_blockBasicSeq_lp` constructs, for
  every `1 ≤ p < ∞`, `W ∈ 𝕎`, and `ε > 0`, a normalized constant-coefficient block basic sequence
  `(x_r)_{r=0}^∞` of the normalized characteristic basis `(K^{-1/p} 1_{(i, i+1]})_{i=0}^∞` that
  is `(1 + ε)`-equivalent to the canonical unit vector basis of `ℓ_p(ℕ, ℝ)` and spans a
  `2`-complemented closed subspace of `[1_i]_{i=0}^∞`.
- **Subspace copy of `ℓ_p` and nonreflexivity of `G_{W,1}(0, ∞)` (`Corollary 4.5`)**:
  `exists_subspace_quasiIsomorphic_lp_garlingSpace` exhibits a closed subspace of `G_{W,p}(0, ∞)`
  that is `(1 + ε)`-isomorphic to `ℓ_p(ℕ, ℝ)`, and `not_reflexiveSpace_garlingSpace_one` deduces
  that `G_{W,1}(0, ∞)` is not reflexive.
-/

public section

open Filter Set Function MeasureTheory
open scoped BigOperators ENNReal NNReal Topology lp

namespace Papers.arxiv_1903_04009

/-! ### Helper Lemmas on Disjoint Characteristic Blocks -/

private noncomputable def unitBlockIdxGeom (t : PosRealLeb) : ℕ := Nat.ceil t.val - 1

private lemma mem_unitBlockIdxGeom (t : PosRealLeb) :
    (unitBlockIdxGeom t : ℝ) < t.val ∧ t.val ≤ (unitBlockIdxGeom t : ℝ) + 1 := by
  have hpos : 0 < Nat.ceil t.val := Nat.ceil_pos.2 t.mem
  have hceil_cast : (Nat.ceil t.val : ℝ) = (unitBlockIdxGeom t : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  have hlt : (Nat.ceil t.val : ℝ) < t.val + 1 := Nat.ceil_lt_add_one t.mem.le
  exact ⟨by linarith, (Nat.le_ceil t.val).trans_eq hceil_cast⟩

private lemma unitBlockIdxGeom_eq_of_mem {t : PosRealLeb} {k : ℕ}
    (hk1 : (k : ℝ) < t.val) (hk2 : t.val ≤ (k : ℝ) + 1) :
    unitBlockIdxGeom t = k := by
  have h := mem_unitBlockIdxGeom t
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (unitBlockIdxGeom t : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have : (k : ℝ) + 1 ≤ unitBlockIdxGeom t := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

private lemma garling_val_finset_sum_ae {ι : Type*} {W : ℝ → ℝ} {hW : IsGarlingPreWeight W}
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

private lemma garlingCharUnit_block_val_ae (W : ℝ → ℝ) (hW : IsGarlingWeight W) {p : ℝ}
    (hp : 1 ≤ p) (I : Finset ℕ) (c : ℝ) :
    ((c • ∑ n ∈ I, garlingCharUnit W hW p hp n).val : PosRealLeb → ℝ) =ᵐ[posRealLebMeasure]
      fun t ↦ if unitBlockIdxGeom t ∈ I then c * garlingWeightConst W ^ (-(1 / p)) else 0 := by
  let K' : ℝ := garlingWeightConst W ^ (-(1 / p))
  have hae : ∀ n : ℕ, (garlingCharUnit W hW p hp n).val =ᵐ[posRealLebMeasure]
      fun t ↦ if unitBlockIdxGeom t = n then K' else 0 := fun n ↦ by
    rw [garlingCharUnit_def, FunctionSpace.val_smul]
    filter_upwards [AEEqFun.coeFn_smul K' (garlingCharVec W hW p hp n).val,
      garlingCharVec_val_ae W hW p hp n] with t hsm hc
    rw [hsm, Pi.smul_apply, smul_eq_mul, hc]
    by_cases hn : (n : ℝ) < t.val ∧ t.val ≤ (n : ℝ) + 1
    · simp only [hn.1, hn.2, and_self, ↓reduceIte, mul_one,
        unitBlockIdxGeom_eq_of_mem hn.1 hn.2]
    · have hne : unitBlockIdxGeom t ≠ n := fun h ↦ hn (h ▸ mem_unitBlockIdxGeom t)
      simp only [hn, ↓reduceIte, mul_zero, hne]
  filter_upwards [AEEqFun.coeFn_smul c (∑ n ∈ I, garlingCharUnit W hW p hp n).val,
    garling_val_finset_sum_ae I (garlingCharUnit W hW p hp),
    ae_all_iff.2 hae] with t hsm hsum hn
  rw [FunctionSpace.val_smul, hsm, Pi.smul_apply, smul_eq_mul, hsum]
  simp_rw [hn, eq_comm]
  rw [Finset.sum_ite_eq']
  by_cases hI : unitBlockIdxGeom t ∈ I <;> simp [hI, K']

private lemma qmp_moIso_val {E F : Set PosRealLeb} (hF : MeasurableSet F)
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

/-! ### `Theorem 4.3`: `(1 + ε)`-`ℓ_p` Block Basic Sequence in `[1_i]_{i=1}^∞` -/

/-- **Block `ℓ_p` subspace of `[1_i]_{i=1}^∞` (`Theorem 4.3`)**: for `1 ≤ p < ∞`, `W ∈ 𝕎`, and
every `ε > 0`, the characteristic basic sequence `(K^{-1/p} 1_{(i, i+1]})_{i=0}^∞` in
`G_{W,p}(0, ∞)` admits a normalized constant-coefficient block basic sequence `(x_r)_{r=0}^∞`
that is `(1 + ε)`-equivalent to the canonical unit vector basis of `ℓ_p(ℕ, ℝ)` and spans a
`2`-complemented closed subspace of `[1_i]_{i=0}^∞`. -/
theorem exists_garlingChar_blockBasicSeq_lp (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    let p_enn : ℝ≥0∞ := ENNReal.ofReal p
    let _ : Fact (1 ≤ p_enn) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (k : ℕ → ℕ) (x : ℕ → garlingCharSubspace W hW p hp),
      k 0 = 0 ∧ StrictMono k ∧ (∀ r : ℕ, ‖x r‖ = 1) ∧
      (∀ r : ℕ, x r =
        (‖∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingCharBasis W hW p hp n‖)⁻¹ •
          ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingCharBasis W hW p hp n) ∧
      (∀ (s : Finset ℕ) (a : ℕ → ℝ),
        (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖∑ r ∈ s, a r • x r‖ ∧
          ‖∑ r ∈ s, a r • x r‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p)) ∧
      NormedSpace.IsQuasiEquivalentSeq ℝ x
        (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p_enn) ENNReal.ofReal_ne_top) ∧
      (Submodule.span ℝ (Set.range x)).topologicalClosure.ClosedComplemented ∧
      ∃ P : garlingCharSubspace W hW p hp →L[ℝ] garlingCharSubspace W hW p hp,
        P.range = (Submodule.span ℝ (Set.range x)).topologicalClosure ∧
          P.comp P = P ∧ ‖P‖ ≤ 2 := by
  intro p_enn hp_fact
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_inv : 0 < 1 / p := one_div_pos.2 hp_pos
  let w := garlingIntervalWeight W
  let hw := isGarlingSeqWeight_garlingIntervalWeight hW
  obtain ⟨k, y, hk0, hk_strict, hy_norm, hy_eq, hy_bnds, _⟩ :=
    exists_garlingSeq_blockBasicSeq_lp w hw hp hε
  let y' : ℕ → GarlingSeqSpace w hw p hp := fun r ↦
    ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingSeqBasis w hw p hp n
  let x' : ℕ → garlingCharSubspace W hW p hp := fun r ↦
    ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingCharBasis W hW p hp n
  let x : ℕ → garlingCharSubspace W hW p hp := fun r ↦ (‖x' r‖)⁻¹ • x' r
  have hx'_coe : ∀ r : ℕ, (x' r : GarlingSpace W hW.isGarlingPreWeight p hp) =
      ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingCharUnit W hW p hp n := fun r ↦ by
    dsimp only [x']
    simp only [Submodule.coe_sum, garlingCharBasis_coe_apply]
  have hx'_eq_y' : ∀ r : ℕ, ‖x' r‖ = ‖y' r‖ := fun r ↦ by
    change ‖(x' r : GarlingSpace W hW.isGarlingPreWeight p hp)‖ = ‖y' r‖
    rw [hx'_coe, norm_sum_const_garlingCharUnit]
  have hy'_pos : ∀ r : ℕ, 0 < ‖y' r‖ := fun r ↦ by
    have h1 := hy_norm r
    rw [hy_eq r, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)] at h1
    have hne : ‖y' r‖ ≠ 0 := fun h0 ↦ by
      rw [h0, inv_zero, zero_mul] at h1
      exact zero_ne_one h1
    exact lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hx'_pos : ∀ r : ℕ, 0 < ‖x' r‖ := fun r ↦ hx'_eq_y' r ▸ hy'_pos r
  have hx_norm : ∀ r : ℕ, ‖x r‖ = 1 := fun r ↦ by
    dsimp only [x]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hx'_pos r).ne']
  have h_disj : ∀ {r₁ r₂ n : ℕ}, r₁ ≠ r₂ →
      n ∈ Finset.Ico (k r₁) (k (r₁ + 1)) → n ∉ Finset.Ico (k r₂) (k (r₂ + 1)) := by
    intro r₁ r₂ n hne h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : k (r₁ + 1) ≤ k r₂ := hk_strict.monotone hlt; omega
    · have : k (r₂ + 1) ≤ k r₁ := hk_strict.monotone hlt; omega
  have h_bnds : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖∑ r ∈ s, a r • x r‖ ∧
        ‖∑ r ∈ s, a r • x r‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := fun s a ↦ by
    classical
    let c : ℕ → ℝ := fun r ↦ a r * (‖x' r‖)⁻¹
    let z : GarlingSpace W hW.isGarlingPreWeight p hp :=
      ((∑ r ∈ s, a r • x r : garlingCharSubspace W hW p hp) :
        GarlingSpace W hW.isGarlingPreWeight p hp)
    let zr : ℕ → GarlingSpace W hW.isGarlingPreWeight p hp := fun r ↦
      (x r : GarlingSpace W hW.isGarlingPreWeight p hp)
    have hz_eq : z = ∑ r ∈ s, a r • zr r := by
      dsimp only [z, zr]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    have hzr_eq : ∀ r : ℕ, zr r =
        (‖x' r‖)⁻¹ • ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingCharUnit W hW p hp n := fun r ↦ by
      dsimp only [zr, x]
      rw [Submodule.coe_smul, hx'_coe]
    have h_low : (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖∑ r ∈ s, a r • x r‖ := by
      let A : Finset ℕ := s.biUnion fun r ↦ Finset.Ico (k r) (k (r + 1))
      let b : ℕ → ℝ := fun n ↦
        ∑ r ∈ s, if n ∈ Finset.Ico (k r) (k (r + 1)) then c r else 0
      have hz_A : z = ∑ n ∈ A, b n • garlingCharUnit W hW p hp n := by
        rw [hz_eq]
        simp_rw [hzr_eq, smul_smul, show ∀ r, a r * (‖x' r‖)⁻¹ = c r from fun _ ↦ rfl,
          Finset.smul_sum, b, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hsub : Finset.Ico (k r) (k (r + 1)) ⊆ A :=
          Finset.subset_biUnion_of_mem (fun r ↦ Finset.Ico (k r) (k (r + 1))) hr
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
        · intro n _ hn_not; simp [hn_not]
      have hy_A : ∑ r ∈ s, a r • y r = ∑ n ∈ A, b n • garlingSeqBasis w hw p hp n := by
        have hy_step : ∀ r : ℕ, a r • y r =
            c r • ∑ n ∈ Finset.Ico (k r) (k (r + 1)), garlingSeqBasis w hw p hp n := fun r ↦ by
          rw [hy_eq r, smul_smul, ← hx'_eq_y' r]
        simp_rw [hy_step, Finset.smul_sum, b, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hsub : Finset.Ico (k r) (k (r + 1)) ⊆ A :=
          Finset.subset_biUnion_of_mem (fun r ↦ Finset.Ico (k r) (k (r + 1))) hr
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
        · intro n _ hn_not; simp [hn_not]
      change (1 + ε)⁻¹ * (∑ r ∈ s, |a r| ^ p) ^ (1 / p) ≤ ‖z‖
      rw [hz_A]
      have h_dom := norm_garlingSeqBasis_le_norm_sum_garlingCharUnit W hW p hp A b
      rw [← hy_A] at h_dom
      exact (hy_bnds s a).1.trans h_dom
    have h_upp : ‖∑ r ∈ s, a r • x r‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := by
      change ‖z‖ ≤ (∑ r ∈ s, |a r| ^ p) ^ (1 / p)
      rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _),
        FunctionSpace.ennreal_ofReal_norm z,
        (garlingFunctionNorm W hW.isGarlingPreWeight p hp).evalAEEqFun_eq_of_ae_eq
          z.val.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
          (by filter_upwards [z.val.aestronglyMeasurable.ae_eq_mk] with t ht; rw [ht]),
        garlingFunctionNorm_apply]
      refine iSup_le fun E ↦ iSup_le fun F ↦ iSup_le fun m ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hp_inv.le]
      refine ENNReal.rpow_le_rpow ?_ hp_inv.le
      let μE : Measure E.1 := posRealLebMeasure.comap Subtype.val
      have hqmp := qmp_moIso_val F.2 m
      let zr_mk : ℕ → PosRealLeb → ℝ := fun r ↦ (zr r).val.aestronglyMeasurable.mk (zr r).val
      have h_term_meas : ∀ r : ℕ, Measurable (fun t : E.1 ↦
          ENNReal.ofReal (|a r| ^ p) * (‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val))) :=
        fun r ↦
          measurable_const.mul
            ((((zr r).val.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
              (measurable_subtype_coe.comp m.toMeasureIso.measurable)).eNorm.pow_const p).mul
              (ENNReal.measurable_ofReal.comp
                (hW.isGarlingPreWeight.measurable.comp measurable_subtype_coe)))
      have h_int_sum :
          ∫⁻ t : E.1, ∑ r ∈ s, ENNReal.ofReal (|a r| ^ p) *
            (‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) ∂μE =
          ∑ r ∈ s, ∫⁻ t : E.1, ENNReal.ofReal (|a r| ^ p) *
            (‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) ∂μE := by
        clear z hz_eq h_low
        induction s using Finset.induction_on with
        | empty => simp
        | @insert r s' hr ih =>
          simp only [Finset.sum_insert hr]
          rw [lintegral_add_left (h_term_meas r), ih]
      have hae_z := hqmp.ae (garling_val_finset_sum_ae s (fun r ↦ a r • zr r))
      have hae_zmk := hqmp.ae z.val.aestronglyMeasurable.ae_eq_mk
      have hae_zrmk := ae_all_iff.2 fun r : ℕ ↦ hqmp.ae (zr r).val.aestronglyMeasurable.ae_eq_mk
      have hae_smul := ae_all_iff.2 fun r : ℕ ↦ hqmp.ae (AEEqFun.coeFn_smul (a r) (zr r).val)
      have hae_zr := ae_all_iff.2 fun r : ℕ ↦ by
        have h1 := garlingCharUnit_block_val_ae W hW hp (Finset.Ico (k r) (k (r + 1))) (‖x' r‖)⁻¹
        rw [← hzr_eq r] at h1
        exact hqmp.ae h1
      have h_pt :
          (fun t : E.1 ↦
            ‖(z.val.aestronglyMeasurable.mk z.val) (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) =ᵐ[
            μE]
          fun t : E.1 ↦ ∑ r ∈ s, ENNReal.ofReal (|a r| ^ p) *
            (‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) := by
        filter_upwards [hae_zmk, hae_z, hae_zrmk, hae_smul, hae_zr] with t hzmk hzt hzrmk hsmt hzrt
        dsimp only [zr_mk]
        rw [← hzmk, hz_eq, hzt]
        simp_rw [← hzrmk, FunctionSpace.val_smul, hsmt, Pi.smul_apply, smul_eq_mul]
        let idx := unitBlockIdxGeom (m t).1
        have h_enorm_term : ∀ r : ℕ, ‖a r * (zr r).val (m t).1‖ₑ ^ p =
            ENNReal.ofReal (|a r| ^ p) * ‖(zr r).val (m t).1‖ₑ ^ p := fun r ↦ by
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
        by_cases hhit : ∃ r ∈ s, idx ∈ Finset.Ico (k r) (k (r + 1))
        · rcases hhit with ⟨r₀, hr₀, hidx₀⟩
          have h_sum_real : (∑ r ∈ s, a r * (zr r).val (m t).1) = a r₀ * (zr r₀).val (m t).1 := by
            rw [Finset.sum_eq_single r₀]
            · intro r _ hne
              have hnot : idx ∉ Finset.Ico (k r) (k (r + 1)) := h_disj hne.symm hidx₀
              rw [hzrt r]; simp [idx, hnot]
            · intro hnot; exact absurd hr₀ hnot
          have h_sum_enn : (∑ r ∈ s, ENNReal.ofReal (|a r| ^ p) *
              (‖(zr r).val (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val))) =
              ENNReal.ofReal (|a r₀| ^ p) *
                (‖(zr r₀).val (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val)) := by
            rw [Finset.sum_eq_single r₀]
            · intro r _ hne
              have hnot : idx ∉ Finset.Ico (k r) (k (r + 1)) := h_disj hne.symm hidx₀
              rw [hzrt r]; simp [idx, hnot, ENNReal.zero_rpow_of_pos hp_pos]
            · intro hnot; exact absurd hr₀ hnot
          rw [h_sum_real, h_sum_enn, h_enorm_term r₀, mul_assoc]
        · push Not at hhit
          have h_sum_real : (∑ r ∈ s, a r * (zr r).val (m t).1) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by rw [hzrt r]; simp [idx, hhit r hr]
          have h_sum_enn : (∑ r ∈ s, ENNReal.ofReal (|a r| ^ p) *
              (‖(zr r).val (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val))) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              rw [hzrt r]; simp [idx, hhit r hr, ENNReal.zero_rpow_of_pos hp_pos]
          rw [h_sum_real, h_sum_enn, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos, zero_mul]
      rw [lintegral_congr_ae h_pt, h_int_sum,
        ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h_zr_int :
          ∫⁻ t : E.1, ‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val) ∂μE ≤ 1 := by
        have h_le_norm :
            (∫⁻ t : E.1, ‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val) ∂μE) ^ (1 / p) ≤
              ENNReal.ofReal ‖zr r‖ := by
          rw [FunctionSpace.ennreal_ofReal_norm (zr r),
            (garlingFunctionNorm W hW.isGarlingPreWeight p hp).evalAEEqFun_eq_of_ae_eq
              (zr r).val.aestronglyMeasurable.stronglyMeasurable_mk.eNorm
              (by filter_upwards [(zr r).val.aestronglyMeasurable.ae_eq_mk] with t ht; rw [ht]),
            garlingFunctionNorm_apply]
          exact le_iSup_of_le E (le_iSup_of_le F (le_iSup_of_le m le_rfl))
        have h_zr_norm : ‖zr r‖ = 1 := hx_norm r
        rw [h_zr_norm, ENNReal.ofReal_one] at h_le_norm
        have h_pow := ENNReal.rpow_le_rpow h_le_norm hp_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
          ENNReal.one_rpow] at h_pow
      calc ENNReal.ofReal (|a r| ^ p) *
            ∫⁻ t : E.1, ‖zr_mk r (m t).1‖ₑ ^ p * ENNReal.ofReal (W t.1.val) ∂μE
        _ ≤ ENNReal.ofReal (|a r| ^ p) * 1 :=
            mul_le_mul_of_nonneg_left h_zr_int zero_le
        _ = ENNReal.ofReal (|a r| ^ p) := mul_one _
    exact ⟨h_low, h_upp⟩
  let b_lp := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p_enn) ENNReal.ofReal_ne_top
  have hp_toReal : p_enn.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have h_lp_norm : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ r ∈ s, a r • b_lp r‖ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := fun s a ↦ by
    have h_eq : ∑ r ∈ s, a r • b_lp r = ∑ r ∈ s, lp.single p_enn r (a r) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    have h_pow : ‖∑ r ∈ s, a r • b_lp r‖ ^ p = ∑ r ∈ s, |a r| ^ p := by
      rw [h_eq, ← hp_toReal, lp.norm_sum_single (hp_toReal.symm ▸ hp_pos)]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs]
    calc ‖∑ r ∈ s, a r • b_lp r‖
      _ = (‖∑ r ∈ s, a r • b_lp r‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := by rw [h_pow]
  have h_equiv : NormedSpace.IsQuasiEquivalentSeq ℝ x b_lp := by
    rw [NormedSpace.isQuasiEquivalentSeq_iff, NormedSpace.isQuasiDominatedBy_iff,
      NormedSpace.isQuasiDominatedBy_iff]
    refine ⟨⟨1, one_pos, fun s a ↦ ?_⟩, ⟨1 + ε, by linarith, fun s a ↦ ?_⟩⟩
    · rw [one_mul, h_lp_norm]; exact (h_bnds s a).2
    · rw [h_lp_norm]
      have h1 := mul_le_mul_of_nonneg_left (h_bnds s a).1 (show (0 : ℝ) ≤ 1 + ε by positivity)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (1 + ε : ℝ) ≠ 0), one_mul] at h1
  let b_char := garlingCharBasis W hW p hp
  have hb_uncond := isOneUnconditional_garlingCharBasis W hW p hp
  have hb_sub := isOneSubsymmetric_garlingCharBasis W hW p hp
  let c_blk : ℕ → ℝ := fun r ↦ (‖x' r‖)⁻¹
  have hc_blk : ∀ r : ℕ, c_blk r ≠ 0 := fun r ↦ inv_ne_zero (hx'_pos r).ne'
  have hx_span_eq : (Submodule.span ℝ (Set.range x)).topologicalClosure =
      (Submodule.span ℝ (Set.range fun r ↦
        c_blk r • ∑ j ∈ Finset.Ico (k r) (k (r + 1)), b_char j)).topologicalClosure := rfl
  have : CompleteSpace (garlingCharSubspace W hW p hp) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let P := blockAvgProj b_char hb_uncond hb_sub hk0 hk_strict
  have hP_range : P.range = (Submodule.span ℝ (Set.range x)).topologicalClosure := by
    rw [hx_span_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact blockAvgProj_mem_closure b_char hb_uncond hb_sub hk0 hk_strict c_blk hc_blk z
    · intro z hz
      exact ⟨z, blockAvgProj_eq_self_of_mem b_char hb_uncond hb_sub hk0 hk_strict c_blk hz⟩
  refine ⟨k, x, hk0, hk_strict, hx_norm, fun _ ↦ rfl, h_bnds, h_equiv, ?_,
    ⟨P, hP_range,
      ContinuousLinearMap.ext (blockAvgProj_idempotent b_char hb_uncond hb_sub hk0 hk_strict),
      norm_blockAvgProj_le_two b_char hb_uncond hb_sub hk0 hk_strict⟩⟩
  rw [hx_span_eq]
  exact closedComplemented_constCoeffBlockSpan b_char hb_uncond hb_sub hk0 hk_strict c_blk hc_blk

/-! ### `Corollary 4.5`: `(1 + ε)`-Copy of `ℓ_p` and Nonreflexivity of `G_{W,1}(0, ∞)` -/

/-- **`(1 + ε)`-isomorphic copy of `ℓ_p` in `G_{W,p}(0, ∞)` (`Corollary 4.5`, part 1)**: for
`1 ≤ p < ∞`, `W ∈ 𝕎`, and every `ε > 0`, `G_{W,p}(0, ∞)` contains a closed subspace `M` that is
`(1 + ε)`-isomorphic to `ℓ_p(ℕ, ℝ)` via a continuous linear equivalence `T : ℓ_p(ℕ, ℝ) ≃L[ℝ] M`
satisfying `(1 + ε)⁻¹ ‖u‖ ≤ ‖T u‖ ≤ ‖u‖`. -/
theorem exists_subspace_quasiIsomorphic_lp_garlingSpace (W : ℝ → ℝ) (hW : IsGarlingWeight W)
    {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    let p_enn : ℝ≥0∞ := ENNReal.ofReal p
    let _ : Fact (1 ≤ p_enn) := ⟨ENNReal.one_le_ofReal.2 hp⟩
    ∃ (M : Submodule ℝ (GarlingSpace W hW.isGarlingPreWeight p hp))
      (T : lp (fun _ : ℕ ↦ ℝ) p_enn ≃L[ℝ] M),
      IsClosed (M : Set (GarlingSpace W hW.isGarlingPreWeight p hp)) ∧
      (∀ u : lp (fun _ : ℕ ↦ ℝ) p_enn, (1 + ε)⁻¹ * ‖u‖ ≤ ‖T u‖ ∧ ‖T u‖ ≤ ‖u‖) := by
  intro p_enn hp_fact
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨_, x, _, _, _, _, h_bnds, _, _, _⟩ :=
    exists_garlingChar_blockBasicSeq_lp W hW hp hε
  let z : ℕ → GarlingSpace W hW.isGarlingPreWeight p hp := fun r ↦ (x r : _)
  let b_lp := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p_enn) ENNReal.ofReal_ne_top
  have hp_toReal : p_enn.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have h_lp_norm : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      ‖∑ r ∈ s, a r • b_lp r‖ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := fun s a ↦ by
    have h_eq : ∑ r ∈ s, a r • b_lp r = ∑ r ∈ s, lp.single p_enn r (a r) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [lp.unconditionalBasis_apply, ← lp.single_smul, smul_eq_mul, mul_one]
    have h_pow : ‖∑ r ∈ s, a r • b_lp r‖ ^ p = ∑ r ∈ s, |a r| ^ p := by
      rw [h_eq, ← hp_toReal, lp.norm_sum_single (hp_toReal.symm ▸ hp_pos)]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [Real.norm_eq_abs]
    calc ‖∑ r ∈ s, a r • b_lp r‖
      _ = (‖∑ r ∈ s, a r • b_lp r‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = (∑ r ∈ s, |a r| ^ p) ^ (1 / p) := by rw [h_pow]
  have h_fin_bnds : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      (1 + ε)⁻¹ * ‖∑ r ∈ s, a r • b_lp r‖ ≤ ‖∑ r ∈ s, a r • z r‖ ∧
        ‖∑ r ∈ s, a r • z r‖ ≤ ‖∑ r ∈ s, a r • b_lp r‖ := fun s a ↦ by
    have h_z_norm : ‖∑ r ∈ s, a r • z r‖ = ‖∑ r ∈ s, a r • x r‖ := by
      have hcoe : ((∑ r ∈ s, a r • x r : garlingCharSubspace W hW p hp) :
          GarlingSpace W hW.isGarlingPreWeight p hp) = ∑ r ∈ s, a r • z r := by
        simp only [Submodule.coe_sum, Submodule.coe_smul, z]
      rw [← hcoe]
      rfl
    rw [h_z_norm, h_lp_norm]
    exact h_bnds s a
  let partP : lp (fun _ : ℕ ↦ ℝ) p_enn → ℕ → lp (fun _ : ℕ ↦ ℝ) p_enn :=
    fun u N ↦ ∑ r ∈ Finset.range N, b_lp.coord r u • b_lp r
  let partS : lp (fun _ : ℕ ↦ ℝ) p_enn → ℕ → GarlingSpace W hW.isGarlingPreWeight p hp :=
    fun u N ↦ ∑ r ∈ Finset.range N, b_lp.coord r u • z r
  have hP_tendsto : ∀ u : lp (fun _ : ℕ ↦ ℝ) p_enn, Tendsto (partP u) atTop (𝓝 u) := fun u ↦ by
    simpa [partP] using (b_lp.expansion u).tendsto_sum_nat
  have hS_cauchy : ∀ u : lp (fun _ : ℕ ↦ ℝ) p_enn, CauchySeq (partS u) := fun u ↦ by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 (hP_tendsto u).cauchySeq δ hδ
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have h_diff : partS u n - partS u m =
        ∑ r ∈ Finset.Ico m n, b_lp.coord r u • z r := by
      dsimp only [partS]
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    have h_diffP : partP u n - partP u m =
        ∑ r ∈ Finset.Ico m n, b_lp.coord r u • b_lp r := by
      dsimp only [partP]
      rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
    rw [dist_eq_norm, norm_sub_rev, h_diff]
    calc ‖∑ r ∈ Finset.Ico m n, b_lp.coord r u • z r‖
      _ ≤ ‖∑ r ∈ Finset.Ico m n, b_lp.coord r u • b_lp r‖ :=
          (h_fin_bnds (Finset.Ico m n) (fun r ↦ b_lp.coord r u)).2
      _ = dist (partP u n) (partP u m) := by rw [dist_eq_norm, h_diffP]
      _ < δ := hN₀ n hn m hm
  let T₀_fun : lp (fun _ : ℕ ↦ ℝ) p_enn → GarlingSpace W hW.isGarlingPreWeight p hp :=
    fun u ↦ limUnder atTop (partS u)
  have hS_tendsto : ∀ u : lp (fun _ : ℕ ↦ ℝ) p_enn, Tendsto (partS u) atTop (𝓝 (T₀_fun u)) :=
    fun u ↦ (hS_cauchy u).tendsto_limUnder
  have hT₀_add : ∀ u v : lp (fun _ : ℕ ↦ ℝ) p_enn, T₀_fun (u + v) = T₀_fun u + T₀_fun v :=
    fun u v ↦ by
      have h_eq : partS (u + v) = fun N ↦ partS u N + partS v N := by
        ext N; dsimp only [partS]; simp [map_add, add_smul, Finset.sum_add_distrib]
      have h1 := hS_tendsto (u + v)
      rw [h_eq] at h1
      exact tendsto_nhds_unique h1 ((hS_tendsto u).add (hS_tendsto v))
  have hT₀_smul : ∀ (c : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) p_enn), T₀_fun (c • u) = c • T₀_fun u :=
    fun c u ↦ by
      have h_eq : partS (c • u) = fun N ↦ c • partS u N := by
        ext N; dsimp only [partS]; simp [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
      have h1 := hS_tendsto (c • u)
      rw [h_eq] at h1
      exact tendsto_nhds_unique h1 ((hS_tendsto u).const_smul c)
  have hT₀_bnds : ∀ u : lp (fun _ : ℕ ↦ ℝ) p_enn,
      (1 + ε)⁻¹ * ‖u‖ ≤ ‖T₀_fun u‖ ∧ ‖T₀_fun u‖ ≤ ‖u‖ := fun u ↦ by
    have hP_norm := (hP_tendsto u).norm
    have hS_norm := (hS_tendsto u).norm
    refine ⟨?_, ?_⟩
    · exact le_of_tendsto_of_tendsto (hP_norm.const_mul (1 + ε)⁻¹) hS_norm
        (Eventually.of_forall fun N ↦ (h_fin_bnds (Finset.range N) (fun r ↦ b_lp.coord r u)).1)
    · exact le_of_tendsto_of_tendsto hS_norm hP_norm
        (Eventually.of_forall fun N ↦ (h_fin_bnds (Finset.range N) (fun r ↦ b_lp.coord r u)).2)
  let T₀ : lp (fun _ : ℕ ↦ ℝ) p_enn →L[ℝ] GarlingSpace W hW.isGarlingPreWeight p hp :=
    LinearMap.mkContinuous
      { toFun := T₀_fun
        map_add' := hT₀_add
        map_smul' := hT₀_smul }
      1 (fun u ↦ by simpa using (hT₀_bnds u).2)
  have h1ε_pos : 0 < 1 + ε := by linarith
  let C1ε : ℝ≥0 := ⟨1 + ε, h1ε_pos.le⟩
  have hT₀_anti : AntilipschitzWith C1ε T₀ :=
    ContinuousLinearMap.antilipschitz_of_bound T₀ fun u ↦ by
      change ‖u‖ ≤ (1 + ε) * ‖T₀ u‖
      exact (inv_mul_le_iff₀ h1ε_pos).1 (hT₀_bnds u).1
  have hM_closed : IsClosed (T₀.range : Set (GarlingSpace W hW.isGarlingPreWeight p hp)) :=
    hT₀_anti.isClosed_range T₀.uniformContinuous
  let T : lp (fun _ : ℕ ↦ ℝ) p_enn ≃L[ℝ] T₀.range :=
    T₀.equivRange hT₀_anti.injective hM_closed
  refine ⟨T₀.range, T, hM_closed, fun u ↦ ?_⟩
  have hTu : ‖T u‖ = ‖T₀ u‖ := rfl
  rw [hTu]
  exact hT₀_bnds u

/-- **Nonreflexivity of `G_{W,1}(0, ∞)` (`Corollary 4.5`, part 2)**: for every Garling weight
`W ∈ 𝕎`, the canonical evaluation map into the bidual of `G_{W,1}(0, ∞)` is not surjective. -/
theorem not_reflexiveSpace_garlingSpace_one (W : ℝ → ℝ) (hW : IsGarlingWeight W) :
    ¬ Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (GarlingSpace W hW.isGarlingPreWeight 1 le_rfl)) := by
  intro hrefl
  have : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 le_rfl⟩
  have hp_enn : ENNReal.ofReal (1 : ℝ) = 1 := ENNReal.ofReal_one
  obtain ⟨M, T, _, hT⟩ :=
    exists_subspace_quasiIsomorphic_lp_garlingSpace W hW le_rfl zero_lt_one
  have h_norm_eq : ∀ u : ℓ^1(ℕ, ℝ),
      ‖(⟨u.1, by simp [hp_enn]⟩ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1))‖ = ‖u‖ :=
    fun u ↦ by
      rw [lp.norm_eq_tsum_rpow (by simp [hp_enn]), lp.norm_eq_tsum_rpow (by norm_num)]
      simp [hp_enn]
  let ι1 : ℓ^1(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1) :=
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨u.1, by simp [hp_enn]⟩
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
      1 (fun u ↦ by
        change ‖(⟨u.1, by simp [hp_enn]⟩ : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1))‖ ≤ 1 * ‖u‖
        rw [h_norm_eq u, one_mul])
  let S : (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)) →L[ℝ] GarlingSpace W hW.isGarlingPreWeight 1 le_rfl :=
    (M.subtypeL.comp (T : lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal 1) →L[ℝ] M)).comp
      (ι1.comp (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)).subtypeL)
  have hS_bound : ∀ x : (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)), (1 / 2 : ℝ) * ‖x‖ ≤ ‖S x‖ := fun x ↦ by
    have h1 := (hT (ι1 x.1)).1
    have hnx : ‖ι1 x.1‖ = ‖x‖ := h_norm_eq x.1
    rw [hnx] at h1
    norm_num at h1
    exact h1
  have hfin : Module.Finite ℝ (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)) :=
    lp.moduleFinite_of_closed_one_of_embed_reflexive hrefl isClosed_univ S (by norm_num) hS_bound
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ (⟨lp.single (1 : ℝ≥0∞) n (1 : ℝ),
      Submodule.mem_top⟩ : (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)))) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 := congrArg (fun z : (⊤ : Submodule ℝ ℓ^1(ℕ, ℝ)) ↦ (z.1 : ℕ → ℝ) i) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ZeroMemClass.coe_zero] at h0
    simpa [hi] using h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

end Papers.arxiv_1903_04009
