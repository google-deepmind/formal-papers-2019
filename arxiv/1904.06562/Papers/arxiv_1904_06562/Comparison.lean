module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.SDPISingularValue

import Papers.arxiv_1904_06562.KappaBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Comparison of Quantum Chi-Square SDPI Constants (`arXiv:1904.06562`)

Comparison of quantum $\chi^2_{\kappa}$ SDPI constants, involution of the Petz recovery map, and
monotonicity for quantum-classical (QC) channels from Yu Cao and Jianfeng Lu, *Tensorization of the
strong data processing inequality for quantum chi-square divergences* (`arXiv:1904.06562v2`, §2.4
lines 846–950):

## Main declarations

- `petzRecovery_petzRecovery`, `upsilonOp_half_eq_petzRecovery_comp`: involution and
  similarity-operator properties of the Petz recovery map `petzRecovery` (building on
  `petzRecovery_self` and `petzRecovery_isQuantumChannel` from `SDPISingularValue`).
- `sdpiConst_half_le_sqrt_mul_petz`, `sdpiConst_half_le_sqrt`,
  `sdpiConst_half_eq_petzRecovery`, `contractionCoef_half_le_sqrt`: uniform comparison bounds
  between $\eta_{\chi^2_{\kappa_{1/2}}}$ and $\sqrt{\eta_{\chi^2_{\kappa}}}$ for all
  $\kappa \in \mathcal{K}$.
- `qcChannel_isQuantumChannel`, `IsQCChannel.isQuantumChannel`, `qcChannel_posDef_iff`,
  `hsInner_qcChannel_omegaOp`: quantum-channel, strict-positivity, and $\kappa$-independence
  properties of QC channels `qcChannel F ψ`.
- `hsInner_omegaOp_ge_half`, `sdpiRatio_qc_le_half`, `sdpiConst_qc_le_half`,
  `sdpiConst_le_half_of_isQCChannel`, `isQCChannel_tensorMap`: monotonicity of QC-channel SDPI
  ratios and constants for $\kappa \ge \kappa_{1/2}$ and closure of QC channels under `tensorMap`.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`, lines 854–950):
- , :
  `petzRecovery_petzRecovery`, `upsilonOp_half_eq_petzRecovery_comp` (with `petzRecovery_self` and
  `petzRecovery_isQuantumChannel` imported from `SDPISingularValue`).
- : `sdpiConst_half_le_sqrt_mul_petz`,
  `sdpiConst_half_le_sqrt`.
- Corollary : `sdpiConst_half_eq_petzRecovery`,
  `contractionCoef_half_le_sqrt`.
- : `qcChannel_isQuantumChannel`, `IsQCChannel.isQuantumChannel`,
  `qcChannel_posDef_iff`, `isQCChannel_tensorMap`.
- : `hsInner_qcChannel_omegaOp`.
- : `hsInner_omegaOp_ge_half`, `sdpiRatio_qc_le_half`,
  `sdpiConst_qc_le_half`, `sdpiConst_le_half_of_isQCChannel`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_1904_06562

/-! ### 1. Petz Recovery Map and `kappaHalf` Comparison (`lem::chialphahalf_less_chihalfsquare`) -/

section PetzComparison

private lemma isUnit_det_cfc_sqrt {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℂ} (hM : M.PosDef) : IsUnit (CFC.sqrt M).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_of_mul_isUnit_left
      (by rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]; exact hM.isUnit))

private lemma cfc_sqrt_mul_inv_mul_self {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℂ} (hM : M.PosDef) (X : Matrix p p ℂ) :
    CFC.sqrt M * ((CFC.sqrt M)⁻¹ * X * (CFC.sqrt M)⁻¹) * CFC.sqrt M = X := by
  have hdet := isUnit_det_cfc_sqrt hM
  calc
    CFC.sqrt M * ((CFC.sqrt M)⁻¹ * X * (CFC.sqrt M)⁻¹) * CFC.sqrt M
        = (CFC.sqrt M * (CFC.sqrt M)⁻¹) * X * ((CFC.sqrt M)⁻¹ * CFC.sqrt M) := by
          simp only [Matrix.mul_assoc]
    _ = X := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
            Matrix.mul_one]

private lemma adjointMap_comp {p q r : Type*} [Finite p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype r]
    (Ψ : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ) (Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :
    Matrix.adjointMap (Ψ.comp Φ) = (Matrix.adjointMap Φ).comp (Matrix.adjointMap Ψ) := by
  have := Fintype.ofFinite p
  ext1 P
  ext i j
  simp only [Matrix.adjointMap_apply, LinearMap.comp_apply, Matrix.trace_mul_adjointMap_eq]

private lemma trace_mul_single {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix p p ℂ) (j i : p) :
    (M * Matrix.single j i (1 : ℂ)).trace = M i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ ↦ by simp [hki.symm]
  · simp

private lemma adjointMap_lrMul {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (A : Matrix q p ℂ) (B : Matrix p q ℂ) :
    Matrix.adjointMap (lrMul A B) = lrMul B A := by
  ext1 P
  ext i j
  simp only [Matrix.adjointMap_apply, lrMul_apply]
  rw [← Matrix.mul_assoc P, Matrix.trace_mul_cycle, ← Matrix.mul_assoc (B * P), trace_mul_single]

private lemma adjointMap_adjointMap {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :
    Matrix.adjointMap (Matrix.adjointMap Φ) = Φ := by
  ext1 X
  ext i j
  rw [Matrix.adjointMap_apply, Matrix.trace_mul_comm, Matrix.trace_mul_adjointMap_eq,
    Matrix.trace_mul_comm, trace_mul_single]

/-- The Petz recovery map is involutive on channels:
`petzRecovery (petzRecovery E σ) (E σ) = E`. -/
theorem petzRecovery_petzRecovery {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix m m ℂ} (hσ : σ.PosDef)
    (hEσ : (E σ).PosDef) :
    petzRecovery (petzRecovery E σ) (E σ) = E := by
  have hadj : Matrix.adjointMap (petzRecovery E σ) =
      lrMul (CFC.sqrt (E σ))⁻¹ (CFC.sqrt (E σ))⁻¹ ∘ₗ E ∘ₗ gammaOp σ := by
    rw [petzRecovery_def, adjointMap_comp, adjointMap_comp, gammaOp_def, adjointMap_lrMul,
      adjointMap_lrMul, adjointMap_adjointMap, LinearMap.comp_assoc]
  ext1 X
  simp only [petzRecovery_apply, petzRecovery_self hE.isTracePreservingMap hσ.posSemidef hEσ, hadj,
    LinearMap.comp_apply, lrMul_apply, gammaOp_apply]
  rw [cfc_sqrt_mul_inv_mul_self hσ, cfc_sqrt_mul_inv_mul_self hEσ]

/-- Eq. `eqn::Upsilon_op_recovery_map`: `upsilonOp kappaHalf E σ = petzRecovery E σ ∘ₗ E`. -/
theorem upsilonOp_half_eq_petzRecovery_comp {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    upsilonOp kappaHalf E σ = petzRecovery E σ ∘ₗ E := by
  let u : (Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ)ˣ :=
    ⟨omegaOp kappaHalf σ, gammaOp σ, omegaOp_half_comp_gammaOp hσ, gammaOp_comp_omegaOp_half hσ⟩
  have hinv : Ring.inverse (omegaOp kappaHalf σ) = gammaOp σ := by
    simpa [u] using Ring.inverse_unit u
  rw [upsilonOp_def, petzRecovery_def, hinv, omegaOp_half_eq_lrMul_inv_sqrt hEσ,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

private lemma re_hsInner_omegaOp_ofReal_smul {p : Type*} [Fintype p] [DecidableEq p]
    (κ : ℝ → ℝ) (τ X : Matrix p p ℂ) (c : ℝ) :
    RCLike.re (hsInner ((c : ℂ) • X) (omegaOp κ τ ((c : ℂ) • X))) =
      c ^ 2 * RCLike.re (hsInner X (omegaOp κ τ X)) := by
  rw [map_smul, hsInner_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, ← mul_assoc, ← sq, ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← hsInner_apply]
  rfl

/-- Lemma `lem::chialphahalf_less_chihalfsquare` (first inequality):
$\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}, \sigma) \le
\sqrt{\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)\,
\eta_{\chi^2_{\kappa}}(\mathcal{R}_{\mathcal{E}, \sigma}, \mathcal{E}(\sigma))}$. -/
theorem sdpiConst_half_le_sqrt_mul_petz {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst kappaHalf E σ ≤
      Real.sqrt (sdpiConst κ E σ * sdpiConst κ (petzRecovery E σ) (E σ)) := by
  rcases subsingleton_or_nontrivial m with hsub | hnontriv
  · have hempty : {r : ℝ | ∃ A : Matrix m m ℂ,
        A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧ r = sdpiRatio kappaHalf E σ A} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro r ⟨A, -, hAtr, hAne, -⟩
      apply hAne
      ext i j
      rw [Subsingleton.elim j i]
      have htr := hAtr
      simp only [Matrix.trace, Matrix.diag_apply] at htr
      rwa [Finset.sum_eq_single i (fun k _ hki ↦ (hki (Subsingleton.elim k i)).elim)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at htr
    rw [sdpiConst_eq_sSup_sdpiRatio isOperatorKappa_kappaHalf E hσ_dm hσ hEσ, hempty,
      Real.sSup_empty]
    exact Real.sqrt_nonneg _
  · obtain ⟨V, -, hV_tr, hV_ne, hV_eig⟩ :=
      exists_sdpiConst_eigenvector isOperatorKappa_kappaHalf hE hσ_dm hσ hEσ
    let R := petzRecovery E σ
    let Vtilde := E V
    have hR : Matrix.IsQuantumChannel R :=
      petzRecovery_isQuantumChannel hE.isCompletelyPositiveMap hσ.posSemidef hEσ
    have hEσ_dm : (E σ).IsDensityMatrix := hE.isDensityMatrix hσ_dm
    have hRσ_eq : R (E σ) = σ := petzRecovery_self hE.isTracePreservingMap hσ.posSemidef hEσ
    have hRσ : (R (E σ)).PosDef := by rw [hRσ_eq]; exact hσ
    have hVtilde_tr : Vtilde.trace = 0 := (hE.isTracePreservingMap V).trans hV_tr
    have hRVtilde : R Vtilde = (sdpiConst kappaHalf E σ : ℂ) • V := by
      change (R ∘ₗ E) V = _
      rw [← upsilonOp_half_eq_petzRecovery_comp E hσ hEσ, hV_eig]
    have hbound1 : RCLike.re (hsInner (R Vtilde) (omegaOp κ σ (R Vtilde))) ≤
        sdpiConst κ R (E σ) * RCLike.re (hsInner Vtilde (omegaOp κ (E σ) Vtilde)) := by
      simpa only [hRσ_eq] using
        re_hsInner_omegaOp_channel_le_sdpiConst hκ hR hEσ_dm hEσ hRσ hVtilde_tr
    have hbound2 : RCLike.re (hsInner Vtilde (omegaOp κ (E σ) Vtilde)) ≤
        sdpiConst κ E σ * RCLike.re (hsInner V (omegaOp κ σ V)) :=
      re_hsInner_omegaOp_channel_le_sdpiConst hκ hE hσ_dm hσ hEσ hV_tr
    have hR_nonneg : 0 ≤ sdpiConst κ R (E σ) := sdpiConst_nonneg hκ R hEσ_dm hEσ hRσ
    have h_mul : sdpiConst kappaHalf E σ ^ 2 * RCLike.re (hsInner V (omegaOp κ σ V)) ≤
        (sdpiConst κ E σ * sdpiConst κ R (E σ)) * RCLike.re (hsInner V (omegaOp κ σ V)) := by
      calc
        sdpiConst kappaHalf E σ ^ 2 * RCLike.re (hsInner V (omegaOp κ σ V))
            = RCLike.re (hsInner (R Vtilde) (omegaOp κ σ (R Vtilde))) := by
              rw [hRVtilde, re_hsInner_omegaOp_ofReal_smul]
        _ ≤ sdpiConst κ R (E σ) * RCLike.re (hsInner Vtilde (omegaOp κ (E σ) Vtilde)) := hbound1
        _ ≤ sdpiConst κ R (E σ) * (sdpiConst κ E σ * RCLike.re (hsInner V (omegaOp κ σ V))) :=
              mul_le_mul_of_nonneg_left hbound2 hR_nonneg
        _ = (sdpiConst κ E σ * sdpiConst κ R (E σ)) * RCLike.re (hsInner V (omegaOp κ σ V)) := by
              ring
    have hd_pos : 0 < RCLike.re (hsInner V (omegaOp κ σ V)) := hsInner_omegaOp_pos hκ hσ hV_ne
    exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right h_mul hd_pos)

/-- Lemma `lem::chialphahalf_less_chihalfsquare` (second inequality):
$\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}, \sigma) \le
\sqrt{\eta_{\chi^2_{\kappa}}(\mathcal{E}, \sigma)}$ for every $\kappa \in \mathcal{K}$. -/
theorem sdpiConst_half_le_sqrt {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst kappaHalf E σ ≤ Real.sqrt (sdpiConst κ E σ) := by
  have h1 : sdpiConst κ (petzRecovery E σ) (E σ) ≤ 1 :=
    sdpiConst_le_one hκ (petzRecovery_isQuantumChannel hE.isCompletelyPositiveMap hσ.posSemidef hEσ)
      (hE.isDensityMatrix hσ_dm) hEσ
      (by rw [petzRecovery_self hE.isTracePreservingMap hσ.posSemidef hEσ]; exact hσ)
  have h0 : 0 ≤ sdpiConst κ E σ := sdpiConst_nonneg hκ E hσ_dm hσ hEσ
  have hmul : sdpiConst κ E σ * sdpiConst κ (petzRecovery E σ) (E σ) ≤ sdpiConst κ E σ := by
    simpa using mul_le_mul_of_nonneg_left h1 h0
  exact (sdpiConst_half_le_sqrt_mul_petz hκ hE hσ_dm hσ hEσ).trans (Real.sqrt_le_sqrt hmul)

private lemma sdpiConst_half_le_petzRecovery {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {F : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ}
    (hF : Matrix.IsQuantumChannel F) {τ : Matrix p p ℂ} (hτ_dm : τ.IsDensityMatrix)
    (hτ : τ.PosDef) (hFτ : (F τ).PosDef) :
    sdpiConst kappaHalf F τ ≤ sdpiConst kappaHalf (petzRecovery F τ) (F τ) := by
  have hsqrt := sdpiConst_half_le_sqrt_mul_petz isOperatorKappa_kappaHalf hF hτ_dm hτ hFτ
  have ha : 0 ≤ sdpiConst kappaHalf F τ :=
    sdpiConst_nonneg isOperatorKappa_kappaHalf F hτ_dm hτ hFτ
  have hb : 0 ≤ sdpiConst kappaHalf (petzRecovery F τ) (F τ) :=
    sdpiConst_nonneg isOperatorKappa_kappaHalf (petzRecovery F τ) (hF.isDensityMatrix hτ_dm) hFτ
      (by rw [petzRecovery_self hF.isTracePreservingMap hτ.posSemidef hFτ]; exact hτ)
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · exact ha0 ▸ hb
  · have hsq : sdpiConst kappaHalf F τ ^ 2 ≤
        sdpiConst kappaHalf F τ * sdpiConst kappaHalf (petzRecovery F τ) (F τ) := by
      calc
        sdpiConst kappaHalf F τ ^ 2
            ≤ Real.sqrt (sdpiConst kappaHalf F τ *
                sdpiConst kappaHalf (petzRecovery F τ) (F τ)) ^ 2 :=
              pow_le_pow_left₀ ha hsqrt 2
        _ = sdpiConst kappaHalf F τ * sdpiConst kappaHalf (petzRecovery F τ) (F τ) :=
              Real.sq_sqrt (mul_nonneg ha hb)
    rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq ha_pos

/-- Corollary `eqn::cc_half_alpha` (i): for $\kappa = \kappa_{1/2}$, the SDPI constant of
`(E, σ)` equals the SDPI constant of the Petz recovery pair `(petzRecovery E σ, E σ)`. -/
theorem sdpiConst_half_eq_petzRecovery {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix m m ℂ} (hσ_dm : σ.IsDensityMatrix)
    (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst kappaHalf E σ = sdpiConst kappaHalf (petzRecovery E σ) (E σ) := by
  have hfwd := sdpiConst_half_le_petzRecovery hE hσ_dm hσ hEσ
  have hbwd := sdpiConst_half_le_petzRecovery
    (petzRecovery_isQuantumChannel hE.isCompletelyPositiveMap hσ.posSemidef hEσ)
    (hE.isDensityMatrix hσ_dm) hEσ
    (by rw [petzRecovery_self hE.isTracePreservingMap hσ.posSemidef hEσ]; exact hσ)
  rw [petzRecovery_self hE.isTracePreservingMap hσ.posSemidef hEσ,
    petzRecovery_petzRecovery hE hσ hEσ] at hbwd
  exact le_antisymm hfwd hbwd

private lemma exists_isDensityMatrix_posDef (m : Type*) [Fintype m] [Nonempty m] :
    ∃ σ : Matrix m m ℂ, σ.IsDensityMatrix ∧ σ.PosDef := by
  classical
  let σ : Matrix m m ℂ := Matrix.diagonal fun _ : m ↦ (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ)
  have hpos : 0 < (Fintype.card m : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hpd : σ.PosDef := Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hpos
  have htr : σ.trace = 1 := by
    simp only [σ, Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Complex.ofReal_one]
  exact ⟨σ, Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, htr⟩, hpd⟩

/-- Corollary `eqn::cc_half_alpha` (ii): for any quantum channel $\mathcal{E}$ preserving full-rank
states, $\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}) \le \sqrt{\eta_{\chi^2_{\kappa}}(\mathcal{E})}$
for every $\kappa \in \mathcal{K}$. -/
theorem contractionCoef_half_le_sqrt {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    (hpos : ∀ σ : Matrix m m ℂ, σ.IsDensityMatrix → σ.PosDef → (E σ).PosDef) :
    contractionCoef kappaHalf E ≤ Real.sqrt (contractionCoef κ E) := by
  rcases isEmpty_or_nonempty m with _ | _
  · have hempty : {r : ℝ | ∃ σ : Matrix m m ℂ,
        σ.IsDensityMatrix ∧ σ.PosDef ∧ (E σ).PosDef ∧ r = sdpiConst kappaHalf E σ} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro r ⟨σ, hσ_dm, -, -, -⟩
      have htr := hσ_dm.trace
      simp [Matrix.trace] at htr
    rw [contractionCoef_def, hempty, Real.sSup_empty]
    exact Real.sqrt_nonneg _
  · obtain ⟨σ₀, hσ₀_dm, hσ₀_pd⟩ := exists_isDensityMatrix_posDef m
    have hEσ₀ : (E σ₀).PosDef := hpos σ₀ hσ₀_dm hσ₀_pd
    have hne : {r : ℝ | ∃ σ : Matrix m m ℂ,
        σ.IsDensityMatrix ∧ σ.PosDef ∧ (E σ).PosDef ∧ r = sdpiConst kappaHalf E σ}.Nonempty :=
      ⟨sdpiConst kappaHalf E σ₀, σ₀, hσ₀_dm, hσ₀_pd, hEσ₀, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ σ : Matrix m m ℂ,
        σ.IsDensityMatrix ∧ σ.PosDef ∧ (E σ).PosDef ∧ r = sdpiConst κ E σ} :=
      ⟨1, by
        rintro r ⟨σ, hσ_dm, hσ_pd, hEσ, rfl⟩
        exact sdpiConst_le_one hκ hE hσ_dm hσ_pd hEσ⟩
    rw [contractionCoef_def]
    refine csSup_le hne ?_
    rintro r ⟨σ, hσ_dm, hσ_pd, hEσ, rfl⟩
    have hle_pt := sdpiConst_half_le_sqrt hκ hE hσ_dm hσ_pd hEσ
    have hle_sup : sdpiConst κ E σ ≤ contractionCoef κ E := by
      rw [contractionCoef_def]
      exact le_csSup hbdd ⟨σ, hσ_dm, hσ_pd, hEσ, rfl⟩
    exact hle_pt.trans (Real.sqrt_le_sqrt hle_sup)

end PetzComparison

/-! ### 2. Quantum-Classical (QC) Channels and Monotonicity (`lem::monotonicity`) -/

section QCChannels

private lemma posSemidef_trace_mul_nonneg {p : Type*} [Fintype p]
    {A B : Matrix p p ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let S := CFC.sqrt A
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [show (A * B).trace = (S * B * Sᴴ).trace by
    rw [hSh.eq, Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]]
  exact (hB.mul_mul_conjTranspose_same S).trace_nonneg

private lemma posSemidef_re_trace_mul_pos_of_posDef {p : Type*} [Fintype p]
    {A σ : Matrix p p ℂ} (hA : A.PosSemidef) (hAne : A ≠ 0) (hσ : σ.PosDef) :
    0 < RCLike.re (A * σ).trace := by
  classical
  let S := CFC.sqrt σ
  have hS_sq : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hS_det : IsUnit S.det := isUnit_det_cfc_sqrt hσ
  let M := S * A * S
  have hM_psd : M.PosSemidef := by simpa [M, hSh.eq] using hA.mul_mul_conjTranspose_same S
  have hM_ne : M ≠ 0 := fun h0 ↦ hAne <| by
    calc
      A = (S⁻¹ * S) * A * (S * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hS_det, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mul,
              Matrix.mul_one]
      _ = S⁻¹ * M * S⁻¹ := by simp only [M, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨hre, him⟩ := RCLike.nonneg_iff.mp hM_psd.trace_nonneg
  have hne0 : RCLike.re M.trace ≠ 0 := fun h0 ↦ hM_ne <| hM_psd.trace_eq_zero_iff.mp
    (RCLike.ext (by simpa using h0) (by simpa using him))
  rw [show (A * σ).trace = M.trace by
    rw [← hS_sq, ← Matrix.mul_assoc A S S, Matrix.trace_mul_comm _ S, ← Matrix.mul_assoc]]
  exact lt_of_le_of_ne hre hne0.symm

private lemma trace_vecMulVec_basis {n : Type*} [Fintype n]
    (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : n) :
    (Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j))).trace = 1 := by
  have htr : (Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j))).trace = ⟪ψ j, ψ j⟫_ℂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [htr, inner_self_eq_norm_sq_to_K, ψ.orthonormal.1 j]
  norm_num

private lemma qcChannel_mulVec_basis {n : Type*} [Fintype n]
    (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (A : Matrix n n ℂ) (k : n) :
    qcChannel F ψ A *ᵥ ⇑(ψ k) = (F k * A).trace • ⇑(ψ k) := by
  classical
  rw [qcChannel_apply]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
  have hterm (j : n) :
      Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j)) *ᵥ ⇑(ψ k) =
        ⟪ψ j, ψ k⟫_ℂ • ⇑(ψ j) := by
    ext i
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm]
  simp_rw [hterm, orthonormal_iff_ite.mp ψ.orthonormal]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · simp

private lemma inner_toEuclideanLin_qcChannel {n : Type*} [Fintype n] [DecidableEq n]
    (F : n → Matrix n n ℂ) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (A : Matrix n n ℂ) (j m : n) :
    ⟪ψ j, Matrix.toEuclideanLin (qcChannel F ψ A) (ψ m)⟫_ℂ =
      if j = m then (F m * A).trace else 0 := by
  have hlin : Matrix.toEuclideanLin (qcChannel F ψ A) (ψ m) = (F m * A).trace • ψ m := by
    ext i
    change (qcChannel F ψ A *ᵥ ⇑(ψ m)) i = ((F m * A).trace • ψ m).ofLp i
    rw [qcChannel_mulVec_basis F ψ A m]
    rfl
  rw [hlin, inner_smul_right, orthonormal_iff_ite.mp ψ.orthonormal j m]
  split_ifs <;> simp

private lemma trace_povm_mul_isReal {n : Type*} [Fintype n]
    {F σ : Matrix n n ℂ} (hF : F.PosSemidef) (hσ : σ.PosSemidef) :
    ((RCLike.re (F * σ).trace : ℝ) : ℂ) = (F * σ).trace := by
  have hconj : star (F * σ).trace = (F * σ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF.isHermitian.eq,
      hσ.isHermitian.eq, Matrix.trace_mul_comm]
  simpa [RCLike.re_to_complex] using Complex.conj_eq_iff_re.mp hconj

private lemma sum_four_swap {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  have h1 (a : α) :
      (∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) = ∑ c : γ, ∑ d : δ, ∑ b : β, f a b c d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-- Eq. `eqn::qc_channel`: every quantum-classical channel `qcChannel F ψ` associated with a POVM
`F` and an orthonormal basis `ψ` is a quantum channel (completely positive and trace-preserving). -/
theorem qcChannel_isQuantumChannel {n : Type*} [Fintype n] [DecidableEq n]
    {F : n → Matrix n n ℂ} (hF : Matrix.IsPOVM F)
    (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    Matrix.IsQuantumChannel (qcChannel F ψ) := by
  refine ⟨fun k X hX ↦ ?_, fun A ↦ ?_⟩
  · let Ablock : n → Matrix (Fin k) (Fin k) ℂ := fun j ↦
      Matrix.of fun a b ↦ (F j * X.submatrix (a, ·) (b, ·)).trace
    let P : n → Matrix n n ℂ := fun j ↦ Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j))
    have hid : Matrix.idTensorMap (Fin k) (qcChannel F ψ) X = ∑ j : n, Ablock j ⊗ₖ P j := by
      ext ⟨a, r⟩ ⟨b, s⟩
      simp only [Matrix.idTensorMap_apply, qcChannel_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, kronecker_apply, Ablock, P, Matrix.of_apply, Matrix.vecMulVec_apply,
        Pi.star_apply]
    rw [hid]
    refine Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_
    have hAblock : (Ablock j).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext a b
        simp only [Ablock, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hsub : (X.submatrix (b, ·) (a, ·))ᴴ = X.submatrix (a, ·) (b, ·) := by
          ext r s
          simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
          exact hX.isHermitian.apply (a, r) (b, s)
        change star (F j * X.submatrix (b, ·) (a, ·)).trace = _
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hsub, (hF.1 j).isHermitian.eq,
          Matrix.trace_mul_comm]
      · let B : Matrix (Fin k × n) n ℂ := Matrix.of fun p s ↦ if p.2 = s then v p.1 else 0
        have hB (b : Fin k) (r' r : n) : B (b, r') r = if r' = r then v b else 0 := rfl
        have hBX (b : Fin k) (r' s : n) :
            (Bᴴ * X) s (b, r') = ∑ a : Fin k, star (v a) * X (a, s) (b, r') := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [hB]
          rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs']) (by simp)]
          simp
        have hY (s r : n) :
            (Bᴴ * X * B) s r = ∑ a : Fin k, ∑ b : Fin k, star (v a) * X (a, s) (b, r) * v b := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          have hinner (b : Fin k) :
              (∑ r' : n, (Bᴴ * X) s (b, r') * B (b, r') r) = (Bᴴ * X) s (b, r) * v b := by
            simp_rw [hB]
            rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr']) (by simp)]
            simp
          simp_rw [hinner, hBX, Finset.sum_mul]
          exact Finset.sum_comm
        have hquad : star v ⬝ᵥ Ablock j *ᵥ v = (F j * (Bᴴ * X * B)).trace := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Ablock, Matrix.of_apply,
            Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, hY,
            Finset.mul_sum, Finset.sum_mul]
          rw [sum_four_swap]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        rw [hquad]
        exact posSemidef_trace_mul_nonneg (hF.1 j) (hX.conjTranspose_mul_mul_same B)
    exact hAblock.kronecker (Matrix.posSemidef_vecMulVec_self_star ⇑(ψ j))
  · rw [qcChannel_apply, Matrix.trace_sum]
    simp_rw [Matrix.trace_smul, trace_vecMulVec_basis, smul_eq_mul, mul_one, ← Matrix.trace_sum,
      ← Finset.sum_mul]
    rw [hF.2, Matrix.one_mul]

/-- Every quantum-classical channel satisfying `IsQCChannel` is a quantum channel. -/
theorem IsQCChannel.isQuantumChannel {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsQCChannel E) :
    Matrix.IsQuantumChannel E := by
  rw [isQCChannel_iff] at hE
  obtain ⟨F, ψ, hF, rfl⟩ := hE
  exact qcChannel_isQuantumChannel hF ψ

/-- A QC channel `qcChannel F ψ` maps a positive definite state `σ` to a positive definite state
iff `F j ≠ 0` for every outcome `j`. -/
theorem qcChannel_posDef_iff {n : Type*} [Fintype n] [DecidableEq n]
    {F : n → Matrix n n ℂ} (hF : Matrix.IsPOVM F)
    (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    (qcChannel F ψ σ).PosDef ↔ ∀ j : n, F j ≠ 0 := by
  constructor
  · intro hEσ j hFj
    have hvne : (⇑(ψ j) : n → ℂ) ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (ψ.orthonormal.ne_zero j)
    have hpos := hEσ.dotProduct_mulVec_pos hvne
    rw [qcChannel_mulVec_basis, hFj, Matrix.zero_mul, Matrix.trace_zero, zero_smul,
      dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hFne
    have hlam : ∀ j : n, 0 < RCLike.re (F j * σ).trace := fun j ↦
      posSemidef_re_trace_mul_pos_of_posDef (hF.1 j) (hFne j) hσ
    have hHerm : (qcChannel F ψ σ).IsHermitian :=
      (qcChannel_isQuantumChannel hF ψ).isHermitian hσ.isHermitian
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    let x' : EuclideanSpace ℂ n := WithLp.toLp 2 x
    have hx' : x' ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hquad : star x ⬝ᵥ (qcChannel F ψ σ) *ᵥ x =
        ∑ j : n, ((RCLike.re (F j * σ).trace * ‖⟪ψ j, x'⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [qcChannel_apply]
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hvec : Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j)) *ᵥ x = ⟪ψ j, x'⟫_ℂ • ⇑(ψ j) := by
        ext i
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, x']
        simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm]
      have hdot : star x ⬝ᵥ ⇑(ψ j) = star ⟪ψ j, x'⟫_ℂ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, x']
      rw [hvec, dotProduct_smul, smul_eq_mul, hdot, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow]
      conv_lhs => rw [← trace_povm_mul_isReal (hF.1 j) hσ.posSemidef, ← Complex.ofReal_mul]
    rw [hquad, ← Complex.ofReal_sum, Complex.zero_lt_real]
    obtain ⟨j₀, hj₀⟩ : ∃ j : n, ⟪ψ j, x'⟫_ℂ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx'
      rw [← ψ.sum_repr' x']
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    have hpos_term : 0 < RCLike.re (F j₀ * σ).trace * ‖⟪ψ j₀, x'⟫_ℂ‖ ^ 2 :=
      mul_pos (hlam j₀) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
    exact hpos_term.trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam j).le (sq_nonneg ‖⟪ψ j, x'⟫_ℂ‖))
        (Finset.mem_univ j₀))

/-- Eq. `eqn::qc_value`: for any $\kappa \in \mathcal{K}$, any QC channel `qcChannel F ψ` with
nonzero POVM elements `F j ≠ 0`, and positive definite `σ`,
$\langle \mathcal{E}(A), \Omega_{\mathcal{E}(\sigma)}^{\kappa}(\mathcal{E}(A))
\rangle_{\mathrm{HS}} = \sum_j \frac{|\mathrm{Tr}(F_j A)|^2}{\mathrm{Tr}(F_j \sigma)}$,
independent of $\kappa$ and $\psi$. -/
theorem hsInner_qcChannel_omegaOp {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {F : n → Matrix n n ℂ} (hF : Matrix.IsPOVM F)
    (hFne : ∀ j : n, F j ≠ 0) (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) (A : Matrix n n ℂ) :
    hsInner (qcChannel F ψ A) (omegaOp κ (qcChannel F ψ σ) (qcChannel F ψ A)) =
      ∑ j : n, ((‖(F j * A).trace‖ ^ 2 / RCLike.re (F j * σ).trace : ℝ) : ℂ) := by
  have hEσ : (qcChannel F ψ σ).PosDef := (qcChannel_posDef_iff hF ψ hσ).mpr hFne
  let lam : n → ℝ := fun j ↦ RCLike.re (F j * σ).trace
  have hlam : ∀ j, 0 < lam j := fun j ↦ posSemidef_re_trace_mul_pos_of_posDef (hF.1 j) (hFne j) hσ
  have hv : ∀ j, qcChannel F ψ σ *ᵥ ⇑(ψ j) = (lam j : ℂ) • ⇑(ψ j) := fun j ↦ by
    rw [qcChannel_mulVec_basis, trace_povm_mul_isReal (hF.1 j) hσ.posSemidef]
  rw [hsInner_omegaOp_eq_sum_eigenbasis κ hEσ ψ lam hv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [inner_toEuclideanLin_qcChannel, ↓reduceIte,
      div_self (hlam j).ne', (isOperatorKappa_iff.mp hκ).2.2.1, one_div, mul_comm,
      ← div_eq_mul_inv]
    rfl
  · intro m _ hmj
    rw [inner_toEuclideanLin_qcChannel]
    simp [hmj.symm]
  · simp

/-- Monotonicity of the $\Omega_{\sigma}^{\kappa}$-quadratic form: if $\kappa_{1/2} \le \kappa$ on
$(0, \infty)$ and $\sigma > 0$, then
$\mathrm{Re}\,\langle A, \Omega_{\sigma}^{\kappa_{1/2}}(A)\rangle_{\mathrm{HS}} \le
\mathrm{Re}\,\langle A, \Omega_{\sigma}^{\kappa}(A)\rangle_{\mathrm{HS}}$. -/
theorem hsInner_omegaOp_ge_half {m : Type*} [Fintype m] [DecidableEq m]
    {κ : ℝ → ℝ} (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (A : Matrix m m ℂ) :
    RCLike.re (hsInner A (omegaOp kappaHalf σ A)) ≤ RCLike.re (hsInner A (omegaOp κ σ A)) := by
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hσ.isHermitian.eigenvalues
  have hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j) := fun j ↦ by
    simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hσ.isHermitian.mulVec_eigenvectorBasis j
  rw [hsInner_omegaOp_eq_sum_eigenbasis kappaHalf hσ v lam hv,
    hsInner_omegaOp_eq_sum_eigenbasis κ hσ v lam hv]
  simp only [map_sum, RCLike.re_to_complex, Complex.ofReal_re]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  have hdiv : 0 < lam j / lam i := div_pos (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos i)
  have hle : kappaHalf (lam j / lam i) ≤ κ (lam j / lam i) := hge _ hdiv
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle (hσ.eigenvalues_pos i).le) (sq_nonneg _)

/-- Lemma `lem::monotonicity` (`eqn::monotonicity_sdpiratio`): for $\kappa \in \mathcal{K}$ with
$\kappa \ge \kappa_{1/2}$ and any QC channel `qcChannel F ψ` with `F j ≠ 0`,
`sdpiRatio κ (qcChannel F ψ) σ A ≤ sdpiRatio kappaHalf (qcChannel F ψ) σ A`. -/
theorem sdpiRatio_qc_le_half {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {F : n → Matrix n n ℂ} (hF : Matrix.IsPOVM F) (hFne : ∀ j : n, F j ≠ 0)
    (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) (A : Matrix n n ℂ) :
    sdpiRatio κ (qcChannel F ψ) σ A ≤ sdpiRatio kappaHalf (qcChannel F ψ) σ A := by
  by_cases hA : A = 0
  · simp [sdpiRatio_def, hA]
  · have hnum_eq :
        RCLike.re (hsInner (qcChannel F ψ A)
          (omegaOp κ (qcChannel F ψ σ) (qcChannel F ψ A))) =
        RCLike.re (hsInner (qcChannel F ψ A)
          (omegaOp kappaHalf (qcChannel F ψ σ) (qcChannel F ψ A))) := by
      rw [hsInner_qcChannel_omegaOp hκ hF hFne ψ hσ A,
        hsInner_qcChannel_omegaOp isOperatorKappa_kappaHalf hF hFne ψ hσ A]
    have hnum_nonneg :
        0 ≤ RCLike.re (hsInner (qcChannel F ψ A)
          (omegaOp kappaHalf (qcChannel F ψ σ) (qcChannel F ψ A))) := by
      rw [hsInner_qcChannel_omegaOp isOperatorKappa_kappaHalf hF hFne ψ hσ A, map_sum]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      exact div_nonneg (sq_nonneg _)
        (posSemidef_re_trace_mul_pos_of_posDef (hF.1 j) (hFne j) hσ).le
    have hden_pos : 0 < RCLike.re (hsInner A (omegaOp kappaHalf σ A)) :=
      hsInner_omegaOp_pos isOperatorKappa_kappaHalf hσ hA
    have hden_le : RCLike.re (hsInner A (omegaOp kappaHalf σ A)) ≤
        RCLike.re (hsInner A (omegaOp κ σ A)) :=
      hsInner_omegaOp_ge_half hge hσ A
    rw [sdpiRatio_def, sdpiRatio_def, hnum_eq]
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le

/-- Lemma `lem::monotonicity` (`eqn::monotonicity_sdpi_constant`): for $\kappa \in \mathcal{K}$
with $\kappa \ge \kappa_{1/2}$ and any QC channel `qcChannel F ψ` with `F j ≠ 0`,
`sdpiConst κ (qcChannel F ψ) σ ≤ sdpiConst kappaHalf (qcChannel F ψ) σ`. -/
theorem sdpiConst_qc_le_half {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {F : n → Matrix n n ℂ} (hF : Matrix.IsPOVM F) (hFne : ∀ j : n, F j ≠ 0)
    (ψ : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    {σ : Matrix n n ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) :
    sdpiConst κ (qcChannel F ψ) σ ≤ sdpiConst kappaHalf (qcChannel F ψ) σ := by
  let E := qcChannel F ψ
  have hE : Matrix.IsQuantumChannel E := qcChannel_isQuantumChannel hF ψ
  have hEσ : (E σ).PosDef := (qcChannel_posDef_iff hF ψ hσ).mpr hFne
  rw [sdpiConst_eq_sSup_sdpiRatio hκ E hσ_dm hσ hEσ]
  set S : Set ℝ := {r : ℝ | ∃ A : Matrix n n ℂ,
    A.IsHermitian ∧ A.trace = 0 ∧ A ≠ 0 ∧ r = sdpiRatio κ E σ A}
  by_cases hS : S.Nonempty
  · refine csSup_le hS ?_
    rintro r ⟨A, hA, hAtr, hAne, rfl⟩
    exact (sdpiRatio_qc_le_half hκ hge hF hFne ψ hσ A).trans
      (sdpiRatio_le_sdpiConst isOperatorKappa_kappaHalf hE hσ_dm hσ hEσ hA hAtr hAne)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    exact sdpiConst_nonneg isOperatorKappa_kappaHalf E hσ_dm hσ hEσ

/-- `IsQCChannel` wrapper for Lemma `lem::monotonicity`: if `E` is a QC channel and
`(E σ).PosDef`, then `sdpiConst κ E σ ≤ sdpiConst kappaHalf E σ`. -/
theorem sdpiConst_le_half_of_isQCChannel {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : IsQCChannel E)
    {σ : Matrix n n ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    sdpiConst κ E σ ≤ sdpiConst kappaHalf E σ := by
  rw [isQCChannel_iff] at hE
  obtain ⟨F, ψ, hF, rfl⟩ := hE
  exact sdpiConst_qc_le_half hκ hge hF ((qcChannel_posDef_iff hF ψ hσ).mp hEσ) ψ hσ_dm hσ

private noncomputable def kronBasis {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    OrthonormalBasis (m × n) ℂ (EuclideanSpace ℂ (m × n)) := by
  classical
  let f : m × n → EuclideanSpace ℂ (m × n) := fun p ↦
    WithLp.toLp 2 fun q : m × n ↦ (u p.1).ofLp q.1 * (w p.2).ofLp q.2
  have hon : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (f q).ofLp ⬝ᵥ star (f p).ofLp = if p = q then 1 else 0
    simp only [f, dotProduct, Pi.star_apply, star_mul']
    rw [Fintype.sum_prod_type]
    dsimp only
    have hfact :
        (∑ a : m, ∑ b : n,
            (u q.1).ofLp a * (w q.2).ofLp b *
              (star ((u p.1).ofLp a) * star ((w p.2).ofLp b))) =
          (∑ a : m, (u q.1).ofLp a * star ((u p.1).ofLp a)) *
            (∑ b : n, (w q.2).ofLp b * star ((w p.2).ofLp b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfact]
    have hu : (∑ a : m, (u q.1).ofLp a * star ((u p.1).ofLp a)) = ⟪u p.1, u q.1⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hw : (∑ b : n, (w q.2).ofLp b * star ((w p.2).ofLp b)) = ⟪w p.2, w q.2⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    rw [hu, hw, orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp w.orthonormal]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rcases isEmpty_or_nonempty (m × n) with _ | _
    · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace])]
  exact OrthonormalBasis.mk hon hsp

private lemma kronBasis_apply {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : m × n) :
    (kronBasis u w p).ofLp q = (u p.1).ofLp q.1 * (w p.2).ofLp q.2 := by
  rw [kronBasis]; simp [OrthonormalBasis.coe_mk]

private lemma vecMulVec_kronBasis {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : m) (p : n) :
    Matrix.vecMulVec (⇑(kronBasis u w (j, p))) (star ⇑(kronBasis u w (j, p))) =
      Matrix.vecMulVec (⇑(u j)) (star ⇑(u j)) ⊗ₖ Matrix.vecMulVec (⇑(w p)) (star ⇑(w p)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, kronBasis_apply, kronecker_apply, star_mul']
  ring

private lemma kronecker_sum_right {l p q r ι : Type*} [Fintype ι] (A : Matrix l p ℂ)
    (B : ι → Matrix q r ℂ) : A ⊗ₖ (∑ i : ι, B i) = ∑ i : ι, A ⊗ₖ B i := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_kronecker_left {l p q r ι : Type*} [Fintype ι] (A : ι → Matrix l p ℂ)
    (B : Matrix q r ℂ) : (∑ i : ι, A i) ⊗ₖ B = ∑ i : ι, A i ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma qcChannel_tensorMap {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂]
    (F₁ : n₁ → Matrix n₁ n₁ ℂ) (ψ₁ : OrthonormalBasis n₁ ℂ (EuclideanSpace ℂ n₁))
    (F₂ : n₂ → Matrix n₂ n₂ ℂ) (ψ₂ : OrthonormalBasis n₂ ℂ (EuclideanSpace ℂ n₂)) :
    tensorMap (qcChannel F₁ ψ₁) (qcChannel F₂ ψ₂) =
      qcChannel (fun p ↦ F₁ p.1 ⊗ₖ F₂ p.2) (kronBasis ψ₁ ψ₂) := by
  ext1 X
  rw [tensorMap_apply, qcChannel_apply, Fintype.sum_prod_type]
  have htr_prod (j₁ : n₁) (j₂ : n₂) :
      ((F₁ j₁ ⊗ₖ F₂ j₂) * X).trace =
        ∑ a : n₁, ∑ b : n₁,
          (F₁ j₁ * Matrix.single a b (1 : ℂ)).trace *
            (F₂ j₂ * X.submatrix (a, ·) (b, ·)).trace := by
    simp_rw [trace_mul_single]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kronecker_apply, Matrix.submatrix_apply, Finset.mul_sum]
    conv_lhs =>
      arg 2; ext b; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  calc
    ∑ a : n₁, ∑ b : n₁,
        qcChannel F₁ ψ₁ (Matrix.single a b 1) ⊗ₖ qcChannel F₂ ψ₂ (X.submatrix (a, ·) (b, ·))
        = ∑ a : n₁, ∑ b : n₁, ∑ j₁ : n₁, ∑ j₂ : n₂,
            ((F₁ j₁ * Matrix.single a b (1 : ℂ)).trace *
              (F₂ j₂ * X.submatrix (a, ·) (b, ·)).trace) •
              Matrix.vecMulVec (⇑(kronBasis ψ₁ ψ₂ (j₁, j₂)))
                (star ⇑(kronBasis ψ₁ ψ₂ (j₁, j₂))) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [qcChannel_apply, qcChannel_apply, sum_kronecker_left]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [kronecker_sum_right]
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, vecMulVec_kronBasis]
    _ = ∑ j₁ : n₁, ∑ j₂ : n₂,
          ((F₁ j₁ ⊗ₖ F₂ j₂) * X).trace •
            Matrix.vecMulVec (⇑(kronBasis ψ₁ ψ₂ (j₁, j₂)))
              (star ⇑(kronBasis ψ₁ ψ₂ (j₁, j₂))) := by
          simp_rw [htr_prod, Finset.sum_smul]
          exact sum_four_swap _

/-- Closure of quantum-classical channels under binary tensor products `tensorMap`. -/
theorem isQCChannel_tensorMap {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    {E₁ : Matrix n₁ n₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ} {E₂ : Matrix n₂ n₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ}
    (hE₁ : IsQCChannel E₁) (hE₂ : IsQCChannel E₂) :
    IsQCChannel (tensorMap E₁ E₂) := by
  rw [isQCChannel_iff] at hE₁ hE₂ ⊢
  obtain ⟨F₁, ψ₁, hF₁, rfl⟩ := hE₁
  obtain ⟨F₂, ψ₂, hF₂, rfl⟩ := hE₂
  refine ⟨fun p ↦ F₁ p.1 ⊗ₖ F₂ p.2, kronBasis ψ₁ ψ₂, ⟨fun p ↦ ?_, ?_⟩,
    qcChannel_tensorMap F₁ ψ₁ F₂ ψ₂⟩
  · exact (hF₁.1 p.1).kronecker (hF₂.1 p.2)
  · rw [Fintype.sum_prod_type]
    simp_rw [← kronecker_sum_right, hF₂.2, ← sum_kronecker_left, hF₁.2, Matrix.one_kronecker_one]

end QCChannels

end Papers.arxiv_1904_06562
