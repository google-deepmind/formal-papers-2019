module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isam Al-Darabsah, Sue Ann Campbell, "A
   Phase Model with Large Time Delayed Coupling", arXiv:1910.03435v4,
   https://arxiv.org/abs/1910.03435, DOI: https://doi.org/10.1016/j.physd.2020.132559. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.DelayedCharacteristic
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import Papers.arxiv_1910_03435.MorrisLecarModel
public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Morris--Lecar Parameter Set I: Alternating In-Phase Solutions at $\tau = 90$

This module formalizes Section 4.1 of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase Model with
Large Time Delayed Coupling"* (`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.setI_tau90_inPhase_alternating_solutions`: existence of at least four
  coexisting in-phase collective frequencies $\omega_1^* < \omega_2^* < \omega_3^* < \omega_4^*$
  for Parameter Set I at $\tau = 90$ alternating between spectral stability and instability.

## Source correspondence

Corresponds to Section 4.1 of `AC_I_arxiv_Final.tex` (`arXiv:1910.03435v4`):
- `setI_tau90_inPhase_alternating_solutions`.
-/

@[expose] public section

namespace Papers.arxiv_1910_03435

/-! ### Section 4.1: Coexisting alternating in-phase solutions for Parameter Set I at $\tau = 90$ -/

private noncomputable def phaseH_IDeriv (ϕ : ℝ) : ℝ :=
  fourHarmonicHDeriv (-2684797 / 1000000) (-3278022 / 10000000)
    (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
    (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) ϕ

private theorem deriv_phaseH_I_eq (ϕ : ℝ) : deriv phaseH_I ϕ = phaseH_IDeriv ϕ := by
  have hfun : phaseH_I = fourHarmonicH (2915252 / 1000000) (-2684797 / 1000000)
      (-3278022 / 10000000) (5596774 / 100000000) (351635 / 10000000)
      (4908449 / 1000000) (-7020183 / 10000000) (-9934668 / 100000000)
      (-1104474 / 100000000) := funext phaseH_I_apply
  rw [hfun]; exact deriv_fourHarmonicH _ _ _ _ _ _ _ _ _ ϕ

private theorem abs_phaseH_ISecondDeriv_le (ϕ : ℝ) :
    |deriv phaseH_IDeriv ϕ| ≤ 14 := by
  have hfun : phaseH_IDeriv = fourHarmonicHDeriv (-2684797 / 1000000) (-3278022 / 10000000)
      (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
      (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) := rfl
  rw [hfun, deriv_fourHarmonicHDeriv]
  exact abs_fourHarmonicHSecondDeriv_le _ _ _ _ _ _ _ _ 14 ϕ (by norm_num [abs_neg, abs_of_pos])

private def phaseH_IPolyQ (c s : ℚ) : ℚ :=
  fourHarmonicPolyQ (2915252 / 1000000) (-2684797 / 1000000) (-3278022 / 10000000)
    (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
    (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) c s

private def phaseH_IDerivPolyQ (c s : ℚ) : ℚ :=
  fourHarmonicDerivPolyQ (-2684797 / 1000000) (-3278022 / 10000000)
    (5596774 / 100000000) (351635 / 10000000) (4908449 / 1000000)
    (-7020183 / 10000000) (-9934668 / 100000000) (-1104474 / 100000000) c s

private theorem phaseH_I_eval_bound {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s) :
    |phaseH_I (θ : ℝ) - (phaseH_IPolyQ c s : ℝ)| ≤ 5 / 10 ^ 4 := by
  have h := fourHarmonicH_eval_bound_of_trigBoxQ (2915252 / 1000000) (-2684797 / 1000000)
    (-3278022 / 10000000) (5596774 / 100000000) (351635 / 10000000)
    (4908449 / 1000000) (-7020183 / 10000000) (-9934668 / 100000000)
    (-1104474 / 100000000) (5 / 10 ^ 4) htrig (by norm_num [abs_neg, abs_of_pos])
  rw [phaseH_I_apply, phaseH_IPolyQ]; push_cast at h ⊢; simp only [neg_div] at h ⊢; exact h

private theorem phaseH_IDeriv_eval_bound {θ δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ θ m r δ₀ c s) :
    |phaseH_IDeriv (θ : ℝ) - (phaseH_IDerivPolyQ c s : ℝ)| ≤ 9 / 10 ^ 4 := by
  have h := fourHarmonicHDeriv_eval_bound_of_trigBoxQ (-2684797 / 1000000)
    (-3278022 / 10000000) (5596774 / 100000000) (351635 / 10000000)
    (4908449 / 1000000) (-7020183 / 10000000) (-9934668 / 100000000)
    (-1104474 / 100000000) (9 / 10 ^ 4) htrig (by norm_num [abs_neg, abs_of_pos])
  rw [phaseH_IDeriv, phaseH_IDerivPolyQ]; push_cast at h ⊢; simp only [neg_div] at h ⊢; exact h

private theorem phaseH_IDeriv_sub_le (x y : ℝ) :
    |phaseH_IDeriv x - phaseH_IDeriv y| ≤ 14 * |x - y| := by
  have hdiff : Differentiable ℝ phaseH_IDeriv := fun z ↦
    (hasDerivAt_fourHarmonicHDeriv _ _ _ _ _ _ _ _ z).differentiableAt
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hdiff z) (fun z _ ↦ by simpa [Real.norm_eq_abs] using abs_phaseH_ISecondDeriv_le z)
    (Set.mem_univ y) (Set.mem_univ x)

private noncomputable def setIInPhaseRes (ω : ℝ) : ℝ :=
  ω - (1 / morrisLecarSetI.Ω) *
    phaseH_I (0 - ω * (morrisLecarSetI.ε * morrisLecarSetI.Ω * 90) - morrisLecarSetI.Ω * 90)

private theorem setIInPhaseRes_eq_zero_iff (ω : ℝ) :
    setIInPhaseRes ω = 0 ↔ IsMLLockedState morrisLecarSetI 90 phaseH_I ω 0 := by
  rw [setIInPhaseRes, sub_eq_zero, isMLLockedState_iff]; simp only [neg_zero, and_self]

private theorem exists_setI_inPhase_branch (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hsign : (setIInPhaseRes lo ≤ 0 ∧ 0 ≤ setIInPhaseRes hi) ∨
      (0 ≤ setIInPhaseRes lo ∧ setIInPhaseRes hi ≤ 0)) :
    let η := morrisLecarSetI.ε * morrisLecarSetI.Ω * 90
    ∃ ω ∈ Set.Icc lo hi,
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω 0 ∧
      (0 < deriv phaseH_I (0 - ω * η - morrisLecarSetI.Ω * 90) →
        Dynamics.IsSpectrallyStableDelayedPair
          (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω 0)
          (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω 0) η) ∧
      (deriv phaseH_I (0 - ω * η - morrisLecarSetI.Ω * 90) < 0 →
        ∃ x : ℝ, 0 < x ∧
          charQuasipoly
            (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω 0)
            (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω 0) η (x : ℂ) = 0) := by
  have hcont : Continuous setIInPhaseRes := by
    refine continuous_id.sub
      (continuous_const.mul ((contDiff_phaseH_I (n := ⊤)).continuous.comp ?_))
    exact (continuous_const.sub (continuous_id.mul continuous_const)).sub continuous_const
  obtain ⟨ω, hω_mem, hω_zero⟩ : ∃ ω ∈ Set.Icc lo hi, setIInPhaseRes ω = 0 := by
    rcases hsign with h1 | h2
    · exact intermediate_value_Icc hlohi hcont.continuousOn h1
    · exact intermediate_value_Icc' hlohi hcont.continuousOn ⟨h2.2, h2.1⟩
  have hlock : IsMLLockedState morrisLecarSetI 90 phaseH_I ω 0 :=
    (setIInPhaseRes_eq_zero_iff ω).mp hω_zero
  have hdiff : DifferentiableAt ℝ phaseH_I
      (0 - ω * (morrisLecarSetI.ε * morrisLecarSetI.Ω * 90) - morrisLecarSetI.Ω * 90) :=
    (contDiff_phaseH_I (n := ⊤)).differentiable (by decide) _
  have hΩ_pos : 0 < morrisLecarSetI.Ω := by norm_num [morrisLecarSetI_omega]
  have hη_pos : 0 < morrisLecarSetI.ε * morrisLecarSetI.Ω * 90 := by
    norm_num [morrisLecarSetI_eps, morrisLecarSetI_omega]
  have hrem := remark_3_2_inPhase_antiPhase_stability (Or.inl rfl) periodic_phaseH_I
    hdiff hΩ_pos hη_pos
  exact ⟨ω, hω_mem, hlock, hrem.2.1.mpr, hrem.2.2.mpr⟩

private def setIThetaQ (ω : ℚ) : ℚ :=
  0 - ω * ((5 / 100) * (2632 / 10000) * 90) - (2632 / 10000) * 90

private theorem setIThetaQ_coe (ω : ℚ) :
    (setIThetaQ ω : ℝ) =
      0 - (ω : ℝ) * (morrisLecarSetI.ε * morrisLecarSetI.Ω * 90) - morrisLecarSetI.Ω * 90 := by
  simp only [setIThetaQ, morrisLecarSetI_eps, morrisLecarSetI_omega]; push_cast; rfl

private theorem abs_phaseH_IDeriv_on_Icc_le {lo hi δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (hwidth_q : hi - lo ≤ 1 / 8)
    (htrig : TrigBoxQ (setIThetaQ ((lo + hi) / 2)) m r δ₀ c s) :
    ∀ ω ∈ Set.Icc (lo : ℝ) (hi : ℝ),
      |deriv phaseH_I
        (0 - ω * (morrisLecarSetI.ε * morrisLecarSetI.Ω * 90) - morrisLecarSetI.Ω * 90) -
        (phaseH_IDerivPolyQ c s : ℝ)| ≤ 7 / 5 := by
  intro ω hω; rw [deriv_phaseH_I_eq]
  set mid : ℝ := (((lo + hi) / 2 : ℚ) : ℝ)
  set η : ℝ := morrisLecarSetI.ε * morrisLecarSetI.Ω * 90
  set θ₀ : ℝ := (setIThetaQ ((lo + hi) / 2) : ℝ)
  set θ : ℝ := 0 - ω * η - morrisLecarSetI.Ω * 90
  have hev := phaseH_IDeriv_eval_bound htrig
  have hmvt := phaseH_IDeriv_sub_le θ θ₀
  have hwidth : (hi : ℝ) - (lo : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hwidth_q; push_cast at h; exact h
  have hmid_eq : mid = ((lo : ℝ) + (hi : ℝ)) / 2 := by dsimp [mid]; push_cast; rfl
  have hω_mid : |ω - mid| ≤ 1 / 16 := by
    rw [hmid_eq, abs_le]; constructor <;> linarith [hω.1, hω.2]
  have hθ_diff : |θ - θ₀| ≤ 3 / 32 := by
    have hθ₀_eq : θ₀ = 0 - mid * η - morrisLecarSetI.Ω * 90 := by
      dsimp [θ₀, mid, η]; exact setIThetaQ_coe ((lo + hi) / 2)
    rw [show θ - θ₀ = -η * (ω - mid) by rw [hθ₀_eq]; dsimp [θ]; ring, abs_mul, abs_neg]
    have hη_le : |η| ≤ 3 / 2 := by norm_num [η, morrisLecarSetI_eps, morrisLecarSetI_omega]
    calc |η| * |ω - mid| ≤ (3 / 2) * (1 / 16) := by gcongr
      _ = 3 / 32 := by norm_num
  have t1 := abs_sub_le (phaseH_IDeriv θ) (phaseH_IDeriv θ₀) (phaseH_IDerivPolyQ c s : ℝ)
  linarith

private theorem setIInPhaseRes_neg_of_approx {ω δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ (setIThetaQ ω) m r δ₀ c s)
    (hres_q : ω - (10000 / 2632) * phaseH_IPolyQ c s ≤ -1 / 10) :
    setIInPhaseRes (ω : ℝ) ≤ 0 := by
  set θ : ℝ := (setIThetaQ ω : ℝ)
  have hev : |phaseH_I θ - (phaseH_IPolyQ c s : ℝ)| ≤ 5 / 10 ^ 4 :=
    phaseH_I_eval_bound htrig
  rw [setIInPhaseRes, ← setIThetaQ_coe ω]
  change (ω : ℝ) - (1 / morrisLecarSetI.Ω) * phaseH_I θ ≤ 0
  have hres : (ω : ℝ) - (1 / morrisLecarSetI.Ω) * (phaseH_IPolyQ c s : ℝ) ≤ -1 / 10 := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hres_q; push_cast at hq
    have hΩ : (1 / morrisLecarSetI.Ω : ℝ) = 10000 / 2632 := by
      norm_num [morrisLecarSetI_omega]
    rwa [hΩ]
  have hΩ_pos : (0 : ℝ) < 1 / morrisLecarSetI.Ω := by norm_num [morrisLecarSetI_omega]
  have hev' : (phaseH_IPolyQ c s : ℝ) - phaseH_I θ ≤ 5 / 10 ^ 4 :=
    (abs_le.mp (abs_sub_comm (phaseH_I θ) (phaseH_IPolyQ c s : ℝ) ▸ hev)).2
  have h1 := mul_le_mul_of_nonneg_left hev' hΩ_pos.le
  have h2 : (1 / morrisLecarSetI.Ω) * (5 / 10 ^ 4 : ℝ) ≤ 1 / 100 := by
    norm_num [morrisLecarSetI_omega]
  linarith

private theorem setIInPhaseRes_pos_of_approx {ω δ₀ c s : ℚ} {m : ℤ} {r : Fin 4}
    (htrig : TrigBoxQ (setIThetaQ ω) m r δ₀ c s)
    (hres_q : 1 / 10 ≤ ω - (10000 / 2632) * phaseH_IPolyQ c s) :
    0 ≤ setIInPhaseRes (ω : ℝ) := by
  set θ : ℝ := (setIThetaQ ω : ℝ)
  have hev : |phaseH_I θ - (phaseH_IPolyQ c s : ℝ)| ≤ 5 / 10 ^ 4 :=
    phaseH_I_eval_bound htrig
  rw [setIInPhaseRes, ← setIThetaQ_coe ω]
  change 0 ≤ (ω : ℝ) - (1 / morrisLecarSetI.Ω) * phaseH_I θ
  have hres : (1 / 10 : ℝ) ≤ (ω : ℝ) - (1 / morrisLecarSetI.Ω) * (phaseH_IPolyQ c s : ℝ) := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hres_q; push_cast at hq
    have hΩ : (1 / morrisLecarSetI.Ω : ℝ) = 10000 / 2632 := by
      norm_num [morrisLecarSetI_omega]
    rwa [hΩ]
  have hΩ_pos : (0 : ℝ) < 1 / morrisLecarSetI.Ω := by norm_num [morrisLecarSetI_omega]
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hev).2 hΩ_pos.le
  have h2 : (1 / morrisLecarSetI.Ω) * (5 / 10 ^ 4 : ℝ) ≤ 1 / 100 := by
    norm_num [morrisLecarSetI_omega]
  linarith

private theorem setI_branch_stable (lo_out hi_out lo hi : ℚ)
    (m₁ : ℤ) (r₁ : Fin 4) (δ₁ c₁ s₁ : ℚ)
    (m₂ : ℤ) (r₂ : Fin 4) (δ₂ c₂ s₂ : ℚ)
    (mm : ℤ) (rm : Fin 4) (δm cm sm : ℚ)
    (hsub : lo_out ≤ lo ∧ hi ≤ hi_out := by norm_num)
    (hlohi : lo ≤ hi := by norm_num) (hw : hi - lo ≤ 1 / 8 := by norm_num)
    (ht1 : TrigBoxQ (setIThetaQ lo) m₁ r₁ δ₁ c₁ s₁ := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hr1 : lo - (10000 / 2632) * phaseH_IPolyQ c₁ s₁ ≤ -1 / 10 := by
      norm_num [phaseH_IPolyQ, fourHarmonicPolyQ])
    (ht2 : TrigBoxQ (setIThetaQ hi) m₂ r₂ δ₂ c₂ s₂ := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hr2 : 1 / 10 ≤ hi - (10000 / 2632) * phaseH_IPolyQ c₂ s₂ := by
      norm_num [phaseH_IPolyQ, fourHarmonicPolyQ])
    (htm : TrigBoxQ (setIThetaQ ((lo + hi) / 2)) mm rm δm cm sm := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hdm : (2 : ℚ) ≤ phaseH_IDerivPolyQ cm sm := by
      norm_num [phaseH_IDerivPolyQ, fourHarmonicDerivPolyQ]) :
    let η := morrisLecarSetI.ε * morrisLecarSetI.Ω * 90
    ∃ ω ∈ Set.Icc (lo_out : ℝ) (hi_out : ℝ),
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω 0 ∧
      Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω 0)
        (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω 0) η := by
  obtain ⟨ω, hω_mem, hlock, hstab, _⟩ := exists_setI_inPhase_branch (lo : ℝ) (hi : ℝ)
    (Rat.cast_le.mpr hlohi)
    (Or.inl ⟨setIInPhaseRes_neg_of_approx ht1 hr1, setIInPhaseRes_pos_of_approx ht2 hr2⟩)
  have hbd := (abs_le.mp (abs_phaseH_IDeriv_on_Icc_le hw htm ω hω_mem)).1
  have hdmR : (2 : ℝ) ≤ (phaseH_IDerivPolyQ cm sm : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hdm; push_cast at h; exact h
  have hloR : (lo_out : ℝ) ≤ (lo : ℝ) := Rat.cast_le.mpr hsub.1
  have hhiR : (hi : ℝ) ≤ (hi_out : ℝ) := Rat.cast_le.mpr hsub.2
  exact ⟨ω, ⟨hloR.trans hω_mem.1, hω_mem.2.trans hhiR⟩, hlock, hstab (by linarith)⟩

private theorem setI_branch_unstable (lo_out hi_out lo hi : ℚ)
    (m₁ : ℤ) (r₁ : Fin 4) (δ₁ c₁ s₁ : ℚ)
    (m₂ : ℤ) (r₂ : Fin 4) (δ₂ c₂ s₂ : ℚ)
    (mm : ℤ) (rm : Fin 4) (δm cm sm : ℚ)
    (hsub : lo_out ≤ lo ∧ hi ≤ hi_out := by norm_num)
    (hlohi : lo ≤ hi := by norm_num) (hw : hi - lo ≤ 1 / 8 := by norm_num)
    (ht1 : TrigBoxQ (setIThetaQ lo) m₁ r₁ δ₁ c₁ s₁ := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hr1 : 1 / 10 ≤ lo - (10000 / 2632) * phaseH_IPolyQ c₁ s₁ := by
      norm_num [phaseH_IPolyQ, fourHarmonicPolyQ])
    (ht2 : TrigBoxQ (setIThetaQ hi) m₂ r₂ δ₂ c₂ s₂ := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hr2 : hi - (10000 / 2632) * phaseH_IPolyQ c₂ s₂ ≤ -1 / 10 := by
      norm_num [phaseH_IPolyQ, fourHarmonicPolyQ])
    (htm : TrigBoxQ (setIThetaQ ((lo + hi) / 2)) mm rm δm cm sm := by
      norm_num [TrigBoxQ, setIThetaQ, reducedCosPolyQ, reducedSinPolyQ, abs_neg, abs_of_pos])
    (hdm : phaseH_IDerivPolyQ cm sm ≤ -2 := by
      norm_num [phaseH_IDerivPolyQ, fourHarmonicDerivPolyQ]) :
    let η := morrisLecarSetI.ε * morrisLecarSetI.Ω * 90
    ∃ ω ∈ Set.Icc (lo_out : ℝ) (hi_out : ℝ),
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω 0 ∧
      ∃ x : ℝ, 0 < x ∧
        charQuasipoly
          (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω 0)
          (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω 0) η (x : ℂ) = 0 := by
  obtain ⟨ω, hω_mem, hlock, _, hunstab⟩ := exists_setI_inPhase_branch (lo : ℝ) (hi : ℝ)
    (Rat.cast_le.mpr hlohi)
    (Or.inr ⟨setIInPhaseRes_pos_of_approx ht1 hr1, setIInPhaseRes_neg_of_approx ht2 hr2⟩)
  have hbd := (abs_le.mp (abs_phaseH_IDeriv_on_Icc_le hw htm ω hω_mem)).2
  have hdmR : (phaseH_IDerivPolyQ cm sm : ℝ) ≤ -2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hdm; push_cast at h; exact h
  have hloR : (lo_out : ℝ) ≤ (lo : ℝ) := Rat.cast_le.mpr hsub.1
  have hhiR : (hi : ℝ) ≤ (hi_out : ℝ) := Rat.cast_le.mpr hsub.2
  exact ⟨ω, ⟨hloR.trans hω_mem.1, hω_mem.2.trans hhiR⟩, hlock, hunstab (by linarith)⟩

/-- For dimensionless Morris--Lecar Parameter Set I ($\Omega = 0.2632$, $\varepsilon = 0.05$)
at delay $\tau = 90$, there exist at least four distinct in-phase collective frequencies
$\omega_1^* < \omega_2^* < \omega_3^* < \omega_4^*$ located in $[-3.9, -3.65]$,
$[-2.5, -2.25]$, $[1.05, 1.25]$, and $[3.1, 3.35]$ respectively, alternating between
spectral stability ($\omega_1^*, \omega_3^*$) and spectral instability with a strictly
positive real characteristic root ($\omega_2^*, \omega_4^*$). -/
theorem setI_tau90_inPhase_alternating_solutions :
    let η := morrisLecarSetI.ε * morrisLecarSetI.Ω * 90
    ∃ ω₁ ω₂ ω₃ ω₄ : ℝ,
      ω₁ ∈ Set.Icc (-39 / 10 : ℝ) (-365 / 100) ∧
      ω₂ ∈ Set.Icc (-5 / 2 : ℝ) (-9 / 4) ∧
      ω₃ ∈ Set.Icc (21 / 20 : ℝ) (5 / 4) ∧
      ω₄ ∈ Set.Icc (31 / 10 : ℝ) (67 / 20) ∧
      ω₁ < ω₂ ∧ ω₂ < ω₃ ∧ ω₃ < ω₄ ∧
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω₁ 0 ∧
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω₂ 0 ∧
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω₃ 0 ∧
      IsMLLockedState morrisLecarSetI 90 phaseH_I ω₄ 0 ∧
      Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω₁ 0)
        (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω₁ 0) η ∧
      (∃ x : ℝ, 0 < x ∧
        charQuasipoly
          (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω₂ 0)
          (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω₂ 0) η (x : ℂ) = 0) ∧
      Dynamics.IsSpectrallyStableDelayedPair
        (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω₃ 0)
        (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω₃ 0) η ∧
      (∃ x : ℝ, 0 < x ∧
        charQuasipoly
          (couplingSlopeA morrisLecarSetI.Ω η 90 phaseH_I ω₄ 0)
          (couplingSlopeB morrisLecarSetI.Ω η 90 phaseH_I ω₄ 0) η (x : ℂ) = 0) := by
  obtain ⟨ω₁, hω₁, hlock₁, hstab₁⟩ := setI_branch_stable
    (-39 / 10) (-365 / 100) (-96 / 25) (-93 / 25)
    (-3) 0 (-2903481 / 10000000) (14971 / 15625) (-143143 / 500000)
    (-3) 0 (-4324761 / 10000000) (907931 / 1000000) (-5239 / 12500)
    (-3) 0 (-3614121 / 10000000) (467699 / 500000) (-70719 / 200000)
  obtain ⟨ω₂, hω₂, hlock₂, hunstab₂⟩ := setI_branch_unstable
    (-5 / 2) (-9 / 4) (-49 / 20) (-233 / 100)
    (-4) 3 (-1829339 / 5000000) (-1118 / 3125) (-466907 / 500000)
    (-4) 3 (-2539979 / 5000000) (-486427 / 1000000) (-873721 / 1000000)
    (-4) 3 (-2184659 / 5000000) (-211581 / 500000) (-453027 / 500000)
  obtain ⟨ω₃, hω₃, hlock₃, hstab₃⟩ := setI_branch_stable
    (21 / 20) (5 / 4) (109 / 100) (121 / 100)
    (-4) 0 (384363 / 2500000) (247051 / 250000) (7657 / 50000)
    (-4) 0 (29043 / 2500000) (999933 / 1000000) (11617 / 1000000)
    (-4) 0 (206703 / 2500000) (124573 / 125000) (82587 / 1000000)
  obtain ⟨ω₄, hω₄, hlock₄, hunstab₄⟩ := setI_branch_unstable
    (31 / 10) (67 / 20) (63 / 20) (327 / 100)
    (-5) 3 (-894153 / 1250000) (-655861 / 1000000) (-2359 / 3125)
    (-5) 2 (7133459 / 10000000) (-30247 / 40000) (-654367 / 1000000)
    (-5) 2 (7844099 / 10000000) (-353901 / 500000) (-706407 / 1000000)
  push_cast at hω₁ hω₂ hω₃ hω₄
  exact ⟨ω₁, ω₂, ω₃, ω₄, hω₁, hω₂, hω₃, hω₄,
    by linarith [hω₁.2, hω₂.1], by linarith [hω₂.2, hω₃.1], by linarith [hω₃.2, hω₄.1],
    hlock₁, hlock₂, hlock₃, hlock₄, hstab₁, hunstab₂, hstab₃, hunstab₄⟩

end Papers.arxiv_1910_03435
