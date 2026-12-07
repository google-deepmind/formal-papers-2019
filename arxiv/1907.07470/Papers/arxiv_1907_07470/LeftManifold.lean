module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Siemer, Ivan Ovsyannikov, Jens D. M.
   Rademacher, "Inhomogeneous domain walls in spintronic nanowires", arXiv:1907.07470,
   https://arxiv.org/abs/1907.07470v2, DOI: https://doi.org/10.1088/1361-6544/ab6f4e. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_1907_07470.LeftPerron
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Left Unstable Manifold $W^0_u$ via Banach IFT (`arXiv:1907.07470`)

This module proves the $C^\infty$ local unstable manifold theorem for `E0Saddle` near the
unperturbed homogeneous domain wall `homDWProfile μ₀ 1` on $(-\infty, 0]$ via the Banach
implicit function theorem (`ContDiffAt.implicitFunction`), proves Perron fixed-point
characterization and local uniqueness on `LeftBCF3`, and establishes the exact parameter
variational integral formula `fderiv_leftManifoldSol_pq_apply`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.leftManifoldW`, `leftManifoldSol`: $C^\infty$ Banach implicit
  perturbation and unstable-manifold trajectory on $(-\infty, 0]$.
* `Papers.arxiv_1907_07470.contDiffAt_leftManifoldW`, `contDiffAt_leftManifoldSol`,
  `leftManifoldSol_baseParam7`, `leftManifoldSol_zero_theta`, `leftManifoldSol_hasDerivWithinAt`,
  `leftManifoldSol_theta_mem_Ioo`: $C^\infty$ regularity, normalization, ODE solving, and strip
  invariance.
* `Papers.arxiv_1907_07470.leftManifoldW_eq_perron_pt`, `leftManifoldW_unique_of_solve`,
  `fderiv_leftManifoldSol_pq_apply`: Perron residual equation, uniqueness, and exact parameter
  variational integral formula.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction

/-! ### 2. $C^\infty$ Left Unstable Manifold via Banach Implicit Function Theorem -/

private noncomputable def prCcp : Param7 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
private noncomputable def prAlpha : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
private noncomputable def prBeta : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
private noncomputable def prH : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
private noncomputable def prMu : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))))
private noncomputable def prS : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))))
private noncomputable def prOmega : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))))

private noncomputable def constLeftBCFCLM : ℝ →L[ℝ] LeftBCF :=
  LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const (Set.Iic (0 : ℝ))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ (BoundedContinuousFunction.norm_const_le x).trans_eq (one_mul _).symm

private lemma constLeftBCFCLM_apply (c : ℝ) (ξ : Set.Iic (0 : ℝ)) :
    constLeftBCFCLM c ξ = c := rfl

private noncomputable def θ₀BCF (κ₀ : ℝ) : LeftBCF :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : Set.Iic (0 : ℝ) ↦ 2 * Real.arctan (Real.exp (κ₀ * ξ.1)))
    (by fun_prop) Real.pi fun ξ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      linarith [abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (Real.exp (κ₀ * ξ.1))).le,
        (Real.arctan_lt_pi_div_two (Real.exp (κ₀ * ξ.1))).le⟩]

private lemma θ₀BCF_apply (κ₀ : ℝ) (ξ : Set.Iic (0 : ℝ)) :
    θ₀BCF κ₀ ξ = 2 * Real.arctan (Real.exp (κ₀ * ξ.1)) := rfl

private noncomputable def uRefBCF (κ₀ : ℝ) (P : Param7) : LeftBCF3 :=
  (θ₀BCF κ₀, constLeftBCFCLM (E0Saddle P).2.1, constLeftBCFCLM (E0Saddle P).2.2)

private lemma contDiffAt_uRefBCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uRefBCF (Real.sqrt (-μ₀))) (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hE := contDiffAt_E0Saddle hα₀ hμ₀ hs₀
  exact contDiffAt_const.prodMk
    ((constLeftBCFCLM.contDiff.contDiffAt.comp _ hE.snd.fst).prodMk
      (constLeftBCFCLM.contDiff.contDiffAt.comp _ hE.snd.snd))

private noncomputable def coherent2BCF (μ₀ : ℝ) (P : Param7) (w : LeftBCF3) : LeftBCF3 :=
  let κ₀ := Real.sqrt (-μ₀); let u := uRefBCF κ₀ P + w
  let sθ := bcfMap Real.sin Real.continuous_sin u.1
  let cθ := bcfMap Real.cos Real.continuous_cos u.1
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (θ₀BCF κ₀)
  (sθ * u.2.1 - κ₀ • sθ₀,
   constLeftBCFCLM (P.2.2.2.1 - P.2.2.2.2.2.2) - (P.2.1 * P.2.2.2.2.2.1) • u.2.1 +
     P.2.2.2.2.2.1 • u.2.2 - (u.2.1 ^ 2 - u.2.2 ^ 2 + constLeftBCFCLM P.2.2.2.2.1) * cθ,
   constLeftBCFCLM (P.2.1 * P.2.2.2.2.2.2) - P.2.2.1 • bcfInvOneAdd (P.1 • cθ) -
     P.2.2.2.2.2.1 • u.2.1 - (P.2.1 * P.2.2.2.2.2.1) • u.2.2 -
     (2 : ℝ) • (u.2.1 * u.2.2 * cθ))

private lemma norm_bcfCos_le_one (f : LeftBCF) : ‖bcfMap Real.cos Real.continuous_cos f‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun ξ ↦ by
    simpa [bcfMap_apply, Real.norm_eq_abs] using Real.abs_cos_le_one (f ξ)

private lemma coherent2BCF_base {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    coherent2BCF μ₀ (baseParam7 α₀ β₀ h₀ μ₀) 0 = 0 := by
  obtain ⟨hrel1, hrel2, hrel3⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  have hE := E0Saddle_baseParam7 hα₀ hμ₀ hs₀
  have hinv0 : ∀ ξ : Set.Iic (0 : ℝ), bcfInvOneAdd (0 : LeftBCF) ξ = 1 := fun ξ ↦ by
    simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Iic (0 : ℝ)) (u := 0) (by simp) ξ
  dsimp only [coherent2BCF, uRefBCF]; rw [hE, baseParam7_apply]
  refine Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
      (BoundedContinuousFunction.ext fun ξ ↦ ?_))
  · simp [bcfMap_apply, constLeftBCFCLM_apply]; ring
  · simp only [add_zero, bcfMap_apply, constLeftBCFCLM_apply, sub_apply, add_apply, mul_apply,
      smul_apply, smul_eq_mul, Prod.snd_zero, Prod.fst_zero, zero_apply, sq, mul_zero, sub_zero,
      add_zero]
    linear_combination hrel1 - Real.cos (θ₀BCF (Real.sqrt (-μ₀)) ξ) * hrel3
  · simp only [add_zero, bcfMap_apply, constLeftBCFCLM_apply, zero_smul, hinv0, sub_apply,
      smul_apply, mul_apply, smul_eq_mul, Prod.snd_zero, zero_apply, mul_one, mul_zero, sub_zero]
    linear_combination hrel2

private lemma evalLeft3_coherent2BCF (μ₀ : ℝ) {P : Param7}
    (hccp : |P.1| < 1) (w : LeftBCF3) {ξ : ℝ} (hξ : ξ ≤ 0) :
    evalLeft3 (coherent2BCF μ₀ P w) ξ =
      coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (evalLeft3 (uRefBCF (Real.sqrt (-μ₀)) P + w) ξ) -
      (Real.sqrt (-μ₀) * Real.sin (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * ξ))), 0, 0) := by
  set u := uRefBCF (Real.sqrt (-μ₀)) P + w
  have hn : ‖P.1 • bcfMap Real.cos Real.continuous_cos u.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg P.1) (norm_bcfCos_le_one u.1)).trans_lt hccp
  have hinv := bcfInvOneAdd_apply_of_norm_lt_one hn (clampIic ξ)
  simp only [evalLeft3_apply, coherent2BCF, sub_apply, add_apply, mul_apply, smul_apply,
    pow_apply]
  rw [hinv]
  ext <;> simp only [coherent2Field_apply, u, uRefBCF, add_apply, smul_apply, bcfMap_apply,
    constLeftBCFCLM_apply, θ₀BCF_apply, clampIic_apply, min_eq_left hξ, div_eq_mul_inv,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring

private noncomputable def leftLinCLM (α₀ s₀ κ₀ : ℝ) : LeftBCF3 →L[ℝ] LeftBCF3 :=
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (θ₀BCF κ₀)
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (θ₀BCF κ₀)
  let mcθ₀ := ContinuousLinearMap.mul ℝ LeftBCF cθ₀
  let msθ₀ := ContinuousLinearMap.mul ℝ LeftBCF sθ₀
  let ma := ContinuousLinearMap.mul ℝ LeftBCF (constLeftBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  let π₁ := ContinuousLinearMap.fst ℝ LeftBCF (LeftBCF × LeftBCF)
  let π₂ := (ContinuousLinearMap.fst ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  let π₃ := (ContinuousLinearMap.snd ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  ((κ₀ • mcθ₀).comp π₁ + msθ₀.comp π₂).prod
    ((-(ma.comp π₂) + s₀ • π₃).prod (-(s₀ • π₂) - ma.comp π₃))

private lemma evalLeft3_leftLinCLM (α₀ s₀ κ₀ : ℝ) (w : LeftBCF3) {ξ : ℝ} (hξ : ξ ≤ 0) :
    evalLeft3 (leftLinCLM α₀ s₀ κ₀ w) ξ = leftLinMat α₀ s₀ κ₀ ξ (evalLeft3 w ξ) := by
  ext <;> simp [evalLeft3_apply, leftLinCLM, leftLinMat_apply, clampIic_apply, min_eq_left hξ,
    ContinuousLinearMap.mul_apply', constLeftBCFCLM_apply, θ₀BCF_apply] <;> ring

private noncomputable def forCLM (α₀ β₀ s₀ Ω₀ κ₀ : ℝ) : Param7 →L[ℝ] LeftBCF3 :=
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (θ₀BCF κ₀)
  let mcθ₀ := ContinuousLinearMap.mul ℝ LeftBCF cθ₀
  let f2 := constLeftBCFCLM.comp prH - constLeftBCFCLM.comp prOmega -
    (s₀ * κ₀) • (constLeftBCFCLM.comp prAlpha) - (α₀ * κ₀) • (constLeftBCFCLM.comp prS) -
    mcθ₀.comp (constLeftBCFCLM.comp prMu)
  let f3 := Ω₀ • (constLeftBCFCLM.comp prAlpha) + α₀ • (constLeftBCFCLM.comp prOmega) -
    constLeftBCFCLM.comp prBeta + β₀ • (mcθ₀.comp (constLeftBCFCLM.comp prCcp)) -
    κ₀ • (constLeftBCFCLM.comp prS)
  (0 : Param7 →L[ℝ] LeftBCF).prod (f2.prod f3)

private lemma forCLM_eval_pq (α₀ β₀ s₀ Ω₀ κ₀ : ℝ) (ΔP : Param7) {τ : ℝ} (hτ : τ ≤ 0) :
    ((forCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP).2.1 ⟨τ, hτ⟩, (forCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP).2.2 ⟨τ, hτ⟩) =
      varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP := by
  simp only [forCLM, varForcingPQ_apply, prCcp, prAlpha, prBeta, prH, prMu, prS, prOmega,
    constLeftBCFCLM_apply, bcfMap_apply, θ₀BCF_apply, ContinuousLinearMap.prod_apply,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', mul_apply, smul_eq_mul, cos_two_arctan_exp,
    show 2 * (κ₀ * τ) = 2 * κ₀ * τ by ring]
  ext <;> simp; ring

private lemma contDiffAt_coherent2BCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun pw : Param7 × LeftBCF3 ↦ coherent2BCF μ₀ pw.1 pw.2)
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hu : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun pw : Param7 × LeftBCF3 ↦ uRefBCF (Real.sqrt (-μ₀)) pw.1 + pw.2) (P₀, 0) :=
    ((contDiffAt_uRefBCF hα₀ hμ₀ hs₀).comp (P₀, 0) contDiffAt_fst).add contDiffAt_snd
  have hsθ := (contDiff_bcfMap Real.contDiff_sin).contDiffAt.comp (P₀, 0) hu.fst
  have hcθ := (contDiff_bcfMap Real.contDiff_cos).contDiffAt.comp (P₀, 0) hu.fst
  have hc (L : Param7 →L[ℝ] ℝ) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun pw : Param7 × LeftBCF3 ↦ L pw.1) (P₀, 0) :=
    L.contDiff.contDiffAt.comp (P₀, 0) contDiffAt_fst
  have hinv := cdAt_comp ((hc prCcp).smul hcθ) contDiffAt_bcfInvOneAdd
    (by change prCcp P₀ • bcfMap Real.cos Real.continuous_cos (uRefBCF _ P₀ + 0).1 = 0
        rw [show prCcp P₀ = 0 by simp [P₀, prCcp], zero_smul])
  have hclm (r : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) constLeftBCFCLM r :=
    constLeftBCFCLM.contDiff.contDiffAt
  dsimp only [coherent2BCF]
  exact ((hsθ.mul hu.snd.fst).sub contDiffAt_const).prodMk
    ((((((hclm _).comp _ ((hc prH).sub (hc prOmega))).sub
        (((hc prAlpha).mul (hc prS)).smul hu.snd.fst)).add ((hc prS).smul hu.snd.snd)).sub
      ((((hu.snd.fst.pow 2).sub (hu.snd.snd.pow 2)).add
        ((hclm _).comp _ (hc prMu))).mul hcθ)).prodMk
      ((((((hclm _).comp _ ((hc prAlpha).mul (hc prOmega))).sub ((hc prBeta).smul hinv)).sub
        ((hc prS).smul hu.snd.fst)).sub (((hc prAlpha).mul (hc prS)).smul hu.snd.snd)).sub
        (((hu.snd.fst.mul hu.snd.snd).mul hcθ).const_smul (2 : ℝ))))

private noncomputable def dCoherent2P (α₀ β₀ h₀ μ₀ : ℝ) : Param7 →L[ℝ] LeftBCF3 :=
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let Ω₀ := omega0Param α₀ β₀ h₀; let P₀ := baseParam7 α₀ β₀ h₀ μ₀
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (θ₀BCF κ₀)
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (θ₀BCF κ₀)
  let msθ₀ := ContinuousLinearMap.mul ℝ LeftBCF sθ₀
  let ma := ContinuousLinearMap.mul ℝ LeftBCF (constLeftBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  let dP2 := constLeftBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (E0Saddle P).2.1) P₀)
  let dP3 := constLeftBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (E0Saddle P).2.2) P₀)
  let π₂ := (ContinuousLinearMap.fst ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  let π₃ := (ContinuousLinearMap.snd ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  (msθ₀.comp dP2).prod
    ((π₂.comp (forCLM α₀ β₀ s₀ Ω₀ κ₀) - ma.comp dP2 + s₀ • dP3).prod
      (π₃.comp (forCLM α₀ β₀ s₀ Ω₀ κ₀) - s₀ • dP2 - ma.comp dP3))

private lemma hasFDerivAt_bcfInvOneAdd_zero :
    HasFDerivAt (bcfInvOneAdd (X := Set.Iic (0 : ℝ))) (-ContinuousLinearMap.id ℝ LeftBCF) 0 := by
  have h0 : bcfInvOneAdd (X := Set.Iic (0 : ℝ)) 0 = 1 := BoundedContinuousFunction.ext fun x ↦ by
    simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Iic (0 : ℝ)) (u := 0) (by simp) x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : LeftBCF)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hc two_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_half : ‖h‖ < 1 / 2 := hh.trans_le (min_le_left _ _)
  have h2h : 2 * ‖h‖ ≤ c := by
    linarith [(lt_div_iff₀ two_pos).mp (hh.trans_le (min_le_right _ _))]
  have hbd : ‖bcfInvOneAdd (0 + h) - bcfInvOneAdd 0 - (-ContinuousLinearMap.id ℝ LeftBCF) h‖ ≤
      2 * ‖h‖ ^ 2 := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    have hhx : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
    have hpos : 0 < 1 + h x := by linarith [(abs_le.mp hhx).1]
    have hinv := bcfInvOneAdd_apply_of_norm_lt_one (hh_half.trans (by norm_num)) x
    simp only [zero_add, h0, sub_apply, FunLike.coe_one, Pi.one_apply,
      neg_apply, ContinuousLinearMap.id_apply, hinv, Real.norm_eq_abs]
    have heq : (1 + h x)⁻¹ - 1 - -h x = (h x) ^ 2 * (1 + h x)⁻¹ := by
      field_simp [hpos.ne']; ring
    rw [heq, abs_mul, abs_pow, abs_inv, abs_of_pos hpos]
    have hinv2 : (1 + h x)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith [(abs_le.mp hhx).1]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhx 2) hinv2 (by positivity)
      (by positivity)).trans_eq (mul_comm _ 2)
  exact hbd.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2h (norm_nonneg h))

private lemma hasFDerivAt_coherent2BCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ coherent2BCF μ₀ pw.1 pw.2)
      ((dCoherent2P α₀ β₀ h₀ μ₀).comp (ContinuousLinearMap.fst ℝ Param7 LeftBCF3) +
        (leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).comp
          (ContinuousLinearMap.snd ℝ Param7 LeftBCF3))
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  set s₀ := s0Param α₀ β₀ h₀ μ₀; set Ω₀ := omega0Param α₀ β₀ h₀
  obtain ⟨_, _, hκ_sq⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  have hE0 := E0Saddle_baseParam7 hα₀ hμ₀ hs₀
  have hdE := (contDiffAt_E0Saddle hα₀ hμ₀ hs₀).differentiableAt (by simp)
  set dP2 := constLeftBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (E0Saddle P).2.1) P₀)
  set dP3 := constLeftBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (E0Saddle P).2.2) P₀)
  set F1 := ContinuousLinearMap.fst ℝ Param7 LeftBCF3
  set F2 := ContinuousLinearMap.snd ℝ Param7 LeftBCF3
  set w₁ := (ContinuousLinearMap.fst ℝ LeftBCF (LeftBCF × LeftBCF)).comp F2
  set π₂ := (ContinuousLinearMap.fst ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  set π₃ := (ContinuousLinearMap.snd ℝ LeftBCF LeftBCF).comp
    (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))
  set w₂ := π₂.comp F2; set w₃ := π₃.comp F2
  set cθ₀ := bcfMap Real.cos Real.continuous_cos (θ₀BCF κ₀)
  set sθ₀ := bcfMap Real.sin Real.continuous_sin (θ₀BCF κ₀)
  set mcθ₀ := ContinuousLinearMap.mul ℝ LeftBCF cθ₀
  set msθ₀ := ContinuousLinearMap.mul ℝ LeftBCF sθ₀
  set ma := ContinuousLinearMap.mul ℝ LeftBCF (constLeftBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  have hu₁ : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ (uRefBCF κ₀ pw.1 + pw.2).1) w₁ (P₀, 0) :=
    ((hasFDerivAt_const (θ₀BCF κ₀) (P₀, 0)).add w₁.hasFDerivAt).congr_fderiv (zero_add w₁)
  have hu₂ : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦
      (uRefBCF κ₀ pw.1 + pw.2).2.1) (dP2.comp F1 + w₂) (P₀, 0) :=
    (((constLeftBCFCLM.hasFDerivAt.comp P₀ hdE.snd.fst.hasFDerivAt).comp
      (P₀, 0) F1.hasFDerivAt).add w₂.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hu₃ : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦
      (uRefBCF κ₀ pw.1 + pw.2).2.2) (dP3.comp F1 + w₃) (P₀, 0) :=
    (((constLeftBCFCLM.hasFDerivAt.comp P₀ hdE.snd.snd.hasFDerivAt).comp
      (P₀, 0) F1.hasFDerivAt).add w₃.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hu1_eq : (uRefBCF κ₀ (P₀, 0).1 + (P₀, 0).2).1 = θ₀BCF κ₀ := by simp [uRefBCF]
  have hu2_eq : (uRefBCF κ₀ (P₀, 0).1 + (P₀, 0).2).2.1 = constLeftBCFCLM κ₀ := by
    dsimp [uRefBCF]; rw [hE0]; simp [κ₀]
  have hu3_eq : (uRefBCF κ₀ (P₀, 0).1 + (P₀, 0).2).2.2 = 0 := by
    dsimp [uRefBCF]; rw [hE0]; simp
  have hsθ : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦
      bcfMap Real.sin Real.continuous_sin (uRefBCF κ₀ pw.1 + pw.2).1) (mcθ₀.comp w₁) (P₀, 0) := by
    refine ((hu1_eq ▸ hasFDerivAt_bcfMap Real.contDiff_sin (θ₀BCF κ₀)).comp
      (P₀, 0) hu₁).congr_fderiv ?_
    rw [hu1_eq]; congr 2; refine BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [cθ₀, bcfMap_apply, show deriv Real.sin = Real.cos from
      funext fun x ↦ (Real.hasDerivAt_sin x).deriv]
  have hcθ : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦
      bcfMap Real.cos Real.continuous_cos (uRefBCF κ₀ pw.1 + pw.2).1)
      ((-msθ₀).comp w₁) (P₀, 0) := by
    refine ((hu1_eq ▸ hasFDerivAt_bcfMap Real.contDiff_cos (θ₀BCF κ₀)).comp
      (P₀, 0) hu₁).congr_fderiv ?_
    rw [hu1_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [msθ₀, sθ₀, bcfMap_apply, ContinuousLinearMap.mul_apply',
      show deriv Real.cos = fun x ↦ -Real.sin x from
        funext fun x ↦ (Real.hasDerivAt_cos x).deriv]
  have hinv : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ bcfInvOneAdd (pw.1.1 •
      bcfMap Real.cos Real.continuous_cos (uRefBCF κ₀ pw.1 + pw.2).1))
      (-mcθ₀.comp (constLeftBCFCLM.comp (prCcp.comp F1))) (P₀, 0) := by
    have hP0_1 : P₀.1 = 0 := by simp [P₀]
    have hsmul : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ pw.1.1 •
        bcfMap Real.cos Real.continuous_cos (uRefBCF κ₀ pw.1 + pw.2).1)
        ((prCcp.comp F1).smulRight cθ₀) (P₀, 0) := by
      refine ((prCcp.comp F1).hasFDerivAt.smul hcθ).congr_fderiv ?_
      change P₀.1 • _ + (prCcp.comp F1).smulRight _ = _
      rw [hP0_1, zero_smul, zero_add, hu1_eq]
    have hz : (P₀, (0 : LeftBCF3)).1.1 • bcfMap Real.cos Real.continuous_cos
        (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).1 = 0 := by
      change P₀.1 • _ = 0; rw [hP0_1, zero_smul]
    refine ((hz ▸ hasFDerivAt_bcfInvOneAdd_zero).comp (P₀, 0) hsmul).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [mcθ₀, cθ₀, constLeftBCFCLM_apply, ContinuousLinearMap.mul_apply', mul_comm]
  have h1 : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ (coherent2BCF μ₀ pw.1 pw.2).1)
      (msθ₀.comp (dP2.comp F1 + w₂) + κ₀ • mcθ₀.comp w₁) (P₀, 0) := by
    refine ((hsθ.mul hu₂).sub (hasFDerivAt_const _ (P₀, 0))).congr_fderiv ?_
    rw [hu1_eq, hu2_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [msθ₀, sθ₀, constLeftBCFCLM_apply, ContinuousLinearMap.mul_apply']
  have h2 : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ (coherent2BCF μ₀ pw.1 pw.2).2.1)
      (π₂.comp ((forCLM α₀ β₀ s₀ Ω₀ κ₀).comp F1) - ma.comp (dP2.comp F1 + w₂) +
        s₀ • (dP3.comp F1 + w₃)) (P₀, 0) := by
    have hsq : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦
        (uRefBCF κ₀ pw.1 + pw.2).2.1 ^ 2 - (uRefBCF κ₀ pw.1 + pw.2).2.2 ^ 2 +
          constLeftBCFCLM pw.1.2.2.2.2.1)
        ((2 * κ₀) • (dP2.comp F1 + w₂) + constLeftBCFCLM.comp (prMu.comp F1)) (P₀, 0) := by
      refine (((hu₂.mul hu₂).sub (hu₃.mul hu₃)).add
        (constLeftBCFCLM.hasFDerivAt.comp (P₀, 0) (prMu.comp F1).hasFDerivAt)
        ).congr_of_eventuallyEq (Eventually.of_forall fun pw ↦ by simp [sq, prMu, F1])
        |>.congr_fderiv ?_
      rw [hu2_eq, hu3_eq]
      refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
      simp [constLeftBCFCLM_apply, prMu]; ring
    have hz_sq : (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).2.1 ^ 2 -
        (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).2.2 ^ 2 +
        constLeftBCFCLM (P₀, (0 : LeftBCF3)).1.2.2.2.2.1 = 0 := by
      change (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).2.1 ^ 2 -
        (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).2.2 ^ 2 +
        constLeftBCFCLM P₀.2.2.2.2.1 = 0
      rw [hu2_eq, hu3_eq, show P₀.2.2.2.2.1 = μ₀ by simp [P₀]]
      refine BoundedContinuousFunction.ext fun ξ ↦ ?_
      simp [constLeftBCFCLM_apply]; linarith
    refine ((((constLeftBCFCLM.hasFDerivAt.comp (P₀, 0)
      ((prH.comp F1).hasFDerivAt.sub (prOmega.comp F1).hasFDerivAt)).sub
      (((prAlpha.comp F1).hasFDerivAt.mul (prS.comp F1).hasFDerivAt).smul hu₂)).add
      ((prS.comp F1).hasFDerivAt.smul hu₃)).sub (hsq.mul hcθ)).congr_fderiv ?_
    rw [hz_sq, hu1_eq, hu2_eq, hu3_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    dsimp only [forCLM, π₂, ma, F1, prAlpha, prH, prMu, prS, prOmega]
    simp only [P₀, baseParam7_apply, s₀, cθ₀, constLeftBCFCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smulRight_apply, mul_apply, zero_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have h3 : HasFDerivAt (fun pw : Param7 × LeftBCF3 ↦ (coherent2BCF μ₀ pw.1 pw.2).2.2)
      (π₃.comp ((forCLM α₀ β₀ s₀ Ω₀ κ₀).comp F1) - s₀ • (dP2.comp F1 + w₂) -
        ma.comp (dP3.comp F1 + w₃)) (P₀, 0) := by
    have hinv0 : bcfInvOneAdd ((P₀, (0 : LeftBCF3)).1.1 • bcfMap Real.cos Real.continuous_cos
        (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).1) = 1 := by
      change bcfInvOneAdd (P₀.1 • _) = 1
      rw [show P₀.1 = 0 by simp [P₀], zero_smul]
      exact BoundedContinuousFunction.ext fun ξ ↦ by
        simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Iic (0 : ℝ)) (u := 0) (by simp) ξ
    refine (((((constLeftBCFCLM.hasFDerivAt.comp (P₀, 0)
      ((prAlpha.comp F1).hasFDerivAt.mul (prOmega.comp F1).hasFDerivAt)).sub
      ((prBeta.comp F1).hasFDerivAt.smul hinv)).sub ((prS.comp F1).hasFDerivAt.smul hu₂)).sub
      (((prAlpha.comp F1).hasFDerivAt.mul (prS.comp F1).hasFDerivAt).smul hu₃)).sub
      (((hu₂.mul hu₃).mul hcθ).const_smul (2 : ℝ))).congr_fderiv ?_
    have hu3_P0 : (uRefBCF κ₀ P₀).2.2 = 0 := by
      have : (uRefBCF κ₀ (P₀, (0 : LeftBCF3)).1 + (P₀, (0 : LeftBCF3)).2).2.2 =
          (uRefBCF κ₀ P₀).2.2 := by simp
      rwa [← this]
    rw [hinv0, hu1_eq, hu2_eq, hu3_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    dsimp only [forCLM, π₃, ma, mcθ₀, msθ₀, F1, prCcp, prAlpha, prBeta, prS, prOmega]
    simp only [P₀, baseParam7_apply, s₀, Ω₀, cθ₀, sθ₀] at hu3_P0 ⊢
    simp only [hu3_P0, constLeftBCFCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smulRight_apply, mul_apply, FunLike.coe_one, Pi.one_apply, Pi.mul_apply,
      zero_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]
    ring
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ Prod.ext
    (BoundedContinuousFunction.ext fun ξ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
      (BoundedContinuousFunction.ext fun ξ ↦ ?_)) <;>
    · dsimp only [dCoherent2P, leftLinCLM, F1, F2, w₁, w₂, w₃, π₂, π₃, msθ₀, mcθ₀, ma,
        dP2, dP3, sθ₀, cθ₀, P₀, κ₀, s₀, Ω₀]
      simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.prod_apply,
        add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply',
        FunLike.coe_add, FunLike.coe_mul, FunLike.coe_smul,
        Pi.add_apply, Pi.mul_apply, Pi.smul_apply, constLeftBCFCLM_apply, smul_eq_mul]
      ring

private noncomputable def leftImplicitF (α₀ β₀ h₀ μ₀ : ℝ)
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0) (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀)
    (pw : Param7 × LeftBCF3) : LeftBCF3 :=
  pw.2 - leftPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) hα₀ hs₀
    (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))
    (coherent2BCF μ₀ pw.1 pw.2 - leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) pw.2)

private lemma contDiffAt_leftImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)
      (baseParam7 α₀ β₀ h₀ μ₀, 0) :=
  contDiffAt_snd.sub ((leftPerronOp α₀ _ _ _ _ _).contDiff.contDiffAt.comp _
    ((contDiffAt_coherent2BCF hα₀ hμ₀ hs₀).sub
      ((leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).contDiff.contDiffAt.comp _
        contDiffAt_snd)))

private lemma hasFDerivAt_leftImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    HasFDerivAt (leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)
      (ContinuousLinearMap.snd ℝ Param7 LeftBCF3 -
        ((leftPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) hα₀ hs₀
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))).comp (dCoherent2P α₀ β₀ h₀ μ₀)).comp
          (ContinuousLinearMap.fst ℝ Param7 LeftBCF3))
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have h1 := (ContinuousLinearMap.snd ℝ Param7 LeftBCF3).hasFDerivAt (x := (P₀, 0))
  have h2 := (leftPerronOp α₀ _ _ hα₀ hs₀ (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))).hasFDerivAt.comp
    (P₀, 0) ((hasFDerivAt_coherent2BCF hα₀ hμ₀ hs₀).sub
      ((leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).hasFDerivAt.comp (P₀, 0)
        (ContinuousLinearMap.snd ℝ Param7 LeftBCF3).hasFDerivAt))
  refine (h1.sub h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ ?_; simp [ContinuousLinearMap.comp_apply]

private lemma isInvertible_leftImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    (fderiv ℝ (leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀) (baseParam7 α₀ β₀ h₀ μ₀, 0) ∘L
      ContinuousLinearMap.inr ℝ Param7 LeftBCF3).IsInvertible := by
  have heq : fderiv ℝ (leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀) (baseParam7 α₀ β₀ h₀ μ₀, 0) ∘L
      ContinuousLinearMap.inr ℝ Param7 LeftBCF3 = ContinuousLinearMap.id ℝ LeftBCF3 := by
    rw [(hasFDerivAt_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀).fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_; simp
  rw [heq]; exact ⟨ContinuousLinearEquiv.refl ℝ LeftBCF3, rfl⟩

/-- Smooth ($C^\infty$) Banach implicit-function perturbation $w^0_L(P) \in$ `LeftBCF3` on
$(-\infty, 0]$ defining the local unstable manifold of `E0Saddle P`. -/
noncomputable def leftManifoldW (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) : Param7 → LeftBCF3 :=
  (contDiffAt_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀).implicitFunction
    (by simp) (isInvertible_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)

/-- At the unperturbed parameter `baseParam7`, the manifold perturbation `leftManifoldW`
vanishes identically. -/
theorem leftManifoldW_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (baseParam7 α₀ β₀ h₀ μ₀) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

/-- $C^\infty$ smoothness of `leftManifoldW` at `baseParam7`. -/
theorem contDiffAt_leftManifoldW {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)
      (baseParam7 α₀ β₀ h₀ μ₀) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- Trajectory on $(-\infty, 0]$ along the $C^\infty$ local unstable manifold
$W^0_u(E^0_{\mathrm{sad}}(P))$ with phase normalization $\theta(0) = \pi/2$. -/
noncomputable def leftManifoldSol (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (P : Param7) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  let z : Set.Iic (0 : ℝ) := ⟨min ξ 0, min_le_right ξ 0⟩
  (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * ξ)) + w.1 z,
   (E0Saddle P).2.1 + w.2.1 z, (E0Saddle P).2.2 + w.2.2 z)

/-- Unapplied equation lemma for `leftManifoldSol`. -/
theorem leftManifoldSol_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ = fun (P : Param7) (ξ : ℝ) ↦
      let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
      let z : Set.Iic (0 : ℝ) := ⟨min ξ 0, min_le_right ξ 0⟩
      (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * ξ)) + w.1 z,
       (E0Saddle P).2.1 + w.2.1 z, (E0Saddle P).2.2 + w.2.2 z) := by rfl

/-- Pointwise evaluation of `leftManifoldSol`. -/
@[simp] theorem leftManifoldSol_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (P : Param7) (ξ : ℝ) :
    leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ =
      let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
      let z : Set.Iic (0 : ℝ) := ⟨min ξ 0, min_le_right ξ 0⟩
      (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * ξ)) + w.1 z,
       (E0Saddle P).2.1 + w.2.1 z, (E0Saddle P).2.2 + w.2.2 z) := by rfl

/-- For every $\xi$, $P \mapsto \mathrm{leftManifoldSol}(\dots, P, \xi)$ is $C^\infty$ smooth at
`baseParam7`. -/
theorem contDiffAt_leftManifoldSol {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) (ξ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ)
      (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hw := contDiffAt_leftManifoldW hα₀ hμ₀ hs₀
  have hE := contDiffAt_E0Saddle hα₀ hμ₀ hs₀
  let ev : LeftBCF →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ ⟨min ξ 0, min_le_right ξ 0⟩
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P ↦ 2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * ξ)) +
        ev (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P).1) (baseParam7 α₀ β₀ h₀ μ₀) :=
    contDiffAt_const.add (ev.contDiff.contDiffAt.comp _ hw.fst)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P ↦ (E0Saddle P).2.1 + ev (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P).2.1)
      (baseParam7 α₀ β₀ h₀ μ₀) :=
    hE.snd.fst.add (ev.contDiff.contDiffAt.comp _ hw.snd.fst)
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun P ↦ (E0Saddle P).2.2 + ev (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P).2.2)
      (baseParam7 α₀ β₀ h₀ μ₀) :=
    hE.snd.snd.add (ev.contDiff.contDiffAt.comp _ hw.snd.snd)
  exact h1.prodMk (h2.prodMk h3)

/-- At `baseParam7`, `leftManifoldSol` coincides with `homDWProfile μ₀ 1` for all $\xi \le 0$. -/
theorem leftManifoldSol_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) {ξ : ℝ} (_hξ : ξ ≤ 0) :
    leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (baseParam7 α₀ β₀ h₀ μ₀) ξ =
      homDWProfile μ₀ 1 ξ := by
  rw [leftManifoldSol_apply, leftManifoldW_baseParam7, E0Saddle_baseParam7 hα₀ hμ₀ hs₀]; simp

private lemma leftManifoldW_eq_perron {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P =
        leftPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) hα₀ hs₀
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))
          (coherent2BCF μ₀ P (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P) -
            leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
              (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)) := by
  have hev := (contDiffAt_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀).eventually_apply_implicitFunction
    (by simp) (isInvertible_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)
  filter_upwards [hev] with P hP
  have h0 : leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (baseParam7 α₀ β₀ h₀ μ₀, 0) = 0 := by
    dsimp only [leftImplicitF]; rw [coherent2BCF_base hα₀ hμ₀ hs₀]; simp
  rw [h0] at hP; exact sub_eq_zero.mp hP

/-- For $P$ near `baseParam7`, the phase condition $\theta(0) = \pi / 2$ holds along
`leftManifoldSol`. -/
theorem leftManifoldSol_zero_theta {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P 0).1 = Real.pi / 2 := by
  filter_upwards [leftManifoldW_eq_perron hα₀ hμ₀ hs₀] with P hP
  have hw0 : (leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P).1 ⟨0, le_rfl⟩ = 0 := by
    rw [hP]; simp [leftPerronOp_apply_fst, leftPerron1_apply]
  simp [hw0]; ring

/-- For $P$ near `baseParam7`, `leftManifoldSol ... P` solves the coherent-structure ODE within
`Set.Iic 0`. -/
theorem leftManifoldSol_hasDerivWithinAt {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ ξ ≤ 0,
      HasDerivWithinAt (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
        (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ)) (Set.Iic 0) ξ := by
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), |P.1| < 1 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually
      (Iio_mem_nhds (by simp [baseParam7_apply]))
  filter_upwards [leftManifoldW_eq_perron hα₀ hμ₀ hs₀, hccp_ev] with P hP hccp ξ hξ
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  let g := coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w
  have hw_d : HasDerivWithinAt (evalLeft3 w)
      (leftLinMat α₀ s₀ κ₀ ξ (evalLeft3 w ξ) + evalLeft3 g ξ) (Set.Iic 0) ξ := by
    have hp := leftPerronOp_hasDerivWithinAt hα₀ hs₀ (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) g hξ
    change HasDerivWithinAt (evalLeft3 (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ _ g)) _ (Set.Iic 0) ξ at hp
    rwa [← hP] at hp
  have href_d : HasDerivWithinAt (fun τ ↦ (2 * Real.arctan (Real.exp (κ₀ * τ)),
      (E0Saddle P).2.1, (E0Saddle P).2.2))
      (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ))), 0, 0) (Set.Iic 0) ξ :=
    (hasDerivAt_homTheta κ₀ ξ).hasDerivWithinAt.prodMk
      ((hasDerivAt_const ξ _).hasDerivWithinAt.prodMk (hasDerivAt_const ξ _).hasDerivWithinAt)
  have heq : Set.EqOn (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P)
      (fun τ ↦ (2 * Real.arctan (Real.exp (κ₀ * τ)), (E0Saddle P).2.1, (E0Saddle P).2.2) +
        evalLeft3 w τ) (Set.Iic 0) := fun τ _ ↦ by
    ext <;>
      simp only [leftManifoldSol_apply, evalLeft3_apply, clampIic_apply, Prod.fst_add,
        Prod.snd_add, κ₀, w]
  refine ((href_d.add hw_d).congr heq (heq hξ)).congr_deriv ?_
  have hg_eval : evalLeft3 g ξ = evalLeft3 (coherent2BCF μ₀ P w) ξ -
      evalLeft3 (leftLinCLM α₀ s₀ κ₀ w) ξ := by
    simp only [evalLeft3_apply, g]; rfl
  rw [hg_eval, evalLeft3_leftLinCLM α₀ s₀ κ₀ w hξ, evalLeft3_coherent2BCF μ₀ hccp w hξ]
  have heval : evalLeft3 (uRefBCF κ₀ P + w) ξ = leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ := by
    ext <;> simp only [evalLeft3_apply, uRefBCF, constLeftBCFCLM_apply, θ₀BCF_apply,
      clampIic_apply, min_eq_left hξ, leftManifoldSol_apply, add_apply, Prod.fst_add,
      Prod.snd_add, κ₀, w]
  rw [heval]; dsimp only [κ₀]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- For $P$ near `baseParam7`, the angle component of `leftManifoldSol` stays in $(0, \pi)$ for
all $\xi \le 0$. -/
theorem leftManifoldSol_theta_mem_Ioo {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ ξ ≤ 0,
      (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).1 ∈ Set.Ioo 0 Real.pi := by
  filter_upwards [leftManifoldSol_zero_theta hα₀ hμ₀ hs₀,
    leftManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀] with P h0 hd
  have hθ_c : ContinuousOn (fun ξ ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).1)
      (Set.Iic 0) := fun ξ hξ ↦ (hd ξ hξ).continuousWithinAt.fst
  have hp_c : ContinuousOn (fun ξ ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).2.1)
      (Set.Iic 0) := fun ξ hξ ↦ (hd ξ hξ).continuousWithinAt.snd.fst
  refine theta_mem_Ioo_of_deriv (convex_Iic 0) hθ_c hp_c (fun ξ hξ ↦ ?_) (le_rfl : (0 : ℝ) ≤ 0)
    ⟨by rw [h0]; positivity, by rw [h0]; linarith [Real.pi_pos]⟩
  rw [interior_Iic] at hξ
  exact ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ξ
    ((hd ξ hξ.le).hasDerivAt (Iic_mem_nhds hξ))).congr_deriv (by simp [coherent2Field_apply])

/-- For $P$ near `baseParam7`, `leftManifoldW ... P` is a fixed point of `leftPerronOp` with an
explicit pointwise residual on $(-\infty, 0]$. -/
theorem leftManifoldW_eq_perron_pt {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∃ g : LeftBCF3,
      leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P =
        leftPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) hα₀ hs₀
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) g ∧
      ∀ {ξ : ℝ} (hξ : ξ ≤ 0),
        let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
        let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
        let u := leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ
        let θ₀ := 2 * Real.arctan (Real.exp (κ₀ * ξ))
        (g.1 ⟨ξ, hξ⟩, g.2.1 ⟨ξ, hξ⟩, g.2.2 ⟨ξ, hξ⟩) =
          coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 u - (κ₀ * Real.sin θ₀, 0, 0) -
          (κ₀ * Real.cos θ₀ * w.1 ⟨ξ, hξ⟩ + Real.sin θ₀ * w.2.1 ⟨ξ, hξ⟩,
           -(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w.2.1 ⟨ξ, hξ⟩ + s₀ * w.2.2 ⟨ξ, hξ⟩,
           -s₀ * w.2.1 ⟨ξ, hξ⟩ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w.2.2 ⟨ξ, hξ⟩) := by
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), |P.1| < 1 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually
      (Iio_mem_nhds (by simp [baseParam7_apply]))
  filter_upwards [leftManifoldW_eq_perron hα₀ hμ₀ hs₀, hccp_ev] with P hP hccp
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let w := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P
  refine ⟨coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w, hP, fun {ξ} hξ ↦ ?_⟩
  have heval : evalLeft3 (uRefBCF κ₀ P + w) ξ =
      leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ := by
    ext <;> simp only [evalLeft3_apply, uRefBCF, constLeftBCFCLM_apply, θ₀BCF_apply,
      clampIic_apply, min_eq_left hξ, leftManifoldSol_apply, add_apply, Prod.fst_add,
      Prod.snd_add, κ₀, w]
  have hlin := evalLeft3_leftLinCLM α₀ s₀ κ₀ w hξ
  have hcf := evalLeft3_coherent2BCF μ₀ hccp w hξ
  have hsub : ((coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w).1 ⟨ξ, hξ⟩,
      (coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w).2.1 ⟨ξ, hξ⟩,
      (coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w).2.2 ⟨ξ, hξ⟩) =
      evalLeft3 (coherent2BCF μ₀ P w) ξ - evalLeft3 (leftLinCLM α₀ s₀ κ₀ w) ξ := by
    simp only [evalLeft3_apply, clampIic_apply, min_eq_left hξ]; rfl
  rw [hsub, hlin, hcf, heval]
  ext <;> simp only [leftLinMat_apply, evalLeft3_apply, clampIic_apply, min_eq_left hξ,
    Prod.fst_sub, Prod.snd_sub, κ₀, s₀, w]

/-- Small bounded continuous perturbations solving the coherent-structure ODE on $(-\infty, 0]$
with $\delta\theta(0) = 0$ necessarily coincide with `leftManifoldW`. -/
theorem leftManifoldW_unique_of_solve {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) :
    ∃ δW > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ w : LeftBCF3, ‖w‖ < δW →
      w.1 ⟨0, le_rfl⟩ = 0 →
      (∀ ξ ≤ 0,
        let uFn : ℝ → ℝ × ℝ × ℝ := fun τ ↦
          (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * τ)) +
              w.1 ⟨min τ 0, min_le_right τ 0⟩,
           (E0Saddle P).2.1 + w.2.1 ⟨min τ 0, min_le_right τ 0⟩,
           (E0Saddle P).2.2 + w.2.2 ⟨min τ 0, min_le_right τ 0⟩)
        HasDerivWithinAt uFn
          (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFn ξ)) (Set.Iic 0) ξ) →
      w = leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀
  have hcd := contDiffAt_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
  have huniq := hcd.eventually_apply_eq_iff_implicitFunction (by simp)
    (isInvertible_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀)
  rw [nhds_prod_eq] at huniq
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp huniq
  obtain ⟨δW, hδW, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 P₀, |P.1| < 1 :=
    (continuous_abs.comp continuous_fst).continuousAt.eventually
      (Iio_mem_nhds (by simp [P₀, baseParam7_apply]))
  refine ⟨δW, hδW, ?_⟩
  filter_upwards [hU, hccp_ev] with P hPU hccp w hw_norm hw0 hw_d
  have h0 : leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ (P₀, 0) = 0 := by
    dsimp only [leftImplicitF]; rw [coherent2BCF_base hα₀ hμ₀ hs₀]; simp
  have hw_V : w ∈ V := hball (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)
  refine ((hUV (Set.mk_mem_prod hPU hw_V)).mp ?_).symm
  rw [h0]; refine sub_eq_zero.mpr (leftPerronOp_left_inverse hα₀ hs₀
    (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) hw0 fun ξ hξ ↦ ?_)
  have href_d : HasDerivWithinAt (fun τ ↦ (2 * Real.arctan (Real.exp (κ₀ * τ)),
      (E0Saddle P).2.1, (E0Saddle P).2.2))
      (κ₀ * Real.sin (2 * Real.arctan (Real.exp (κ₀ * ξ))), 0, 0) (Set.Iic 0) ξ :=
    (hasDerivAt_homTheta κ₀ ξ).hasDerivWithinAt.prodMk
      ((hasDerivAt_const ξ _).hasDerivWithinAt.prodMk (hasDerivAt_const ξ _).hasDerivWithinAt)
  have hsub_eq : Set.EqOn (evalLeft3 w) (fun τ ↦
      (2 * Real.arctan (Real.exp (Real.sqrt (-μ₀) * τ)) + w.1 ⟨min τ 0, min_le_right τ 0⟩,
       (E0Saddle P).2.1 + w.2.1 ⟨min τ 0, min_le_right τ 0⟩,
       (E0Saddle P).2.2 + w.2.2 ⟨min τ 0, min_le_right τ 0⟩) -
      (2 * Real.arctan (Real.exp (κ₀ * τ)), (E0Saddle P).2.1, (E0Saddle P).2.2)) Set.univ :=
    fun τ _ ↦ by
      ext <;> simp only [evalLeft3_apply, clampIic_apply, Prod.fst_sub, Prod.snd_sub, κ₀] <;> ring
  have hsub_d := ((hw_d ξ hξ).sub href_d).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ hsub_eq (Set.mem_univ τ)) (hsub_eq (Set.mem_univ ξ))
  refine hsub_d.congr_deriv ?_
  have heq_u : evalLeft3 (uRefBCF κ₀ P + w) ξ =
      (2 * Real.arctan (Real.exp (κ₀ * ξ)) + w.1 ⟨min ξ 0, min_le_right ξ 0⟩,
       (E0Saddle P).2.1 + w.2.1 ⟨min ξ 0, min_le_right ξ 0⟩,
       (E0Saddle P).2.2 + w.2.2 ⟨min ξ 0, min_le_right ξ 0⟩) := by
    ext <;> simp [evalLeft3_apply, uRefBCF, constLeftBCFCLM_apply, θ₀BCF_apply, clampIic_apply,
      min_eq_left hξ]
  have hsub_bcf : evalLeft3 (coherent2BCF μ₀ P w - leftLinCLM α₀ s₀ κ₀ w) ξ =
      evalLeft3 (coherent2BCF μ₀ P w) ξ - evalLeft3 (leftLinCLM α₀ s₀ κ₀ w) ξ := by
    simp only [evalLeft3_apply]; rfl
  dsimp only; dsimp only [κ₀, s₀] at heq_u hsub_bcf ⊢
  rw [hsub_bcf, evalLeft3_leftLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) w hξ,
    evalLeft3_coherent2BCF μ₀ hccp w hξ, heq_u]
  abel

/-- Exact Perron integral formula for the parameter Fréchet derivative of
`(leftManifoldSol ... P ξ).2` at `baseParam7` for every $\xi \le 0$. -/
theorem fderiv_leftManifoldSol_pq_apply {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀ : 0 ≤ s0Param α₀ β₀ h₀ μ₀) {ξ : ℝ} (hξ : ξ ≤ 0) (ΔP : Param7) :
    fderiv ℝ (fun P ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).2)
      (baseParam7 α₀ β₀ h₀ μ₀) ΔP =
      ∫ τ in Set.Iic ξ,
        (varRadius α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) ξ /
          varRadius α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) τ) •
        varRot (-(s0Param α₀ β₀ h₀ μ₀) * (ξ - τ))
          (varForcingPQ α₀ β₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀)
            (Real.sqrt (-μ₀)) τ ΔP) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀
  set Ω₀ := omega0Param α₀ β₀ h₀; have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  set wF := leftManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀
  have hwF_d : HasFDerivAt wF (fderiv ℝ wF P₀) P₀ :=
    ((contDiffAt_leftManifoldW hα₀ hμ₀ hs₀).differentiableAt (by simp)).hasFDerivAt
  have hpair : HasFDerivAt (fun P ↦ (P, wF P))
      ((ContinuousLinearMap.id ℝ Param7).prod (fderiv ℝ wF P₀)) P₀ :=
    (hasFDerivAt_id P₀).prodMk hwF_d
  have hbase : (P₀, wF P₀) = (P₀, (0 : LeftBCF3)) :=
    Prod.ext rfl (leftManifoldW_baseParam7 hα₀ hμ₀ hs₀)
  have hcomp := (hbase ▸ hasFDerivAt_leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀).comp P₀ hpair
  have hev0 : (leftImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ ∘ fun P ↦ (P, wF P)) =ᶠ[𝓝 P₀]
      fun _ ↦ (0 : LeftBCF3) := by
    filter_upwards [leftManifoldW_eq_perron hα₀ hμ₀ hs₀] with P hP
    dsimp only [leftImplicitF, Function.comp_apply]; exact sub_eq_zero.mpr hP
  have hzero := hcomp.unique
    ((hasFDerivAt_const (0 : LeftBCF3) P₀).congr_of_eventuallyEq hev0)
  have hwF_fderiv : fderiv ℝ wF P₀ =
      (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀).comp (dCoherent2P α₀ β₀ h₀ μ₀) := by
    refine ContinuousLinearMap.ext fun ΔP' ↦ ?_
    have hΔ := DFunLike.congr_fun hzero ΔP'
    simp only [zero_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hΔ
    exact sub_eq_zero.mp hΔ
  have hdE := ((contDiffAt_E0Saddle hα₀ hμ₀ hs₀).differentiableAt (by simp)).snd.hasFDerivAt
  let ev23 : LeftBCF3 →L[ℝ] ℝ × ℝ :=
    ((BoundedContinuousFunction.evalCLM ℝ ⟨ξ, hξ⟩).comp
      ((ContinuousLinearMap.fst ℝ LeftBCF LeftBCF).comp
        (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF)))).prod
    ((BoundedContinuousFunction.evalCLM ℝ ⟨ξ, hξ⟩).comp
      ((ContinuousLinearMap.snd ℝ LeftBCF LeftBCF).comp
        (ContinuousLinearMap.snd ℝ LeftBCF (LeftBCF × LeftBCF))))
  have hsol_d := hdE.add (ev23.hasFDerivAt.comp P₀ hwF_d)
  have hsol_eq : (fun P ↦ (leftManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀ P ξ).2) =
      (fun P ↦ (E0Saddle P).2) + ⇑ev23 ∘ wF := funext fun P ↦ by
    dsimp only [wF]; ext <;> simp [leftManifoldSol_apply, ev23, min_eq_left hξ]
  rw [hsol_eq, hsol_d.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hwF_fderiv]
  set c := fderiv ℝ (fun P ↦ (E0Saddle P).2) P₀ ΔP
  have hc1 : fderiv ℝ (fun P ↦ (E0Saddle P).2.1) (baseParam7 α₀ β₀ h₀ μ₀) ΔP = c.1 := by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ fun P ↦ (E0Saddle P).2) P₀ ΔP = c.1
    rw [((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp P₀ hdE).fderiv]; rfl
  have hc2 : fderiv ℝ (fun P ↦ (E0Saddle P).2.2) (baseParam7 α₀ β₀ h₀ μ₀) ΔP = c.2 := by
    change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ fun P ↦ (E0Saddle P).2) P₀ ΔP = c.2
    rw [((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp P₀ hdE).fderiv]; rfl
  set d := dCoherent2P α₀ β₀ h₀ μ₀ ΔP
  set fP := forCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP
  have hev_op : ev23 (leftPerronOp α₀ s₀ κ₀ hα₀ hs₀ hκ₀ d) =
      leftPerron23 α₀ s₀ κ₀ d.2.1 d.2.2 ξ := by
    ext <;> simp [ev23]
  rw [hev_op]
  set gA2 := d.2.1 - fP.2.1; set gA3 := d.2.2 - fP.2.2
  have hadd : leftPerron23 α₀ s₀ κ₀ d.2.1 d.2.2 ξ =
      leftPerron23 α₀ s₀ κ₀ fP.2.1 fP.2.2 ξ + leftPerron23 α₀ s₀ κ₀ gA2 gA3 ξ := by
    rw [← leftPerron23_add hα₀ hs₀ hκ₀]; congr 2 <;> simp [gA2, gA3]
  have hA : leftPerron23 α₀ s₀ κ₀ gA2 gA3 ξ = -c := by
    rw [leftPerron23_apply, ← leftPerron23_A23_const hα₀ hs₀ hκ₀ c (ξ := ξ)]
    refine setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ ?_
    have hτ0 : τ ≤ 0 := (hτ : τ ≤ ξ).trans hξ
    refine congrArg (_ • ·) (congrArg (varRot _) ?_)
    ext <;> dsimp only [gA2, gA3, d, fP, dCoherent2P, κ₀, s₀, Ω₀, P₀] <;>
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.mul_apply', sub_apply, add_apply, smul_apply, mul_apply,
        constLeftBCFCLM_apply, bcfMap_apply, θ₀BCF_apply, min_eq_left hτ0, smul_eq_mul,
        hc1, hc2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] <;> ring
  have hF : leftPerron23 α₀ s₀ κ₀ fP.2.1 fP.2.2 ξ = ∫ τ in Set.Iic ξ,
      (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP) := by
    rw [leftPerron23_apply]; refine setIntegral_congr_fun measurableSet_Iic fun τ hτ ↦ ?_
    have hτ0 : τ ≤ 0 := (hτ : τ ≤ ξ).trans hξ
    have hpq := forCLM_eval_pq α₀ β₀ s₀ Ω₀ κ₀ ΔP hτ0
    simp only [min_eq_left hτ0]; rw [show (fP.2.1 ⟨τ, hτ0⟩, fP.2.2 ⟨τ, hτ0⟩) =
      varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP from hpq]
  rw [hadd, hA, hF]; abel

end Papers.arxiv_1907_07470

end
