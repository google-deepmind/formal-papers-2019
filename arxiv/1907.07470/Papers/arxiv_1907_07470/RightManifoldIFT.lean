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
public import Papers.arxiv_1907_07470.RightManifold

import PaperLib.Analysis.ODE.LyapunovComparison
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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Right Stable Manifold $W^\pi_s$ via Banach IFT & Local Uniqueness (`arXiv:1907.07470`)

This module proves the $C^\infty$ local stable manifold theorem for `EPiSaddleCodim2` near the
unperturbed homogeneous domain wall `homDWProfile μ₀ 1` on $[0, \infty)$ in the codimension-2
regime $s_0 < 2\sqrt{-\mu_0}/\alpha_0$ via the Banach implicit function theorem
(`ContDiffAt.implicitFunction`), establishes the exact parameter variational integral formula
`fderiv_rightManifoldSol_pq_apply`, proves exponential convergence as $\xi \to +\infty$ to
`EPiSaddleCodim2` (and `ZPiMinus` when $s_0 > 0$), and proves local uniqueness on $[0, \infty)$
with and without spatial phase shift for `arXiv:1907.07470v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.rightManifoldW`, `rightManifoldSol`: $C^\infty$ Banach implicit
  perturbation and stable-manifold trajectory on $[0, \infty)$.
* `Papers.arxiv_1907_07470.contDiffAt_rightManifoldW`, `contDiffAt_rightManifoldSol`,
  `rightManifoldSol_baseParam7`, `rightManifoldSol_zero_theta`,
  `rightManifoldSol_hasDerivWithinAt`, `rightManifoldSol_theta_mem_Ioo`: $C^\infty$ regularity,
  normalization, ODE solving, and $(0, \pi)$ strip invariance.
* `Papers.arxiv_1907_07470.rightManifoldW_eq_perron_pt`, `rightManifoldW_unique_of_solve`,
  `fderiv_rightManifoldSol_pq_apply`: Perron fixed-point characterization, uniqueness on
  `RightBCF3`, and exact parameter variational integral formula.
* `Papers.arxiv_1907_07470.rightManifoldSol_tendsto_atTop`,
  `rightManifoldSol_tendsto_ZPiMinus_atTop`, `rightManifoldSol_localUnique`,
  `exists_shift_eq_rightManifoldSol`: $\xi \to +\infty$ convergence and local uniqueness near
  `homDWProfile μ₀ 1` on $[0, \infty)$.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set
open scoped ContDiff BoundedContinuousFunction

/-! ### 1. $C^\infty$ Right Stable Manifold via Banach Implicit Function Theorem -/

private noncomputable def rPrCcp : Param7 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
private noncomputable def rPrAlpha : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)
private noncomputable def rPrBeta : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _))
private noncomputable def rPrH : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))
private noncomputable def rPrMu : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      (ContinuousLinearMap.snd ℝ ℝ _))))
private noncomputable def rPrS : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))))
private noncomputable def rPrOmega : Param7 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ ℝ _)))))

private lemma codim2_nu_pos {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    0 < 2 * Real.sqrt (-μ₀) - α₀ * s0Param α₀ β₀ h₀ μ₀ := by
  linarith [(lt_div_iff₀ hα₀).mp hs₀_hi]

private lemma rightTheta0Deriv_eq_sin (κ ξ : ℝ) :
    rightTheta0Deriv κ ξ = κ * Real.sin (rightTheta0 κ ξ) := by
  rw [sin_rightTheta0, rightTheta0Deriv_apply]; ring

private noncomputable def constRightBCFCLM : ℝ →L[ℝ] RightBCF :=
  LinearMap.mkContinuous
    { toFun := BoundedContinuousFunction.const (Set.Ici (0 : ℝ))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ (BoundedContinuousFunction.norm_const_le x).trans_eq (one_mul _).symm

private lemma constRightBCFCLM_apply (c : ℝ) (ξ : Set.Ici (0 : ℝ)) :
    constRightBCFCLM c ξ = c := rfl

private noncomputable def rightTheta0BCF (κ₀ : ℝ) : RightBCF :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ξ : Set.Ici (0 : ℝ) ↦ rightTheta0 κ₀ ξ.1)
    (by simp_rw [rightTheta0_def]; fun_prop) Real.pi fun ξ ↦ by
      rw [rightTheta0_apply, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      linarith [abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan (Real.exp (κ₀ * ξ.1))).le,
        (Real.arctan_lt_pi_div_two (Real.exp (κ₀ * ξ.1))).le⟩]

private lemma rightTheta0BCF_apply (κ₀ : ℝ) (ξ : Set.Ici (0 : ℝ)) :
    rightTheta0BCF κ₀ ξ = rightTheta0 κ₀ ξ.1 := rfl

private noncomputable def uRefRightBCF (κ₀ : ℝ) (P : Param7) : RightBCF3 :=
  (rightTheta0BCF κ₀, constRightBCFCLM (EPiSaddleCodim2 P).2.1,
    constRightBCFCLM (EPiSaddleCodim2 P).2.2)

private lemma contDiffAt_uRefRightBCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (uRefRightBCF (Real.sqrt (-μ₀))) (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hE := contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi
  exact contDiffAt_const.prodMk
    ((constRightBCFCLM.contDiff.contDiffAt.comp _ hE.snd.fst).prodMk
      (constRightBCFCLM.contDiff.contDiffAt.comp _ hE.snd.snd))

private noncomputable def evalRight3 (w : RightBCF3) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (rightExt w.1 ξ, rightExt w.2.1 ξ, rightExt w.2.2 ξ)

private noncomputable def rightLinMat (α₀ s₀ κ₀ ξ : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (κ₀ * Real.cos (rightTheta0 κ₀ ξ) * v.1 + Real.sin (rightTheta0 κ₀ ξ) * v.2.1,
   -(α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * v.2.1 + s₀ * v.2.2,
   -s₀ * v.2.1 - (α₀ * s₀ + 2 * κ₀ * Real.cos (rightTheta0 κ₀ ξ)) * v.2.2)

private noncomputable def coherent2RightBCF (μ₀ : ℝ) (P : Param7) (w : RightBCF3) : RightBCF3 :=
  let κ₀ := Real.sqrt (-μ₀); let u := uRefRightBCF κ₀ P + w
  let sθ := bcfMap Real.sin Real.continuous_sin u.1
  let cθ := bcfMap Real.cos Real.continuous_cos u.1
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (rightTheta0BCF κ₀)
  (sθ * u.2.1 - κ₀ • sθ₀,
   constRightBCFCLM (P.2.2.2.1 - P.2.2.2.2.2.2) - (P.2.1 * P.2.2.2.2.2.1) • u.2.1 +
     P.2.2.2.2.2.1 • u.2.2 - (u.2.1 ^ 2 - u.2.2 ^ 2 + constRightBCFCLM P.2.2.2.2.1) * cθ,
   constRightBCFCLM (P.2.1 * P.2.2.2.2.2.2) - P.2.2.1 • bcfInvOneAdd (P.1 • cθ) -
     P.2.2.2.2.2.1 • u.2.1 - (P.2.1 * P.2.2.2.2.2.1) • u.2.2 -
     (2 : ℝ) • (u.2.1 * u.2.2 * cθ))

private lemma norm_rightBcfCos_le_one (f : RightBCF) :
    ‖bcfMap Real.cos Real.continuous_cos f‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr fun ξ ↦ by
    simpa [bcfMap_apply, Real.norm_eq_abs] using Real.abs_cos_le_one (f ξ)

private lemma coherent2RightBCF_base {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    coherent2RightBCF μ₀ (baseParam7 α₀ β₀ h₀ μ₀) 0 = 0 := by
  obtain ⟨hrel1, hrel2, hrel3⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  have hE := EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi
  have hinv0 : ∀ ξ : Set.Ici (0 : ℝ), bcfInvOneAdd (0 : RightBCF) ξ = 1 := fun ξ ↦ by
    simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Ici (0 : ℝ)) (u := 0) (by simp) ξ
  dsimp only [coherent2RightBCF, uRefRightBCF]; rw [hE, baseParam7_apply]
  refine Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
      (BoundedContinuousFunction.ext fun ξ ↦ ?_))
  · simp [bcfMap_apply, constRightBCFCLM_apply]; ring
  · simp only [add_zero, bcfMap_apply, constRightBCFCLM_apply, sub_apply, add_apply, mul_apply,
      smul_apply, smul_eq_mul, Prod.snd_zero, Prod.fst_zero, zero_apply, sq, mul_zero, sub_zero,
      add_zero]
    linear_combination hrel1 - Real.cos (rightTheta0BCF (Real.sqrt (-μ₀)) ξ) * hrel3
  · simp only [add_zero, bcfMap_apply, constRightBCFCLM_apply, zero_smul, hinv0, sub_apply,
      smul_apply, mul_apply, smul_eq_mul, Prod.snd_zero, zero_apply, mul_one, mul_zero, sub_zero]
    linear_combination hrel2

private lemma evalRight3_coherent2RightBCF (μ₀ : ℝ) {P : Param7}
    (hccp : |P.1| < 1) (w : RightBCF3) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    evalRight3 (coherent2RightBCF μ₀ P w) ξ =
      coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
        (evalRight3 (uRefRightBCF (Real.sqrt (-μ₀)) P + w) ξ) -
      (Real.sqrt (-μ₀) * Real.sin (rightTheta0 (Real.sqrt (-μ₀)) ξ), 0, 0) := by
  set u := uRefRightBCF (Real.sqrt (-μ₀)) P + w
  have hn : ‖P.1 • bcfMap Real.cos Real.continuous_cos u.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg P.1) (norm_rightBcfCos_le_one u.1)).trans_lt hccp
  have hinv := bcfInvOneAdd_apply_of_norm_lt_one hn ⟨max ξ 0, le_max_right ξ 0⟩
  simp only [evalRight3, rightExt_apply, coherent2RightBCF, sub_apply, add_apply, mul_apply,
    smul_apply, pow_apply]
  rw [hinv]
  ext <;> simp only [coherent2Field_apply, u, uRefRightBCF, add_apply, smul_apply, bcfMap_apply,
    constRightBCFCLM_apply, rightTheta0BCF_apply, max_eq_left hξ, div_eq_mul_inv,
    smul_eq_mul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring

private noncomputable def rightLinCLM (α₀ s₀ κ₀ : ℝ) : RightBCF3 →L[ℝ] RightBCF3 :=
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (rightTheta0BCF κ₀)
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (rightTheta0BCF κ₀)
  let mcθ₀ := ContinuousLinearMap.mul ℝ RightBCF cθ₀
  let msθ₀ := ContinuousLinearMap.mul ℝ RightBCF sθ₀
  let ma := ContinuousLinearMap.mul ℝ RightBCF (constRightBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  let π₁ := ContinuousLinearMap.fst ℝ RightBCF (RightBCF × RightBCF)
  let π₂ := (ContinuousLinearMap.fst ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  let π₃ := (ContinuousLinearMap.snd ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  ((κ₀ • mcθ₀).comp π₁ + msθ₀.comp π₂).prod
    ((-(ma.comp π₂) + s₀ • π₃).prod (-(s₀ • π₂) - ma.comp π₃))

private lemma evalRight3_rightLinCLM (α₀ s₀ κ₀ : ℝ) (w : RightBCF3) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    evalRight3 (rightLinCLM α₀ s₀ κ₀ w) ξ = rightLinMat α₀ s₀ κ₀ ξ (evalRight3 w ξ) := by
  ext <;> simp [evalRight3, rightExt_apply, rightLinCLM, rightLinMat, max_eq_left hξ,
    ContinuousLinearMap.mul_apply', constRightBCFCLM_apply, rightTheta0BCF_apply] <;> ring

private noncomputable def forRightCLM (α₀ β₀ s₀ Ω₀ κ₀ : ℝ) : Param7 →L[ℝ] RightBCF3 :=
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (rightTheta0BCF κ₀)
  let mcθ₀ := ContinuousLinearMap.mul ℝ RightBCF cθ₀
  let f2 := constRightBCFCLM.comp rPrH - constRightBCFCLM.comp rPrOmega -
    (s₀ * κ₀) • (constRightBCFCLM.comp rPrAlpha) - (α₀ * κ₀) • (constRightBCFCLM.comp rPrS) -
    mcθ₀.comp (constRightBCFCLM.comp rPrMu)
  let f3 := Ω₀ • (constRightBCFCLM.comp rPrAlpha) + α₀ • (constRightBCFCLM.comp rPrOmega) -
    constRightBCFCLM.comp rPrBeta + β₀ • (mcθ₀.comp (constRightBCFCLM.comp rPrCcp)) -
    κ₀ • (constRightBCFCLM.comp rPrS)
  (0 : Param7 →L[ℝ] RightBCF).prod (f2.prod f3)

private lemma forRightCLM_eval_pq (α₀ β₀ s₀ Ω₀ κ₀ : ℝ) (ΔP : Param7) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((forRightCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP).2.1 ⟨τ, hτ⟩,
     (forRightCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP).2.2 ⟨τ, hτ⟩) =
      varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP := by
  simp only [forRightCLM, varForcingPQ_apply, rPrCcp, rPrAlpha, rPrBeta, rPrH, rPrMu, rPrS,
    rPrOmega, constRightBCFCLM_apply, bcfMap_apply, rightTheta0BCF_apply,
    ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_apply, smul_eq_mul,
    cos_rightTheta0]
  ext <;> simp; ring

private lemma contDiffAt_coherent2RightBCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun pw : Param7 × RightBCF3 ↦ coherent2RightBCF μ₀ pw.1 pw.2)
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have hu : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun pw : Param7 × RightBCF3 ↦ uRefRightBCF (Real.sqrt (-μ₀)) pw.1 + pw.2) (P₀, 0) :=
    ((contDiffAt_uRefRightBCF hα₀ hμ₀ hs₀_hi).comp (P₀, 0) contDiffAt_fst).add contDiffAt_snd
  have hsθ := (contDiff_bcfMap Real.contDiff_sin).contDiffAt.comp (P₀, 0) hu.fst
  have hcθ := (contDiff_bcfMap Real.contDiff_cos).contDiffAt.comp (P₀, 0) hu.fst
  have hc (L : Param7 →L[ℝ] ℝ) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun pw : Param7 × RightBCF3 ↦ L pw.1) (P₀, 0) :=
    L.contDiff.contDiffAt.comp (P₀, 0) contDiffAt_fst
  have hinv := cdAt_comp ((hc rPrCcp).smul hcθ) contDiffAt_bcfInvOneAdd
    (by change rPrCcp P₀ • bcfMap Real.cos Real.continuous_cos (uRefRightBCF _ P₀ + 0).1 = 0
        rw [show rPrCcp P₀ = 0 by simp [P₀, rPrCcp], zero_smul])
  have hclm (r : ℝ) : ContDiffAt ℝ (⊤ : ℕ∞) constRightBCFCLM r :=
    constRightBCFCLM.contDiff.contDiffAt
  dsimp only [coherent2RightBCF]
  exact ((hsθ.mul hu.snd.fst).sub contDiffAt_const).prodMk
    ((((((hclm _).comp _ ((hc rPrH).sub (hc rPrOmega))).sub
        (((hc rPrAlpha).mul (hc rPrS)).smul hu.snd.fst)).add ((hc rPrS).smul hu.snd.snd)).sub
      ((((hu.snd.fst.pow 2).sub (hu.snd.snd.pow 2)).add
        ((hclm _).comp _ (hc rPrMu))).mul hcθ)).prodMk
      ((((((hclm _).comp _ ((hc rPrAlpha).mul (hc rPrOmega))).sub
        ((hc rPrBeta).smul hinv)).sub ((hc rPrS).smul hu.snd.fst)).sub
        (((hc rPrAlpha).mul (hc rPrS)).smul hu.snd.snd)).sub
        (((hu.snd.fst.mul hu.snd.snd).mul hcθ).const_smul (2 : ℝ))))

private noncomputable def dCoherent2RightP (α₀ β₀ h₀ μ₀ : ℝ) : Param7 →L[ℝ] RightBCF3 :=
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let Ω₀ := omega0Param α₀ β₀ h₀; let P₀ := baseParam7 α₀ β₀ h₀ μ₀
  let cθ₀ := bcfMap Real.cos Real.continuous_cos (rightTheta0BCF κ₀)
  let sθ₀ := bcfMap Real.sin Real.continuous_sin (rightTheta0BCF κ₀)
  let msθ₀ := ContinuousLinearMap.mul ℝ RightBCF sθ₀
  let ma := ContinuousLinearMap.mul ℝ RightBCF (constRightBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  let dP2 := constRightBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (EPiSaddleCodim2 P).2.1) P₀)
  let dP3 := constRightBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (EPiSaddleCodim2 P).2.2) P₀)
  let π₂ := (ContinuousLinearMap.fst ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  let π₃ := (ContinuousLinearMap.snd ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  (msθ₀.comp dP2).prod
    ((π₂.comp (forRightCLM α₀ β₀ s₀ Ω₀ κ₀) - ma.comp dP2 + s₀ • dP3).prod
      (π₃.comp (forRightCLM α₀ β₀ s₀ Ω₀ κ₀) - s₀ • dP2 - ma.comp dP3))

private lemma hasFDerivAt_rightBcfInvOneAdd_zero :
    HasFDerivAt (bcfInvOneAdd (X := Set.Ici (0 : ℝ))) (-ContinuousLinearMap.id ℝ RightBCF) 0 := by
  have h0 : bcfInvOneAdd (X := Set.Ici (0 : ℝ)) 0 = 1 := BoundedContinuousFunction.ext fun x ↦ by
    simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Ici (0 : ℝ)) (u := 0) (by simp) x
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : RightBCF)
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hc two_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_half : ‖h‖ < 1 / 2 := hh.trans_le (min_le_left _ _)
  have h2h : 2 * ‖h‖ ≤ c := by linarith [(lt_div_iff₀ two_pos).mp (hh.trans_le (min_le_right _ _))]
  have hbd : ‖bcfInvOneAdd (0 + h) - bcfInvOneAdd 0 - (-ContinuousLinearMap.id ℝ RightBCF) h‖ ≤
      2 * ‖h‖ ^ 2 := (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ by
    have hhx : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x
    have hpos : 0 < 1 + h x := by linarith [(abs_le.mp hhx).1]
    have hinv := bcfInvOneAdd_apply_of_norm_lt_one (hh_half.trans (by norm_num)) x
    simp only [zero_add, h0, sub_apply, FunLike.coe_one, Pi.one_apply, neg_apply,
      ContinuousLinearMap.id_apply, hinv, Real.norm_eq_abs]
    rw [show (1 + h x)⁻¹ - 1 - -h x = (h x) ^ 2 * (1 + h x)⁻¹ by field_simp [hpos.ne']; ring,
      abs_mul, abs_pow, abs_inv, abs_of_pos hpos]
    have hinv2 : (1 + h x)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]; linarith [(abs_le.mp hhx).1]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hhx 2) hinv2 (by positivity)
      (by positivity)).trans_eq (mul_comm _ 2)
  exact hbd.trans (by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h2h (norm_nonneg h))

private lemma hasFDerivAt_coherent2RightBCF {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ coherent2RightBCF μ₀ pw.1 pw.2)
      ((dCoherent2RightP α₀ β₀ h₀ μ₀).comp (ContinuousLinearMap.fst ℝ Param7 RightBCF3) +
        (rightLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).comp
          (ContinuousLinearMap.snd ℝ Param7 RightBCF3))
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  set s₀ := s0Param α₀ β₀ h₀ μ₀; set Ω₀ := omega0Param α₀ β₀ h₀
  obtain ⟨_, _, hκ_sq⟩ := baseParam_relations (α₀ := α₀) (β₀ := β₀) (h₀ := h₀) hμ₀
  have hE0 := EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi
  have hdE := (contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi).differentiableAt (by simp)
  set dP2 := constRightBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (EPiSaddleCodim2 P).2.1) P₀)
  set dP3 := constRightBCFCLM.comp (fderiv ℝ (fun P : Param7 ↦ (EPiSaddleCodim2 P).2.2) P₀)
  set F1 := ContinuousLinearMap.fst ℝ Param7 RightBCF3
  set F2 := ContinuousLinearMap.snd ℝ Param7 RightBCF3
  set w₁ := (ContinuousLinearMap.fst ℝ RightBCF (RightBCF × RightBCF)).comp F2
  set π₂ := (ContinuousLinearMap.fst ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  set π₃ := (ContinuousLinearMap.snd ℝ RightBCF RightBCF).comp
    (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))
  set w₂ := π₂.comp F2; set w₃ := π₃.comp F2
  set cθ₀ := bcfMap Real.cos Real.continuous_cos (rightTheta0BCF κ₀)
  set sθ₀ := bcfMap Real.sin Real.continuous_sin (rightTheta0BCF κ₀)
  set mcθ₀ := ContinuousLinearMap.mul ℝ RightBCF cθ₀
  set msθ₀ := ContinuousLinearMap.mul ℝ RightBCF sθ₀
  set ma := ContinuousLinearMap.mul ℝ RightBCF (constRightBCFCLM (α₀ * s₀) + (2 * κ₀) • cθ₀)
  have hu₁ : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (uRefRightBCF κ₀ pw.1 + pw.2).1)
      w₁ (P₀, 0) :=
    ((hasFDerivAt_const (rightTheta0BCF κ₀) (P₀, 0)).add w₁.hasFDerivAt).congr_fderiv (zero_add w₁)
  have hu₂ : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (uRefRightBCF κ₀ pw.1 + pw.2).2.1)
      (dP2.comp F1 + w₂) (P₀, 0) :=
    (((constRightBCFCLM.hasFDerivAt.comp P₀ hdE.snd.fst.hasFDerivAt).comp (P₀, 0) F1.hasFDerivAt
      ).add w₂.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu₃ : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (uRefRightBCF κ₀ pw.1 + pw.2).2.2)
      (dP3.comp F1 + w₃) (P₀, 0) :=
    (((constRightBCFCLM.hasFDerivAt.comp P₀ hdE.snd.snd.hasFDerivAt).comp (P₀, 0) F1.hasFDerivAt
      ).add w₃.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hu1_eq : (uRefRightBCF κ₀ (P₀, 0).1 + (P₀, 0).2).1 = rightTheta0BCF κ₀ := by
    simp [uRefRightBCF]
  have hu2_eq : (uRefRightBCF κ₀ (P₀, 0).1 + (P₀, 0).2).2.1 = constRightBCFCLM κ₀ := by
    dsimp [uRefRightBCF]; rw [hE0]; simp [κ₀]
  have hu3_eq : (uRefRightBCF κ₀ (P₀, 0).1 + (P₀, 0).2).2.2 = 0 := by
    dsimp [uRefRightBCF]; rw [hE0]; simp
  have hsθ : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦
      bcfMap Real.sin Real.continuous_sin (uRefRightBCF κ₀ pw.1 + pw.2).1) (mcθ₀.comp w₁) (P₀, 0) :=
    ((hu1_eq ▸ hasFDerivAt_bcfMap Real.contDiff_sin (rightTheta0BCF κ₀)).comp (P₀, 0) hu₁
      ).congr_fderiv <| by
        rw [hu1_eq]; congr 2; refine BoundedContinuousFunction.ext fun ξ ↦ ?_
        simp [cθ₀, bcfMap_apply, show deriv Real.sin = Real.cos from
          funext fun x ↦ (Real.hasDerivAt_sin x).deriv]
  have hcθ : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦
      bcfMap Real.cos Real.continuous_cos (uRefRightBCF κ₀ pw.1 + pw.2).1)
      ((-msθ₀).comp w₁) (P₀, 0) :=
    ((hu1_eq ▸ hasFDerivAt_bcfMap Real.contDiff_cos (rightTheta0BCF κ₀)).comp (P₀, 0) hu₁
      ).congr_fderiv <| by
        rw [hu1_eq]
        refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
        simp [msθ₀, sθ₀, bcfMap_apply, ContinuousLinearMap.mul_apply',
          show deriv Real.cos = fun x ↦ -Real.sin x from
            funext fun x ↦ (Real.hasDerivAt_cos x).deriv]
  have hinv : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ bcfInvOneAdd (pw.1.1 •
      bcfMap Real.cos Real.continuous_cos (uRefRightBCF κ₀ pw.1 + pw.2).1))
      (-mcθ₀.comp (constRightBCFCLM.comp (rPrCcp.comp F1))) (P₀, 0) := by
    have hP0_1 : P₀.1 = 0 := by simp [P₀]
    have hsmul : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ pw.1.1 •
        bcfMap Real.cos Real.continuous_cos (uRefRightBCF κ₀ pw.1 + pw.2).1)
        ((rPrCcp.comp F1).smulRight cθ₀) (P₀, 0) :=
      ((rPrCcp.comp F1).hasFDerivAt.smul hcθ).congr_fderiv <| by
        change P₀.1 • _ + (rPrCcp.comp F1).smulRight _ = _
        rw [hP0_1, zero_smul, zero_add, hu1_eq]
    have hz : (P₀, (0 : RightBCF3)).1.1 • bcfMap Real.cos Real.continuous_cos
        (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).1 = 0 := by
      change P₀.1 • _ = 0; rw [hP0_1, zero_smul]
    refine ((hz ▸ hasFDerivAt_rightBcfInvOneAdd_zero).comp (P₀, 0) hsmul).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [mcθ₀, cθ₀, constRightBCFCLM_apply, ContinuousLinearMap.mul_apply', mul_comm]
  have h1 : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (coherent2RightBCF μ₀ pw.1 pw.2).1)
      (msθ₀.comp (dP2.comp F1 + w₂) + κ₀ • mcθ₀.comp w₁) (P₀, 0) := by
    refine ((hsθ.mul hu₂).sub (hasFDerivAt_const _ (P₀, 0))).congr_fderiv ?_
    rw [hu1_eq, hu2_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    simp [msθ₀, sθ₀, constRightBCFCLM_apply, ContinuousLinearMap.mul_apply']
  have h2 : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (coherent2RightBCF μ₀ pw.1 pw.2).2.1)
      (π₂.comp ((forRightCLM α₀ β₀ s₀ Ω₀ κ₀).comp F1) - ma.comp (dP2.comp F1 + w₂) +
        s₀ • (dP3.comp F1 + w₃)) (P₀, 0) := by
    have hsq : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦
        (uRefRightBCF κ₀ pw.1 + pw.2).2.1 ^ 2 - (uRefRightBCF κ₀ pw.1 + pw.2).2.2 ^ 2 +
          constRightBCFCLM pw.1.2.2.2.2.1)
        ((2 * κ₀) • (dP2.comp F1 + w₂) + constRightBCFCLM.comp (rPrMu.comp F1)) (P₀, 0) := by
      refine (((hu₂.mul hu₂).sub (hu₃.mul hu₃)).add
        (constRightBCFCLM.hasFDerivAt.comp (P₀, 0) (rPrMu.comp F1).hasFDerivAt)
        ).congr_of_eventuallyEq (Eventually.of_forall fun pw ↦ by simp [sq, rPrMu, F1])
        |>.congr_fderiv ?_
      rw [hu2_eq, hu3_eq]
      refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
      simp [constRightBCFCLM_apply, rPrMu]; ring
    have hz_sq : (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).2.1 ^ 2 -
        (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).2.2 ^ 2 +
        constRightBCFCLM (P₀, (0 : RightBCF3)).1.2.2.2.2.1 = 0 := by
      change (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).2.1 ^ 2 -
        (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).2.2 ^ 2 +
        constRightBCFCLM P₀.2.2.2.2.1 = 0
      rw [hu2_eq, hu3_eq, show P₀.2.2.2.2.1 = μ₀ by simp [P₀]]
      exact BoundedContinuousFunction.ext fun ξ ↦ by simp [constRightBCFCLM_apply]; linarith
    refine ((((constRightBCFCLM.hasFDerivAt.comp (P₀, 0)
      ((rPrH.comp F1).hasFDerivAt.sub (rPrOmega.comp F1).hasFDerivAt)).sub
      (((rPrAlpha.comp F1).hasFDerivAt.mul (rPrS.comp F1).hasFDerivAt).smul hu₂)).add
      ((rPrS.comp F1).hasFDerivAt.smul hu₃)).sub (hsq.mul hcθ)).congr_fderiv ?_
    rw [hz_sq, hu1_eq, hu2_eq, hu3_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    dsimp only [forRightCLM, π₂, ma, F1, rPrAlpha, rPrH, rPrMu, rPrS, rPrOmega]
    simp only [P₀, baseParam7_apply, s₀, cθ₀, constRightBCFCLM_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.smulRight_apply, mul_apply, zero_apply,
      Pi.mul_apply, smul_eq_mul]; ring
  have h3 : HasFDerivAt (fun pw : Param7 × RightBCF3 ↦ (coherent2RightBCF μ₀ pw.1 pw.2).2.2)
      (π₃.comp ((forRightCLM α₀ β₀ s₀ Ω₀ κ₀).comp F1) - s₀ • (dP2.comp F1 + w₂) -
        ma.comp (dP3.comp F1 + w₃)) (P₀, 0) := by
    have hinv0 : bcfInvOneAdd ((P₀, (0 : RightBCF3)).1.1 • bcfMap Real.cos Real.continuous_cos
        (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).1) = 1 := by
      change bcfInvOneAdd (P₀.1 • _) = 1; rw [show P₀.1 = 0 by simp [P₀], zero_smul]
      exact BoundedContinuousFunction.ext fun ξ ↦ by
        simpa using bcfInvOneAdd_apply_of_norm_lt_one (X := Set.Ici (0 : ℝ)) (u := 0) (by simp) ξ
    refine (((((constRightBCFCLM.hasFDerivAt.comp (P₀, 0)
      ((rPrAlpha.comp F1).hasFDerivAt.mul (rPrOmega.comp F1).hasFDerivAt)).sub
      ((rPrBeta.comp F1).hasFDerivAt.smul hinv)).sub ((rPrS.comp F1).hasFDerivAt.smul hu₂)).sub
      (((rPrAlpha.comp F1).hasFDerivAt.mul (rPrS.comp F1).hasFDerivAt).smul hu₃)).sub
      (((hu₂.mul hu₃).mul hcθ).const_smul (2 : ℝ))).congr_fderiv ?_
    have hu3_P0 : (uRefRightBCF κ₀ P₀).2.2 = 0 := by
      have : (uRefRightBCF κ₀ (P₀, (0 : RightBCF3)).1 + (P₀, (0 : RightBCF3)).2).2.2 =
          (uRefRightBCF κ₀ P₀).2.2 := by simp
      rwa [← this]
    rw [hinv0, hu1_eq, hu2_eq, hu3_eq]
    refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ BoundedContinuousFunction.ext fun ξ ↦ ?_
    dsimp only [forRightCLM, π₃, ma, mcθ₀, msθ₀, F1, rPrCcp, rPrAlpha, rPrBeta, rPrS, rPrOmega]
    simp only [P₀, baseParam7_apply, s₀, Ω₀, cθ₀, sθ₀] at hu3_P0 ⊢
    simp only [hu3_P0, constRightBCFCLM_apply, ContinuousLinearMap.prod_apply, add_apply,
      sub_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smulRight_apply, mul_apply, FunLike.coe_one, Pi.one_apply, Pi.mul_apply,
      zero_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]; ring
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ Prod.ext
    (BoundedContinuousFunction.ext fun ξ ↦ ?_)
    (Prod.ext (BoundedContinuousFunction.ext fun ξ ↦ ?_)
      (BoundedContinuousFunction.ext fun ξ ↦ ?_)) <;>
    · dsimp only [dCoherent2RightP, rightLinCLM, F1, F2, w₁, w₂, w₃, π₂, π₃, msθ₀, mcθ₀, ma,
        dP2, dP3, sθ₀, cθ₀, P₀, κ₀, s₀, Ω₀]
      simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
        smul_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply', FunLike.coe_add,
        FunLike.coe_mul, FunLike.coe_smul, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
        constRightBCFCLM_apply, smul_eq_mul]; ring

private noncomputable def rightImplicitF (α₀ β₀ h₀ μ₀ : ℝ)
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀)
    (pw : Param7 × RightBCF3) : RightBCF3 :=
  pw.2 - rightPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
    (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) (codim2_nu_pos hα₀ hs₀_hi)
    (coherent2RightBCF μ₀ pw.1 pw.2 -
      rightLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) pw.2)

private lemma contDiffAt_rightImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)
      (baseParam7 α₀ β₀ h₀ μ₀, 0) :=
  contDiffAt_snd.sub ((rightPerronOp α₀ _ _ _ _).contDiff.contDiffAt.comp _
    ((contDiffAt_coherent2RightBCF hα₀ hμ₀ hs₀_hi).sub
      ((rightLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).contDiff.contDiffAt.comp _
        contDiffAt_snd)))

private lemma hasFDerivAt_rightImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    HasFDerivAt (rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)
      (ContinuousLinearMap.snd ℝ Param7 RightBCF3 -
        ((rightPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) (codim2_nu_pos hα₀ hs₀_hi)).comp
          (dCoherent2RightP α₀ β₀ h₀ μ₀)).comp
          (ContinuousLinearMap.fst ℝ Param7 RightBCF3))
      (baseParam7 α₀ β₀ h₀ μ₀, 0) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀
  have h1 := (ContinuousLinearMap.snd ℝ Param7 RightBCF3).hasFDerivAt (x := (P₀, 0))
  have h2 := (rightPerronOp α₀ _ _ (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))
    (codim2_nu_pos hα₀ hs₀_hi)).hasFDerivAt.comp (P₀, 0)
    ((hasFDerivAt_coherent2RightBCF hα₀ hμ₀ hs₀_hi).sub
      ((rightLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))).hasFDerivAt.comp (P₀, 0)
        (ContinuousLinearMap.snd ℝ Param7 RightBCF3).hasFDerivAt))
  refine (h1.sub h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨ΔP, Δw⟩ ↦ ?_; simp [ContinuousLinearMap.comp_apply]

private lemma isInvertible_rightImplicitF (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    (fderiv ℝ (rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi) (baseParam7 α₀ β₀ h₀ μ₀, 0) ∘L
      ContinuousLinearMap.inr ℝ Param7 RightBCF3).IsInvertible := by
  have heq : fderiv ℝ (rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi) (baseParam7 α₀ β₀ h₀ μ₀, 0) ∘L
      ContinuousLinearMap.inr ℝ Param7 RightBCF3 = ContinuousLinearMap.id ℝ RightBCF3 := by
    rw [(hasFDerivAt_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi).fderiv]
    refine ContinuousLinearMap.ext fun w ↦ ?_; simp
  rw [heq]; exact ⟨ContinuousLinearEquiv.refl ℝ RightBCF3, rfl⟩

/-- Smooth ($C^\infty$) Banach implicit-function perturbation $w^\pi_R(P) \in$ `RightBCF3` on
$[0, \infty)$ defining the local stable manifold of `EPiSaddleCodim2 P`. -/
noncomputable def rightManifoldW (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) : Param7 → RightBCF3 :=
  (contDiffAt_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi).implicitFunction
    (by simp) (isInvertible_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)

/-- At the unperturbed parameter `baseParam7`, the manifold perturbation `rightManifoldW`
vanishes identically. -/
theorem rightManifoldW_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi (baseParam7 α₀ β₀ h₀ μ₀) = 0 :=
  ContDiffAt.implicitFunction_apply_self _ _ _

/-- $C^\infty$ smoothness of `rightManifoldW` at `baseParam7`. -/
theorem contDiffAt_rightManifoldW {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)
      (baseParam7 α₀ β₀ h₀ μ₀) :=
  ContDiffAt.contDiffAt_implicitFunction _ _ _

/-- Trajectory on $[0, \infty)$ along the $C^\infty$ local stable manifold
$W^\pi_s(E^\pi_{\mathrm{sad}}(P))$ with phase normalization $\theta(0) = \pi / 2$. -/
noncomputable def rightManifoldSol (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀)
    (P : Param7) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  let z : Set.Ici (0 : ℝ) := ⟨max ξ 0, le_max_right ξ 0⟩
  (rightTheta0 (Real.sqrt (-μ₀)) ξ + w.1 z,
   (EPiSaddleCodim2 P).2.1 + w.2.1 z, (EPiSaddleCodim2 P).2.2 + w.2.2 z)

/-- Unapplied equation lemma for `rightManifoldSol`. -/
theorem rightManifoldSol_def (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi = fun (P : Param7) (ξ : ℝ) ↦
      let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
      let z : Set.Ici (0 : ℝ) := ⟨max ξ 0, le_max_right ξ 0⟩
      (rightTheta0 (Real.sqrt (-μ₀)) ξ + w.1 z,
       (EPiSaddleCodim2 P).2.1 + w.2.1 z, (EPiSaddleCodim2 P).2.2 + w.2.2 z) := by rfl

/-- Pointwise evaluation of `rightManifoldSol`. -/
@[simp] theorem rightManifoldSol_apply (α₀ β₀ h₀ μ₀ : ℝ) (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (P : Param7) (ξ : ℝ) :
    rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ =
      let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
      let z : Set.Ici (0 : ℝ) := ⟨max ξ 0, le_max_right ξ 0⟩
      (rightTheta0 (Real.sqrt (-μ₀)) ξ + w.1 z,
       (EPiSaddleCodim2 P).2.1 + w.2.1 z, (EPiSaddleCodim2 P).2.2 + w.2.2 z) := by rfl

/-- For every $\xi$, $P \mapsto \mathrm{rightManifoldSol}(\dots, P, \xi)$ is $C^\infty$ smooth at
`baseParam7`. -/
theorem contDiffAt_rightManifoldSol {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) (ξ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun P ↦ rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ)
      (baseParam7 α₀ β₀ h₀ μ₀) := by
  have hw := contDiffAt_rightManifoldW hα₀ hμ₀ hs₀_hi
  have hE := contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi
  let ev : RightBCF →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ ⟨max ξ 0, le_max_right ξ 0⟩
  exact (contDiffAt_const.add (ev.contDiff.contDiffAt.comp _ hw.fst)).prodMk
    ((hE.snd.fst.add (ev.contDiff.contDiffAt.comp _ hw.snd.fst)).prodMk
      (hE.snd.snd.add (ev.contDiff.contDiffAt.comp _ hw.snd.snd)))

/-- At `baseParam7`, `rightManifoldSol` coincides with `homDWProfile μ₀ 1` for all $\xi \ge 0$. -/
theorem rightManifoldSol_baseParam7 {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) {ξ : ℝ} (_hξ : 0 ≤ ξ) :
    rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi (baseParam7 α₀ β₀ h₀ μ₀) ξ =
      homDWProfile μ₀ 1 ξ := by
  rw [rightManifoldSol_apply, rightManifoldW_baseParam7,
    EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi]
  simp [rightTheta0_apply]

private lemma rightManifoldW_eq_perron {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P =
        rightPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) (codim2_nu_pos hα₀ hs₀_hi)
          (coherent2RightBCF μ₀ P (rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P) -
            rightLinCLM α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
              (rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P)) := by
  have hev := (contDiffAt_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi
    ).eventually_apply_implicitFunction (by simp)
    (isInvertible_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)
  filter_upwards [hev] with P hP
  have h0 : rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi (baseParam7 α₀ β₀ h₀ μ₀, 0) = 0 := by
    dsimp only [rightImplicitF]; rw [coherent2RightBCF_base hα₀ hμ₀ hs₀_hi]; simp
  rw [h0] at hP; exact sub_eq_zero.mp hP

/-- For $P$ near `baseParam7`, the phase condition $\theta(0) = \pi / 2$ holds along
`rightManifoldSol`. -/
theorem rightManifoldSol_zero_theta {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P 0).1 = Real.pi / 2 := by
  filter_upwards [rightManifoldW_eq_perron hα₀ hμ₀ hs₀_hi] with P hP
  have hw0 : (rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P).1 ⟨0, le_rfl⟩ = 0 := by
    rw [hP]; exact rightPerronOp_zero_theta _ _ _ _ _ _
  simp [rightManifoldSol_apply, rightTheta0_apply, hw0]; ring

private lemma eventually_abs_ccp_lt_one (α₀ β₀ h₀ μ₀ : ℝ) :
    ∀ᶠ P : Param7 in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), |P.1| < 1 :=
  (continuous_abs.comp continuous_fst).continuousAt.eventually
    (Iio_mem_nhds (by simp [baseParam7_apply]))

/-- For $P$ near `baseParam7`, `rightManifoldSol ... P` solves the coherent-structure ODE within
`Set.Ici 0`. -/
theorem rightManifoldSol_hasDerivWithinAt {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ ξ ≥ 0,
      HasDerivWithinAt (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P)
        (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
          (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ)) (Set.Ici 0) ξ := by
  filter_upwards [rightManifoldW_eq_perron hα₀ hμ₀ hs₀_hi,
    eventually_abs_ccp_lt_one α₀ β₀ h₀ μ₀] with P hP hccp ξ hξ
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  let g := coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w
  have hw_d : HasDerivWithinAt (evalRight3 w)
      (rightLinMat α₀ s₀ κ₀ ξ (evalRight3 w ξ) + evalRight3 g ξ) (Set.Ici 0) ξ := by
    have hp := rightPerronOp_hasDerivWithinAt α₀ s₀ κ₀ (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀))
      (codim2_nu_pos hα₀ hs₀_hi) g hξ
    change HasDerivWithinAt (evalRight3 (rightPerronOp α₀ s₀ κ₀ _ _ g)) _ (Set.Ici 0) ξ at hp
    rw [← hP] at hp
    exact hp.congr_deriv (by
      ext <;> simp only [rightLinMat, evalRight3, Prod.fst_add, Prod.snd_add] <;> ring)
  have href_d : HasDerivWithinAt (fun τ ↦ (rightTheta0 κ₀ τ,
      (EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2))
      (κ₀ * Real.sin (rightTheta0 κ₀ ξ), 0, 0) (Set.Ici 0) ξ :=
    ((hasDerivAt_rightTheta0 κ₀ ξ).congr_deriv (rightTheta0Deriv_eq_sin κ₀ ξ)).hasDerivWithinAt
      |>.prodMk ((hasDerivAt_const ξ _).hasDerivWithinAt.prodMk
        (hasDerivAt_const ξ _).hasDerivWithinAt)
  have heq : Set.EqOn (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P)
      (fun τ ↦ (rightTheta0 κ₀ τ, (EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2) +
        evalRight3 w τ) (Set.Ici 0) := fun τ _ ↦ by
    ext <;> simp only [rightManifoldSol_apply, evalRight3, rightExt_apply, Prod.fst_add,
      Prod.snd_add, κ₀, w]
  refine ((href_d.add hw_d).congr heq (heq hξ)).congr_deriv ?_
  have hg_eval : evalRight3 g ξ = evalRight3 (coherent2RightBCF μ₀ P w) ξ -
      evalRight3 (rightLinCLM α₀ s₀ κ₀ w) ξ := by simp only [evalRight3, rightExt_apply, g]; rfl
  have heval : evalRight3 (uRefRightBCF κ₀ P + w) ξ =
      rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ := by
    ext <;> simp only [evalRight3, rightExt_apply, uRefRightBCF, constRightBCFCLM_apply,
      rightTheta0BCF_apply, max_eq_left hξ, rightManifoldSol_apply, add_apply, Prod.fst_add,
      Prod.snd_add, κ₀, w]
  rw [hg_eval, evalRight3_rightLinCLM α₀ s₀ κ₀ w hξ, evalRight3_coherent2RightBCF μ₀ hccp w hξ,
    heval]; dsimp only [κ₀]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

/-- For $P$ near `baseParam7`, the angle component of `rightManifoldSol` stays in $(0, \pi)$ for
all $\xi \ge 0$. -/
theorem rightManifoldSol_theta_mem_Ioo {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ ξ ≥ 0,
      (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ).1 ∈ Set.Ioo 0 Real.pi := by
  filter_upwards [rightManifoldSol_zero_theta hα₀ hμ₀ hs₀_hi,
    rightManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀_hi] with P h0 hd
  refine theta_mem_Ioo_of_deriv (convex_Ici 0)
    (fun ξ hξ ↦ (hd ξ hξ).continuousWithinAt.fst)
    (fun ξ hξ ↦ (hd ξ hξ).continuousWithinAt.snd.fst) (fun ξ hξ ↦ ?_) (le_rfl : (0 : ℝ) ≤ 0)
    ⟨by rw [h0]; positivity, by rw [h0]; linarith [Real.pi_pos]⟩
  rw [interior_Ici] at hξ
  exact ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt ξ
    ((hd ξ hξ.le).hasDerivAt (Ici_mem_nhds hξ))).congr_deriv (by simp [coherent2Field_apply])

/-- For $P$ near `baseParam7`, `rightManifoldW ... P` is a fixed point of `rightPerronOp` with an
explicit pointwise residual on $[0, \infty)$. -/
theorem rightManifoldW_eq_perron_pt {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∃ g : RightBCF3,
      rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P =
        rightPerronOp α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀))
          (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) (by linarith [(lt_div_iff₀ hα₀).mp hs₀_hi]) g ∧
      ∀ {ξ : ℝ} (hξ : 0 ≤ ξ),
        let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
        let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
        let u := rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ
        let θ₀ := rightTheta0 κ₀ ξ
        (g.1 ⟨ξ, hξ⟩, g.2.1 ⟨ξ, hξ⟩, g.2.2 ⟨ξ, hξ⟩) =
          coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 u - (κ₀ * Real.sin θ₀, 0, 0) -
          (κ₀ * Real.cos θ₀ * w.1 ⟨ξ, hξ⟩ + Real.sin θ₀ * w.2.1 ⟨ξ, hξ⟩,
           -(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w.2.1 ⟨ξ, hξ⟩ + s₀ * w.2.2 ⟨ξ, hξ⟩,
           -s₀ * w.2.1 ⟨ξ, hξ⟩ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w.2.2 ⟨ξ, hξ⟩) := by
  filter_upwards [rightManifoldW_eq_perron hα₀ hμ₀ hs₀_hi,
    eventually_abs_ccp_lt_one α₀ β₀ h₀ μ₀] with P hP hccp
  let κ₀ := Real.sqrt (-μ₀); let s₀ := s0Param α₀ β₀ h₀ μ₀
  let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  refine ⟨coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w, hP, fun {ξ} hξ ↦ ?_⟩
  have heval : evalRight3 (uRefRightBCF κ₀ P + w) ξ =
      rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ := by
    ext <;> simp only [evalRight3, rightExt_apply, uRefRightBCF, constRightBCFCLM_apply,
      rightTheta0BCF_apply, max_eq_left hξ, rightManifoldSol_apply, add_apply, Prod.fst_add,
      Prod.snd_add, κ₀, w]
  have hsub : ((coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w).1 ⟨ξ, hξ⟩,
      (coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w).2.1 ⟨ξ, hξ⟩,
      (coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w).2.2 ⟨ξ, hξ⟩) =
      evalRight3 (coherent2RightBCF μ₀ P w) ξ - evalRight3 (rightLinCLM α₀ s₀ κ₀ w) ξ := by
    simp only [evalRight3, rightExt_apply, max_eq_left hξ]; rfl
  rw [hsub, evalRight3_rightLinCLM α₀ s₀ κ₀ w hξ, evalRight3_coherent2RightBCF μ₀ hccp w hξ, heval]
  ext <;> simp only [rightLinMat, evalRight3, rightExt_apply, max_eq_left hξ, Prod.fst_sub,
    Prod.snd_sub, κ₀, s₀, w]

/-- Small bounded continuous perturbations solving the coherent-structure ODE on $[0, \infty)$
with $\delta\theta(0) = 0$ necessarily coincide with `rightManifoldW`. -/
theorem rightManifoldW_unique_of_solve {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∃ δW > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ w : RightBCF3, ‖w‖ < δW →
      w.1 ⟨0, le_rfl⟩ = 0 →
      (∀ ξ ≥ 0,
        let uFn : ℝ → ℝ × ℝ × ℝ := fun τ ↦
          (rightTheta0 (Real.sqrt (-μ₀)) τ + w.1 ⟨max τ 0, le_max_right τ 0⟩,
           (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨max τ 0, le_max_right τ 0⟩,
           (EPiSaddleCodim2 P).2.2 + w.2.2 ⟨max τ 0, le_max_right τ 0⟩)
        HasDerivWithinAt uFn
          (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
            P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFn ξ)) (Set.Ici 0) ξ) →
      w = rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀
  have huniq := (contDiffAt_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi
    ).eventually_apply_eq_iff_implicitFunction (by simp)
    (isInvertible_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi)
  rw [nhds_prod_eq] at huniq
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp huniq
  obtain ⟨δW, hδW, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δW, hδW, ?_⟩
  filter_upwards [hU, eventually_abs_ccp_lt_one α₀ β₀ h₀ μ₀] with P hPU hccp w hw_norm hw0 hw_d
  have h0 : rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi (P₀, 0) = 0 := by
    dsimp only [rightImplicitF]; rw [coherent2RightBCF_base hα₀ hμ₀ hs₀_hi]; simp
  refine ((hUV (Set.mk_mem_prod hPU
    (hball (by simpa [Metric.mem_ball, dist_zero_right] using hw_norm)))).mp ?_).symm
  rw [h0]; refine sub_eq_zero.mpr (rightPerronOp_left_inverse α₀ s₀ κ₀
    (Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)) (codim2_nu_pos hα₀ hs₀_hi) hw0 fun ξ hξ ↦ ?_)
  have href_d : HasDerivWithinAt (fun τ ↦ (rightTheta0 κ₀ τ,
      (EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2))
      (κ₀ * Real.sin (rightTheta0 κ₀ ξ), 0, 0) (Set.Ici 0) ξ :=
    ((hasDerivAt_rightTheta0 κ₀ ξ).congr_deriv (rightTheta0Deriv_eq_sin κ₀ ξ)).hasDerivWithinAt
      |>.prodMk ((hasDerivAt_const ξ _).hasDerivWithinAt.prodMk
        (hasDerivAt_const ξ _).hasDerivWithinAt)
  have hsub_eq : Set.EqOn (evalRight3 w) (fun τ ↦
      (rightTheta0 (Real.sqrt (-μ₀)) τ + w.1 ⟨max τ 0, le_max_right τ 0⟩,
       (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨max τ 0, le_max_right τ 0⟩,
       (EPiSaddleCodim2 P).2.2 + w.2.2 ⟨max τ 0, le_max_right τ 0⟩) -
      (rightTheta0 κ₀ τ, (EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2)) Set.univ :=
    fun τ _ ↦ by
      ext <;> simp only [evalRight3, rightExt_apply, Prod.fst_sub, Prod.snd_sub, κ₀] <;> ring
  refine (((hw_d ξ hξ).sub href_d).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ hsub_eq (Set.mem_univ τ)) (hsub_eq (Set.mem_univ ξ))).congr_deriv
    ?_
  have heq_u : evalRight3 (uRefRightBCF κ₀ P + w) ξ =
      (rightTheta0 κ₀ ξ + w.1 ⟨max ξ 0, le_max_right ξ 0⟩,
       (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨max ξ 0, le_max_right ξ 0⟩,
       (EPiSaddleCodim2 P).2.2 + w.2.2 ⟨max ξ 0, le_max_right ξ 0⟩) := by
    ext <;> simp [evalRight3, rightExt_apply, uRefRightBCF, constRightBCFCLM_apply,
      rightTheta0BCF_apply, max_eq_left hξ]
  have hsub_bcf : evalRight3 (coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w) ξ =
      evalRight3 (coherent2RightBCF μ₀ P w) ξ - evalRight3 (rightLinCLM α₀ s₀ κ₀ w) ξ := by
    simp only [evalRight3, rightExt_apply]; rfl
  change _ = rightLinMat α₀ s₀ κ₀ ξ (evalRight3 w ξ) +
    evalRight3 (coherent2RightBCF μ₀ P w - rightLinCLM α₀ s₀ κ₀ w) ξ
  rw [hsub_bcf, evalRight3_rightLinCLM α₀ s₀ κ₀ w hξ, evalRight3_coherent2RightBCF μ₀ hccp w hξ,
    heq_u]
  dsimp only [κ₀, s₀]; abel

/-- Exact Perron integral formula for the parameter Fréchet derivative of
`(rightManifoldSol ... P ξ).2` at `baseParam7` for every $\xi \ge 0$. -/
theorem fderiv_rightManifoldSol_pq_apply {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (ΔP : Param7) :
    fderiv ℝ (fun P ↦ (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ).2)
      (baseParam7 α₀ β₀ h₀ μ₀) ΔP =
      -(∫ τ in Set.Ici ξ,
        (varRadius α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) ξ /
          varRadius α₀ (s0Param α₀ β₀ h₀ μ₀) (Real.sqrt (-μ₀)) τ) •
        varRot (-(s0Param α₀ β₀ h₀ μ₀) * (ξ - τ))
          (varForcingPQ α₀ β₀ (s0Param α₀ β₀ h₀ μ₀) (omega0Param α₀ β₀ h₀)
            (Real.sqrt (-μ₀)) τ ΔP)) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀
  set Ω₀ := omega0Param α₀ β₀ h₀; have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hν : 0 < 2 * κ₀ - α₀ * s₀ := codim2_nu_pos hα₀ hs₀_hi
  set wF := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi
  have hwF_d : HasFDerivAt wF (fderiv ℝ wF P₀) P₀ :=
    ((contDiffAt_rightManifoldW hα₀ hμ₀ hs₀_hi).differentiableAt (by simp)).hasFDerivAt
  have hbase : (P₀, wF P₀) = (P₀, (0 : RightBCF3)) :=
    Prod.ext rfl (rightManifoldW_baseParam7 hα₀ hμ₀ hs₀_hi)
  have hcomp := (hbase ▸ hasFDerivAt_rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi).comp P₀
    ((hasFDerivAt_id P₀).prodMk hwF_d)
  have hev0 : (rightImplicitF α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi ∘ fun P ↦ (P, wF P)) =ᶠ[𝓝 P₀]
      fun _ ↦ (0 : RightBCF3) :=
    (rightManifoldW_eq_perron hα₀ hμ₀ hs₀_hi).mono fun P hP ↦ sub_eq_zero.mpr hP
  have hzero := hcomp.unique ((hasFDerivAt_const (0 : RightBCF3) P₀).congr_of_eventuallyEq hev0)
  have hwF_fderiv : fderiv ℝ wF P₀ =
      (rightPerronOp α₀ s₀ κ₀ hκ₀ hν).comp (dCoherent2RightP α₀ β₀ h₀ μ₀) := by
    refine ContinuousLinearMap.ext fun ΔP' ↦ ?_
    have hΔ := DFunLike.congr_fun hzero ΔP'
    simp only [zero_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] at hΔ
    exact sub_eq_zero.mp hΔ
  have hdE := ((contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi).differentiableAt (by simp)).snd
    |>.hasFDerivAt
  let ev23 : RightBCF3 →L[ℝ] ℝ × ℝ :=
    ((BoundedContinuousFunction.evalCLM ℝ ⟨ξ, hξ⟩).comp
      ((ContinuousLinearMap.fst ℝ RightBCF RightBCF).comp
        (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF)))).prod
    ((BoundedContinuousFunction.evalCLM ℝ ⟨ξ, hξ⟩).comp
      ((ContinuousLinearMap.snd ℝ RightBCF RightBCF).comp
        (ContinuousLinearMap.snd ℝ RightBCF (RightBCF × RightBCF))))
  have hsol_eq : (fun P ↦ (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ).2) =
      (fun P ↦ (EPiSaddleCodim2 P).2) + ⇑ev23 ∘ wF := funext fun P ↦ by
    dsimp only [wF]; ext <;> simp [rightManifoldSol_apply, ev23, max_eq_left hξ]
  rw [hsol_eq, (hdE.add (ev23.hasFDerivAt.comp P₀ hwF_d)).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, hwF_fderiv]
  set c := fderiv ℝ (fun P ↦ (EPiSaddleCodim2 P).2) P₀ ΔP
  have hc1 : fderiv ℝ (fun P ↦ (EPiSaddleCodim2 P).2.1) (baseParam7 α₀ β₀ h₀ μ₀) ΔP = c.1 := by
    change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ fun P ↦ (EPiSaddleCodim2 P).2) P₀ ΔP = c.1
    rw [((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp P₀ hdE).fderiv]; rfl
  have hc2 : fderiv ℝ (fun P ↦ (EPiSaddleCodim2 P).2.2) (baseParam7 α₀ β₀ h₀ μ₀) ΔP = c.2 := by
    change fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ fun P ↦ (EPiSaddleCodim2 P).2) P₀ ΔP = c.2
    rw [((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp P₀ hdE).fderiv]; rfl
  set d := dCoherent2RightP α₀ β₀ h₀ μ₀ ΔP; set fP := forRightCLM α₀ β₀ s₀ Ω₀ κ₀ ΔP
  have hev_op : ev23 (rightPerronOp α₀ s₀ κ₀ hκ₀ hν d) = rightPerronPQ α₀ s₀ κ₀ d.2.1 d.2.2 ξ := by
    have h := rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν d ⟨ξ, hξ⟩
    exact Prod.ext (congrArg (fun x ↦ x.2.1) h) (congrArg (fun x ↦ x.2.2) h)
  rw [hev_op]; set gA2 := d.2.1 - fP.2.1; set gA3 := d.2.2 - fP.2.2
  have hadd : rightPerronPQ α₀ s₀ κ₀ d.2.1 d.2.2 ξ =
      rightPerronPQ α₀ s₀ κ₀ fP.2.1 fP.2.2 ξ + rightPerronPQ α₀ s₀ κ₀ gA2 gA3 ξ := by
    rw [← rightPerronPQ_add hν]; congr 2 <;> simp [gA2, gA3]
  have hA : rightPerronPQ α₀ s₀ κ₀ gA2 gA3 ξ = -c := by
    rw [rightPerronPQ_eq_integral hν, ← rightPerronPQ_A23_const hν c (ξ := ξ)]; congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := hξ.trans (hτ : ξ ≤ τ)
    refine congrArg (_ • ·) (congrArg (varRot _) ?_)
    ext <;> dsimp only [gA2, gA3, d, fP, dCoherent2RightP, κ₀, s₀, Ω₀, P₀] <;>
      simp only [rightExt_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply',
        sub_apply, add_apply, smul_apply, mul_apply, constRightBCFCLM_apply, bcfMap_apply,
        rightTheta0BCF_apply, max_eq_left hτ0, smul_eq_mul, hc1, hc2, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd] <;> ring
  have hF : rightPerronPQ α₀ s₀ κ₀ fP.2.1 fP.2.2 ξ = -(∫ τ in Set.Ici ξ,
      (varRadius α₀ s₀ κ₀ ξ / varRadius α₀ s₀ κ₀ τ) •
        varRot (-s₀ * (ξ - τ)) (varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP)) := by
    rw [rightPerronPQ_eq_integral hν]; congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ ?_
    have hτ0 : 0 ≤ τ := hξ.trans (hτ : ξ ≤ τ)
    simp only [rightExt_apply, max_eq_left hτ0]
    rw [show (fP.2.1 ⟨τ, hτ0⟩, fP.2.2 ⟨τ, hτ0⟩) = varForcingPQ α₀ β₀ s₀ Ω₀ κ₀ τ ΔP from
      forRightCLM_eval_pq α₀ β₀ s₀ Ω₀ κ₀ ΔP hτ0]
  rw [hadd, hA, hF]; abel

/-! ### 2. Exponential Convergence of `rightManifoldSol` as `ξ → +∞` -/

private lemma coherent2Field_EPiSaddleCodim2_eq_zero {P : Param7} :
    coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
      (EPiSaddleCodim2 P) = 0 :=
  ((hasDerivAt_const (0 : ℝ) (EPiSaddleCodim2 P)).unique
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp (EPiSaddleCodim2_isCoherent2Sol P) 0)).symm

private lemma rightManifold_theta_exp_decay {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    let κ₀ := Real.sqrt (-μ₀)
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      ∀ ξ ≥ 0, 0 < Real.pi - (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ).1 ∧
        Real.pi - (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ).1 ≤
          (Real.pi / 2) * Real.exp (-(κ₀ / Real.pi) * ξ) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  have hE_c := (contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi).continuousAt
  have hw_c := (contDiffAt_rightManifoldW hα₀ hμ₀ hs₀_hi).continuousAt
  have hp_base : (EPiSaddleCodim2 P₀).2.1 = κ₀ := by
    rw [EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi]
  have hp_ev : ∀ᶠ P in 𝓝 P₀, |(EPiSaddleCodim2 P).2.1 - κ₀| < κ₀ / 4 :=
    ((continuous_fst.comp continuous_snd).continuousAt.comp hE_c).sub continuousAt_const |>.abs
      |>.eventually (Iio_mem_nhds (by
        change |(EPiSaddleCodim2 P₀).2.1 - κ₀| < κ₀ / 4
        rw [hp_base, sub_self, abs_zero]; exact div_pos hκ₀ (by norm_num)))
  have hw_ev : ∀ᶠ P in 𝓝 P₀, ‖rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P‖ < κ₀ / 4 :=
    (hw_c.norm).eventually (Iio_mem_nhds (by
      dsimp only [P₀]; rw [rightManifoldW_baseParam7 hα₀ hμ₀ hs₀_hi, norm_zero]
      exact div_pos hκ₀ (by norm_num)))
  filter_upwards [rightManifoldSol_zero_theta hα₀ hμ₀ hs₀_hi,
    rightManifoldSol_hasDerivWithinAt hα₀ hμ₀ hs₀_hi,
    rightManifoldSol_theta_mem_Ioo hα₀ hμ₀ hs₀_hi, hp_ev, hw_ev] with P h0 hd hmem hp_bd hw_bd ξ hξ
  let u := rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  have hp_ge : ∀ τ ≥ 0, κ₀ / 2 ≤ (u τ).2.1 := fun τ hτ ↦ by
    have h2 : |w.2.1 ⟨τ, hτ⟩| ≤ κ₀ / 4 :=
      ((w.2.1.norm_coe_le_norm ⟨τ, hτ⟩).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans
        hw_bd.le
    have hu21 : (u τ).2.1 = (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨τ, hτ⟩ := by
      dsimp only [u, w]; rw [rightManifoldSol_apply]; dsimp only
      rw [show (⟨max τ 0, le_max_right τ 0⟩ : Set.Ici (0 : ℝ)) = ⟨τ, hτ⟩ from
        Subtype.ext (max_eq_left hτ)]
    rw [hu21]; linarith [(abs_le.mp hp_bd.le).1, (abs_le.mp h2).1]
  have hθ_cont : ContinuousOn (fun t ↦ (u t).1) (Set.Ici 0) :=
    fun τ hτ ↦ (hd τ hτ).continuousWithinAt.fst
  have hmono : StrictMonoOn (fun t ↦ (u t).1) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hθ_cont fun τ hτ ↦ by
      rw [interior_Ici] at hτ
      have hdt : HasDerivAt (fun t ↦ (u t).1) (Real.sin (u τ).1 * (u τ).2.1) τ := by
        simpa only [coherent2Field_apply, ContinuousLinearMap.coe_fst', Function.comp_def] using
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt τ
            ((hd τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)))
      rw [hdt.deriv]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (hmem τ hτ.le).1 (hmem τ hτ.le).2)
        (by linarith [hp_ge τ hτ.le])
  have hθ_ge_pi2 : ∀ τ ≥ 0, Real.pi / 2 ≤ (u τ).1 := fun τ hτ ↦
    h0 ▸ hmono.monotoneOn le_rfl hτ hτ
  let V : ℝ → ℝ := fun t ↦ Real.pi - (u t).1
  have hV_cont : ContinuousOn V (Set.Ici 0) := continuousOn_const.sub hθ_cont
  have hV_d : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt V (-Real.sin (u t).1 * (u t).2.1) (Set.Ici t) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (fun τ ↦ (u τ).1) (Real.sin (u t).1 * (u t).2.1) (Set.Ici 0) t := by
      simpa only [coherent2Field_apply, ContinuousLinearMap.coe_fst', Function.comp_def] using
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht))
    exact ((hasDerivWithinAt_const t _ Real.pi).sub (h1.mono (Ici_subset_Ici.mpr ht))).congr_deriv
      (by ring)
  have hV_le : ∀ t ∈ Set.Ici (0 : ℝ),
      -Real.sin (u t).1 * (u t).2.1 ≤ -(κ₀ / Real.pi) * V t := fun t ht ↦ by
    have hsin_ge : 2 / Real.pi * V t ≤ Real.sin (u t).1 :=
      Real.sin_pi_sub (u t).1 ▸ Real.mul_le_sin (sub_nonneg.mpr (hmem t ht).2.le)
        (by dsimp [V]; linarith [hθ_ge_pi2 t ht])
    have hmul := mul_le_mul hsin_ge (hp_ge t ht) (by positivity)
      (Real.sin_nonneg_of_mem_Icc ⟨(hmem t ht).1.le, (hmem t ht).2.le⟩)
    have heq : 2 / Real.pi * V t * (κ₀ / 2) = (κ₀ / Real.pi) * V t := by ring
    linarith
  have hcmp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_d hV_le hξ
  rw [show V 0 = Real.pi / 2 by simp only [V, u, h0]; ring, sub_zero] at hcmp
  exact ⟨sub_pos.mpr (hmem ξ hξ).2, hcmp⟩

private lemma rightResidual_frac_le {β ccp cosθ : ℝ}
    (hccp : |ccp| ≤ 1 / 2) (hcos : |cosθ| ≤ 1) :
    |β * ccp / ((1 + ccp * cosθ) * (1 - ccp))| ≤ 4 * |β| := by
  have hd1 : 1 / 2 ≤ 1 - ccp := by linarith [(abs_le.mp hccp).2]
  have hmc : |ccp * cosθ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hcos).trans hccp
  have hd2 : 1 / 2 ≤ 1 + ccp * cosθ := by linarith [(abs_le.mp hmc).1]
  have hden : 1 / 4 ≤ (1 + ccp * cosθ) * (1 - ccp) := by nlinarith
  rw [abs_div, abs_of_pos (show 0 < (1 + ccp * cosθ) * (1 - ccp) by linarith),
    div_le_iff₀ (by linarith), abs_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith : |ccp| ≤ 1) (abs_nonneg _)).trans
    (by nlinarith [abs_nonneg β])

private lemma rightResidual_pq_abs_le {P : Param7} {α₀ s₀ κ₀ θ θ₀ w₂ w₃ : ℝ}
    (hccp : |P.1| ≤ 1 / 2) :
    let p_eq := (EPiSaddleCodim2 P).2.1
    let q_eq := (EPiSaddleCodim2 P).2.2
    let u : ℝ × ℝ × ℝ := (θ, p_eq + w₂, q_eq + w₃)
    let f := coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u
    let L₁ := |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀| * |Real.pi - θ₀| + 2 * |κ₀ - p_eq| +
      2 * |p_eq| * |Real.pi - θ| + |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + (|w₂| + |w₃|)
    let Cθ := (|p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1| +
      (2 * |p_eq| * |q_eq| + 4 * |P.2.2.1|)) * |Real.pi - θ|
    max |f.2.1 - (-(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₂ + s₀ * w₃)|
        |f.2.2 - (-s₀ * w₂ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₃)| ≤
      L₁ * max |w₂| |w₃| + Cθ := by
  intro p_eq q_eq u f L₁ Cθ
  have h0 := coherent2Field_EPiSaddleCodim2_eq_zero (P := P)
  have h0_2 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) h0
  have h0_3 := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) h0
  simp only [coherent2Field_apply, EPiSaddleCodim2_apply, Real.cos_pi, mul_neg_one, Prod.snd_zero,
    Prod.fst_zero] at h0_2 h0_3
  have hden1 : 1 / 2 ≤ 1 - P.1 := by linarith [(abs_le.mp hccp).2]
  have hden2 : 1 / 2 ≤ 1 + P.1 * Real.cos θ := by
    have hcos : |P.1 * Real.cos θ| ≤ 1 / 2 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hccp
    linarith [(abs_le.mp hcos).1]
  have hcθ0 : |Real.cos θ₀ + 1| ≤ |Real.pi - θ₀| := by
    simpa [Real.cos_pi, sub_neg_eq_add, abs_sub_comm] using Real.abs_cos_sub_cos_le θ₀ Real.pi
  have hcθ : |Real.cos θ + 1| ≤ |Real.pi - θ| := by
    simpa [Real.cos_pi, sub_neg_eq_add, abs_sub_comm] using Real.abs_cos_sub_cos_le θ Real.pi
  let W := max |w₂| |w₃|
  have hw2 : |w₂| ≤ W := le_max_left _ _; have hw3 : |w₃| ≤ W := le_max_right _ _
  have hr2 : f.2.1 - (-(α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₂ + s₀ * w₃) =
      ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1) - 2 * (κ₀ - p_eq) -
        2 * p_eq * (Real.cos θ + 1) - Real.cos θ * w₂) * w₂ +
      ((P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ + Real.cos θ * w₃) * w₃ -
      (p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1) * (Real.cos θ + 1) := by
    rw [← sub_zero f.2.1, ← h0_2]; dsimp [f, u, p_eq, q_eq]
    simp only [coherent2Field_apply, EPiSaddleCodim2_apply]; ring
  have hr3 : f.2.2 - (-s₀ * w₂ - (α₀ * s₀ + 2 * κ₀ * Real.cos θ₀) * w₃) =
      ((s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ - Real.cos θ * w₃) * w₂ +
      ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1) - 2 * (κ₀ - p_eq) -
        2 * p_eq * (Real.cos θ + 1) - Real.cos θ * w₂) * w₃ +
      (P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 - P.1)) - 2 * p_eq * q_eq) *
        (Real.cos θ + 1) := by
    rw [← sub_zero f.2.2, ← h0_3]; dsimp [f, u, p_eq, q_eq]
    simp only [coherent2Field_apply, EPiSaddleCodim2_apply]
    field_simp [show (1 : ℝ) + -P.1 ≠ 0 by linarith, show (1 : ℝ) - P.1 ≠ 0 by linarith,
      show (1 : ℝ) + P.1 * Real.cos θ ≠ 0 by linarith]; ring
  have h1 : |2 * κ₀ * (Real.cos θ₀ + 1)| ≤ 2 * |κ₀| * |Real.pi - θ₀| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hcθ0 (by positivity)
  have h2 : |2 * (κ₀ - p_eq)| = 2 * |κ₀ - p_eq| := by rw [abs_mul, abs_of_pos two_pos]
  have h3 : |2 * p_eq * (Real.cos θ + 1)| ≤ 2 * |p_eq| * |Real.pi - θ| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left hcθ (by positivity)
  have h4 : |Real.cos θ * w₂| ≤ |w₂| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))
  have hc_q : |2 * q_eq * Real.cos θ| ≤ 2 * |q_eq| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
  have hc_w3 : |Real.cos θ * w₃| ≤ |w₃| :=
    (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))
  have hA : |(α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1) - 2 * (κ₀ - p_eq) -
      2 * p_eq * (Real.cos θ + 1) - Real.cos θ * w₂| ≤
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀| * |Real.pi - θ₀| + 2 * |κ₀ - p_eq| +
        2 * |p_eq| * |Real.pi - θ| + |w₂| := by
    linarith [abs_sub ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1) -
        2 * (κ₀ - p_eq) - 2 * p_eq * (Real.cos θ + 1)) (Real.cos θ * w₂),
      abs_sub ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1) -
        2 * (κ₀ - p_eq)) (2 * p_eq * (Real.cos θ + 1)),
      abs_sub ((α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) + 2 * κ₀ * (Real.cos θ₀ + 1)) (2 * (κ₀ - p_eq)),
      abs_add_le (α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) (2 * κ₀ * (Real.cos θ₀ + 1))]
  have hB2 : |(P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ + Real.cos θ * w₃| ≤
      |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + |w₃| := by
    linarith [abs_add_le ((P.2.2.2.2.2.1 - s₀) + 2 * q_eq * Real.cos θ) (Real.cos θ * w₃),
      abs_add_le (P.2.2.2.2.2.1 - s₀) (2 * q_eq * Real.cos θ)]
  have hB3 : |(s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ - Real.cos θ * w₃| ≤
      |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| + |w₃| := by
    linarith [abs_sub ((s₀ - P.2.2.2.2.2.1) - 2 * q_eq * Real.cos θ) (Real.cos θ * w₃),
      abs_sub (s₀ - P.2.2.2.2.2.1) (2 * q_eq * Real.cos θ), abs_sub_comm s₀ P.2.2.2.2.2.1]
  have hC2 : |(p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1) * (Real.cos θ + 1)| ≤ Cθ :=
    (abs_mul _ _).trans_le <| (mul_le_mul_of_nonneg_left hcθ (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _))
  have hC3 : |(P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 - P.1)) - 2 * p_eq * q_eq) *
      (Real.cos θ + 1)| ≤ Cθ := by
    have hfrac := rightResidual_frac_le (β := P.2.2.1) hccp (Real.abs_cos_le_one θ)
    have h2pq : |2 * p_eq * q_eq| = 2 * |p_eq| * |q_eq| := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
    have hpre : |P.2.2.1 * P.1 / ((1 + P.1 * Real.cos θ) * (1 - P.1)) - 2 * p_eq * q_eq| ≤
        2 * |p_eq| * |q_eq| + 4 * |P.2.2.1| := (abs_sub _ _).trans (by linarith)
    exact (abs_mul _ _).trans_le <| (mul_le_mul hpre hcθ (abs_nonneg _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _))
  rw [max_le_iff]; constructor
  · rw [hr2]; refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) hC2)).trans ?_
    rw [abs_mul, abs_mul]; have := mul_le_mul hA hw2 (abs_nonneg _) (by positivity)
    have := mul_le_mul hB2 hw3 (abs_nonneg _) (by positivity); dsimp [L₁]; linarith
  · rw [hr3]; refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hC3)).trans ?_
    rw [abs_mul, abs_mul]; have := mul_le_mul hB3 hw2 (abs_nonneg _) (by positivity)
    have := mul_le_mul hA hw3 (abs_nonneg _) (by positivity); dsimp [L₁]; linarith

/-- For $P$ near `baseParam7 α₀ β₀ h₀ μ₀`, `rightManifoldSol` converges exponentially as
$\xi \to +\infty$ to `EPiSaddleCodim2 P`. -/
theorem rightManifoldSol_tendsto_atTop {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      Tendsto (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P) atTop
        (𝓝 (EPiSaddleCodim2 P)) := by
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  set ν := 2 * κ₀ - α₀ * s₀; have hν : 0 < ν := codim2_nu_pos hα₀ hs₀_hi
  have hE_c := (contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi).continuousAt
  have hw_c := (contDiffAt_rightManifoldW hα₀ hμ₀ hs₀_hi).continuousAt
  have hL0 : |α₀ * s₀ - P₀.2.1 * P₀.2.2.2.2.2.1| + 2 * |κ₀ - (EPiSaddleCodim2 P₀).2.1| +
      |P₀.2.2.2.2.2.1 - s₀| + 2 * |(EPiSaddleCodim2 P₀).2.2| +
      2 * ‖rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P₀‖ = 0 := by
    dsimp only [P₀]
    rw [EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi, rightManifoldW_baseParam7 hα₀ hμ₀ hs₀_hi,
      baseParam7_apply]; simp [κ₀, s₀]
  have hL_cont : ContinuousAt (fun P : Param7 ↦
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀ - (EPiSaddleCodim2 P).2.1| +
        |P.2.2.2.2.2.1 - s₀| + 2 * |(EPiSaddleCodim2 P).2.2| +
        2 * ‖rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P‖) P₀ := by
    have hc1 : ContinuousAt (fun P : Param7 ↦ α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1) P₀ := by fun_prop
    have hc2 : ContinuousAt (fun P : Param7 ↦ κ₀ - (EPiSaddleCodim2 P).2.1) P₀ :=
      continuousAt_const.sub ((continuous_fst.comp continuous_snd).continuousAt.comp hE_c)
    have hc3 : ContinuousAt (fun P : Param7 ↦ P.2.2.2.2.2.1 - s₀) P₀ := by fun_prop
    have hc4 : ContinuousAt (fun P : Param7 ↦ (EPiSaddleCodim2 P).2.2) P₀ :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hE_c
    exact (((hc1.abs.add (continuousAt_const.mul hc2.abs)).add hc3.abs).add
      (continuousAt_const.mul hc4.abs)).add (continuousAt_const.mul hw_c.norm)
  have hL_ev : ∀ᶠ P in 𝓝 P₀,
      |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| + 2 * |κ₀ - (EPiSaddleCodim2 P).2.1| +
        |P.2.2.2.2.2.1 - s₀| + 2 * |(EPiSaddleCodim2 P).2.2| +
        2 * ‖rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P‖ < ν / 32 :=
    hL_cont.eventually (Iio_mem_nhds (by dsimp only [P₀] at hL0 ⊢; rw [hL0]; positivity))
  have hccp_ev : ∀ᶠ P : Param7 in 𝓝 P₀, |P.1| ≤ 1 / 2 :=
    ((continuous_abs.comp continuous_fst).continuousAt.eventually
      (Iio_mem_nhds (by dsimp only [P₀]; simp))).mono fun _ h ↦ h.le
  filter_upwards [rightManifold_theta_exp_decay hα₀ hμ₀ hs₀_hi,
    rightManifoldW_eq_perron_pt hα₀ hμ₀ hs₀_hi, hL_ev, hccp_ev]
    with P hθ_dec ⟨g, hw_eq, hg_eq⟩ hL_lt hccp_le
  let u := rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  let w := rightManifoldW α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P
  have hθ_sub_lim : Tendsto (fun ξ ↦ Real.pi - (u ξ).1) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun ξ ↦ (Real.pi / 2) * Real.exp (-(κ₀ / Real.pi) * ξ)) atTop (𝓝 0) := by
      have hk_neg : -(κ₀ / Real.pi) < 0 := neg_lt_zero.mpr (div_pos hκ₀ Real.pi_pos)
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hk_neg tendsto_id)).const_mul (Real.pi / 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
      (eventually_ge_atTop 0 |>.mono fun ξ hξ ↦ (hθ_dec ξ hξ).1.le)
      (eventually_ge_atTop 0 |>.mono fun ξ hξ ↦ (hθ_dec ξ hξ).2)
  have hθ_lim : Tendsto (fun ξ ↦ (u ξ).1) atTop (𝓝 Real.pi) := by
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := Real.pi)).sub hθ_sub_lim
  have hθ0_sub_lim : Tendsto (fun ξ ↦ Real.pi - rightTheta0 κ₀ ξ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun ξ ↦ rightTheta0 κ₀ ξ) atTop (𝓝 Real.pi) := by
      have h1 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ₀ tendsto_id))).const_mul 2
      simpa [rightTheta0_apply, Function.comp_def, id_eq, mul_div_cancel₀ Real.pi two_ne_zero]
        using h1
    simpa [sub_self] using (tendsto_const_nhds (x := Real.pi)).sub h0
  have hpq_lim : Tendsto (fun ξ ↦
      ((u ξ).2.1 - (EPiSaddleCodim2 P).2.1, (u ξ).2.2 - (EPiSaddleCodim2 P).2.2))
      atTop (𝓝 (0, 0)) := by
    rw [Metric.tendsto_nhds]; intro ε hε; simp only [Filter.eventually_atTop]
    let p_eq := (EPiSaddleCodim2 P).2.1; let q_eq := (EPiSaddleCodim2 P).2.2
    let Cθ_coef := |p_eq ^ 2 - q_eq ^ 2 + P.2.2.2.2.1| + (2 * |p_eq| * |q_eq| + 4 * |P.2.2.1|)
    let C_rad := 2 * |κ₀| + 2 * |p_eq|; let c_lip := (ν / 32) / (C_rad + 1)
    let c_tail := (ε / 4) / ((8 / ν) * (Cθ_coef + 1))
    have hc_lip : 0 < c_lip := div_pos (by positivity) (by positivity)
    have hc_tail : 0 < c_tail := div_pos (by positivity) (by positivity)
    obtain ⟨T, hT⟩ := eventually_atTop.mp <| (eventually_ge_atTop (0 : ℝ)).and
      ((hθ_sub_lim.eventually (Iio_mem_nhds (lt_min hc_lip hc_tail))).and
        (hθ0_sub_lim.eventually (Iio_mem_nhds (lt_min hc_lip hc_tail))))
    have hT0 : 0 ≤ T := (hT T le_rfl).1
    let R₀ := max ‖w.2.1‖ ‖w.2.2‖; have hR₀_nn : 0 ≤ R₀ := le_max_of_le_left (norm_nonneg _)
    have hind : ∀ n : ℕ, ∀ ξ (hξ : T ≤ ξ),
        max |w.2.1 ⟨ξ, hT0.trans hξ⟩| |w.2.2 ⟨ξ, hT0.trans hξ⟩| ≤
          (1 / 2 : ℝ) ^ n * R₀ + 2 * (ε / 4) := by
      intro n; induction n with
      | zero =>
        intro ξ hξ; have hξ0 : 0 ≤ ξ := hT0.trans hξ
        have h1 : |w.2.1 ⟨ξ, hξ0⟩| ≤ R₀ :=
          ((Real.norm_eq_abs _).symm.trans_le (w.2.1.norm_coe_le_norm ⟨ξ, hξ0⟩)).trans
            (le_max_left _ _)
        have h2 : |w.2.2 ⟨ξ, hξ0⟩| ≤ R₀ :=
          ((Real.norm_eq_abs _).symm.trans_le (w.2.2.norm_coe_le_norm ⟨ξ, hξ0⟩)).trans
            (le_max_right _ _)
        simpa [pow_zero, one_mul] using le_add_of_le_of_nonneg (max_le h1 h2) (by linarith)
      | succ n ih =>
        intro ξ hξT; have hξ0 : 0 ≤ ξ := hT0.trans hξT
        let R := (1 / 2 : ℝ) ^ n * R₀ + 2 * (ε / 4); have hR_nn : 0 ≤ R := by positivity
        let B := (ν / 16) * R + (ν / 8) * (ε / 4); have hB_nn : 0 ≤ B := by positivity
        have hg_tail : ∀ τ ≥ T, max |rightExt g.2.1 τ| |rightExt g.2.2 τ| ≤ B := fun τ hτT ↦ by
          have hτ0 : 0 ≤ τ := hT0.trans hτT; have hτ_sm := hT τ hτT
          have hθ_nn : 0 ≤ Real.pi - (u τ).1 := (hθ_dec τ hτ0).1.le
          have hθ0_nn : 0 ≤ Real.pi - rightTheta0 κ₀ τ := by
            rw [rightTheta0_apply]; linarith [Real.arctan_lt_pi_div_two (Real.exp (κ₀ * τ))]
          rw [rightExt_of_nonneg g.2.1 hτ0, rightExt_of_nonneg g.2.2 hτ0]
          have h2_eq := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (hg_eq hτ0)
          have h3_eq := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (hg_eq hτ0)
          simp only [Prod.fst_sub, Prod.snd_sub, sub_zero] at h2_eq h3_eq
          have hu_eq : u τ = ((u τ).1, p_eq + w.2.1 ⟨τ, hτ0⟩, q_eq + w.2.2 ⟨τ, hτ0⟩) := by
            ext <;> simp [u, rightManifoldSol_apply, p_eq, q_eq, max_eq_left hτ0, w]
          have hbd := rightResidual_pq_abs_le (P := P) (α₀ := α₀) (s₀ := s₀) (κ₀ := κ₀)
            (θ := (u τ).1) (θ₀ := rightTheta0 κ₀ τ)
            (w₂ := w.2.1 ⟨τ, hτ0⟩) (w₃ := w.2.2 ⟨τ, hτ0⟩) hccp_le
          dsimp only at hbd; rw [← hu_eq] at hbd; rw [h2_eq, h3_eq]
          have hw_sum : |w.2.1 ⟨τ, hτ0⟩| + |w.2.2 ⟨τ, hτ0⟩| ≤ 2 * ‖w‖ := by
            have h1 : |w.2.1 ⟨τ, hτ0⟩| ≤ ‖w‖ :=
              ((Real.norm_eq_abs _).symm.trans_le (w.2.1.norm_coe_le_norm ⟨τ, hτ0⟩)).trans
                ((norm_fst_le w.2).trans (norm_snd_le w))
            have h2 : |w.2.2 ⟨τ, hτ0⟩| ≤ ‖w‖ :=
              ((Real.norm_eq_abs _).symm.trans_le (w.2.2.norm_coe_le_norm ⟨τ, hτ0⟩)).trans
                ((norm_snd_le w.2).trans (norm_snd_le w))
            linarith
          have ha_θ : |Real.pi - (u τ).1| < c_lip :=
            (abs_of_nonneg hθ_nn).symm ▸ (hτ_sm.2.1.trans_le (min_le_left _ _))
          have ha_θ0 : |Real.pi - rightTheta0 κ₀ τ| < c_lip :=
            (abs_of_nonneg hθ0_nn).symm ▸ (hτ_sm.2.2.trans_le (min_le_left _ _))
          have hrad_le : 2 * |κ₀| * |Real.pi - rightTheta0 κ₀ τ| +
              2 * |p_eq| * |Real.pi - (u τ).1| ≤ ν / 32 := by
            have h1 := mul_le_mul_of_nonneg_left ha_θ0.le (by positivity : 0 ≤ 2 * |κ₀|)
            have h2 := mul_le_mul_of_nonneg_left ha_θ.le (by positivity : 0 ≤ 2 * |p_eq|)
            have h3 : (2 * |κ₀| + 2 * |p_eq|) * c_lip ≤ (C_rad + 1) * c_lip :=
              mul_le_mul_of_nonneg_right (by change C_rad ≤ C_rad + 1; linarith) hc_lip.le
            have h4 : (C_rad + 1) * c_lip = ν / 32 := mul_div_cancel₀ (ν / 32) (by positivity)
            linarith
          have hL_le : |α₀ * s₀ - P.2.1 * P.2.2.2.2.2.1| +
              2 * |κ₀| * |Real.pi - rightTheta0 κ₀ τ| + 2 * |κ₀ - p_eq| +
              2 * |p_eq| * |Real.pi - (u τ).1| + |P.2.2.2.2.2.1 - s₀| + 2 * |q_eq| +
              (|w.2.1 ⟨τ, hτ0⟩| + |w.2.2 ⟨τ, hτ0⟩|) ≤ ν / 16 := by
            linarith [hL_lt, hw_sum, hrad_le]
          have ha_θt : |Real.pi - (u τ).1| ≤ c_tail :=
            (abs_of_nonneg hθ_nn).symm ▸ (hτ_sm.2.1.trans_le (min_le_right _ _)).le
          have hC_le : Cθ_coef * |Real.pi - (u τ).1| ≤ (ν / 8) * (ε / 4) := by
            have h1 : Cθ_coef * |Real.pi - (u τ).1| ≤ (Cθ_coef + 1) * c_tail :=
              mul_le_mul (le_add_of_nonneg_right zero_le_one) ha_θt (abs_nonneg _) (by positivity)
            have h2 : (Cθ_coef + 1) * c_tail = (ν / 8) * (ε / 4) := by
              have hC1 : Cθ_coef + 1 ≠ 0 := by positivity
              dsimp only [c_tail]; field_simp [hC1, hν.ne']
            exact h1.trans_eq h2
          refine hbd.trans ?_; change _ * _ + Cθ_coef * |Real.pi - (u τ).1| ≤ B; dsimp only [B]
          exact add_le_add (mul_le_mul hL_le (ih τ hτT) (by positivity) (by positivity)) hC_le
        have hperr := rightPerronPQ_tail_le hκ₀ hν g.2.1 g.2.2 hT0 hξT hB_nn hg_tail
        have hw23_eq : (w.2.1 ⟨ξ, hξ0⟩, w.2.2 ⟨ξ, hξ0⟩) =
            rightPerronPQ α₀ s₀ κ₀ g.2.1 g.2.2 ξ := by
          have h1 := congrArg (fun x : RightBCF3 ↦ (x.2.1 ⟨ξ, hξ0⟩, x.2.2 ⟨ξ, hξ0⟩)) hw_eq
          have h2 := rightPerronOp_apply α₀ s₀ κ₀ hκ₀ hν g ⟨ξ, hξ0⟩
          exact h1.trans (Prod.ext (congrArg (fun x ↦ x.2.1) h2) (congrArg (fun x ↦ x.2.2) h2))
        rw [← hw23_eq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hperr
        refine hperr.trans_eq ?_; rw [show 2 * κ₀ - α₀ * s₀ = ν from rfl]
        dsimp only [B, R]; field_simp [hν.ne']; ring
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * R₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (1 / 2 : ℝ) < 1)).mul_const R₀
    obtain ⟨n, hn⟩ := (hpow.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists
    refine ⟨T, fun ξ hξT ↦ ?_⟩; have hξ0 : 0 ≤ ξ := hT0.trans hξT
    have hw_eq2 : (u ξ).2.1 - (EPiSaddleCodim2 P).2.1 = w.2.1 ⟨ξ, hξ0⟩ := by
      simp [u, rightManifoldSol_apply, max_eq_left hξ0, w]
    have hw_eq3 : (u ξ).2.2 - (EPiSaddleCodim2 P).2.2 = w.2.2 ⟨ξ, hξ0⟩ := by
      simp [u, rightManifoldSol_apply, max_eq_left hξ0, w]
    rw [dist_eq_norm, ← Prod.zero_eq_mk, sub_zero, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, hw_eq2, hw_eq3]
    exact (hind n ξ hξT).trans_lt (by linarith)
  have h2 : Tendsto (fun ξ ↦ ((u ξ).2.1, (u ξ).2.2)) atTop
      (𝓝 ((EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2)) := by
    simpa using hpq_lim.add_const ((EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2)
  have hpi_eq : (EPiSaddleCodim2 P).1 = Real.pi := by simp [EPiSaddleCodim2_apply]
  simpa [show ((EPiSaddleCodim2 P).1, (EPiSaddleCodim2 P).2.1, (EPiSaddleCodim2 P).2.2) =
    EPiSaddleCodim2 P from rfl, hpi_eq] using hθ_lim.prodMk_nhds h2

/-- When $0 < s_0 < 2\sqrt{-\mu_0}/\alpha_0$, `rightManifoldSol` converges exponentially as
$\xi \to +\infty$ to `ZPiMinus` near `baseParam7`. -/
theorem rightManifoldSol_tendsto_ZPiMinus_atTop {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 0 < s0Param α₀ β₀ h₀ μ₀)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀),
      Tendsto (rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P) atTop
        (𝓝 (ZPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2)) := by
  filter_upwards [rightManifoldSol_tendsto_atTop hα₀ hμ₀ hs₀_hi,
    eventually_EPiSaddleCodim2_eq_ZPiMinus hα₀ hμ₀ hs₀_lo hs₀_hi] with P h_tend hE_eq
  rw [EPiMinus_apply] at hE_eq; exact hE_eq ▸ h_tend

/-! ### 3. Local Uniqueness Near `homDWProfile μ₀ 1` on `[0, ∞)` -/

/-- Local uniqueness of `rightManifoldSol` among half-line solutions staying uniformly close to
`homDWProfile μ₀ 1` on $[0, \infty)$ with $\theta(0) = \pi / 2$. -/
theorem rightManifoldSol_localUnique {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∃ δ > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ u : ℝ → ℝ × ℝ × ℝ,
      IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
      (∀ ξ ≥ 0, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ) →
      (u 0).1 = Real.pi / 2 →
      ∀ ξ ≥ 0, u ξ = rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ := by
  obtain ⟨δW, hδW, huniq⟩ := rightManifoldW_unique_of_solve hα₀ hμ₀ hs₀_hi
  set P₀ := baseParam7 α₀ β₀ h₀ μ₀; set κ₀ := Real.sqrt (-μ₀)
  have hE_c := (contDiffAt_EPiSaddleCodim2 hα₀ hμ₀ hs₀_hi).continuousAt
  have hE_ev : ∀ᶠ P in 𝓝 P₀, ‖(EPiSaddleCodim2 P).2 - (κ₀, (0 : ℝ))‖ < δW / 4 := by
    have heq : (EPiSaddleCodim2 P₀).2 = (κ₀, (0 : ℝ)) := by
      dsimp only [P₀]; rw [EPiSaddleCodim2_baseParam7 hα₀ hμ₀ hs₀_hi]
    exact ((hE_c.snd.sub continuousAt_const).norm).eventually (Iio_mem_nhds (by
      change ‖(EPiSaddleCodim2 P₀).2 - (κ₀, (0 : ℝ))‖ < δW / 4
      rw [heq, sub_self, norm_zero]; positivity))
  refine ⟨δW / 4, by positivity, ?_⟩
  filter_upwards [huniq, hE_ev] with P hP hE u hu_sol hu_dist hu0 ξ hξ
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol t).continuousAt
  have hdist_le : ∀ τ : Set.Ici (0 : ℝ), ‖u τ.1 - homDWProfile μ₀ 1 τ.1‖ ≤ δW / 4 := fun τ ↦
    (dist_eq_norm (u τ.1) (homDWProfile μ₀ 1 τ.1)).symm.trans_le (hu_dist τ.1 τ.2).le
  let w₁ : RightBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Ici (0 : ℝ) ↦ (u τ.1).1 - rightTheta0 κ₀ τ.1)
    ((continuous_fst.comp (hu_cont.comp continuous_subtype_val)).sub
      (by simp_rw [rightTheta0_def]; fun_prop))
    (δW / 4) fun τ ↦ by
      simpa [homDWProfile_apply, rightTheta0_apply, Real.norm_eq_abs, κ₀] using
        (norm_fst_le (u τ.1 - homDWProfile μ₀ 1 τ.1)).trans (hdist_le τ)
  let w₂ : RightBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Ici (0 : ℝ) ↦ (u τ.1).2.1 - (EPiSaddleCodim2 P).2.1)
    ((continuous_fst.comp (continuous_snd.comp (hu_cont.comp continuous_subtype_val))).sub
      continuous_const)
    (δW / 2) fun τ ↦ by
      have h1 : |(u τ.1).2.1 - κ₀| ≤ δW / 4 := by
        simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using
          ((norm_fst_le _).trans (norm_snd_le (u τ.1 - homDWProfile μ₀ 1 τ.1))).trans (hdist_le τ)
      have h2 : |κ₀ - (EPiSaddleCodim2 P).2.1| ≤ δW / 4 := by
        simpa [Real.norm_eq_abs, abs_sub_comm] using
          ((norm_fst_le ((EPiSaddleCodim2 P).2 - (κ₀, (0 : ℝ)))).trans_lt hE).le
      rw [Real.norm_eq_abs]; exact (abs_sub_le _ κ₀ _).trans (by linarith)
  let w₃ : RightBCF := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun τ : Set.Ici (0 : ℝ) ↦ (u τ.1).2.2 - (EPiSaddleCodim2 P).2.2)
    ((continuous_snd.comp (continuous_snd.comp (hu_cont.comp continuous_subtype_val))).sub
      continuous_const)
    (δW / 2) fun τ ↦ by
      have h1 : |(u τ.1).2.2| ≤ δW / 4 := by
        simpa [homDWProfile_apply, Real.norm_eq_abs] using
          ((norm_snd_le _).trans (norm_snd_le (u τ.1 - homDWProfile μ₀ 1 τ.1))).trans (hdist_le τ)
      have h2 : |(EPiSaddleCodim2 P).2.2| ≤ δW / 4 := by
        have h' := ((norm_snd_le ((EPiSaddleCodim2 P).2 - (κ₀, (0 : ℝ)))).trans_lt hE).le
        rw [Real.norm_eq_abs] at h'; simpa using h'
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  let w : RightBCF3 := (w₁, w₂, w₃)
  have hw_norm : ‖w‖ < δW := by
    have h1 : ‖w₁‖ ≤ δW / 4 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have h2 : ‖w₂‖ ≤ δW / 2 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    have h3 : ‖w₃‖ ≤ δW / 2 :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    rw [Prod.norm_def, Prod.norm_def]
    exact lt_of_le_of_lt (max_le (h1.trans (by linarith)) (max_le h2 h3)) (by linarith)
  have hw0 : w.1 ⟨0, le_rfl⟩ = 0 := by simp [w, w₁, rightTheta0_apply, hu0]; ring
  have hw_d : ∀ τ ≥ 0,
      let uFn : ℝ → ℝ × ℝ × ℝ := fun t ↦
        (rightTheta0 (Real.sqrt (-μ₀)) t + w.1 ⟨max t 0, le_max_right t 0⟩,
         (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨max t 0, le_max_right t 0⟩,
         (EPiSaddleCodim2 P).2.2 + w.2.2 ⟨max t 0, le_max_right t 0⟩)
      HasDerivWithinAt uFn
        (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
          P.2.2.2.2.2.1 P.2.2.2.2.2.2 (uFn τ)) (Set.Ici 0) τ := fun τ hτ ↦ by
    have heq : Set.EqOn u (fun t ↦
        (rightTheta0 (Real.sqrt (-μ₀)) t + w.1 ⟨max t 0, le_max_right t 0⟩,
         (EPiSaddleCodim2 P).2.1 + w.2.1 ⟨max t 0, le_max_right t 0⟩,
         (EPiSaddleCodim2 P).2.2 + w.2.2 ⟨max t 0, le_max_right t 0⟩)) (Set.Ici 0) := fun t ht ↦ by
      ext <;> simp [w, w₁, w₂, w₃, max_eq_left ht, κ₀]
    have hderiv := (((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol τ).hasDerivWithinAt).congr
      (fun t ht ↦ (heq ht).symm) (heq hτ).symm
    rwa [heq hτ] at hderiv
  rw [rightManifoldSol_apply, ← hP w hw_norm hw0 hw_d]
  ext <;> simp [w, w₁, w₂, w₃, max_eq_left hξ, κ₀]

private lemma dist_homDWProfile_right_le {μ₀ : ℝ} (ξ ξ₀ : ℝ) :
    dist (homDWProfile μ₀ 1 (ξ + ξ₀)) (homDWProfile μ₀ 1 ξ) ≤ Real.sqrt (-μ₀) * |ξ₀| := by
  set κ₀ := Real.sqrt (-μ₀); have hκ₀ : 0 ≤ κ₀ := Real.sqrt_nonneg _
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ ((hasDerivAt_rightTheta0 κ₀ t).congr_deriv
      (rightTheta0Deriv_eq_sin κ₀ t)).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ₀]
      exact mul_le_of_le_one_right hκ₀ (Real.abs_sin_le_one _))
    convex_univ (Set.mem_univ ξ) (Set.mem_univ (ξ + ξ₀))
  rw [add_sub_cancel_left] at hmvt; rw [dist_eq_norm]
  have hsub : homDWProfile μ₀ 1 (ξ + ξ₀) - homDWProfile μ₀ 1 ξ =
      (rightTheta0 κ₀ (ξ + ξ₀) - rightTheta0 κ₀ ξ, (0, 0)) := by
    ext <;> simp [homDWProfile_apply, rightTheta0_apply, κ₀]
  rw [hsub, Prod.norm_def, Prod.norm_def, norm_zero, max_self, max_eq_left (norm_nonneg _)]
  exact hmvt

/-- Unique small spatial phase shift `ξ₀` normalizing any solution uniformly close to
`homDWProfile μ₀ 1` on `[-1, ∞)` to satisfy `(translateSol ξ₀ u 0).1 = π / 2` and coincide with
`rightManifoldSol` on `[0, ∞)`. -/
theorem exists_shift_eq_rightManifoldSol {α₀ β₀ h₀ μ₀ : ℝ} (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_hi : s0Param α₀ β₀ h₀ μ₀ < 2 * Real.sqrt (-μ₀) / α₀) :
    ∃ δ > 0, ∀ᶠ P in 𝓝 (baseParam7 α₀ β₀ h₀ μ₀), ∀ u : ℝ → ℝ × ℝ × ℝ,
      IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 u →
      (∀ ξ ≥ -1, dist (u ξ) (homDWProfile μ₀ 1 ξ) < δ) →
      ∃! ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (translateSol ξ₀ u 0).1 = Real.pi / 2 ∧
        ∀ ξ ≥ 0, translateSol ξ₀ u ξ = rightManifoldSol α₀ β₀ h₀ μ₀ hα₀ hμ₀ hs₀_hi P ξ := by
  obtain ⟨δu, hδu, hloc⟩ := rightManifoldSol_localUnique hα₀ hμ₀ hs₀_hi
  set κ₀ := Real.sqrt (-μ₀); have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (neg_pos.mpr hμ₀)
  let r : ℝ := min (1 / 2) (δu / (4 * (κ₀ + 1)))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hδu (by positivity))
  have hr_half : r ≤ 1 / 2 := min_le_left _ _
  let θ_lo := (homDWProfile μ₀ 1 (-r)).1; let θ_hi := (homDWProfile μ₀ 1 r).1
  have hθ_lo_lt : θ_lo < Real.pi / 2 := by
    dsimp [θ_lo]; rw [homDWProfile_apply]
    linarith [Real.arctan_strictMono (Real.exp_lt_one_iff.mpr (by nlinarith : 1 * κ₀ * -r < 0)),
      Real.arctan_one]
  have hθ_hi_gt : Real.pi / 2 < θ_hi := by
    dsimp [θ_hi]; rw [homDWProfile_apply]
    linarith [Real.arctan_strictMono (Real.one_lt_exp_iff.mpr (by nlinarith : 0 < 1 * κ₀ * r)),
      Real.arctan_one]
  let θ_mhalf := (homDWProfile μ₀ 1 (-1 / 2)).1; let θ_phalf := (homDWProfile μ₀ 1 (1 / 2)).1
  have hθ_mhalf_pos : 0 < θ_mhalf := by
    dsimp [θ_mhalf]; rw [homDWProfile_apply]
    exact mul_pos two_pos (Real.arctan_pos.mpr (Real.exp_pos _))
  have hθ_phalf_lt : θ_phalf < Real.pi := by
    dsimp [θ_phalf]; rw [homDWProfile_apply]
    linarith [Real.arctan_lt_pi_div_two (Real.exp (1 * κ₀ * (1 / 2)))]
  let δ : ℝ := min (min (min (δu / 2) (κ₀ / 2))
      (min ((Real.pi / 2 - θ_lo) / 2) ((θ_hi - Real.pi / 2) / 2)))
    (min (θ_mhalf / 2) ((Real.pi - θ_phalf) / 2))
  refine ⟨δ, lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (by linarith)), ?_⟩
  filter_upwards [hloc] with P hlocP u hu_sol hu_dist
  have hu_comp := (isCoherent2Sol_iff_components _ _ _ _ _ _ _ _).mp hu_sol
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦
    ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu_sol t).continuousAt
  have hfst_bd : ∀ ξ ≥ -1, |(u ξ).1 - (homDWProfile μ₀ 1 ξ).1| ≤ δ := fun ξ hξ ↦ by
    simpa [Real.norm_eq_abs] using (norm_fst_le (u ξ - homDWProfile μ₀ 1 ξ)).trans
      ((dist_eq_norm _ _).symm.trans_le (hu_dist ξ hξ).le)
  have hθ_Ioo : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (u ξ).1 ∈ Set.Ioo 0 Real.pi := fun ξ hξ ↦ by
    have hm1 : θ_mhalf ≤ (homDWProfile μ₀ 1 ξ).1 := by
      dsimp [θ_mhalf]; simp only [homDWProfile_apply]
      linarith [Real.arctan_mono (Real.exp_le_exp.mpr (by nlinarith [hξ.1] :
        1 * κ₀ * (-1 / 2) ≤ 1 * κ₀ * ξ))]
    have hm2 : (homDWProfile μ₀ 1 ξ).1 ≤ θ_phalf := by
      dsimp [θ_phalf]; simp only [homDWProfile_apply]
      linarith [Real.arctan_mono (Real.exp_le_exp.mpr (by nlinarith [hξ.2] :
        1 * κ₀ * ξ ≤ 1 * κ₀ * (1 / 2)))]
    have hδ1 : δ ≤ θ_mhalf / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (Real.pi - θ_phalf) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have ha := abs_le.mp (hfst_bd ξ (by linarith [hξ.1])); exact ⟨by linarith, by linarith⟩
  have hp_pos_half : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 < (u ξ).2.1 := fun ξ hξ ↦ by
    have h1 := ((norm_fst_le _).trans (norm_snd_le (u ξ - homDWProfile μ₀ 1 ξ))).trans
      ((dist_eq_norm _ _).symm.trans_le (hu_dist ξ (by linarith [hξ.1])).le)
    have hδκ : δ ≤ κ₀ / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have ha := abs_le.mp (by simpa [homDWProfile_apply, Real.norm_eq_abs, κ₀] using h1); linarith
  have hmono : StrictMonoOn (fun ξ ↦ (u ξ).1) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_fst.comp hu_cont).continuousOn
      fun ξ hξ ↦ by
        rw [interior_Icc] at hξ; rw [(hu_comp ξ).1.deriv]
        have hmem := hθ_Ioo ξ (Ioo_subset_Icc_self hξ)
        exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2)
          (hp_pos_half ξ (Ioo_subset_Icc_self hξ))
  have h_lo : (u (-r)).1 < Real.pi / 2 := by
    have hδ_lo : δ ≤ (Real.pi / 2 - θ_lo) / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have ha := abs_le.mp (hfst_bd (-r) (by linarith)); linarith
  have h_hi : Real.pi / 2 < (u r).1 := by
    have hδ_hi : δ ≤ (θ_hi - Real.pi / 2) / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have ha := abs_le.mp (hfst_bd r (by linarith)); linarith
  obtain ⟨ξ₀, hξ₀_r, hξ₀_pi2⟩ := intermediate_value_Icc (by linarith : -r ≤ r)
    (continuous_fst.comp hu_cont).continuousOn ⟨h_lo.le, h_hi.le⟩
  have hξ₀_half : ξ₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hξ₀_r.1], by linarith [hξ₀_r.2]⟩
  have h_shift_dist : ∀ ξ ≥ 0, dist (translateSol ξ₀ u ξ) (homDWProfile μ₀ 1 ξ) < δu :=
    fun ξ hξ ↦ by
    have h1 := hu_dist (ξ + ξ₀) (by linarith [hξ₀_half.1])
    have h2 := dist_homDWProfile_right_le (μ₀ := μ₀) ξ ξ₀
    have hδ_u : δ ≤ δu / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_u : κ₀ * |ξ₀| ≤ δu / 4 := by
      have hdiv : κ₀ / (κ₀ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc κ₀ * |ξ₀| ≤ κ₀ * (δu / (4 * (κ₀ + 1))) :=
            mul_le_mul_of_nonneg_left ((abs_le.mpr hξ₀_r).trans (min_le_right _ _)) hκ₀.le
        _ = (δu / 4) * (κ₀ / (κ₀ + 1)) := by field_simp [show (1 : ℝ) + κ₀ ≠ 0 by positivity]
        _ ≤ δu / 4 := by nlinarith
    rw [translateSol_apply]
    linarith [dist_triangle (u (ξ + ξ₀)) (homDWProfile μ₀ 1 (ξ + ξ₀)) (homDWProfile μ₀ 1 ξ)]
  have htr_0 : (translateSol ξ₀ u 0).1 = Real.pi / 2 := by simpa [translateSol_apply] using hξ₀_pi2
  refine ⟨ξ₀, ⟨hξ₀_half, htr_0, hlocP (translateSol ξ₀ u) (hu_sol.translate ξ₀)
    h_shift_dist htr_0⟩, fun ξ' ⟨hξ'_half, htr', _⟩ ↦ hmono.injOn hξ'_half hξ₀_half
      ((by simpa [translateSol_apply] using htr' : (u ξ').1 = Real.pi / 2).trans hξ₀_pi2.symm)⟩

end Papers.arxiv_1907_07470

end
