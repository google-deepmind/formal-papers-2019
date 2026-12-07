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
public import Papers.arxiv_1907_07470.ChartDynamics
public import Papers.arxiv_1907_07470.HalfLineManifold

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth Parametric Forward Flow and Uniform Möbius Trapping (`arXiv:1907.07470`)

This module constructs the jointly $C^\infty$ parametric forward flow `rightFlowSol` of the
desingularized blow-up ODE on `c_p ∈ (-1, 1)` and proves uniform Möbius trapping and global
forward $C^\infty$ continuation in the regime $2 \sqrt{-\mu_0} / \alpha_0 \le s_0$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.coherent2ParamField`, `rightFlowSol`, `mobiusRho`: parametric
  blow-up vector field, smooth parametric flow, and south-pole Möbius ratio.
* `Papers.arxiv_1907_07470.rightFlowSol_zero`, `rightFlowSol_eq_of_isCoherent2Sol`,
  `contDiffAt_rightFlowSol_of_hasDerivAt`: basic flow properties and joint $C^\infty$ regularity.
* `Papers.arxiv_1907_07470.exists_uniform_rightFlow_trapping`: uniform Möbius trapping and
  global forward $C^\infty$ continuation for $2\sqrt{-\mu_0}/\alpha_0 \le s_0$.
-/

public section

namespace Papers.arxiv_1907_07470

open Filter Topology MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

/-! ### 1. Parametric Vector Field, Smooth Flow, and Joint $C^\infty$ Regularity -/

/-- Parametric vector field `(P, u) ↦ (0, coherent2Field P u)` on `Param7 × (ℝ × ℝ × ℝ)`. -/
noncomputable def coherent2ParamField (x : Param7 × (ℝ × ℝ × ℝ)) : Param7 × (ℝ × ℝ × ℝ) :=
  let P := x.1
  (0, coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2 x.2)

theorem coherent2ParamField_def :
    coherent2ParamField = fun x : Param7 × (ℝ × ℝ × ℝ) ↦
      (0, coherent2Field x.1.2.1 x.1.2.2.1 x.1.1 x.1.2.2.2.1 x.1.2.2.2.2.1
        x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2 x.2) := by rfl

@[simp] theorem coherent2ParamField_apply (x : Param7 × (ℝ × ℝ × ℝ)) :
    coherent2ParamField x =
      (0, coherent2Field x.1.2.1 x.1.2.2.1 x.1.1 x.1.2.2.2.1 x.1.2.2.2.2.1
        x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2 x.2) := by rfl

private abbrev ParamState : Type := Param7 × (ℝ × ℝ × ℝ)
private abbrev ParamVec : Type := ParamState

private noncomputable abbrev c2FieldP (P : Param7) :=
  coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev zPiMP (P : Param7) :=
  zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev zPiPP (P : Param7) :=
  zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
private noncomputable abbrev gamPiP (P : Param7) :=
  gammaPi P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2

private lemma hasDerivAt_real_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ × F} {v : ℝ × F} {x : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun t ↦ (f t).1) v.1 x :=
  (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivWithinAt_real_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ × F} {v : ℝ × F} {s : Set ℝ} {x : ℝ} (hf : HasDerivWithinAt f v s x) :
    HasDerivWithinAt (fun t ↦ (f t).1) v.1 s x :=
  (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.comp_hasDerivWithinAt x hf

private lemma hasDerivAt_param_snd {f : ℝ → ParamState} {v : ParamState} {x : ℝ}
    (hf : HasDerivAt f v x) : HasDerivAt (fun t ↦ (f t).2) v.2 x :=
  (ContinuousLinearMap.snd ℝ Param7 (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x hf

private noncomputable def toParamVec : ParamState →L[ℝ] ParamVec :=
  ContinuousLinearMap.id ℝ ParamState
private noncomputable def ofParamVec : ParamVec →L[ℝ] ParamState :=
  ContinuousLinearMap.id ℝ ParamState
private lemma ofParamVec_toParamVec (x : ParamState) : ofParamVec (toParamVec x) = x := rfl
private def paramFlowOpen : Set ParamVec := { v : ParamVec | v.1.1 ∈ Set.Ioo (-1 : ℝ) 1 }
private lemma isOpen_paramFlowOpen : IsOpen paramFlowOpen :=
  isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
private abbrev paramFlowManifold : Opens ParamVec := ⟨paramFlowOpen, isOpen_paramFlowOpen⟩
private noncomputable def paramVecField (v : ParamVec) : ParamVec :=
  toParamVec (coherent2ParamField (ofParamVec v))

private lemma cpow_half_eq_ofReal_sqrt {w : ℂ} (him : w.im = 0) (hre : 0 ≤ w.re) :
    w ^ ((1 : ℂ) / 2) = (Real.sqrt w.re : ℂ) := by
  rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using him),
    show ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hre, ← Real.sqrt_eq_rpow, Complex.ofReal_re]

private lemma cpow_half_im_neg_iff {w : ℂ} : (w ^ ((1 : ℂ) / 2)).im < 0 ↔ w.im < 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have him_eq : (w ^ ((1 : ℂ) / 2)).im =
        Real.exp ((Complex.log w).re / 2) * Real.sin (Complex.arg w / 2) := by
      rw [Complex.cpow_def_of_ne_zero hw, show Complex.log w * ((1 : ℂ) / 2) =
          (((Complex.log w).re / 2 : ℝ) : ℂ) + (((Complex.arg w / 2 : ℝ) : ℂ) * Complex.I) by
        rw [Complex.log_re, Complex.log]; push_cast; ring,
        Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hexp : 0 < Real.exp ((Complex.log w).re / 2) := Real.exp_pos _
    have hsin : Real.sin (Complex.arg w / 2) < 0 ↔ Complex.arg w / 2 < 0 :=
      ⟨fun hs ↦ by by_contra hge; exact hs.not_ge (Real.sin_nonneg_of_mem_Icc
        ⟨not_lt.mp hge, by linarith [Complex.arg_le_pi w]⟩),
       fun ha ↦ Real.sin_neg_of_neg_of_neg_pi_lt ha (by linarith [Complex.neg_pi_lt_arg w])⟩
    rw [him_eq, mul_neg_iff, hsin, div_neg_iff]
    simp [hexp, hexp.not_gt, (by norm_num : (0 : ℝ) < 2), (by norm_num : ¬(2 : ℝ) < 0),
      Complex.arg_neg_iff]

private lemma cpow_half_im_eq_zero_iff {w : ℂ} :
    (w ^ ((1 : ℂ) / 2)).im = 0 ↔ w.im = 0 ∧ 0 ≤ w.re := by
  constructor
  · intro him; have hsq := cpow_half_sq w
    rw [show w ^ ((1 : ℂ) / 2) = (((w ^ ((1 : ℂ) / 2)).re : ℝ) : ℂ) from
      Complex.ext rfl (by simpa using him)] at hsq
    rw [← hsq]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by ring, by nlinarith⟩
  · rintro ⟨him, hre⟩; rw [cpow_half_eq_ofReal_sqrt him hre, Complex.ofReal_im]

private lemma contDiffOn_coherent2ParamField :
    ContDiffOn ℝ (⊤ : ℕ∞) coherent2ParamField
      { x : ParamState | x.1.1 ∈ Set.Ioo (-1 : ℝ) 1 } := by
  intro x hx
  have hθ : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.2.1) x := by fun_prop
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.2.2.1) x := by fun_prop
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.2.2.2) x := by fun_prop
  have hccp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.1) x := by fun_prop
  have hα : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.1) x := by fun_prop
  have hβ : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.2.1) x := by fun_prop
  have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.2.2.1) x := by fun_prop
  have hμ : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.2.2.2.1) x := by fun_prop
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.2.2.2.2.1) x := by fun_prop
  have hΩ : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ParamState ↦ z.1.2.2.2.2.2.2) x := by fun_prop
  have hcos := Real.contDiff_cos.contDiffAt.comp x hθ
  have hsin := Real.contDiff_sin.contDiffAt.comp x hθ
  have hdiv := hβ.div (contDiffAt_const.add (hccp.mul hcos)) (one_add_ccp_mul_cos_pos hx x.2.1).ne'
  rw [coherent2ParamField_def]; simp_rw [coherent2Field_def]
  exact ((contDiffAt_const (c := (0 : Param7))).prodMk ((hsin.mul hp).prodMk
    (((((hh.sub hΩ).sub ((hα.mul hs).mul hp)).add (hs.mul hq)).sub
      ((((hp.pow 2).sub (hq.pow 2)).add hμ).mul hcos)).prodMk
    (((((hα.mul hΩ).sub hdiv).sub (hs.mul hp)).sub ((hα.mul hs).mul hq)).sub
      ((((contDiffAt_const (c := (2 : ℝ))).mul hp).mul hq).mul hcos))))).contDiffWithinAt

private lemma contDiffOn_paramVecField :
    ContDiffOn ℝ (⊤ : ℕ∞) paramVecField paramFlowOpen :=
  toParamVec.contDiff.comp_contDiffOn
    (contDiffOn_coherent2ParamField.comp ofParamVec.contDiff.contDiffOn fun _ hv ↦ hv)

private noncomputable def paramFlowVec (x : paramFlowManifold) :
    TangentSpace 𝓘(ℝ, ParamVec) x :=
  paramVecField x.1

private lemma contMDiff_paramFlowVec :
    ContMDiff 𝓘(ℝ, ParamVec) 𝓘(ℝ, ParamVec).tangent (⊤ : ℕ∞)
      (fun x : paramFlowManifold ↦
        (⟨x, paramFlowVec x⟩ : TangentBundle 𝓘(ℝ, ParamVec) paramFlowManifold)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hv_at : ContDiffAt ℝ (⊤ : ℕ∞) paramVecField (x : ParamVec) :=
    contDiffOn_paramVecField.contDiffAt (isOpen_paramFlowOpen.mem_nhds x.2)
  have hcoord :
      (fun y : paramFlowManifold ↦
        (trivializationAt ParamVec
          (TangentSpace 𝓘(ℝ, ParamVec) : paramFlowManifold → Type _) x
            ⟨y, paramFlowVec y⟩).2) =ᶠ[𝓝 x]
      (fun y : paramFlowManifold ↦ paramVecField (y : ParamVec)) := by
    have htriv_open :
        (trivializationAt ParamVec
          (TangentSpace 𝓘(ℝ, ParamVec) : paramFlowManifold → Type _) x).baseSet ∈ 𝓝 x :=
      (trivializationAt ParamVec
        (TangentSpace 𝓘(ℝ, ParamVec) : paramFlowManifold → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt ParamVec _ x)
    filter_upwards [htriv_open,
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ, ParamVec)) (U := paramFlowManifold) x] with y hy hsymm
    let tr := trivializationAt ParamVec
      (TangentSpace 𝓘(ℝ, ParamVec) : paramFlowManifold → Type _) x
    have hproj : (tr ⟨y, paramFlowVec y⟩).2 = tr.continuousLinearMapAt ℝ y (paramFlowVec y) :=
      (tr.continuousLinearMapAt_apply_of_mem (R := ℝ) hy (paramFlowVec y)).symm
    rw [hproj]
    let z : ParamVec := tr.continuousLinearMapAt ℝ y (paramFlowVec y)
    have hz1 : tr.symmL ℝ y z = paramFlowVec y :=
      tr.symmL_continuousLinearMapAt hy (paramFlowVec y)
    have hz2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ParamVec)) y (tr.symmL ℝ y z) =
        (trivializationAt ParamVec
          (TangentSpace 𝓘(ℝ, ParamVec) : ParamVec → Type _) (x : ParamVec)).symmL
            ℝ (y : ParamVec) z := hsymm z
    rw [hz1] at hz2
    have hmodel :
        (trivializationAt ParamVec
          (TangentSpace 𝓘(ℝ, ParamVec) : ParamVec → Type _) (x : ParamVec)).symmL
            ℝ (y : ParamVec) z = z := by
      rw [TangentBundle.symmL_trivializationAt_eq_core (by simp)]
      exact DFunLike.congr_fun
        (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, ParamVec))
          (x : ParamVec) (y : ParamVec) (y : ParamVec)) z
    rw [hmodel, TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hz2
    exact hz2.symm
  have hv_mdiff : ContMDiffAt 𝓘(ℝ, ParamVec) 𝓘(ℝ, ParamVec) (⊤ : ℕ∞)
      (fun y : paramFlowManifold ↦ paramVecField (y : ParamVec)) x :=
    hv_at.contMDiffAt.comp x (contMDiff_subtype_val (I := 𝓘(ℝ, ParamVec))
      (U := paramFlowManifold) x)
  exact hv_mdiff.congr_of_eventuallyEq hcoord

private lemma contMDiff1_paramFlowVec :
    ContMDiff 𝓘(ℝ, ParamVec) 𝓘(ℝ, ParamVec).tangent 1
      (fun x : paramFlowManifold ↦
        (⟨x, paramFlowVec x⟩ : TangentBundle 𝓘(ℝ, ParamVec) paramFlowManifold)) :=
  contMDiff_paramFlowVec.of_le (by simp)

/-- Jointly $C^\infty$ parametric forward/backward flow `rightFlowSol P x₀ ξ` of
`coherent2Field` for `P.1 ∈ (-1, 1)` (returning `x₀` outside the domain). -/
noncomputable def rightFlowSol (P : Param7) (x₀ : ℝ × ℝ × ℝ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  if h : P.1 ∈ Set.Ioo (-1 : ℝ) 1 then
    (ofParamVec (TauCeti.flowOf paramFlowVec ξ ⟨toParamVec (P, x₀), h⟩).1).2
  else x₀

/-- The parametric flow satisfies `rightFlowSol P x₀ 0 = x₀`. -/
@[simp] theorem rightFlowSol_zero (P : Param7) (x₀ : ℝ × ℝ × ℝ) :
    rightFlowSol P x₀ 0 = x₀ := by
  by_cases h : P.1 ∈ Set.Ioo (-1 : ℝ) 1
  · rw [rightFlowSol, dite_eq_left h, TauCeti.flowOf_zero, ofParamVec_toParamVec]
  · rw [rightFlowSol, dite_eq_right h]

private lemma isMIntegralCurveOn_lift_param {P : Param7}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1) {s : Set ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hu : ∀ t ∈ s, HasDerivWithinAt u (c2FieldP P (u t)) s t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ParamVec))
      (fun t ↦ (⟨toParamVec (P, u t), hccp⟩ : paramFlowManifold)) paramFlowVec s := by
  intro t ht
  have hderiv_st : HasDerivWithinAt (fun r ↦ (P, u r))
      (coherent2ParamField (P, u t)) s t :=
    (hasDerivWithinAt_const t s P).prodMk (hu t ht)
  have hderiv : HasDerivWithinAt (fun r ↦ toParamVec (P, u r))
      (paramVecField (toParamVec (P, u t))) s t := by
    refine (toParamVec.hasFDerivAt.comp_hasDerivWithinAt t hderiv_st).congr_deriv ?_
    simp [paramVecField, ofParamVec_toParamVec]
  have hcont : ContinuousWithinAt
      (fun r ↦ (⟨toParamVec (P, u r), hccp⟩ : paramFlowManifold)) s t :=
    tendsto_subtype_rng.mpr hderiv.continuousWithinAt
  refine ⟨hcont, ?_⟩
  have hchart_eq :
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ParamVec) t
        (fun r ↦ (⟨toParamVec (P, u r), hccp⟩ : paramFlowManifold)) =ᶠ[𝓝[s] t]
      (fun r ↦ toParamVec (P, u r)) := by
    have hsrc := hcont.preimage_mem_nhdsWithin (chart_source_mem_nhds ParamVec
      (⟨toParamVec (P, u t), hccp⟩ : paramFlowManifold))
    filter_upwards [hsrc] with r _
    simp [writtenInExtChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
      chartAt]
  have hchart_at :
      writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ParamVec) t
        (fun r ↦ (⟨toParamVec (P, u r), hccp⟩ : paramFlowManifold)) t = toParamVec (P, u t) := by
    simp [writtenInExtChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
      chartAt]
  have hderiv_normed :
      @HasDerivWithinAt ℝ _ ParamVec Prod.normedAddCommGroup.toAddCommGroup
        Prod.normedSpace.toModule _ _ (fun r ↦ toParamVec (P, u r))
        (paramVecField (toParamVec (P, u t))) s t := by
    rw [HasDerivWithinAt, hasDerivAtFilter_iff_hasFDerivAtFilter,
      hasFDerivAtFilter_iff_isLittleOTVS] at hderiv ⊢
    exact ⟨fun U hU ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
        hderiv.exists_eventuallyLE_mul U hU⟩
  have hderiv_self := hderiv_normed.hasFDerivWithinAt
  rw [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hderiv_self
  have hderiv_chart := hderiv_self.congr_of_eventuallyEq hchart_eq hchart_at
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq,
    ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ), preimage_id, inter_univ]
  exact hderiv_chart

private lemma hasDerivAt_flowOf_param {P : Param7} {x₀ : ℝ × ℝ × ℝ}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1) {ξ : ℝ}
    (hmem : (ξ, (⟨toParamVec (P, x₀), hccp⟩ : paramFlowManifold)) ∈
      TauCeti.flowDomain paramFlowVec) :
    HasDerivAt (rightFlowSol P x₀) (c2FieldP P (rightFlowSol P x₀ ξ)) ξ := by
  let xM : paramFlowManifold := ⟨toParamVec (P, x₀), hccp⟩
  let γM : ℝ → paramFlowManifold := fun t ↦ TauCeti.flowOf paramFlowVec t xM
  have hic := TauCeti.isMIntegralCurveOn_flowOf contMDiff1_paramFlowVec xM
  have hpush : IsMIntegralCurveOn (I := 𝓘(ℝ, ParamVec)) (Subtype.val ∘ γM)
      (fun x : ParamVec ↦ (paramVecField x : TangentSpace 𝓘(ℝ, ParamVec) x))
      {t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec} :=
    hic.map_of_mfderiv_eq (f := (Subtype.val : paramFlowManifold → ParamVec))
      (fun t _ ↦ (contMDiff_subtype_val (I := 𝓘(ℝ, ParamVec))
        (U := paramFlowManifold) (n := 1)).mdifferentiableAt one_ne_zero)
      (fun t _ ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        exact TauCeti.Manifold.tangentSpaceOpenEquiv_apply (I := 𝓘(ℝ, ParamVec)) (γM t)
          (paramFlowVec (γM t)))
  have hderiv_set : HasDerivWithinAt (fun t ↦ ofParamVec (γM t : ParamVec))
      (coherent2ParamField (ofParamVec (γM ξ : ParamVec)))
      {t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec} ξ := by
    have hd := (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) ξ hmem
    refine (ofParamVec.hasFDerivAt.comp_hasDerivWithinAt ξ hd).congr_deriv ?_
    simp [paramVecField, ofParamVec_toParamVec]
  have hopen_t : IsOpen {t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec} :=
    (TauCeti.isOpen_flowDomain contMDiff1_paramFlowVec).preimage
      (continuous_id.prodMk continuous_const)
  have hderiv_at : HasDerivAt (fun t ↦ ofParamVec (γM t : ParamVec))
      (coherent2ParamField (ofParamVec (γM ξ : ParamVec))) ξ :=
    hderiv_set.hasDerivAt (hopen_t.mem_nhds hmem)
  have hconst_P : ∀ t ∈ {t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec},
      (ofParamVec (γM t : ParamVec)).1 = P := fun t ht ↦ by
    have h0 : (ofParamVec (γM 0 : ParamVec)).1 = P := by
      simp [γM, xM, ofParamVec_toParamVec]
    by_cases h0t : (0 : ℝ) = t
    · subst h0t; exact h0
    · have hord : ({t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec}).OrdConnected := by
        rw [show {t | (t, xM) ∈ TauCeti.flowDomain paramFlowVec} =
            maximalIntegralCurveInterval paramFlowVec xM by ext s; exact TauCeti.mem_flowDomain]
        exact ordConnected_maximalIntegralCurveInterval
      have hsub_uIcc := hord.uIcc_subset
        (TauCeti.mem_flowDomain_zero contMDiff1_paramFlowVec xM) ht
      have hdf : ∀ r ∈ Set.uIcc 0 t,
          HasFDerivWithinAt (fun s ↦ (ofParamVec (γM s : ParamVec)).1) 0 (Set.uIcc 0 t) r :=
        fun r hr ↦ by
          have hr_v :=
            (TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp hpush) r (hsub_uIcc hr)
          have hr_st := (ofParamVec.hasFDerivAt.comp_hasDerivWithinAt r hr_v).hasDerivAt
            (hopen_t.mem_nhds (hsub_uIcc hr))
          have hr1 := (ContinuousLinearMap.fst ℝ Param7 (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r
            hr_st
          refine hr1.hasFDerivAt.hasFDerivWithinAt.congr_fderiv ?_
          ext1; simp [paramVecField, ofParamVec_toParamVec]
      have heq := (convex_uIcc 0 t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun r hr ↦ (hdf r hr).differentiableWithinAt)
        (fun r hr ↦ (hdf r hr).fderivWithin ((uniqueDiffOn_uIcc h0t) r hr))
        Set.right_mem_uIcc Set.left_mem_uIcc
      exact heq.trans h0
  have heq_fn : (fun t ↦ (ofParamVec (γM t : ParamVec)).2) = rightFlowSol P x₀ := by
    funext t; simp [rightFlowSol, hccp, γM, xM]
  have hd2 := hasDerivAt_param_snd hderiv_at
  rw [heq_fn, coherent2ParamField_apply, hconst_P ξ hmem] at hd2
  simpa [rightFlowSol, hccp, γM, xM] using hd2

/-- On `P.1 ∈ (-1, 1)`, `rightFlowSol P x₀` reproduces any global solution `IsCoherent2Sol`
starting at `u 0 = x₀` for all `ξ : ℝ`. -/
theorem rightFlowSol_eq_of_isCoherent2Sol {P : Param7} {x₀ : ℝ × ℝ × ℝ}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1) {u : ℝ → ℝ × ℝ × ℝ}
    (hu : IsCoherent2Sol P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
      P.2.2.2.2.2.2 u) (hu0 : u 0 = x₀) (ξ : ℝ) :
    rightFlowSol P x₀ ξ = u ξ := by
  let γM : ℝ → paramFlowManifold := fun t ↦ ⟨toParamVec (P, u t), hccp⟩
  have hγ : IsMIntegralCurve γM paramFlowVec := by
    rw [isMIntegralCurve_iff_isMIntegralCurveOn]
    exact isMIntegralCurveOn_lift_param hccp fun t _ ↦
      ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu t).hasDerivWithinAt
  have h0 : γM 0 = ⟨toParamVec (P, x₀), hccp⟩ := Subtype.ext (by simp [γM, hu0])
  have hflow := TauCeti.flowOf_eq_of_isMIntegralCurve contMDiff1_paramFlowVec hγ ξ
  rw [h0] at hflow
  have hval := congrArg (fun m : paramFlowManifold ↦ (ofParamVec m.1).2) hflow
  simpa [rightFlowSol, hccp, γM, ofParamVec_toParamVec] using hval

/-- Local agreement and joint $C^\infty$ smoothness of `rightFlowSol` whenever an ODE solution
`u` exists on an open interval `(a, b)` containing `0` and `ξ₀`. -/
theorem contDiffAt_rightFlowSol_of_hasDerivAt {P : Param7} {x₀ : ℝ × ℝ × ℝ} {ξ₀ a b : ℝ}
    (hccp : P.1 ∈ Set.Ioo (-1 : ℝ) 1) (ha : a < min 0 ξ₀) (hb : max 0 ξ₀ < b)
    {u : ℝ → ℝ × ℝ × ℝ} (hu0 : u 0 = x₀)
    (hu : ∀ t ∈ Set.Ioo a b,
      HasDerivAt u (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 (u t)) t) :
    (∀ t ∈ Set.Ioo a b, rightFlowSol P x₀ t = u t) ∧
      ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2) (P, x₀, ξ₀) := by
  classical
  let γM : ℝ → paramFlowManifold := fun t ↦ ⟨toParamVec (P, u t), hccp⟩
  have hic : IsMIntegralCurveOn γM paramFlowVec (Set.Ioo a b) :=
    isMIntegralCurveOn_lift_param hccp fun t ht ↦ (hu t ht).hasDerivWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo a b :=
    ⟨ha.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb⟩
  have hξ_mem : ξ₀ ∈ Set.Ioo a b :=
    ⟨ha.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb⟩
  have h0_eq : γM 0 = ⟨toParamVec (P, x₀), hccp⟩ := Subtype.ext (by simp [γM, hu0])
  have hsub := hic.subset_maximalIntegralCurveInterval h0_mem h0_eq
  have heq := hic.eqOn_maximalIntegralCurve contMDiff1_paramFlowVec h0_mem h0_eq
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hmt := congrArg (fun m : paramFlowManifold ↦ (ofParamVec m.1).2) (heq ht)
    simpa [rightFlowSol, hccp, TauCeti.flowOf_apply, γM, ofParamVec_toParamVec] using hmt
  · let x₀M : paramFlowManifold := ⟨toParamVec (P, x₀), hccp⟩
    have hdom_mem : (ξ₀, x₀M) ∈ TauCeti.flowDomain paramFlowVec :=
      TauCeti.mem_flowDomain.mpr (hsub hξ_mem)
    let ι : ParamVec → paramFlowManifold :=
      fun z ↦ if hz : z ∈ paramFlowOpen then ⟨z, hz⟩ else x₀M
    have hι_eq : ι (toParamVec (P, x₀)) = x₀M := dite_eq_left hccp
    have hι_mdiff : ContMDiffAt 𝓘(ℝ, ParamVec) 𝓘(ℝ, ParamVec) (⊤ : ℕ∞) ι
        (toParamVec (P, x₀)) := by
      rw [contMDiffAt_iff]
      have hopen_mem : paramFlowOpen ∈ 𝓝 (toParamVec (P, x₀)) :=
        isOpen_paramFlowOpen.mem_nhds hccp
      have hev : (fun z : ParamVec ↦ (ι z : ParamVec)) =ᶠ[𝓝 (toParamVec (P, x₀))] id :=
        Filter.eventually_of_mem hopen_mem fun z hz ↦ by simp [ι, hz]
      have hchart : (extChartAt 𝓘(ℝ, ParamVec) (ι (toParamVec (P, x₀))) ∘ ι ∘
          (extChartAt 𝓘(ℝ, ParamVec) (toParamVec (P, x₀))).symm) =ᶠ[𝓝 (toParamVec (P, x₀))] id :=
        Filter.eventually_of_mem hopen_mem fun z hz ↦ by
          simp [Function.comp_apply, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
            ι, hz, chartAt]
      exact ⟨tendsto_subtype_rng.mpr (continuousAt_id.congr hev.symm),
        (contDiffAt_id.congr_of_eventuallyEq hchart).contDiffWithinAt⟩
    have hτ : ContMDiffAt 𝓘(ℝ, Param7 × (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ) (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ q.2.2) (P, x₀, ξ₀) :=
      (contDiff_snd.comp contDiff_snd).contDiffAt.contMDiffAt
    have hf := hι_mdiff.comp (P, x₀, ξ₀) (toParamVec.contDiff.contDiffAt.comp (P, x₀, ξ₀)
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt).contMDiffAt
    have hflow_md := TauCeti.contMDiffAt_flowOf_comp le_top contMDiff_paramFlowVec hτ hf
      (by simpa [hι_eq] using hdom_mem)
    have hval_cd := (contDiff_snd.comp ofParamVec.contDiff).contDiffAt.comp (P, x₀, ξ₀)
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiff_subtype_val (I := 𝓘(ℝ, ParamVec)) (U := paramFlowManifold) _).comp
          (P, x₀, ξ₀) hflow_md))
    refine hval_cd.congr_of_eventuallyEq ?_
    have hq_open : IsOpen { q : Param7 × (ℝ × ℝ × ℝ) × ℝ | q.1.1 ∈ Set.Ioo (-1 : ℝ) 1 } :=
      isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)
    filter_upwards [hq_open.mem_nhds hccp] with q hq
    have hq_mem : toParamVec (q.1, q.2.1) ∈ paramFlowOpen := hq
    simp [rightFlowSol, hq, ι, hq_mem]

/-! ### 2. South-Pole Möbius Ratio and Uniform Trapping (`2 √(-μ₀) / α₀ ≤ s₀`) -/

/-- South-pole Fubini–Study Möbius ratio
$\rho(P, z) = \frac{|z - z^\pi_-|^2}{|z - z^\pi_-|^2 + |z - z^\pi_+|^2}$. -/
noncomputable def mobiusRho (P : Param7) (z : ℂ) : ℝ :=
  let zm := zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
  let zp := zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
  Complex.normSq (z - zm) / (Complex.normSq (z - zm) + Complex.normSq (z - zp))

theorem mobiusRho_def : mobiusRho = fun (P : Param7) (z : ℂ) ↦
    let zm := zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    let zp := zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    Complex.normSq (z - zm) / (Complex.normSq (z - zm) + Complex.normSq (z - zp)) := by rfl

@[simp] theorem mobiusRho_apply (P : Param7) (z : ℂ) : mobiusRho P z =
    let zm := zPiMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    let zp := zPiPlus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1 P.2.2.2.2.2.2
    Complex.normSq (z - zm) / (Complex.normSq (z - zm) + Complex.normSq (z - zp)) := by rfl

private lemma mobiusRho_denom_ge {P : Param7} (z : ℂ) :
    ‖zPiPP P - zPiMP P‖ ^ 2 / 2 ≤
      Complex.normSq (z - zPiMP P) + Complex.normSq (z - zPiPP P) := by
  have htri : ‖zPiPP P - zPiMP P‖ ≤ ‖z - zPiMP P‖ + ‖z - zPiPP P‖ := by
    simpa [sub_sub_sub_cancel_left] using norm_sub_le (z - zPiMP P) (z - zPiPP P)
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (zPiPP P - zPiMP P), sq_nonneg (‖z - zPiMP P‖ - ‖z - zPiPP P‖)]

private lemma mobiusRho_mem_Icc (P : Param7) (z : ℂ) :
    mobiusRho P z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [mobiusRho_apply]; dsimp only
  have h1 := Complex.normSq_nonneg (z - zPiMP P)
  have h2 := Complex.normSq_nonneg (z - zPiPP P)
  refine ⟨div_nonneg h1 (by linarith), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg h1 h2) with hd | hd
  · rw [← hd, div_zero]; norm_num
  · exact (div_le_one hd).mpr (le_add_of_nonneg_right h2)

private lemma norm_sub_zPiMinus_le_of_mobiusRho_lt_half {P : Param7} {ρ₀ : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₀_lt : ρ₀ < 1 / 2) (hne : zPiPP P ≠ zPiMP P) {z : ℂ}
    (hρ : mobiusRho P z ≤ ρ₀) :
    let k := Real.sqrt (ρ₀ / (1 - ρ₀))
    ‖z - zPiMP P‖ ≤ (k / (1 - k)) * ‖zPiPP P - zPiMP P‖ := by
  intro k
  set zm := zPiMP P; set zp := zPiPP P
  set D := Complex.normSq (z - zm) + Complex.normSq (z - zp)
  have hd_pos : 0 < ‖zp - zm‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P) z)
  have hk_lt : k < 1 := (Real.sqrt_lt' zero_lt_one).mpr
    (by simpa using (div_lt_one (by linarith)).mpr (by linarith))
  have hk_sq : k ^ 2 = ρ₀ / (1 - ρ₀) := Real.sq_sqrt (div_nonneg hρ₀_nn (by linarith))
  rw [mobiusRho_apply, div_le_iff₀ hD_pos] at hρ
  have hsq_le : ‖z - zm‖ ^ 2 ≤ k ^ 2 * ‖z - zp‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hk_sq, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    linarith
  have hnorm_le : ‖z - zm‖ ≤ k * ‖z - zp‖ := by
    have h_abs : |‖z - zm‖| ≤ |k * ‖z - zp‖| := by rw [← sq_le_sq, mul_pow]; exact hsq_le
    rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h_abs
  have htri : ‖z - zp‖ ≤ ‖z - zm‖ + ‖zp - zm‖ := by
    simpa [sub_sub_sub_cancel_left, norm_sub_rev] using norm_add_le (z - zm) (zm - zp)
  have hmul : ‖z - zm‖ * (1 - k) ≤ k * ‖zp - zm‖ := by
    linarith [hnorm_le.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))]
  exact ((le_div_iff₀ (sub_pos.mpr hk_lt)).mpr hmul).trans_eq (by ring)

private lemma continuous_mobiusRho_of_ne {P : Param7} (hne : zPiPP P ≠ zPiMP P) :
    Continuous (mobiusRho P) := by
  simp_rw [mobiusRho_def]
  have hns : ∀ w : ℂ, Continuous (fun z : ℂ ↦ Complex.normSq (z - w)) := fun w ↦ by
    have : (fun z : ℂ ↦ Complex.normSq (z - w)) = fun z ↦ (z - w).re ^ 2 + (z - w).im ^ 2 :=
      funext fun z ↦ by simp [Complex.normSq_apply, sq]
    rw [this]; fun_prop
  refine (hns (zPiMP P)).div ((hns (zPiMP P)).add (hns (zPiPP P))) fun z ↦ ?_
  have hd_pos : 0 < ‖zPiPP P - zPiMP P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P) z)).ne'

private lemma hasDerivWithinAt_normSq {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {ξ : ℝ}
    (hf : HasDerivWithinAt f f' s ξ) :
    HasDerivWithinAt (fun η ↦ Complex.normSq (f η)) (2 * (star (f ξ) * f').re) s ξ := by
  convert (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hf).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hf) |>.add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hf)) using 1
  · funext η; exact Complex.normSq_apply (f η)
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.reCLM_apply, Complex.imCLM_apply, Function.comp_apply]; ring

private lemma hasDerivWithinAt_mobiusRho {P : Param7} {u : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} {ξ : ℝ}
    (hne : zPiPP P ≠ zPiMP P)
    (hu : HasDerivWithinAt u (c2FieldP P (u ξ)) s ξ) :
    let zm := zPiMP P; let zp := zPiPP P; let γ := gamPiP P
    let z : ℝ → ℂ := fun η ↦ ((u η).2.1 : ℂ) + Complex.I * ((u η).2.2 : ℂ)
    let R := (chartA (u ξ).1 - chartA Real.pi : ℂ) * z ξ ^ 2 +
      (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1 -
        chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
    let D := Complex.normSq (z ξ - zm) + Complex.normSq (z ξ - zp)
    HasDerivWithinAt (fun η ↦ mobiusRho P (z η))
      (2 * γ.im * mobiusRho P (z ξ) * (1 - mobiusRho P (z ξ)) +
        2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re / D ^ 2) s ξ := by
  intro zm zp γ z R D
  have hd_pos : 0 < ‖zp - zm‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P) (z ξ))
  let z' : ℂ := (chartA (u ξ).1 : ℂ) * z ξ ^ 2 + chartB P.2.1 P.2.2.2.2.2.1 * z ξ +
    chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1
  have hz_d : HasDerivWithinAt z z' s ξ := by
    obtain ⟨hre, him⟩ := fiberRiccati_rhs_re_im P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 (u ξ).1 (u ξ).2.1 (u ξ).2.2
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hu.snd.fst).add
      ((hasDerivWithinAt_const ξ s Complex.I).mul
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt ξ hu.snd.snd))).congr_deriv ?_
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofRealCLM_apply,
        zero_mul, one_mul, zero_add, coherent2Field_apply]
    · dsimp [z', z] at hre ⊢; linarith
    · dsimp [z', z] at him ⊢; linarith
  have hU_d := hasDerivWithinAt_normSq (hz_d.sub_const zm)
  have hV_d := hasDerivWithinAt_normSq (hz_d.sub_const zp)
  let U := Complex.normSq (z ξ - zm); let V := Complex.normSq (z ξ - zp)
  simp_rw [mobiusRho_def]
  refine (hU_d.div (hU_d.add hV_d) hD_pos.ne').congr_deriv ?_
  have hz'_split : z' = (chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm) + R := by
    have hfac := fiberRiccati_poly_factor (α := P.2.1) (β := P.2.2.1) (ccp := P.1)
      (h := P.2.2.2.1) (μ := P.2.2.2.2.1) (s := P.2.2.2.2.2.1) (Ω := P.2.2.2.2.2.2)
      (θ := Real.pi) (by simp [chartA_apply]) (z ξ)
    rw [chartEquilPlus_pi, chartEquilMinus_pi] at hfac; dsimp [z', R]; rw [← hfac]; ring
  have hpoly : (V : ℂ) * star (z ξ - zm) - (U : ℂ) * star (z ξ - zp) =
      (zm - zp) * star (z ξ - zp) * star (z ξ - zm) := by
    dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]; ring
  have hmain_term : (zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm)) = (-Complex.I * γ) * V * U := by
    have hdiff := chartEquilPlus_sub_chartEquilMinus P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1
      P.2.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi
    rw [chartEquilPlus_pi, chartEquilMinus_pi, chartGamma_pi] at hdiff
    have hAzm : (chartA Real.pi : ℂ) * (zm - zp) = -Complex.I * γ := by
      rw [show zm - zp = -(zp - zm) by ring, hdiff]
      have hAc : (chartA Real.pi : ℂ) ≠ 0 := by simp [chartA_apply]
      dsimp [γ, gamPiP]; field_simp [hAc]
    dsimp [U, V]; rw [← Complex.mul_conj (z ξ - zp), ← Complex.mul_conj (z ξ - zm)]
    change (zm - zp) * starRingEnd ℂ (z ξ - zp) * starRingEnd ℂ (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm)) =
      (-Complex.I * γ) * ((z ξ - zp) * starRingEnd ℂ (z ξ - zp)) *
        ((z ξ - zm) * starRingEnd ℂ (z ξ - zm))
    linear_combination (z ξ - zp) * starRingEnd ℂ (z ξ - zp) *
      ((z ξ - zm) * starRingEnd ℂ (z ξ - zm)) * hAzm
  have hnum_re : 2 * (star (z ξ - zm) * z').re * D -
        U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re) =
      2 * (((V : ℂ) * star (z ξ - zm) - (U : ℂ) * star (z ξ - zp)) * z').re := by
    have h1 : V * (star (z ξ - zm) * z').re = ((V : ℂ) * star (z ξ - zm) * z').re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    have h2 : U * (star (z ξ - zp) * z').re = ((U : ℂ) * star (z ξ - zp) * z').re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    change 2 * (star (z ξ - zm) * z').re * (U + V) -
      U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re) = _
    rw [sub_mul, Complex.sub_re, ← h1, ← h2]; ring
  have hmain_re : (-Complex.I * γ * (V : ℂ) * (U : ℂ)).re = γ.im * V * U := by
    simp [Complex.mul_re, Complex.mul_im]
  have hρ1m : 2 * γ.im * (U / D) * (1 - U / D) = 2 * γ.im * V * U / D ^ 2 := by
    have hUV : U + V ≠ 0 := hD_pos.ne'
    change 2 * γ.im * (U / (U + V)) * (1 - U / (U + V)) = 2 * γ.im * V * U / (U + V) ^ 2
    field_simp [hUV]; ring
  have hmt : ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) *
        ((chartA Real.pi : ℂ) * (z ξ - zp) * (z ξ - zm) + R)).re =
      (-Complex.I * γ * (V : ℂ) * (U : ℂ)).re +
        ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re := by
    rw [mul_add, Complex.add_re, hmain_term]
  change (2 * (star (z ξ - zm) * z').re * D -
      U * (2 * (star (z ξ - zm) * z').re + 2 * (star (z ξ - zp) * z').re)) / D ^ 2 =
    2 * γ.im * (U / D) * (1 - U / D) +
      2 * ((zm - zp) * star (z ξ - zp) * star (z ξ - zm) * R).re / D ^ 2
  rw [hnum_re, hpoly, hz'_split, hmt, hmain_re, hρ1m, ← add_div]; ring

private lemma mobiusRho_err_abs_le {P : Param7} {z R : ℂ} {d_lo : ℝ} (hd_lo : 0 < d_lo)
    (hd : d_lo ≤ ‖zPiPP P - zPiMP P‖) :
    let zm := zPiMP P; let zp := zPiPP P
    let D := Complex.normSq (z - zm) + Complex.normSq (z - zp)
    |2 * ((zm - zp) * star (z - zp) * star (z - zm) * R).re / D ^ 2| ≤ (2 / d_lo) * ‖R‖ := by
  intro zm zp D
  have hD_ge : d_lo ^ 2 / 2 ≤ D :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd_lo.le hd 2) (by norm_num)).trans
      (mobiusRho_denom_ge (P := P) z)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hamgm : 2 * ‖z - zp‖ * ‖z - zm‖ ≤ D := by
    dsimp [D]; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖z - zp‖ - ‖z - zm‖)]
  have hre_le : |((zm - zp) * star (z - zp) * star (z - zm) * R).re| ≤
      ‖zp - zm‖ * ‖z - zp‖ * ‖z - zm‖ * ‖R‖ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    change ‖(zm - zp) * starRingEnd ℂ (z - zp) * starRingEnd ℂ (z - zm) * R‖ = _
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_sub_rev zm zp]
  have hratio : ‖zp - zm‖ / D ≤ 2 / d_lo := by
    rw [div_le_div_iff₀ hD_pos hd_lo]
    have hD_ge' : ‖zp - zm‖ ^ 2 ≤ 2 * D := by linarith [mobiusRho_denom_ge (P := P) z]
    have h1 : ‖zp - zm‖ * d_lo ≤ ‖zp - zm‖ ^ 2 := by nlinarith [norm_nonneg (zp - zm), hd]
    linarith
  rw [abs_div, abs_of_pos (sq_pos_of_pos hD_pos), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (sq_pos_of_pos hD_pos)]
  calc 2 * |((zm - zp) * star (z - zp) * star (z - zm) * R).re|
      ≤ 2 * (‖zp - zm‖ * ‖z - zp‖ * ‖z - zm‖ * ‖R‖) := by gcongr
    _ = ‖zp - zm‖ * (2 * ‖z - zp‖ * ‖z - zm‖) * ‖R‖ := by ring
    _ ≤ ‖zp - zm‖ * D * ‖R‖ := by gcongr
    _ = (‖zp - zm‖ / D) * ‖R‖ * D ^ 2 := by field_simp [hD_pos.ne']
    _ ≤ (2 / d_lo) * ‖R‖ * D ^ 2 := by gcongr

private lemma abs_chartA_sub_pi_le (θ : ℝ) : |chartA θ - chartA Real.pi| ≤ |Real.pi - θ| := by
  calc |chartA θ - chartA Real.pi| = |Real.cos Real.pi - Real.cos θ| := by
        simp [chartA_apply]; ring_nf
    _ ≤ |Real.pi - θ| := Real.abs_cos_sub_cos_le Real.pi θ

private lemma norm_chartC_sub_pi_le {P : Param7} {θ c_lo M_μ M_β : ℝ}
    (hc_lo : 0 < c_lo) (hccp : c_lo ≤ 1 - |P.1|) (hμ : |P.2.2.2.2.1| ≤ M_μ)
    (hβ : |P.2.2.1| ≤ M_β) :
    ‖chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
        chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi‖ ≤
      (M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
  have hA_le := abs_chartA_sub_pi_le θ
  have hden : ∀ η : ℝ, c_lo ≤ 1 - P.1 * chartA η := fun η ↦ by
    have h1 : |P.1 * chartA η| ≤ |P.1| := by
      rw [abs_mul, chartA_apply, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one η)
    linarith [(abs_le.mp h1).2]
  have hden1 := hden θ; have hden2 := hden Real.pi
  have hd1 : 1 - P.1 * chartA θ ≠ 0 := by linarith
  have hd2 : 1 - P.1 * chartA Real.pi ≠ 0 := by linarith
  have hMβ : 0 ≤ M_β := (abs_nonneg P.2.2.1).trans hβ
  have heq : chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
      chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi =
      (((chartA θ - chartA Real.pi) * P.2.2.2.2.1 : ℝ) : ℂ) + Complex.I *
        (((-P.2.2.1 * P.1 * (chartA θ - chartA Real.pi) /
          ((1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi))) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
        chartC_apply]
      ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, zero_add, chartC_apply]
      rw [mul_comm (chartA θ) P.1, mul_comm (chartA Real.pi) P.1]
      field_simp [hd1, hd2]; ring
  rw [heq]
  have hre : ‖(((chartA θ - chartA Real.pi) * P.2.2.2.2.1 : ℝ) : ℂ)‖ ≤ M_μ * |Real.pi - θ| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul hA_le hμ (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have him : ‖Complex.I * (((-P.2.2.1 * P.1 * (chartA θ - chartA Real.pi) /
      ((1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi))) : ℝ) : ℂ)‖ ≤
      M_β / c_lo ^ 2 * |Real.pi - θ| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith : 0 < 1 - P.1 * chartA θ),
      abs_of_pos (by linarith : 0 < 1 - P.1 * chartA Real.pi)]
    have hP1 : |P.1| ≤ 1 := by linarith
    have hnum : |P.2.2.1| * |P.1| * |chartA θ - chartA Real.pi| ≤ M_β * 1 * |Real.pi - θ| :=
      mul_le_mul (mul_le_mul hβ hP1 (abs_nonneg _) hMβ) hA_le (abs_nonneg _) (by positivity)
    have hden_ge : c_lo ^ 2 ≤ (1 - P.1 * chartA θ) * (1 - P.1 * chartA Real.pi) := by nlinarith
    exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc_lo) hden_ge).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hre him).trans_eq (by ring))

private lemma norm_mobius_err_le {P : Param7} {θ : ℝ} {z : ℂ} {d_lo c_lo M_z M_μ M_β : ℝ}
    (hd_lo : 0 < d_lo) (hc_lo : 0 < c_lo) (hccp : c_lo ≤ 1 - |P.1|)
    (hd : d_lo ≤ ‖zPiPP P - zPiMP P‖) (hz : ‖z‖ ≤ M_z) (hμ : |P.2.2.2.2.1| ≤ M_μ)
    (hβ : |P.2.2.1| ≤ M_β) :
    let zm := zPiMP P; let zp := zPiPP P
    let R := (chartA θ - chartA Real.pi : ℂ) * z ^ 2 +
      (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 θ -
        chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
    let D := Complex.normSq (z - zm) + Complex.normSq (z - zp)
    |2 * ((zm - zp) * star (z - zp) * star (z - zm) * R).re / D ^ 2| ≤
      (2 / d_lo) * (M_z ^ 2 + M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
  intro zm zp R D
  have h1 : ‖((chartA θ - chartA Real.pi : ℝ) : ℂ) * z ^ 2‖ ≤ M_z ^ 2 * |Real.pi - θ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    exact (mul_le_mul (abs_chartA_sub_pi_le θ) (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (by positivity) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hR_le : ‖R‖ ≤ (M_z ^ 2 + M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| := by
    dsimp only [R]; rw [← Complex.ofReal_sub]
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ M_z ^ 2 * |Real.pi - θ| + (M_μ + M_β / c_lo ^ 2) * |Real.pi - θ| :=
        add_le_add h1 (norm_chartC_sub_pi_le hc_lo hccp hμ hβ)
      _ = _ := by ring
  exact (mobiusRho_err_abs_le hd_lo hd).trans
    ((mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by ring))

private lemma continuousAt_gammaPi_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt gamPiP P₀ :=
  ((cdAt_cpow_half hslit).comp P₀ (cdAt_chartDiscr P₀ Real.pi
    (by simp only [chartA_apply, Real.cos_pi, neg_neg, one_mul]; exact sub_ne_zero.mpr hP.symm))
    ).continuousAt.congr (Eventually.of_forall fun P ↦ by
      simp [gamPiP, gammaPi_apply, chartDiscr_apply, chartA_apply])

private lemma continuousAt_zPiMinus_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt zPiMP P₀ :=
  (((cdAt_chartB P₀).continuousAt.neg.sub
    ((continuousAt_const (y := Complex.I)).mul (continuousAt_gammaPi_of_slitPlane hP hslit))).mul
    (continuousAt_const (y := (2 : ℂ)⁻¹))).congr (Eventually.of_forall fun P ↦ by
      simp [zPiMP, zPiMinus_apply, div_eq_mul_inv])

private lemma continuousAt_zPiPlus_of_slitPlane {P₀ : Param7} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) :
    ContinuousAt zPiPP P₀ :=
  (((cdAt_chartB P₀).continuousAt.neg.add
    ((continuousAt_const (y := Complex.I)).mul (continuousAt_gammaPi_of_slitPlane hP hslit))).mul
    (continuousAt_const (y := (2 : ℂ)⁻¹))).congr (Eventually.of_forall fun P ↦ by
      simp [zPiPP, zPiPlus_apply, div_eq_mul_inv])

private lemma continuousAt_mobiusRho_prod {P₀ : Param7} {z₀ : ℂ} (hP : P₀.1 ≠ 1)
    (hslit : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane) (hne : zPiPP P₀ ≠ zPiMP P₀) :
    ContinuousAt (fun q : Param7 × ℂ ↦ mobiusRho q.1 q.2) (P₀, z₀) := by
  have hns : ∀ {f : Param7 × ℂ → ℂ}, ContinuousAt f (P₀, z₀) →
      ContinuousAt (fun q ↦ Complex.normSq (f q)) (P₀, z₀) := fun {f} hf ↦
    (((Complex.continuous_re.continuousAt.comp hf).pow 2).add
      ((Complex.continuous_im.continuousAt.comp hf).pow 2)).congr
      (Eventually.of_forall fun q ↦ by simp [Complex.normSq_apply, sq])
  have h1 := hns (continuousAt_snd.sub
    ((continuousAt_zPiMinus_of_slitPlane hP hslit).comp continuousAt_fst))
  have h2 := hns (continuousAt_snd.sub
    ((continuousAt_zPiPlus_of_slitPlane hP hslit).comp continuousAt_fst))
  have hD0 : 0 < Complex.normSq (z₀ - zPiMP P₀) + Complex.normSq (z₀ - zPiPP P₀) := by
    have hd_pos : 0 < ‖zPiPP P₀ - zPiMP P₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact lt_of_lt_of_le (by positivity) (mobiusRho_denom_ge (P := P₀) z₀)
  exact (h1.div (h1.add h2) hD0.ne').congr (Eventually.of_forall fun q ↦ by simp [mobiusRho_def])

private lemma trap_Ico_mem_K {P : Param7} {u₀ : ℝ × ℝ × ℝ}
    {κ₀ d₀ M_z M_μ M_β C_err cθ ϑ₀ ϑ₁ ρ₀ : ℝ}
    (hccp : 1 / 2 ≤ 1 - |P.1|) (hd₀ : 0 < d₀) (hcθ : 0 < cθ) (hC_err : 0 ≤ C_err)
    (hϑ₀_lt : ϑ₀ < Real.pi / 2) (hϑ₁ : 0 < ϑ₁) (hϑ₁_lt : ϑ₁ < ϑ₀)
    (hϑ₁_err : C_err * ϑ₁ / cθ ≤ ρ₀ / 4) (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hd_lo : d₀ / 2 ≤ ‖zPiPP P - zPiMP P‖) (hne : zPiPP P ≠ zPiMP P)
    (hμ : |P.2.2.2.2.1| ≤ M_μ) (hβ : |P.2.2.1| ≤ M_β)
    (hC_err_eq : C_err = (2 / (d₀ / 2)) * (M_z ^ 2 + M_μ + M_β / (1 / 2 : ℝ) ^ 2))
    (hγ_le : (gamPiP P).im ≤ 0)
    (hu₀_Ioo : u₀.1 ∈ Set.Ioo 0 Real.pi) (hu₀_θ : Real.pi - u₀.1 < ϑ₁)
    (hu₀_ρ : mobiusRho P ((u₀.2.1 : ℂ) + Complex.I * (u₀.2.2 : ℂ)) ≤ ρ₀ / 4)
    (hcθ_eq : 2 / Real.pi * (κ₀ / 2) = cθ)
    (hK_bd : ∀ u : ℝ × ℝ × ℝ, Real.pi - ϑ₀ ≤ u.1 ∧ u.1 ≤ Real.pi ∧
      mobiusRho P ((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) ≤ ρ₀ →
      ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ))‖ ≤ M_z ∧ κ₀ / 2 ≤ u.2.1)
    {T : ℝ} {y : ℝ → ℝ × ℝ × ℝ} (hT : 0 < T) (hy0 : y 0 = u₀)
    (hy : ∀ t ∈ Set.Ico 0 T,
      y t ∈ Set.univ ∧ HasDerivWithinAt y (c2FieldP P (y t)) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ico 0 T, Real.pi - ϑ₀ ≤ (y t).1 ∧ (y t).1 ≤ Real.pi ∧
      mobiusRho P (((y t).2.1 : ℂ) + Complex.I * ((y t).2.2 : ℂ)) ≤ ρ₀ := by
  have h2pi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hκ₀ : 0 < κ₀ := by nlinarith
  have hy_cont : ContinuousOn y (Set.Ico 0 T) := fun t ht ↦
    (hy t ht).2.continuousWithinAt.mono Ico_subset_Ici_self
  have hy_Ioo : ∀ t ∈ Set.Ioo 0 T, HasDerivAt y (c2FieldP P (y t)) t := fun t ht ↦
    (hy t ⟨ht.1.le, ht.2⟩).2.hasDerivAt (Ici_mem_nhds ht.1)
  have hθ_Ioo : ∀ t ∈ Set.Ico 0 T, (y t).1 ∈ Set.Ioo 0 Real.pi :=
    theta_mem_Ioo_of_deriv (convex_Ico 0 T) hy_cont.fst hy_cont.snd.fst
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        simpa [coherent2Field_apply] using hasDerivAt_real_fst (hy_Ioo t ht))
      ⟨le_rfl, hT⟩ (by simpa [hy0] using hu₀_Ioo)
  let ρFn : ℝ → ℝ := fun t ↦ mobiusRho P ((y t).2.1 + Complex.I * (y t).2.2)
  have hρ_cont : ContinuousOn ρFn (Set.Ico 0 T) :=
    (continuous_mobiusRho_of_ne hne).comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hy_cont.snd.fst).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hy_cont.snd.snd)))
  suffices hstrict : ∀ t ∈ Set.Ico 0 T, Real.pi - (y t).1 < ϑ₀ ∧ ρFn t < ρ₀ from
    fun t ht ↦ ⟨by linarith [(hstrict t ht).1], (hθ_Ioo t ht).2.le, (hstrict t ht).2.le⟩
  by_contra hnot; push Not at hnot; obtain ⟨b, hb_mem, hb_exit⟩ := hnot
  let S_b : Set ℝ := { t ∈ Set.Icc 0 b | ϑ₀ ≤ Real.pi - (y t).1 ∨ ρ₀ ≤ ρFn t }
  have hS_closed : IsClosed S_b := by
    have hsub_b : Set.Icc 0 b ⊆ Set.Ico 0 T := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb_mem.2⟩
    have h1 := ((continuousOn_const (c := Real.pi)).sub
      (hy_cont.mono hsub_b).fst).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Ici (a := ϑ₀))
    have h2 := (hρ_cont.mono hsub_b).preimage_isClosed_of_isClosed
      isClosed_Icc (isClosed_Ici (a := ρ₀))
    convert h1.union h2 using 1; ext t
    simp only [S_b, Set.mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ici,
      Pi.sub_apply]
    tauto
  have hb_S : b ∈ S_b := ⟨⟨hb_mem.1, le_rfl⟩,
    if hϑ : ϑ₀ ≤ Real.pi - (y b).1 then Or.inl hϑ else Or.inr (hb_exit (not_le.mp hϑ))⟩
  let tstar : ℝ := sInf S_b
  have hts_mem : tstar ∈ S_b := hS_closed.csInf_mem ⟨b, hb_S⟩ ⟨0, fun _ ht ↦ ht.1.1⟩
  have h0_not_S : (0 : ℝ) ∉ S_b := by
    rintro ⟨_, h | h⟩
    · rw [hy0] at h; linarith [hu₀_θ, hϑ₁_lt]
    · dsimp [ρFn] at h; rw [hy0] at h; linarith [hu₀_ρ, hρ₀.1]
  have hts_pos : 0 < tstar := lt_of_le_of_ne hts_mem.1.1 fun h0 ↦ h0_not_S (h0 ▸ hts_mem)
  have hts_lt : tstar < T := lt_of_le_of_lt hts_mem.1.2 hb_mem.2
  have hIco_ts : ∀ t ∈ Set.Ico 0 tstar, Real.pi - (y t).1 < ϑ₀ ∧ ρFn t < ρ₀ := fun t ht ↦ by
    by_contra hbad
    have ht_S : t ∈ S_b := ⟨⟨ht.1, ht.2.le.trans hts_mem.1.2⟩,
      if hϑ : ϑ₀ ≤ Real.pi - (y t).1 then Or.inl hϑ
      else Or.inr (not_lt.mp fun hρ ↦ hbad ⟨not_le.mp hϑ, hρ⟩)⟩
    exact (not_le_of_gt ht.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ht_S)
  have hsub_ts : Set.Icc 0 tstar ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hts_lt⟩
  have hIcc_K : ∀ t ∈ Set.Icc 0 tstar,
      Real.pi - ϑ₀ ≤ (y t).1 ∧ (y t).1 ≤ Real.pi ∧ ρFn t ≤ ρ₀ := fun t ht ↦ by
    rcases ht.2.lt_or_eq with hlt | rfl
    · have hs := hIco_ts t ⟨ht.1, hlt⟩
      exact ⟨by linarith [hs.1], (hθ_Ioo t ⟨ht.1, lt_trans hlt hts_lt⟩).2.le, hs.2.le⟩
    · have hnh : (𝓝[Set.Ico 0 tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hts_pos]; infer_instance
      have hsub' : Set.Ico 0 tstar ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, lt_trans hs.2 hts_lt⟩
      have hth_c : ContinuousWithinAt (fun t ↦ Real.pi - (y t).1) (Set.Ico 0 tstar) tstar :=
        (continuousWithinAt_const.sub (hy_cont tstar (hsub_ts ⟨hts_pos.le, le_rfl⟩)).fst).mono
          hsub'
      have hth_le : Real.pi - (y tstar).1 ≤ ϑ₀ :=
        le_of_tendsto hth_c (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_ts s hs).1.le)
      have hρ_le : ρFn tstar ≤ ρ₀ :=
        le_of_tendsto ((hρ_cont tstar (hsub_ts ⟨hts_pos.le, le_rfl⟩)).mono hsub')
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_ts s hs).2.le)
      exact ⟨by linarith, (hθ_Ioo tstar (hsub_ts ⟨hts_pos.le, le_rfl⟩)).2.le, hρ_le⟩
  let ϑ : ℝ → ℝ := fun t ↦ Real.pi - (y t).1
  have hϑ_exp : ∀ t ∈ Set.Icc 0 tstar, ϑ t ≤ ϑ 0 * Real.exp (-cθ * t) := fun t ht ↦ by
    simpa [neg_mul] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := ϑ)
      (V' := fun s ↦ -Real.sin (y s).1 * (y s).2.1) (a := 0) (b := tstar) (lam := cθ)
      (continuousOn_const.sub (hy_cont.mono hsub_ts).fst)
      (fun s hs ↦ by
        have hs_d := hasDerivWithinAt_real_fst
          ((hy s (hsub_ts (Ico_subset_Icc_self hs))).2.mono (Ici_subset_Ici.mpr hs.1))
        refine ((hasDerivWithinAt_const s (Set.Ici s) Real.pi).sub hs_d).congr_deriv ?_
        simp only [coherent2Field_apply]; ring)
      (fun s hs ↦ by
        have hs_K := hIcc_K s (Ico_subset_Icc_self hs)
        have hϑ_s : 0 ≤ ϑ s ∧ ϑ s ≤ Real.pi / 2 :=
          ⟨sub_nonneg.mpr hs_K.2.1, by linarith [hs_K.1, hϑ₀_lt]⟩
        have hsin_ge : 2 / Real.pi * ϑ s ≤ Real.sin (y s).1 := by
          have := Real.mul_le_sin hϑ_s.1 hϑ_s.2; rwa [Real.sin_pi_sub] at this
        have hmul := mul_le_mul hsin_ge (hK_bd (y s) hs_K).2 (by linarith [hκ₀])
          (Real.sin_nonneg_of_mem_Icc ⟨(hθ_Ioo s (hsub_ts (Ico_subset_Icc_self hs))).1.le,
            hs_K.2.1⟩)
        linarith [show 2 / Real.pi * ϑ s * (κ₀ / 2) = cθ * ϑ s by rw [← hcθ_eq]; ring])
      ht
  have hϑ_ts : ϑ tstar < ϑ₀ := by
    have h0 : ϑ 0 < ϑ₁ := by dsimp [ϑ]; rw [hy0]; exact hu₀_θ
    have hexp1 : Real.exp (-cθ * tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcθ.le) hts_pos.le)
    have hϑ0_nn : 0 ≤ ϑ 0 := sub_nonneg.mpr (hθ_Ioo 0 ⟨le_rfl, hT⟩).2.le
    calc ϑ tstar ≤ ϑ 0 * Real.exp (-cθ * tstar) := hϑ_exp tstar ⟨hts_pos.le, le_rfl⟩
      _ ≤ ϑ 0 * 1 := mul_le_mul_of_nonneg_left hexp1 hϑ0_nn
      _ < ϑ₁ := by linarith
      _ < ϑ₀ := hϑ₁_lt
  let f : ℝ → ℝ := fun t ↦ ρFn t + (C_err * ϑ₁ / cθ) * Real.exp (-cθ * t)
  let zf : ℝ → ℂ := fun s ↦ ((y s).2.1 : ℂ) + Complex.I * ((y s).2.2 : ℂ)
  let Rf : ℝ → ℂ := fun s ↦ (chartA (y s).1 - chartA Real.pi : ℂ) * zf s ^ 2 +
    (chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 (y s).1 -
      chartC P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.2 Real.pi)
  let Df : ℝ → ℝ := fun s ↦ Complex.normSq (zf s - zPiMP P) + Complex.normSq (zf s - zPiPP P)
  have hf_le : f tstar ≤ f 0 := by
    have h0 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := f)
      (V' := fun s ↦ 2 * (gamPiP P).im * ρFn s * (1 - ρFn s) +
        2 * ((zPiMP P - zPiPP P) * star (zf s - zPiPP P) * star (zf s - zPiMP P) * Rf s).re /
          Df s ^ 2 - C_err * ϑ₁ * Real.exp (-cθ * s))
      (a := 0) (b := tstar) (lam := 0)
      ((hρ_cont.mono hsub_ts).add (continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
      (fun s hs ↦ by
        have hρ_d := hasDerivWithinAt_mobiusRho hne
          ((hy s (hsub_ts (Ico_subset_Icc_self hs))).2.mono (Ici_subset_Ici.mpr hs.1))
        have hexp_d : HasDerivWithinAt (fun t ↦ (C_err * ϑ₁ / cθ) * Real.exp (-cθ * t))
            (-(C_err * ϑ₁) * Real.exp (-cθ * s)) (Set.Ici s) s := by
          have hid : HasDerivAt (fun t ↦ -cθ * t) (-cθ) s := by
            simpa using (hasDerivAt_id s).const_mul (-cθ)
          refine (hid.exp.const_mul (C_err * ϑ₁ / cθ)).hasDerivWithinAt.congr_deriv ?_
          field_simp [hcθ.ne']
        refine (hρ_d.add hexp_d).congr_deriv ?_; ring)
      (fun s hs ↦ by
        have hs_K := hIcc_K s (Ico_subset_Icc_self hs)
        have herr := norm_mobius_err_le (θ := (y s).1) (z := zf s) (by positivity : 0 < d₀ / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) hccp hd_lo (hK_bd (y s) hs_K).1 hμ hβ
        have hρ_Icc := mobiusRho_mem_Icc P (zf s)
        have h1st : 2 * (gamPiP P).im * ρFn s * (1 - ρFn s) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hρ_Icc.1)
            (sub_nonneg.mpr hρ_Icc.2)
        have h2nd : 2 * ((zPiMP P - zPiPP P) * star (zf s - zPiPP P) *
              star (zf s - zPiMP P) * Rf s).re / Df s ^ 2 ≤
            C_err * ϑ₁ * Real.exp (-cθ * s) := by
          have hle_err := (le_abs_self _).trans herr
          rw [abs_of_nonneg (sub_nonneg.mpr hs_K.2.1), ← hC_err_eq] at hle_err
          have hϑ0_le : ϑ 0 ≤ ϑ₁ := by dsimp [ϑ]; rw [hy0]; exact hu₀_θ.le
          exact hle_err.trans ((mul_le_mul_of_nonneg_left ((hϑ_exp s (Ico_subset_Icc_self hs)).trans
            (mul_le_mul_of_nonneg_right hϑ0_le (Real.exp_pos _).le)) hC_err).trans_eq (by ring))
        simp only [neg_zero, zero_mul]; linarith)
      ⟨hts_pos.le, le_rfl⟩
    simpa using h0
  have hρ_ts : ρFn tstar < ρ₀ := by
    have h0 : ρFn 0 ≤ ρ₀ / 4 := by dsimp [ρFn]; rw [hy0]; exact hu₀_ρ
    have hf_0 : f 0 ≤ ρ₀ / 2 := by
      dsimp [f]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith
    have : ρFn tstar ≤ f tstar := le_add_of_nonneg_right (by positivity)
    linarith [hρ₀.1]
  rcases hts_mem.2 with h1 | h2 <;> linarith

private lemma eventually_gamPiP_im_nonpos {α₀ β₀ h₀ μ₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let P₀ := baseParam7 α₀ β₀ h₀ μ₀
    ∀ᶠ P in 𝓝 P₀,
      P.2.2.2.2.2.2 ≤ betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
      (gamPiP P).im ≤ 0 := by
  intro P₀
  set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀; set Ω₀ := omega0Param α₀ β₀ h₀
  have hP0_eq : P₀ = (0, α₀, β₀, h₀, μ₀, s₀, Ω₀) := baseParam7_apply α₀ β₀ h₀ μ₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (by linarith)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (div_pos (by positivity) hα₀) hs₀_lo
  have hαs₀ : 2 * κ₀ ≤ α₀ * s₀ := by nlinarith [(div_le_iff₀ hα₀).mp hs₀_lo]
  have hslit₀ : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane := by
    simpa [hP0_eq, s₀, Ω₀] using chartDiscr_pi_mem_slitPlane hμ₀ hs₀
  rcases eq_or_lt_of_le hαs₀ with heq_αs | hlt_αs
  · have hd0_re : 0 < (chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ Real.pi).re := by
      rw [show s₀ = s0Param α₀ β₀ h₀ μ₀ from rfl, show Ω₀ = omega0Param α₀ β₀ h₀ from rfl,
        chartDiscr_pi_base_eq_sq hμ₀,
        show α₀ * s0Param α₀ β₀ h₀ μ₀ - 2 * Real.sqrt (-μ₀) = 0 by linarith,
        Complex.ofReal_zero, mul_zero, sub_zero, ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_pos_of_pos hs₀
    have hdisc_c := (cdAt_chartDiscr P₀ Real.pi (by simp [P₀])).continuousAt
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually
        (Ioi_mem_nhds (a := (0 : ℝ)) (by simpa [hP0_eq] using hα₀)),
      (Complex.continuous_re.continuousAt.comp hdisc_c).eventually
        (Ioi_mem_nhds (a := (0 : ℝ)) (by
          change 0 < (chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
            P₀.2.2.2.2.2.2 Real.pi).re
          rw [hP0_eq]; exact hd0_re))] with P hαP hreP hΩP
    change 0 < P.2.1 at hαP
    have him_d : (chartDiscr P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
        P.2.2.2.2.2.2 Real.pi).im ≤ 0 := by
      rw [(chartDiscr_pi_re_im (α := P.2.1) (β := P.2.2.1) (ccp := P.1) (h := P.2.2.2.1)
        (μ := P.2.2.2.2.1) (s := P.2.2.2.2.2.1) (Ω := P.2.2.2.2.2.2) hαP.ne').2]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hΩP)
    rw [gamPiP, ← chartGamma_pi, chartGamma_apply]
    rcases lt_or_eq_of_le him_d with hlt | heq
    · exact (cpow_half_im_neg_iff.mpr hlt).le
    · exact (cpow_half_im_eq_zero_iff.mpr ⟨heq, hreP.le⟩).le
  · have hroot_g : gammaPi α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ =
        (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ) := by
      have hr := (sq_mem_slitPlane_and_cpow_half
        (w := (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ)) (by simpa using hs₀)).2
      rw [gammaPi_apply, show 4 * chartC α₀ β₀ 0 h₀ μ₀ Ω₀ Real.pi - chartB α₀ s₀ ^ 2 =
        chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ Real.pi by simp [chartDiscr_apply],
        chartDiscr_pi_base_eq_sq hμ₀, hr]
    have him_neg0 : (gammaPi α₀ β₀ 0 h₀ μ₀ s₀ Ω₀).im < 0 := by rw [hroot_g]; simp; linarith
    filter_upwards [(Complex.continuous_im.continuousAt.comp
      (continuousAt_gammaPi_of_slitPlane (by simp [P₀]) hslit₀)).eventually
      (Iio_mem_nhds (show (gamPiP P₀).im < 0 by simpa [gamPiP, hP0_eq, s₀, Ω₀] using him_neg0))]
      with P hP _; exact hP.le

private lemma bridge_hasDerivAt {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {t₀ : ℝ}
    (h : @HasDerivAt ℝ _ (ℝ × ℝ × ℝ) Prod.normedAddCommGroup.toAddCommGroup
      Prod.normedSpace.toModule _ _ f v t₀) : HasDerivAt f v t₀ := by
  rw [HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at h ⊢
  exact ⟨fun U hU ↦ by simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    h.exists_eventuallyLE_mul U hU⟩

private lemma bridge_hasDerivWithinAt {f : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t₀ : ℝ}
    (h : @HasDerivWithinAt ℝ _ (ℝ × ℝ × ℝ) Prod.normedAddCommGroup.toAddCommGroup
      Prod.normedSpace.toModule _ _ f v s t₀) : HasDerivWithinAt f v s t₀ := by
  rw [HasDerivWithinAt, hasDerivAtFilter_iff_hasFDerivAtFilter,
    hasFDerivAtFilter_iff_isLittleOTVS] at h ⊢
  exact ⟨fun U hU ↦ by simpa only [ContinuousLinearMap.toSpanSingleton_apply] using
    h.exists_eventuallyLE_mul U hU⟩

private lemma trap_rightFlow_forward {P : Param7} {x₀ : ℝ × ℝ × ℝ}
    {κ₀ s₀ d₀ M_z M_μ M_β C_err cθ ϑ₀ ϑ₁ ρ₀ T₀ C_tr c_q r_z d_hi : ℝ}
    (hκ₀ : 0 < κ₀) (_hs₀ : 0 < s₀) (hd₀ : 0 < d₀) (hcθ : 0 < cθ) (hC_err : 0 ≤ C_err)
    (hϑ₀_lt : ϑ₀ < Real.pi / 2) (hϑ₁ : 0 < ϑ₁) (hϑ₁_lt : ϑ₁ < ϑ₀)
    (hϑ₁_err : C_err * ϑ₁ / cθ ≤ ρ₀ / 4) (hρ₀ : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hT₀ : 0 ≤ T₀) (hC_tr : C_tr = ϑ₀ * Real.exp (cθ * T₀))
    (hcθ_eq : 2 / Real.pi * (κ₀ / 2) = cθ) (_hc_q : c_q = s₀ / 4)
    (hC_err_eq : C_err = (2 / (d₀ / 2)) * (M_z ^ 2 + M_μ + M_β / (1 / 2 : ℝ) ^ 2))
    (hr_z : 0 < r_z) (_hr_κ : r_z ≤ κ₀ / 4) (_hr_s : r_z ≤ s₀ / 8)
    (hd_hi : 0 < d_hi) (hM_z : M_z = κ₀ + r_z)
    (hρ_k : ρ₀ / (1 - ρ₀) ≤ (r_z / (r_z + 2 * d_hi)) ^ 2)
    (hccp_abs : |P.1| ≤ 1 / 2) (hμP : |P.2.2.2.2.1| ≤ M_μ) (hβP : |P.2.2.1| ≤ M_β)
    (_hsP : 3 / 4 * s₀ ≤ P.2.2.2.2.2.1) (hd_loP : d₀ / 2 ≤ ‖zPiPP P - zPiMP P‖)
    (hd_hiP : ‖zPiPP P - zPiMP P‖ ≤ d_hi) (_hzmP : ‖zPiMP P - (κ₀ : ℂ)‖ ≤ r_z / 2)
    (hγ_le : (gamPiP P).im ≤ 0) (hccpP : P.1 ∈ Set.Ioo (-1 : ℝ) 1)
    (hm1_P : (-1, (⟨toParamVec (P, x₀), hccpP⟩ : paramFlowManifold)) ∈
      TauCeti.flowDomain paramFlowVec)
    (hT1_P : (T₀ + 1, (⟨toParamVec (P, x₀), hccpP⟩ : paramFlowManifold)) ∈
      TauCeti.flowDomain paramFlowVec)
    (hthT0_P : Real.pi - (rightFlowSol P x₀ T₀).1 < ϑ₁)
    (hρT0_P : mobiusRho P (((rightFlowSol P x₀ T₀).2.1 : ℂ) +
      Complex.I * ((rightFlowSol P x₀ T₀).2.2 : ℂ)) ≤ ρ₀ / 4)
    (hx₀_Ioo : x₀.1 ∈ Set.Ioo 0 Real.pi) :
    (∀ ξ ≥ 0,
      HasDerivAt (rightFlowSol P x₀) (c2FieldP P (rightFlowSol P x₀ ξ)) ξ ∧
      ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2) (P, x₀, ξ)) ∧
    (∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
    Tendsto (fun ξ ↦ (rightFlowSol P x₀ ξ).1) atTop (𝓝 Real.pi) ∧
    (∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
      Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ)) ∧
    (∀ ξ ≥ T₀,
      mobiusRho P ((rightFlowSol P x₀ ξ).2.1 + Complex.I * (rightFlowSol P x₀ ξ).2.2) ≤ ρ₀ ∧
      (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q ∧
      κ₀ / 2 ≤ (rightFlowSol P x₀ ξ).2.1) := by
  have hneP : zPiPP P ≠ zPiMP P := fun heq ↦ by
    have hd0_p : 0 < ‖zPiPP P - zPiMP P‖ := lt_of_lt_of_le (half_pos hd₀) hd_loP
    rw [heq, sub_self, norm_zero] at hd0_p; linarith
  let xM : paramFlowManifold := ⟨toParamVec (P, x₀), hccpP⟩
  have hIoo_sub : Set.Ioo (-1 : ℝ) (T₀ + 1) ⊆ maximalIntegralCurveInterval paramFlowVec xM :=
    fun t ht ↦ ordConnected_maximalIntegralCurveInterval.out
      (TauCeti.mem_flowDomain.mp hm1_P) (TauCeti.mem_flowDomain.mp hT1_P) ⟨ht.1.le, ht.2.le⟩
  have hsol_init : ∀ t ∈ Set.Ioo (-1 : ℝ) (T₀ + 1),
      HasDerivAt (rightFlowSol P x₀) (c2FieldP P (rightFlowSol P x₀ t)) t := fun t ht ↦
    hasDerivAt_flowOf_param hccpP (TauCeti.mem_flowDomain.mpr (hIoo_sub ht))
  have hθ_init : ∀ t ∈ Set.Icc (0 : ℝ) T₀, (rightFlowSol P x₀ t).1 ∈ Set.Ioo 0 Real.pi := by
    have hsub : Set.Icc (0 : ℝ) T₀ ⊆ Set.Ioo (-1 : ℝ) (T₀ + 1) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact theta_mem_Ioo_of_deriv (convex_Icc 0 T₀)
      (fun t ht ↦ (hsol_init t (hsub ht)).continuousAt.continuousWithinAt.fst)
      (fun t ht ↦ (hsol_init t (hsub ht)).continuousAt.continuousWithinAt.snd.fst)
      (fun t ht ↦ by simpa [coherent2Field_apply] using
        hasDerivAt_real_fst (hsol_init t (hsub (interior_subset ht))))
      ⟨le_rfl, hT₀⟩ (by simpa [rightFlowSol_zero] using hx₀_Ioo)
  let u₀ := rightFlowSol P x₀ T₀
  have hu₀_Ioo : u₀.1 ∈ Set.Ioo 0 Real.pi := hθ_init T₀ ⟨hT₀, le_rfl⟩
  let K : Set (ℝ × ℝ × ℝ) := { u | Real.pi - ϑ₀ ≤ u.1 ∧ u.1 ≤ Real.pi ∧
    mobiusRho P ((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) ≤ ρ₀ }
  let k : ℝ := r_z / (r_z + 2 * d_hi)
  have hk_mem : k ∈ Set.Ioo 0 1 :=
    ⟨div_pos hr_z (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hK_bounds : ∀ u ∈ K, ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ))‖ ≤ M_z ∧
      κ₀ / 2 ≤ u.2.1 ∧ u.2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q := fun u hu ↦ by
    have hzm_u := norm_sub_zPiMinus_le_of_mobiusRho_lt_half hρ₀.1.le hρ₀.2 hneP hu.2.2
    set k_P := Real.sqrt (ρ₀ / (1 - ρ₀))
    have hkP_le : k_P ≤ k := Real.sqrt_le_iff.mpr ⟨hk_mem.1.le, hρ_k⟩
    have hrat_le : k_P / (1 - k_P) ≤ r_z / (2 * d_hi) := by
      have h1 : k_P / (1 - k_P) ≤ k / (1 - k) :=
        div_le_div₀ hk_mem.1.le hkP_le (sub_pos.mpr hk_mem.2) (by linarith)
      refine h1.trans_eq ?_; dsimp [k]; have hden : r_z + 2 * d_hi ≠ 0 := by linarith
      field_simp [hden]; ring
    have hzu_zm : ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - zPiMP P‖ ≤ r_z / 2 :=
      hzm_u.trans ((mul_le_mul_of_nonneg_right hrat_le (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hd_hiP (by positivity)).trans_eq
          (by field_simp [hd_hi.ne'])))
    have hz_k : ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - (κ₀ : ℂ)‖ ≤ r_z :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    have hz_M : ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ))‖ ≤ M_z := by
      have htri : ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ))‖ ≤
          ‖((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - (κ₀ : ℂ)‖ + ‖(κ₀ : ℂ)‖ := by
        simpa using norm_add_le (((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - (κ₀ : ℂ)) (κ₀ : ℂ)
      have hkn : ‖(κ₀ : ℂ)‖ = κ₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ₀]
      linarith
    have hre := Complex.abs_re_le_norm (((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - (κ₀ : ℂ))
    have him := Complex.abs_im_le_norm (((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) - (κ₀ : ℂ))
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_add] at hre him
    exact ⟨hz_M, by linarith [(abs_le.mp (hre.trans hz_k)).1],
      by linarith [(abs_le.mp (him.trans hz_k)).2]⟩
  have hK_compact : IsCompact K := by
    have hcont_ρ : Continuous (fun u : ℝ × ℝ × ℝ ↦
        mobiusRho P ((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ))) :=
      (continuous_mobiusRho_of_ne hneP).comp
        ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd))))
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Ici.preimage continuous_fst).inter
        ((isClosed_Iic.preimage continuous_fst).inter (isClosed_Iic.preimage hcont_ρ)))
      ((Metric.isBounded_ball (x := (0 : ℝ × ℝ × ℝ)) (r := max Real.pi M_z + 1)).subset
        fun u hu ↦ ?_)
    have hz_M := (hK_bounds u hu).1
    have hu1 : |u.1| ≤ Real.pi := abs_le.mpr ⟨by linarith [hu.1, hϑ₀_lt], hu.2.1⟩
    have hu_re : |u.2.1| ≤ M_z :=
      (by simpa using Complex.abs_re_le_norm ((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) :
        |u.2.1| ≤ ‖(u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)‖).trans hz_M
    have hu_im : |u.2.2| ≤ M_z :=
      (by simpa using Complex.abs_im_le_norm ((u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)) :
        |u.2.2| ≤ ‖(u.2.1 : ℂ) + Complex.I * (u.2.2 : ℂ)‖).trans hz_M
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (hu1.trans_lt (by linarith [le_max_left Real.pi M_z])) (max_lt
      (hu_re.trans_lt (by linarith [le_max_right Real.pi M_z]))
      (hu_im.trans_lt (by linarith [le_max_right Real.pi M_z])))
  have hcont_field : ContDiffOn ℝ 1 (c2FieldP P) Set.univ :=
    (contDiff_coherent2Field hccpP).of_le (by simp) |>.contDiffOn
  have htrap_K : ∀ (T : ℝ) (y : ℝ → ℝ × ℝ × ℝ), 0 < T → y 0 = u₀ →
      (∀ t ∈ Set.Ico 0 T, y t ∈ Set.univ ∧ HasDerivWithinAt y (c2FieldP P (y t)) (Set.Ici 0) t) →
      ∀ t ∈ Set.Ico 0 T, y t ∈ K := fun T y hT hy0 hy ↦
    trap_Ico_mem_K (by linarith) hd₀ hcθ hC_err hϑ₀_lt hϑ₁ hϑ₁_lt hϑ₁_err hρ₀ hd_loP hneP
      hμP hβP hC_err_eq hγ_le hu₀_Ioo hthT0_P hρT0_P hcθ_eq
      (fun u hu ↦ ⟨(hK_bounds u hu).1, (hK_bounds u hu).2.1⟩) hT hy0 hy
  obtain ⟨γ, hγ0, hγ_prop, -⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_univ hcont_field (Set.mem_univ u₀) hK_compact (Set.subset_univ K) htrap_K
  let u_glued : ℝ → ℝ × ℝ × ℝ := glueTrajAt T₀ (rightFlowSol P x₀) (fun t ↦ γ (t - T₀))
  have hu_glued_0 : u_glued 0 = x₀ := by
    dsimp [u_glued]; rw [glueTrajAt_of_le hT₀, rightFlowSol_zero]
  have hu_glued_sol : ∀ ξ ≥ 0, ∀ t ∈ Set.Ioo (-1 / 2 : ℝ) (max T₀ ξ + 1),
      HasDerivAt u_glued (c2FieldP P (u_glued t)) t := fun ξ _ t ht ↦ by
    rcases lt_trichotomy t T₀ with hlt | heq | hgt
    · rw [show u_glued t = rightFlowSol P x₀ t from glueTrajAt_of_le hlt.le]
      exact (hsol_init t ⟨by linarith [ht.1], hlt.trans (by linarith)⟩).congr_of_eventuallyEq
        ((eventually_lt_nhds hlt).mono fun r hr ↦ glueTrajAt_of_le hr.le)
    · have hL : HasDerivWithinAt u_glued (c2FieldP P (u_glued t)) (Set.Iic t) t := by
        have heq_L : Set.EqOn u_glued (rightFlowSol P x₀) (Set.Iic t) :=
          fun r (hr : r ≤ t) ↦ glueTrajAt_of_le (hr.trans heq.le)
        rw [heq_L le_rfl]
        exact ((hsol_init t ⟨by linarith [ht.1], by linarith⟩).hasDerivWithinAt).congr
          heq_L (heq_L le_rfl)
      have hR : HasDerivWithinAt u_glued (c2FieldP P (u_glued t)) (Set.Ici t) t := by
        have hsub0 : HasDerivWithinAt (fun r ↦ r - t) 1 (Set.Ici t) t :=
          ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt
        have hγ0_at : @HasDerivAt ℝ _ (ℝ × ℝ × ℝ) Prod.normedAddCommGroup.toAddCommGroup
            Prod.normedSpace.toModule _ _ γ (c2FieldP P (γ 0)) (t - t) := by
          rw [sub_self]; exact (hγ_prop 0 le_rfl).2.2
        have hγ_sub := hγ0_at.scomp_hasDerivWithinAt (h := fun r ↦ r - t) t hsub0
        have hc : HasDerivWithinAt (fun r ↦ γ (r - t)) (c2FieldP P (γ 0)) (Set.Ici t) t := by
          simpa only [Function.comp_def, one_smul] using bridge_hasDerivWithinAt hγ_sub
        have hval : u_glued t = γ 0 := by
          dsimp [u_glued]; rw [glueTrajAt_of_le heq.le, hγ0, heq]
        rw [hval]; refine hc.congr (fun r (hr : t ≤ r) ↦ ?_) (by simp [hval])
        rcases eq_or_lt_of_le hr with heqr | hgt_r
        · rw [← heqr, hval, sub_self]
        · rw [heq] at hgt_r ⊢; exact glueTrajAt_of_gt hgt_r
      have hu := hL.union hR; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have hγ_sub := (hγ_prop (t - T₀) (sub_nonneg.mpr hgt.le)).2.2.scomp t
        ((hasDerivAt_id' t).sub_const T₀)
      have hc : HasDerivAt (fun r ↦ γ (r - T₀)) (c2FieldP P (γ (t - T₀))) t := by
        simpa only [Function.comp_def, one_smul] using bridge_hasDerivAt hγ_sub
      rw [show u_glued t = γ (t - T₀) from glueTrajAt_of_gt hgt]
      exact hc.congr_of_eventuallyEq ((eventually_gt_nhds hgt).mono fun r hr ↦ glueTrajAt_of_gt hr)
  have hflow_all : ∀ ξ ≥ 0, HasDerivAt (rightFlowSol P x₀) (c2FieldP P (rightFlowSol P x₀ ξ)) ξ ∧
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
        (P, x₀, ξ) ∧ rightFlowSol P x₀ ξ = u_glued ξ := fun ξ hξ ↦ by
    obtain ⟨heq_Ioo, hcd⟩ := contDiffAt_rightFlowSol_of_hasDerivAt hccpP (ξ₀ := ξ) (a := -1 / 2)
      (b := max T₀ ξ + 1) (by rw [min_eq_left hξ]; norm_num)
      (by rw [max_eq_right hξ]; linarith [le_max_right T₀ ξ]) hu_glued_0 (hu_glued_sol ξ hξ)
    have hξ_mem : ξ ∈ Set.Ioo (-1 / 2 : ℝ) (max T₀ ξ + 1) :=
      ⟨by linarith, by linarith [le_max_right T₀ ξ]⟩
    refine ⟨(hu_glued_sol ξ hξ ξ hξ_mem).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hξ_mem.1 hξ_mem.2) fun t ht ↦
        heq_Ioo t ht) |>.congr_deriv (by rw [heq_Ioo ξ hξ_mem]), hcd, heq_Ioo ξ hξ_mem⟩
  have hθ_all : ∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi := fun ξ hξ ↦
    theta_mem_Ioo_of_deriv (convex_Icc 0 ξ)
      (fun t ht ↦ (hflow_all t ht.1).1.continuousAt.continuousWithinAt.fst)
      (fun t ht ↦ (hflow_all t ht.1).1.continuousAt.continuousWithinAt.snd.fst)
      (fun t ht ↦ by simpa [coherent2Field_apply] using
        hasDerivAt_real_fst (hflow_all t (interior_subset ht).1).1)
      ⟨le_rfl, hξ⟩ (by simpa [rightFlowSol_zero] using hx₀_Ioo) ξ ⟨hξ, le_rfl⟩
  have htrap_all : ∀ ξ ≥ T₀,
      mobiusRho P ((rightFlowSol P x₀ ξ).2.1 + Complex.I * (rightFlowSol P x₀ ξ).2.2) ≤ ρ₀ ∧
      (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q ∧
      κ₀ / 2 ≤ (rightFlowSol P x₀ ξ).2.1 ∧
      Real.pi - ϑ₀ ≤ (rightFlowSol P x₀ ξ).1 ∧ (rightFlowSol P x₀ ξ).1 ≤ Real.pi := fun ξ hξ ↦ by
    have heq_γ : rightFlowSol P x₀ ξ = γ (ξ - T₀) := by
      rw [(hflow_all ξ (hT₀.trans hξ)).2.2]
      rcases eq_or_lt_of_le hξ with rfl | hgt
      · simp [u_glued, hγ0, u₀]
      · exact glueTrajAt_of_gt hgt
    have hK_mem : rightFlowSol P x₀ ξ ∈ K := by
      rw [heq_γ]; exact (hγ_prop (ξ - T₀) (sub_nonneg.mpr hξ)).2.1
    have hbd := hK_bounds _ hK_mem
    exact ⟨hK_mem.2.2, hbd.2.2, hbd.2.1, hK_mem.1, hK_mem.2.1⟩
  have hθ_exp : ∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
      Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ) := fun ξ hξ ↦ by
    refine ⟨sub_pos.mpr (hθ_all ξ (hT₀.trans hξ)).2, ?_⟩
    have hdec := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun t ↦ Real.pi - (rightFlowSol P x₀ t).1)
      (V' := fun t ↦ -Real.sin (rightFlowSol P x₀ t).1 * (rightFlowSol P x₀ t).2.1)
      (a := T₀) (lam := cθ)
      (fun t ht ↦ ((hflow_all t (hT₀.trans ht)).1.continuousAt.continuousWithinAt.fst).const_sub
        Real.pi)
      (fun t ht ↦ by
        refine ((hasDerivWithinAt_const t (Set.Ici t) Real.pi).sub
          ((hasDerivAt_real_fst (hflow_all t (hT₀.trans ht)).1).hasDerivWithinAt)).congr_deriv
          ?_
        simp only [coherent2Field_apply]; ring)
      (fun t ht ↦ by
        have htr := htrap_all t ht
        have hsin_ge := Real.mul_le_sin (sub_nonneg.mpr htr.2.2.2.2)
          (by linarith [htr.2.2.2.1, hϑ₀_lt])
        rw [Real.sin_pi_sub] at hsin_ge
        have hmul := mul_le_mul hsin_ge htr.2.2.1 (by positivity) (Real.sin_nonneg_of_mem_Icc
          ⟨(hθ_all t (hT₀.trans ht)).1.le, htr.2.2.2.2⟩)
        linarith [show 2 / Real.pi * (Real.pi - (rightFlowSol P x₀ t).1) * (κ₀ / 2) =
          cθ * (Real.pi - (rightFlowSol P x₀ t).1) by rw [← hcθ_eq]; ring])
      hξ
    have hmul := hdec.trans (mul_le_mul_of_nonneg_right
      ((hthT0_P.trans hϑ₁_lt).le : Real.pi - (rightFlowSol P x₀ T₀).1 ≤ ϑ₀) (Real.exp_pos _).le)
    have hexp_eq : ϑ₀ * Real.exp (-cθ * (ξ - T₀)) = C_tr * Real.exp (-cθ * ξ) := by
      rw [hC_tr, mul_assoc, ← Real.exp_add]; congr 2; ring
    exact hmul.trans_eq hexp_eq
  have hθ_top : Tendsto (fun ξ ↦ (rightFlowSol P x₀ ξ).1) atTop (𝓝 Real.pi) := by
    simpa using (tendsto_const_nhds (x := Real.pi)).sub
      (squeeze_zero' (g := fun ξ ↦ C_tr * Real.exp (-cθ * ξ))
        (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ (hθ_exp ξ hξ).1.le)
        (eventually_ge_atTop T₀ |>.mono fun ξ hξ ↦ (hθ_exp ξ hξ).2)
        (by simpa using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hcθ) tendsto_id)).const_mul C_tr))
  exact ⟨fun ξ hξ ↦ ⟨(hflow_all ξ hξ).1, (hflow_all ξ hξ).2.1⟩, hθ_all, hθ_top, hθ_exp,
    fun ξ hξ ↦ ⟨(htrap_all ξ hξ).1, (htrap_all ξ hξ).2.1, (htrap_all ξ hξ).2.2.1⟩⟩

/-- Uniform Möbius trapping and global forward $C^\infty$ continuation in the center and
codimension-0 regimes $2 \sqrt{-\mu_0} / \alpha_0 \le s_0$. -/
theorem exists_uniform_rightFlow_trapping {α₀ β₀ h₀ μ₀ : ℝ}
    (hα₀ : 0 < α₀) (hμ₀ : μ₀ < 0)
    (hs₀_lo : 2 * Real.sqrt (-μ₀) / α₀ ≤ s0Param α₀ β₀ h₀ μ₀) :
    let P₀ := baseParam7 α₀ β₀ h₀ μ₀
    ∃ δP > 0, ∃ δx > 0, ∃ T₀ ≥ 0, ∃ ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∃ cθ > 0, ∃ C_tr > 0, ∃ c_q > 0,
        ∀ P ∈ Metric.ball P₀ δP,
          P.2.2.2.2.2.2 ≤ betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
          ∀ x₀ ∈ Metric.ball (homDWProfile μ₀ 1 0) δx,
            (∀ ξ ≥ 0,
              HasDerivAt (rightFlowSol P x₀)
                (coherent2Field P.2.1 P.2.2.1 P.1 P.2.2.2.1 P.2.2.2.2.1 P.2.2.2.2.2.1
                  P.2.2.2.2.2.2 (rightFlowSol P x₀ ξ)) ξ ∧
              ContDiffAt ℝ (⊤ : ℕ∞)
                (fun q : Param7 × (ℝ × ℝ × ℝ) × ℝ ↦ rightFlowSol q.1 q.2.1 q.2.2)
                (P, x₀, ξ)) ∧
            (∀ ξ ≥ 0, (rightFlowSol P x₀ ξ).1 ∈ Set.Ioo 0 Real.pi) ∧
            Tendsto (fun ξ ↦ (rightFlowSol P x₀ ξ).1) atTop (𝓝 Real.pi) ∧
            (∀ ξ ≥ T₀, 0 < Real.pi - (rightFlowSol P x₀ ξ).1 ∧
              Real.pi - (rightFlowSol P x₀ ξ).1 ≤ C_tr * Real.exp (-cθ * ξ)) ∧
            (∀ ξ ≥ T₀,
              mobiusRho P ((rightFlowSol P x₀ ξ).2.1 +
                Complex.I * (rightFlowSol P x₀ ξ).2.2) ≤ ρ₀ ∧
              (rightFlowSol P x₀ ξ).2.2 ≤ P.2.2.2.2.2.1 / 2 - c_q ∧
              Real.sqrt (-μ₀) / 2 ≤ (rightFlowSol P x₀ ξ).2.1) := by
  classical
  intro P₀
  set κ₀ := Real.sqrt (-μ₀); set s₀ := s0Param α₀ β₀ h₀ μ₀; set Ω₀ := omega0Param α₀ β₀ h₀
  have hP0_eq : P₀ = (0, α₀, β₀, h₀, μ₀, s₀, Ω₀) := baseParam7_apply α₀ β₀ h₀ μ₀
  have hκ₀ : 0 < κ₀ := Real.sqrt_pos.mpr (by linarith)
  have hs₀ : 0 < s₀ := lt_of_lt_of_le (div_pos (by positivity) hα₀) hs₀_lo
  have hroot_g : gammaPi α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ =
      (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ) := by
    have hr := (sq_mem_slitPlane_and_cpow_half
      (w := (s₀ : ℂ) - Complex.I * ((α₀ * s₀ - 2 * κ₀ : ℝ) : ℂ)) (by simpa using hs₀)).2
    rw [gammaPi_apply, show 4 * chartC α₀ β₀ 0 h₀ μ₀ Ω₀ Real.pi - chartB α₀ s₀ ^ 2 =
      chartDiscr α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ Real.pi by simp [chartDiscr_apply],
      chartDiscr_pi_base_eq_sq hμ₀, hr]
  have hzm₀ : zPiMinus α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ = (κ₀ : ℂ) := by
    rw [zPiMinus_apply, hroot_g, chartB_apply]; apply Complex.ext <;> simp
  have hzp₀ : zPiPlus α₀ β₀ 0 h₀ μ₀ s₀ Ω₀ =
      ((α₀ * s₀ - κ₀ : ℝ) : ℂ) + Complex.I * (s₀ : ℂ) := by
    rw [zPiPlus_apply, hroot_g, chartB_apply]; apply Complex.ext <;> simp; ring
  set d₀ := ‖zPiPP P₀ - zPiMP P₀‖
  have hd₀_ge : s₀ ≤ d₀ := by
    change s₀ ≤ ‖zPiPP P₀ - zPiMP P₀‖; dsimp only [zPiPP, zPiMP]; rw [hP0_eq, hzp₀, hzm₀]
    simpa [abs_of_pos hs₀] using Complex.abs_im_le_norm
      (((α₀ * s₀ - κ₀ : ℝ) : ℂ) + Complex.I * (s₀ : ℂ) - (κ₀ : ℂ))
  have hd₀ : 0 < d₀ := lt_of_lt_of_le hs₀ hd₀_ge
  let ϑ₀ : ℝ := Real.pi / 4
  have hϑ₀_lt : ϑ₀ < Real.pi / 2 := by dsimp [ϑ₀]; linarith [Real.pi_pos]
  let cθ : ℝ := κ₀ / Real.pi; have hcθ : 0 < cθ := div_pos hκ₀ Real.pi_pos
  let c_q : ℝ := s₀ / 4; have hc_q : 0 < c_q := div_pos hs₀ (by norm_num)
  let r_z : ℝ := min (κ₀ / 4) (s₀ / 8)
  have hr_z : 0 < r_z := lt_min (by positivity) (by positivity)
  let d_hi : ℝ := 2 * d₀
  let k : ℝ := r_z / (r_z + 2 * d_hi)
  have hk_mem : k ∈ Set.Ioo 0 1 :=
    ⟨div_pos hr_z (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  let ρ₀ : ℝ := min (1 / 4) (k ^ 2 / (1 + k ^ 2))
  have hρ₀_mem : ρ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (div_pos (sq_pos_of_pos hk_mem.1) (by positivity)),
     (min_le_left _ _).trans_lt (by norm_num)⟩
  have hρ₀_k : ρ₀ / (1 - ρ₀) ≤ k ^ 2 := by
    have h2 : ρ₀ * (1 + k ^ 2) ≤ k ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < 1 + k ^ 2)).mp (min_le_right _ _)
    rw [div_le_iff₀ (by linarith [hρ₀_mem.2])]; nlinarith
  let M_z : ℝ := κ₀ + r_z; let M_μ : ℝ := |μ₀| + 1; let M_β : ℝ := |β₀| + 1
  let C_err : ℝ := (2 / (d₀ / 2)) * (M_z ^ 2 + M_μ + M_β / (1 / 2 : ℝ) ^ 2)
  have hC_err_nn : 0 ≤ C_err := by positivity
  let ϑ₁ : ℝ := min (ϑ₀ / 2) (cθ * ρ₀ / (4 * (C_err + 1)))
  have hϑ₁ : 0 < ϑ₁ :=
    lt_min (div_pos (by dsimp [ϑ₀]; positivity) (by norm_num))
      (div_pos (mul_pos hcθ hρ₀_mem.1) (by positivity))
  have hϑ₁_lt : ϑ₁ < ϑ₀ := (min_le_left _ _).trans_lt (by dsimp [ϑ₀]; linarith [Real.pi_pos])
  have hϑ₁_err : C_err * ϑ₁ / cθ ≤ ρ₀ / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * (C_err + 1))).mp
      (min_le_right (ϑ₀ / 2) (cθ * ρ₀ / (4 * (C_err + 1))))
    rw [div_le_iff₀ hcθ]; nlinarith
  have hθ₀_top : Tendsto (fun t ↦ (homDWProfile μ₀ 1 t).1) atTop (𝓝 Real.pi) :=
    ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp
      (homDWProfile_one_isRightDomainWall (α := α₀) (β := β₀) (h := h₀) hμ₀).1).2.2.2
  obtain ⟨T₀, hT₀_gt, hT₀_lt⟩ := ((hθ₀_top.eventually (Ioi_mem_nhds
    (by linarith : Real.pi - ϑ₁ / 2 < Real.pi))).and (eventually_ge_atTop (0 : ℝ))).exists
  have hT₀_ge : Real.pi - (homDWProfile μ₀ 1 T₀).1 ≤ ϑ₁ / 2 := by linarith
  have hP₀_ne1 : P₀.1 ≠ 1 := by simp [P₀]
  have hslit₀ : chartDiscr P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 Real.pi ∈ Complex.slitPlane := by
    simpa [hP0_eq, s₀, Ω₀] using chartDiscr_pi_mem_slitPlane hμ₀ hs₀
  have hcd_zm := continuousAt_zPiMinus_of_slitPlane hP₀_ne1 hslit₀
  have hcd_zp := continuousAt_zPiPlus_of_slitPlane hP₀_ne1 hslit₀
  have hev_P_gamma := eventually_gamPiP_im_nonpos hα₀ hμ₀ hs₀_lo
  have hu₀_sol_P₀ : IsCoherent2Sol P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 (homDWProfile μ₀ 1) := by
    simpa [hP0_eq, s₀, Ω₀] using ((isRightDomainWall_iff _ _ _ _ _ _ _ _).mp
      (homDWProfile_one_isRightDomainWall (α := α₀) (β := β₀) (h := h₀) hμ₀).1).1
  let x₀_base := homDWProfile μ₀ 1 0
  have hP₀_mem : toParamVec (P₀, x₀_base) ∈ paramFlowOpen := by
    simp [paramFlowOpen, toParamVec, P₀]
  let x₀M : paramFlowManifold := ⟨toParamVec (P₀, x₀_base), hP₀_mem⟩
  have hdom_univ : maximalIntegralCurveInterval paramFlowVec x₀M = Set.univ := by
    let γM : ℝ → paramFlowManifold := fun t ↦ ⟨toParamVec (P₀, homDWProfile μ₀ 1 t), hP₀_mem⟩
    exact (show IsMIntegralCurve γM paramFlowVec from isMIntegralCurve_iff_isMIntegralCurveOn.mpr
      (isMIntegralCurveOn_lift_param hP₀_mem fun t _ ↦
        ((isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₀_sol_P₀ t).hasDerivWithinAt)
      ).maximalIntegralCurveInterval_eq_univ rfl
  have hev_dom : ∀ t : ℝ, ∀ᶠ q : ParamState in 𝓝 (P₀, x₀_base),
      ∃ hq : q.1.1 ∈ Set.Ioo (-1 : ℝ) 1,
        (t, (⟨toParamVec q, hq⟩ : paramFlowManifold)) ∈ TauCeti.flowDomain paramFlowVec :=
    fun t ↦ by
    let ι : ParamVec → paramFlowManifold :=
      fun v ↦ if hv : v ∈ paramFlowOpen then ⟨v, hv⟩ else x₀M
    have hι_cont : ContinuousAt (fun q : ParamState ↦ (t, ι (toParamVec q))) (P₀, x₀_base) := by
      have hev_eq : (fun q : ParamState ↦ toParamVec q) =ᶠ[𝓝 (P₀, x₀_base)]
          fun q ↦ (ι (toParamVec q) : ParamVec) :=
        Filter.eventually_of_mem ((isOpen_paramFlowOpen.preimage toParamVec.continuous).mem_nhds
          hP₀_mem) fun q (hq : toParamVec q ∈ paramFlowOpen) ↦ by simp [ι, hq]
      exact continuousAt_const.prodMk (tendsto_subtype_rng.mpr
        (toParamVec.continuous.continuousAt.congr hev_eq))
    filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).mem_nhds hP₀_mem,
      hι_cont.preimage_mem_nhds ((TauCeti.isOpen_flowDomain contMDiff1_paramFlowVec).mem_nhds
        (by rw [TauCeti.mem_flowDomain, show ι (toParamVec (P₀, x₀_base)) = x₀M by
              dsimp [ι]; exact dite_eq_left hP₀_mem, hdom_univ]; trivial))]
      with q (hq : toParamVec q ∈ paramFlowOpen) hdom
    exact ⟨hq, by simpa [ι, hq] using hdom⟩
  have hflow_cd := (contDiffAt_rightFlowSol_of_hasDerivAt (P := P₀) (x₀ := x₀_base)
    hP₀_mem (a := -1) (b := T₀ + 1) (ξ₀ := T₀)
    (by rw [min_eq_left hT₀_lt]; norm_num) (by rw [max_eq_right hT₀_lt]; linarith)
    (u := homDWProfile μ₀ 1) rfl fun t _ ↦
      (isCoherent2Sol_iff _ _ _ _ _ _ _ _).mp hu₀_sol_P₀ t).2
  have hT0_cd : ContinuousAt (fun q : ParamState ↦ rightFlowSol q.1 q.2 T₀) (P₀, x₀_base) :=
    ContDiffAt.continuousAt (hflow_cd.comp (P₀, x₀_base)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (contDiffAt_const (c := T₀)))))
  have heq0 : rightFlowSol P₀ x₀_base T₀ = homDWProfile μ₀ 1 T₀ :=
    rightFlowSol_eq_of_isCoherent2Sol hP₀_mem hu₀_sol_P₀ rfl T₀
  have hth_ev : ∀ᶠ q : ParamState in 𝓝 (P₀, x₀_base),
      Real.pi - (rightFlowSol q.1 q.2 T₀).1 < ϑ₁ :=
    (continuousAt_const.sub (continuous_fst.continuousAt.comp hT0_cd)).eventually (Iio_mem_nhds
      (by change Real.pi - (rightFlowSol P₀ x₀_base T₀).1 < ϑ₁; rw [heq0]; linarith))
  have hrho_ev : ∀ᶠ q : ParamState in 𝓝 (P₀, x₀_base),
      mobiusRho q.1 ((rightFlowSol q.1 q.2 T₀).2.1 +
        Complex.I * (rightFlowSol q.1 q.2 T₀).2.2) ≤ ρ₀ / 4 := by
    have hne₀ : zPiPP P₀ ≠ zPiMP P₀ := fun h ↦ by
      have : 0 < ‖zPiPP P₀ - zPiMP P₀‖ := hd₀; rw [h, sub_self, norm_zero] at this; linarith
    have hzf : ContinuousAt (fun q : ParamState ↦
        ((rightFlowSol q.1 q.2 T₀).2.1 : ℂ) + Complex.I * ((rightFlowSol q.1 q.2 T₀).2.2 : ℂ))
        (P₀, x₀_base) :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuous_fst.continuousAt.comp (continuous_snd.continuousAt.comp hT0_cd))).add
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuous_snd.continuousAt.comp (continuous_snd.continuousAt.comp hT0_cd))))
    have hmob_c := (continuousAt_mobiusRho_prod (z₀ := ((rightFlowSol P₀ x₀_base T₀).2.1 : ℂ) +
      Complex.I * ((rightFlowSol P₀ x₀_base T₀).2.2 : ℂ)) hP₀_ne1 hslit₀ hne₀).comp
        (x := (P₀, x₀_base)) (continuousAt_fst.prodMk hzf)
    refine (hmob_c.eventually (Iio_mem_nhds (a := ρ₀ / 4) ?_)).mono fun _ h ↦ h.le
    change mobiusRho P₀ ((rightFlowSol P₀ x₀_base T₀).2.1 +
      Complex.I * (rightFlowSol P₀ x₀_base T₀).2.2) < ρ₀ / 4
    rw [heq0, homDWProfile_apply, mobiusRho_apply]; dsimp only
    rw [show zPiMinus P₀.2.1 P₀.2.2.1 P₀.1 P₀.2.2.2.1 P₀.2.2.2.2.1 P₀.2.2.2.2.2.1
      P₀.2.2.2.2.2.2 = (κ₀ : ℂ) by rw [hP0_eq]; exact hzm₀]
    simp only [κ₀, one_mul, Complex.ofReal_zero, mul_zero, add_zero, sub_self, map_zero, zero_div]
    exact div_pos hρ₀_mem.1 (by norm_num)
  have hth0_ev : ∀ᶠ q : ParamState in 𝓝 (P₀, x₀_base), q.2.1 ∈ Set.Ioo 0 Real.pi :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      dsimp [x₀_base]; rw [homDWProfile_apply]; simp; constructor <;> linarith [Real.pi_pos]))
  have hP_nhds := (hev_dom (-1)).and ((hev_dom (T₀ + 1)).and
    (hth_ev.and (hrho_ev.and hth0_ev)))
  have hP_all : ∀ᶠ P : Param7 in 𝓝 P₀,
      (|P.1| ≤ 1 / 2 ∧ 0 < P.2.1 ∧ |P.2.2.2.2.1| ≤ M_μ ∧ |P.2.2.1| ≤ M_β ∧
      3 / 4 * s₀ ≤ P.2.2.2.2.2.1 ∧ d₀ / 2 ≤ ‖zPiPP P - zPiMP P‖ ∧
      ‖zPiPP P - zPiMP P‖ ≤ d_hi ∧ ‖zPiMP P - (κ₀ : ℂ)‖ ≤ r_z / 2) ∧
      (P.2.2.2.2.2.2 ≤ betaMinus P.2.2.1 P.1 / P.2.1 + P.2.2.2.2.2.1 ^ 2 / 2 →
        (gamPiP P).im ≤ 0) := by
    have hd_cont : ContinuousAt (fun P : Param7 ↦ ‖zPiPP P - zPiMP P‖) P₀ :=
      (hcd_zp.sub hcd_zm).norm
    have hzm_lt0 : ‖zPiMP P₀ - (κ₀ : ℂ)‖ < r_z / 2 := by
      rw [show zPiMP P₀ = (κ₀ : ℂ) by rw [hP0_eq]; exact hzm₀, sub_self, norm_zero]; positivity
    have hP_ev5 : ∀ᶠ P : Param7 in 𝓝 P₀, |P.1| ≤ 1 / 2 ∧ 0 < P.2.1 ∧ |P.2.2.2.2.1| ≤ M_μ ∧
        |P.2.2.1| ≤ M_β ∧ 3 / 4 * s₀ ≤ P.2.2.2.2.2.1 :=
      ((by fun_prop : ContinuousAt (fun P : Param7 ↦ (|P.1|, P.2.1, |P.2.2.2.2.1|, |P.2.2.1|,
        P.2.2.2.2.2.1)) P₀).eventually ((isOpen_Iio.prod (isOpen_Ioi.prod (isOpen_Iio.prod
        (isOpen_Iio.prod isOpen_Ioi)))).mem_nhds (by
          simp only [P₀, baseParam7_apply, Set.mem_prod, Set.mem_Iio, Set.mem_Ioi, M_μ, M_β]
          exact ⟨by norm_num, hα₀, by linarith, by linarith, by linarith⟩))).mono
        fun P ⟨a, b, c, d, e⟩ ↦ ⟨a.le, b, c.le, d.le, e.le⟩
    filter_upwards [hP_ev5,
      (hd_cont.eventually (Ioi_mem_nhds (half_lt_self hd₀ : d₀ / 2 < d₀))).mono fun _ h ↦ h.le,
      (hd_cont.eventually (Iio_mem_nhds (lt_two_mul_self hd₀ : d₀ < d_hi))).mono fun _ h ↦ h.le,
      (((hcd_zm.sub continuousAt_const).norm).eventually (Iio_mem_nhds hzm_lt0)).mono
        fun _ h ↦ h.le,
      hev_P_gamma] with P ⟨a1, a2, a3, a4, a5⟩ a6 a7 a8 a9
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9⟩
  rw [Metric.eventually_nhds_iff_ball] at hP_all
  obtain ⟨εP, hεP, hP_ball⟩ := hP_all
  obtain ⟨⟨ε₁, ε₂⟩, ⟨hε₁, hε₂⟩, hPx_ball⟩ :=
    (Metric.nhds_basis_ball.prod_nhds Metric.nhds_basis_ball).mem_iff.mp hP_nhds
  refine ⟨min εP ε₁, lt_min hεP hε₁, ε₂, hε₂, T₀, hT₀_lt, ρ₀, hρ₀_mem, cθ, hcθ,
    ϑ₀ * Real.exp (cθ * T₀), by positivity, c_q, hc_q, fun P hP_mem hΩP x₀ hx₀_mem ↦ ?_⟩
  obtain ⟨⟨hccp_abs, _, hμP, hβP, hsP, hd_loP, hd_hiP, hzmP⟩, hγ_imP⟩ :=
    hP_ball P (Metric.mem_ball.mpr ((Metric.mem_ball.mp hP_mem).trans_le (min_le_left _ _)))
  obtain ⟨⟨hccpP, hm1_P⟩, ⟨_, hT1_P⟩, hthT0_P, hρT0_P, hx₀_Ioo⟩ := hPx_ball (⟨Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hP_mem).trans_le (min_le_right _ _)), hx₀_mem⟩ :
    (P, x₀) ∈ Metric.ball P₀ ε₁ ×ˢ Metric.ball x₀_base ε₂)
  exact trap_rightFlow_forward hκ₀ hs₀ hd₀ hcθ hC_err_nn hϑ₀_lt hϑ₁ hϑ₁_lt hϑ₁_err hρ₀_mem
    hT₀_lt rfl (by dsimp [cθ]; ring) rfl rfl hr_z (min_le_left _ _) (min_le_right _ _)
    (by positivity) rfl hρ₀_k hccp_abs hμP hβP hsP hd_loP hd_hiP hzmP (hγ_imP hΩP) hccpP
    hm1_P hT1_P hthT0_P hρT0_P hx₀_Ioo

end Papers.arxiv_1907_07470
end
