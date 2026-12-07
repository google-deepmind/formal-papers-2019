module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Okyere, J. D. Ankamah, A. K. Hunkpe, D.
   Mensah, "Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls",
   arXiv:1908.07974v2, https://arxiv.org/abs/1908.07974v2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.BoxControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import Papers.arxiv_1908_07974.SmoothCutoff

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Bolza-to-Mayer Pontryagin Reduction and Quadratic Box Minimization

This module connects the fixed-horizon nonlinear Mayer Pontryagin Maximum Principle
(`Dynamics.pontryagin_maximum_principle_fixedHorizon`) and box-constrained quadratic control
minimization (`Dynamics.eq_quadControlMinimizer_of_isMinOn`) to finite-horizon Bolza optimal
control problems with locally $C^1$ vector fields on compact invariant boxes in
`EuclideanSpace ℝ (Fin d)`:

- Global regularity (`Dynamics.IsRegularControlField`) of box-truncated $C^1$ controlled vector
  fields and augmented Bolza dynamics on compact control spaces
  (`isRegularControlField_bolzaCutoff`).
- Normal Pontryagin necessary conditions (`pontryagin_bolza_boxInvariant`) via state augmentation
  `(x, x₀) ∈ WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`, proving automatic normality (`λ > 0`) for
  free-terminal-state Bolza problems and deriving the backward Carathéodory adjoint equation with
  zero terminal transversality and a.e. Hamiltonian minimization.
- Exact 1D and 2D `[0, 1]`-clamped quadratic Hamiltonian minimization formulas
  (`eq_projIcc_of_isMinOn_quadHamiltonian`, `eq_projIcc_prod_of_isMinOn_quadHamiltonian`).

## Main declarations

- `Papers.arxiv_1908_07974.BolzaAugState`, `Papers.arxiv_1908_07974.cutoffStateField`,
  `Papers.arxiv_1908_07974.cutoffBolzaAugField`: box-truncated Bolza state augmentation.
- `Papers.arxiv_1908_07974.isRegularControlField_bolzaCutoff`: global regularity of
  box-truncated $C^1$ Bolza vector fields on compact control spaces.
- `Papers.arxiv_1908_07974.pontryagin_bolza_boxInvariant`: normal Pontryagin Maximum Principle
  for Bolza optimal control on invariant `[0, 1]^d` boxes.
- `Papers.arxiv_1908_07974.eq_projIcc_of_isMinOn_quadHamiltonian`,
  `Papers.arxiv_1908_07974.eq_projIcc_prod_of_isMinOn_quadHamiltonian`: `[0, 1]`-projected
  quadratic Hamiltonian minimizers.

## Source correspondence

Variational Pontryagin framework supporting Theorems 1–5 of E. Okyere, J. D. Ankamah, A. K. Hunkpe,
and D. Mensah, *Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls*
(`arXiv:1908.07974v2`).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Global regularity of box-truncated Bolza systems -/

/-- Augmented Mayer state space `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
abbrev BolzaAugState (d : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

private noncomputable def bolzaFstL (d : ℕ) : BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ :
      BolzaAugState d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) :
        BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)

private noncomputable def bolzaSndL (d : ℕ) : BolzaAugState d →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ :
      BolzaAugState d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) :
        BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)

/-- Box-truncated controlled vector field `(x, u) ↦ f (boxCutoff R x, u)`. -/
@[expose] noncomputable def cutoffStateField {d : ℕ} {U : Type*}
    (f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × U) : EuclideanSpace ℝ (Fin d) :=
  f (boxCutoff R q.1, q.2)

/-- Box-truncated Bolza augmented Mayer vector field on `BolzaAugState d`. -/
@[expose] noncomputable def cutoffBolzaAugField {d : ℕ} {U : Type*}
    (f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) × U → ℝ) (R : ℝ)
    (q : BolzaAugState d × U) : BolzaAugState d :=
  WithLp.toLp 2 (f (boxCutoff R (WithLp.ofLp q.1).1, q.2),
    L (boxCutoff R (WithLp.ofLp q.1).1, q.2))

private lemma norm_boxCutoff_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖boxCutoff R x‖ ≤ Real.sqrt d * (R + 1 / 3) := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin d, ‖boxCutoff R x k‖ ^ 2 ≤ (d : ℝ) * (R + 1 / 3) ^ 2 := by
    calc ∑ k : Fin d, ‖boxCutoff R x k‖ ^ 2
      _ ≤ ∑ _k : Fin d, (R + 1 / 3) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hb := boxCutoff_mem_box hR x k
          rw [Real.norm_eq_abs]
          have habs : |boxCutoff R x k| ≤ R + 1 / 3 := abs_le.mpr ⟨by linarith [hb.1], hb.2⟩
          nlinarith [abs_nonneg (boxCutoff R x k)]
      _ = (d : ℝ) * (R + 1 / 3) ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin d, ‖boxCutoff R x k‖ ^ 2)
    _ ≤ Real.sqrt ((d : ℝ) * (R + 1 / 3) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * (R + 1 / 3) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by linarith)]

private lemma fderiv_cutoffStateField {d : ℕ} {U : Type*}
    {f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d)}
    (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) (u : U) :
    fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x =
      (fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)).comp (fderiv ℝ (boxCutoff R) x) :=
  HasFDerivAt.fderiv
    ((((hf_c1 u).differentiable one_ne_zero (boxCutoff R x)).hasFDerivAt).comp x
      (((contDiff_boxCutoff hR).differentiable one_ne_zero x).hasFDerivAt))

private lemma fderiv_cutoffLField {d : ℕ} {U : Type*}
    {L : EuclideanSpace ℝ (Fin d) × U → ℝ}
    (hL_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ L (x, u)))
    {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin d)) (u : U) :
    fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x =
      (fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)).comp (fderiv ℝ (boxCutoff R) x) :=
  HasFDerivAt.fderiv
    ((((hL_c1 u).differentiable one_ne_zero (boxCutoff R x)).hasFDerivAt).comp x
      (((contDiff_boxCutoff hR).differentiable one_ne_zero x).hasFDerivAt))

private lemma fderiv_cutoffBolzaAugField {d : ℕ} {U : Type*}
    {f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) × U → ℝ}
    (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hL_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ L (x, u)))
    {R : ℝ} (hR : 0 ≤ R) (z : BolzaAugState d) (u : U) :
    fderiv ℝ (fun w ↦ cutoffBolzaAugField f L R (w, u)) z =
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm :
          (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d)).comp
        (((fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) ((WithLp.ofLp z).1)).comp
            ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :
                BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ))).prod
          ((fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) ((WithLp.ofLp z).1)).comp
            ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
              ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :
                BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)))) := by
  let eProd : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] BolzaAugState d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
  let fstL := bolzaFstL d
  have h1 : HasFDerivAt (fun w : BolzaAugState d ↦ cutoffStateField f R ((WithLp.ofLp w).1, u))
      ((fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) ((WithLp.ofLp z).1)).comp fstL) z :=
    HasFDerivAt.comp (g := fun y ↦ cutoffStateField f R (y, u))
      (f := fun w : BolzaAugState d ↦ (WithLp.ofLp w).1) z
      (((hf_c1 u).comp (contDiff_boxCutoff hR)).differentiable one_ne_zero
        (WithLp.ofLp z).1).hasFDerivAt
      fstL.hasFDerivAt
  have h2 : HasFDerivAt (fun w : BolzaAugState d ↦ L (boxCutoff R (WithLp.ofLp w).1, u))
      ((fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) ((WithLp.ofLp z).1)).comp fstL) z :=
    HasFDerivAt.comp (g := fun y ↦ L (boxCutoff R y, u))
      (f := fun w : BolzaAugState d ↦ (WithLp.ofLp w).1) z
      (((hL_c1 u).comp (contDiff_boxCutoff hR)).differentiable one_ne_zero
        (WithLp.ofLp z).1).hasFDerivAt
      fstL.hasFDerivAt
  exact (eProd.hasFDerivAt.comp z (h1.prodMk h2)).fderiv

private lemma continuous_compCLM {X A B C : Type*} [TopologicalSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {g : X → B →L[ℝ] C} {f : X → A →L[ℝ] B} (hg : Continuous g) (hf : Continuous f) :
    Continuous (fun x ↦ (g x).comp (f x)) :=
  (ContinuousLinearMap.compL ℝ A B C).continuous₂.comp (hg.prodMk hf)

/-- A locally $C^1$ controlled vector field `f` and running cost `L` on a compact control space `U`
become globally regular (`Dynamics.IsRegularControlField`) after smooth box truncation
`boxCutoff R`. -/
theorem isRegularControlField_bolzaCutoff {d : ℕ} {U : Type*}
    [TopologicalSpace U] [CompactSpace U] [Nonempty U]
    {f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) × U → ℝ}
    (hf_cont : Continuous f) (hL_cont : Continuous L)
    (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hL_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ L (x, u)))
    (hf_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    (hL_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun x ↦ L (x, q.2)) q.1))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M L_lip : ℝ,
      Dynamics.IsRegularControlField (cutoffStateField f R) M L_lip ∧
      Dynamics.IsRegularControlField (cutoffBolzaAugField f L R) M L_lip := by
  let B_rad : ℝ := Real.sqrt d * (R + 1 / 3)
  let K : Set (EuclideanSpace ℝ (Fin d) × U) := Metric.closedBall 0 B_rad ×ˢ Set.univ
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) B_rad).prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(0, Classical.arbitrary U), by
    simp only [K, B_rad, mem_prod, Metric.mem_closedBall, dist_self, mem_univ, and_true]
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)⟩
  have hmemK : ∀ (x : EuclideanSpace ℝ (Fin d)) (u : U), (boxCutoff R x, u) ∈ K := fun x u ↦ by
    simp only [K, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_univ, and_true]
    exact norm_boxCutoff_le hR x
  let g_val : EuclideanSpace ℝ (Fin d) × U → ℝ := fun q ↦ ‖f q‖ + |L q|
  let g_lip : EuclideanSpace ℝ (Fin d) × U → ℝ := fun q ↦
    ‖fderiv ℝ (fun x ↦ f (x, q.2)) q.1‖ + ‖fderiv ℝ (fun x ↦ L (x, q.2)) q.1‖
  obtain ⟨q₁, _, hq₁⟩ := hK.exists_isMaxOn hK_ne (hf_cont.norm.add hL_cont.abs).continuousOn
  obtain ⟨q₂, _, hq₂⟩ :=
    hK.exists_isMaxOn hK_ne (hf_jac_cont.norm.add hL_jac_cont.norm).continuousOn
  let M : ℝ := g_val q₁
  let L_lip : ℝ := g_lip q₂
  have hM0 : 0 ≤ M := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hL0 : 0 ≤ L_lip := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcut_cont : Continuous (boxCutoff R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (contDiff_boxCutoff hR).continuous
  have hf_cut_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ cutoffStateField f R (x, u)) := fun u ↦
    (hf_c1 u).comp (contDiff_boxCutoff hR)
  have hL_cut_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ L (boxCutoff R x, u)) := fun u ↦
    (hL_c1 u).comp (contDiff_boxCutoff hR)
  have hcut_jac_cont : Continuous (fderiv ℝ (boxCutoff R : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))) := (contDiff_boxCutoff hR).continuous_fderiv one_ne_zero
  let eProd : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] BolzaAugState d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
  let fstL := bolzaFstL d
  have haug_c1 : ∀ u, ContDiff ℝ 1 (fun z : BolzaAugState d ↦ cutoffBolzaAugField f L R (z, u)) :=
    fun u ↦ eProd.contDiff.comp
      (((hf_cut_c1 u).comp fstL.contDiff).prodMk ((hL_cut_c1 u).comp fstL.contDiff))
  have haug_fderiv : ∀ (z : BolzaAugState d) (u : U),
      fderiv ℝ (fun w ↦ cutoffBolzaAugField f L R (w, u)) z =
        (eProd : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d).comp
          (((fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) ((WithLp.ofLp z).1)).comp fstL).prod
            ((fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) ((WithLp.ofLp z).1)).comp fstL)) := by
    intro z u
    have h1 : HasFDerivAt (fun w : BolzaAugState d ↦ cutoffStateField f R ((WithLp.ofLp w).1, u))
        ((fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) ((WithLp.ofLp z).1)).comp fstL) z :=
      HasFDerivAt.comp (g := fun y ↦ cutoffStateField f R (y, u))
        (f := fun w : BolzaAugState d ↦ (WithLp.ofLp w).1) z
        (((hf_cut_c1 u).differentiable one_ne_zero (WithLp.ofLp z).1).hasFDerivAt)
        fstL.hasFDerivAt
    have h2 : HasFDerivAt (fun w : BolzaAugState d ↦ L (boxCutoff R (WithLp.ofLp w).1, u))
        ((fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) ((WithLp.ofLp z).1)).comp fstL) z :=
      HasFDerivAt.comp (g := fun y ↦ L (boxCutoff R y, u))
        (f := fun w : BolzaAugState d ↦ (WithLp.ofLp w).1) z
        (((hL_cut_c1 u).differentiable one_ne_zero (WithLp.ofLp z).1).hasFDerivAt)
        fstL.hasFDerivAt
    exact (eProd.hasFDerivAt.comp z (h1.prodMk h2)).fderiv
  have hf_cut_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun y ↦ cutoffStateField f R (y, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × U ↦
        fderiv ℝ (fun y ↦ cutoffStateField f R (y, q.2)) q.1) =
        fun q ↦ (fderiv ℝ (fun y ↦ f (y, q.2)) (boxCutoff R q.1)).comp
          (fderiv ℝ (boxCutoff R) q.1) := by
      ext q : 1; exact fderiv_cutoffStateField hf_c1 hR q.1 q.2
    rw [heq]
    exact continuous_compCLM
      (hf_jac_cont.comp ((hcut_cont.comp continuous_fst).prodMk continuous_snd))
      (hcut_jac_cont.comp continuous_fst)
  have hL_cut_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun y ↦ L (boxCutoff R y, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × U ↦
        fderiv ℝ (fun y ↦ L (boxCutoff R y, q.2)) q.1) =
        fun q ↦ (fderiv ℝ (fun y ↦ L (y, q.2)) (boxCutoff R q.1)).comp
          (fderiv ℝ (boxCutoff R) q.1) := by
      ext q : 1; exact fderiv_cutoffLField hL_c1 hR q.1 q.2
    rw [heq]
    exact continuous_compCLM
      (hL_jac_cont.comp ((hcut_cont.comp continuous_fst).prodMk continuous_snd))
      (hcut_jac_cont.comp continuous_fst)
  refine ⟨M, L_lip, ?_, ?_⟩
  · refine ⟨hM0, hL0,
      hf_cont.comp ((hcut_cont.comp continuous_fst).prodMk continuous_snd),
      hf_cut_c1, hf_cut_jac_cont, ?_, ?_⟩
    · intro x u
      have hb := hq₁ (hmemK x u)
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hb
      dsimp only [cutoffStateField]
      linarith [abs_nonneg (L (boxCutoff R x, u))]
    · intro x u
      rw [fderiv_cutoffStateField hf_c1 hR]
      have hb := hq₂ (hmemK x u)
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hb
      calc ‖(fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)).comp (fderiv ℝ (boxCutoff R) x)‖
        _ ≤ ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ * ‖fderiv ℝ (boxCutoff R) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ * 1 :=
            mul_le_mul_of_nonneg_left (opNorm_fderiv_boxCutoff_le hR x) (norm_nonneg _)
        _ ≤ L_lip := by linarith [norm_nonneg (fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x))]
  · refine ⟨hM0, hL0, ?_, haug_c1, ?_, ?_, ?_⟩
    · exact eProd.continuous.comp
        ((hf_cont.comp ((hcut_cont.comp fstL.continuous).comp continuous_fst |>.prodMk
          continuous_snd)).prodMk
          (hL_cont.comp ((hcut_cont.comp fstL.continuous).comp continuous_fst |>.prodMk
            continuous_snd)))
    · have heq : (fun q : BolzaAugState d × U ↦
          fderiv ℝ (fun w ↦ cutoffBolzaAugField f L R (w, q.2)) q.1) =
          fun q ↦ (eProd : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d).comp
            (((fderiv ℝ (fun y ↦ cutoffStateField f R (y, q.2)) ((WithLp.ofLp q.1).1)).comp
              fstL).prod
              ((fderiv ℝ (fun y ↦ L (boxCutoff R y, q.2)) ((WithLp.ofLp q.1).1)).comp fstL)) := by
        ext q : 1; exact haug_fderiv q.1 q.2
      rw [heq]
      have hfst_eq : (fun x : BolzaAugState d × U ↦ (((bolzaFstL d) ∘ Prod.fst) x, x.2)) =
          fun q : BolzaAugState d × U ↦ ((WithLp.ofLp q.1).1, q.2) := by
        ext q : 1; rfl
      have hf_j := continuous_compCLM
        (hf_cut_jac_cont.comp ((fstL.continuous.comp continuous_fst).prodMk continuous_snd))
        (continuous_const : Continuous fun _ : BolzaAugState d × U ↦ fstL)
      have hL_j := continuous_compCLM
        (hL_cut_jac_cont.comp ((fstL.continuous.comp continuous_fst).prodMk continuous_snd))
        (continuous_const : Continuous fun _ : BolzaAugState d × U ↦ fstL)
      dsimp only [fstL] at hf_j hL_j
      rw [hfst_eq] at hf_j hL_j
      have hprod_eq : (fun q : BolzaAugState d × U ↦
            ((fderiv ℝ (fun y ↦ cutoffStateField f R (y, q.2)) (WithLp.ofLp q.1).1).comp
              (bolzaFstL d)).prod
              ((fderiv ℝ (fun y ↦ L (boxCutoff R y, q.2)) (WithLp.ofLp q.1).1).comp
                (bolzaFstL d))) =
          fun q ↦
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
              ((fderiv ℝ (fun y ↦ cutoffStateField f R (y, q.2)) (WithLp.ofLp q.1).1).comp
                (bolzaFstL d)) +
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
              ((fderiv ℝ (fun y ↦ L (boxCutoff R y, q.2)) (WithLp.ofLp q.1).1).comp
                (bolzaFstL d)) := by
        ext q w : 2; simp
      dsimp only [fstL]
      simp_rw [congr_fun hprod_eq]
      exact continuous_compCLM continuous_const
        ((continuous_compCLM continuous_const hf_j).add
          (continuous_compCLM continuous_const hL_j))
    · intro z u
      have hb := hq₁ (hmemK (WithLp.ofLp z).1 u)
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hb
      dsimp only [cutoffBolzaAugField]
      rw [WithLp.prod_norm_eq_of_L2]
      have hsq : ‖f (boxCutoff R (WithLp.ofLp z).1, u)‖ ^ 2 +
          ‖L (boxCutoff R (WithLp.ofLp z).1, u)‖ ^ 2 ≤
          (‖f (boxCutoff R (WithLp.ofLp z).1, u)‖ +
            |L (boxCutoff R (WithLp.ofLp z).1, u)|) ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [norm_nonneg (f (boxCutoff R (WithLp.ofLp z).1, u)),
          abs_nonneg (L (boxCutoff R (WithLp.ofLp z).1, u))]
      calc Real.sqrt (‖f (boxCutoff R (WithLp.ofLp z).1, u)‖ ^ 2 +
            ‖L (boxCutoff R (WithLp.ofLp z).1, u)‖ ^ 2)
        _ ≤ Real.sqrt ((‖f (boxCutoff R (WithLp.ofLp z).1, u)‖ +
            |L (boxCutoff R (WithLp.ofLp z).1, u)|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖f (boxCutoff R (WithLp.ofLp z).1, u)‖ +
            |L (boxCutoff R (WithLp.ofLp z).1, u)| :=
            Real.sqrt_sq (add_nonneg (norm_nonneg _) (abs_nonneg _))
        _ ≤ M := hb
    · intro z u
      rw [haug_fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun w ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eProd,
        ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply, fstL]
      rw [WithLp.prod_norm_eq_of_L2]
      have hw1 : ‖(WithLp.ofLp w).1‖ ≤ ‖w‖ := by
        rw [WithLp.prod_norm_eq_of_L2]
        exact Real.le_sqrt_of_sq_le (by
          change ‖(WithLp.ofLp w).1‖ ^ 2 ≤ ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2
          linarith [sq_nonneg ‖(WithLp.ofLp w).2‖])
      set x := (WithLp.ofLp z).1
      have h1 : ‖fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1‖ ≤
          ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ * ‖w‖ := by
        rw [fderiv_cutoffStateField hf_c1 hR]
        calc ‖(fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x))
              (fderiv ℝ (boxCutoff R) x (WithLp.ofLp w).1)‖
          _ ≤ ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ *
                ‖fderiv ℝ (boxCutoff R) x (WithLp.ofLp w).1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ * (1 * ‖(WithLp.ofLp w).1‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (opNorm_fderiv_boxCutoff_le hR x) (norm_nonneg _)))
                (norm_nonneg _)
          _ ≤ ‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ * ‖w‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
      have h2 : ‖fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1‖ ≤
          ‖fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)‖ * ‖w‖ := by
        rw [fderiv_cutoffLField hL_c1 hR]
        calc ‖(fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x))
              (fderiv ℝ (boxCutoff R) x (WithLp.ofLp w).1)‖
          _ ≤ ‖fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)‖ *
                ‖fderiv ℝ (boxCutoff R) x (WithLp.ofLp w).1‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)‖ * (1 * ‖(WithLp.ofLp w).1‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (opNorm_fderiv_boxCutoff_le hR x) (norm_nonneg _)))
                (norm_nonneg _)
          _ ≤ ‖fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)‖ * ‖w‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
      have hb := hq₂ (hmemK x u)
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hb
      have hsq : ‖fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1‖ ^ 2 +
          ‖fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1‖ ^ 2 ≤
            (L_lip * ‖w‖) ^ 2 := by
        have hsum_le : ‖fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1‖ +
            ‖fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1‖ ≤ L_lip * ‖w‖ := by
          calc ‖fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1‖ +
              ‖fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1‖
            _ ≤ (‖fderiv ℝ (fun y ↦ f (y, u)) (boxCutoff R x)‖ +
                ‖fderiv ℝ (fun y ↦ L (y, u)) (boxCutoff R x)‖) * ‖w‖ := by linarith
            _ ≤ L_lip * ‖w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg w)
        nlinarith [norm_nonneg (fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1),
          norm_nonneg (fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1)]
      calc Real.sqrt (‖fderiv ℝ (fun y ↦ cutoffStateField f R (y, u)) x (WithLp.ofLp w).1‖ ^ 2 +
            ‖fderiv ℝ (fun y ↦ L (boxCutoff R y, u)) x (WithLp.ofLp w).1‖ ^ 2)
        _ ≤ Real.sqrt ((L_lip * ‖w‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = L_lip * ‖w‖ := Real.sqrt_sq (mul_nonneg hL0 (norm_nonneg w))

/-! ### Bolza-to-Mayer Pontryagin Maximum Principle on invariant `[0, 1]^d` boxes -/

private lemma ae_hasDerivAt_of_eq_sub_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {φ rhs : ℝ → E}
    (hrhs_int : IntegrableOn rhs (Icc a b))
    (hφ_eq : ∀ r ∈ Icc a b, φ r = φ a - ∫ s in a..r, rhs s) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt φ (-rhs t) t := by
  have hrhs_i : IntervalIntegrable rhs volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hrhs_int
  have hae_ioo : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ Ioo a b := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae (IntervalIntegrable.ae_hasDerivAt_integral hrhs_i),
    hae_ioo] with t ht_prim ht_ioo
  have ht_u : t ∈ uIcc a b := uIcc_of_le hab ▸ ⟨ht_ioo.1.le, ht_ioo.2.le⟩
  have hderiv : HasDerivAt (fun r ↦ φ a - ∫ s in a..r, rhs s) (-rhs t) t :=
    ((hasDerivAt_const t (φ a)).sub (ht_prim ht_u a left_mem_uIcc)).congr_deriv
      (zero_sub (rhs t))
  exact hderiv.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2) hφ_eq)

/-- **Normal Pontryagin Maximum Principle for finite-horizon Bolza problems on invariant `[0, 1]^d`
boxes.** Given a locally $C^1$ controlled vector field `f` and running cost `L` over a compact
pseudometrizable control space `U`, if every admissible control `u : Dynamics.EkelandControl 0 tf U`
produces a `[0, 1]^d`-valued trajectory `x_u` from `x₀`, and `u_bar` minimizes the Bolza integral
`∫ t in 0..tf, L (x_u t, u.rep t)` over `Dynamics.EkelandControl 0 tf U`, then there exists an
absolutely continuous costate `φ : ℝ → EuclideanSpace ℝ (Fin d)` on `[0, tf]` satisfying:
- terminal transversality `φ tf = 0`,
- the backward Carathéodory adjoint integral equation,
- a.e. backward adjoint differentiability `HasDerivAt φ (...) t`, and
- a.e. pointwise Hamiltonian minimization
  `L (x_bar t, u_bar.rep t) + ⟪φ t, f (x_bar t, u_bar.rep t)⟫ ≤`
  `L (x_bar t, v) + ⟪φ t, f (x_bar t, v)⟫`. -/
theorem pontryagin_bolza_boxInvariant {d : ℕ} {U : Type*}
    [TopologicalSpace U] [PseudoMetrizableSpace U] [CompactSpace U]
    {f : EuclideanSpace ℝ (Fin d) × U → EuclideanSpace ℝ (Fin d)}
    {L : EuclideanSpace ℝ (Fin d) × U → ℝ}
    (hf_cont : Continuous f) (hL_cont : Continuous L)
    (hf_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hL_c1 : ∀ u, ContDiff ℝ 1 (fun x ↦ L (x, u)))
    (hf_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun x ↦ f (x, q.2)) q.1))
    (hL_jac_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × U ↦
      fderiv ℝ (fun x ↦ L (x, q.2)) q.1))
    {tf : ℝ} (htf : 0 < tf)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (x_of : Dynamics.EkelandControl 0 tf U → ℝ → EuclideanSpace ℝ (Fin d))
    (hx_cont : ∀ u, ContinuousOn (x_of u) (Icc 0 tf))
    (hx_sol : ∀ u, ∀ t ∈ Icc 0 tf, x_of u t = x₀ + ∫ s in (0 : ℝ)..t, f (x_of u s, u.rep s))
    (hx_box : ∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin d, x_of u t k ∈ Icc (0 : ℝ) 1)
    (u_bar : Dynamics.EkelandControl 0 tf U)
    (h_opt : ∀ u : Dynamics.EkelandControl 0 tf U,
      (∫ t in (0 : ℝ)..tf, L (x_of u_bar t, u_bar.rep t)) ≤
        ∫ t in (0 : ℝ)..tf, L (x_of u t, u.rep t)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin d),
      AbsolutelyContinuousOnInterval φ 0 tf ∧
      φ tf = 0 ∧
      (∀ t ∈ Icc 0 tf,
        φ t = ∫ s in t..tf,
          ((fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)).adjoint (φ s) +
            gradient (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt φ
          (-((fderiv ℝ (fun y ↦ f (y, u_bar.rep t)) (x_of u_bar t)).adjoint (φ t) +
            gradient (fun y ↦ L (y, u_bar.rep t)) (x_of u_bar t))) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf), ∀ v : U,
        L (x_of u_bar t, u_bar.rep t) + inner ℝ (φ t) (f (x_of u_bar t, u_bar.rep t)) ≤
          L (x_of u_bar t, v) + inner ℝ (φ t) (f (x_of u_bar t, v)) := by
  have : Nonempty U := ⟨u_bar.rep 0⟩
  have hR : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨M, L_lip, hf_reg, haug_reg⟩ :=
    isRegularControlField_bolzaCutoff hf_cont hL_cont hf_c1 hL_c1 hf_jac_cont hL_jac_cont hR
  have hbox_id : ∀ u : Dynamics.EkelandControl 0 tf U, ∀ t ∈ Icc 0 tf,
      boxCutoff 2 (x_of u t) = x_of u t := fun u t ht ↦
    boxCutoff_eq_of_mem_box fun k ↦
      ⟨by linarith [(hx_box u t ht k).1], by linarith [(hx_box u t ht k).2]⟩
  let z₀ : BolzaAugState d := WithLp.toLp 2 (x₀, 0)
  have haug_proj : ∀ u : Dynamics.EkelandControl 0 tf U, ∀ t ∈ Icc 0 tf,
      Dynamics.controlTraj haug_reg htf.le z₀ u t =
        WithLp.toLp 2 (x_of u t, ∫ s in (0 : ℝ)..t, L (x_of u s, u.rep s)) := by
    intro u t ht
    let y : ℝ → BolzaAugState d := fun r ↦
      WithLp.toLp 2 (x_of u r, ∫ s in (0 : ℝ)..r, L (x_of u s, u.rep s))
    have hL_int_on : IntegrableOn (fun s ↦ L (x_of u s, u.rep s)) (Icc 0 tf) := by
      have hbd : ∀ s ∈ Icc 0 tf, ‖L (x_of u s, u.rep s)‖ ≤ M := fun s hs ↦ by
        have hn := haug_reg.norm_le (WithLp.toLp 2 (x_of u s, 0)) (u.rep s)
        dsimp only [cutoffBolzaAugField] at hn
        rw [hbox_id u s hs, WithLp.prod_norm_eq_of_L2] at hn
        simp only [WithLp.fst, WithLp.snd] at hn
        exact (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖f (x_of u s, u.rep s)‖])).trans hn
      refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' ?_
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbd))
      exact hL_cont.comp_aestronglyMeasurable
        (((hx_cont u).aestronglyMeasurable measurableSet_Icc).prodMk u.aestronglyMeasurable_rep)
    have hL_int : IntervalIntegrable (fun s ↦ L (x_of u s, u.rep s)) volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hL_int_on
    have hy_cont : ContinuousOn y (Icc 0 tf) := by
      have hprim : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, L (x_of u s, u.rep s)) (Icc 0 tf) := by
        have h := intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le htf.le])
        rwa [uIcc_of_le htf.le] at h
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.continuous
        |>.comp_continuousOn ((hx_cont u).prodMk hprim)
    have hy_sol : ∀ r ∈ Icc 0 tf,
        y r = z₀ + ∫ s in (0 : ℝ)..r, cutoffBolzaAugField f L 2 (y s, u.rep s) := by
      intro r hr
      have hf_int : IntervalIntegrable (fun s ↦ f (x_of u s, u.rep s)) volume 0 r := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr.1]
        have hbd : ∀ s ∈ Icc 0 r, ‖f (x_of u s, u.rep s)‖ ≤ M := fun s hs ↦ by
          have hn := hf_reg.norm_le (x_of u s) (u.rep s)
          dsimp only [cutoffStateField] at hn
          rwa [hbox_id u s ⟨hs.1, hs.2.trans hr.2⟩] at hn
        refine (integrableOn_const (C := M) (hs := measure_Icc_lt_top.ne)).mono' ?_
          ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbd))
        exact hf_cont.comp_aestronglyMeasurable
          ((((hx_cont u).mono (Icc_subset_Icc_right hr.2)).aestronglyMeasurable
            measurableSet_Icc).prodMk
            (u.aestronglyMeasurable_rep.mono_set (Icc_subset_Icc_right hr.2)))
      have hL_int_r : IntervalIntegrable (fun s ↦ L (x_of u s, u.rep s)) volume 0 r :=
        hL_int.mono_set (uIcc_of_le htf.le ▸ uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)
      let eSymm : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm :
          (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d)
      have hcongr : (∫ s in (0 : ℝ)..r, cutoffBolzaAugField f L 2 (y s, u.rep s)) =
          ∫ s in (0 : ℝ)..r, eSymm (f (x_of u s, u.rep s), L (x_of u s, u.rep s)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hst
        rw [uIoc_of_le hr.1] at hst
        simp only [cutoffBolzaAugField, y, hbox_id u s ⟨hst.1.le, hst.2.trans hr.2⟩, eSymm]
        rfl
      have hpair_int : IntervalIntegrable
          (fun s ↦ (f (x_of u s, u.rep s), L (x_of u s, u.rep s))) volume 0 r :=
        ⟨hf_int.1.prodMk hL_int_r.1, hf_int.2.prodMk hL_int_r.2⟩
      have hcomm := eSymm.intervalIntegral_comp_comm hpair_int
      rw [hcongr, hcomm]
      have hfst :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ).intervalIntegral_comp_comm
          hpair_int
      have hsnd :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).intervalIntegral_comp_comm
          hpair_int
      simp only [ContinuousLinearMap.coe_fst'] at hfst
      simp only [ContinuousLinearMap.coe_snd'] at hsnd
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
      refine Prod.ext ?_ ?_
      · simp only [map_add, eSymm, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, y, z₀, WithLp.prodContinuousLinearEquiv_apply,
          Prod.fst_add, ← hfst, hx_sol u r hr]
      · simp only [map_add, eSymm, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, y, z₀, WithLp.prodContinuousLinearEquiv_apply,
          Prod.snd_add, ← hsnd, zero_add]
    exact (Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral haug_reg htf.le hy_cont hy_sol ht)
      |>.symm
  let Φ_aug : BolzaAugState d → ℝ := fun z ↦ (WithLp.ofLp z).2
  have hΦ_c1 : ContDiff ℝ 1 Φ_aug :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :
        BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ) |>.contDiff
  let C_end : Set (WithLp 2 (BolzaAugState d × BolzaAugState d)) :=
    WithLp.ofLp ⁻¹' (({z₀} : Set (BolzaAugState d)) ×ˢ (Set.univ : Set (BolzaAugState d)))
  have hC_closed : IsClosed C_end :=
    (isClosed_singleton.prod isClosed_univ).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ (BolzaAugState d) (BolzaAugState d)).continuous
  have h_feas : WithLp.toLp 2 (Dynamics.controlTraj haug_reg htf.le z₀ u_bar 0,
      Dynamics.controlTraj haug_reg htf.le z₀ u_bar tf) ∈ C_end := by
    simp [C_end, Dynamics.controlTraj_initial]
  have h_opt_aug : ∀ (y₀ : BolzaAugState d) (u : Dynamics.EkelandControl 0 tf U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj haug_reg htf.le y₀ u tf) ∈ C_end →
        Φ_aug (Dynamics.controlTraj haug_reg htf.le z₀ u_bar tf) ≤
          Φ_aug (Dynamics.controlTraj haug_reg htf.le y₀ u tf) := by
    intro y₀ u hmem
    have hy₀ : y₀ = z₀ := by simpa [C_end] using hmem
    subst hy₀
    rw [haug_proj u_bar tf (right_mem_Icc.mpr htf.le), haug_proj u tf (right_mem_Icc.mpr htf.le)]
    exact h_opt u
  obtain ⟨lam, P, hlam_nn, hnontriv, hP_ac, hP_sol, htrans, hmax⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon htf haug_reg hΦ_c1 hC_closed z₀ u_bar
      h_feas h_opt_aug
  have hgrad_Φ : ∀ z : BolzaAugState d, gradient Φ_aug z = WithLp.toLp 2 (0, 1) := by
    intro z
    have hg : HasGradientAt Φ_aug (WithLp.toLp 2 (0, 1)) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hfd : HasFDerivAt Φ_aug
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ) :
              BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)) z :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).hasFDerivAt.comp z
          (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).hasFDerivAt
      refine hfd.congr_fderiv ?_
      ext w
      rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
      simp
    exact hg.gradient
  have hP_tf : P tf = WithLp.toLp 2 (0, -lam) := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    have hgrad := hgrad_Φ (Dynamics.controlTraj haug_reg htf.le z₀ u_bar tf)
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
    refine Prod.ext ?_ ?_
    · have hc := congrArg (fun q : BolzaAugState d ↦ (WithLp.ofLp q).1) h2
      simp only [hgrad, WithLp.ofLp_zero, Prod.fst_zero] at hc
      simpa using hc
    · have hc := congrArg (fun q : BolzaAugState d ↦ (WithLp.ofLp q).2) h2
      simp only [hgrad, WithLp.snd, WithLp.ofLp_zero, Prod.snd_zero] at hc
      rw [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_toLp] at hc
      simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_eq_mul, mul_one,
        WithLp.prodContinuousLinearEquiv_apply] at hc ⊢
      linarith
  have hlam_pos : 0 < lam := by
    refine lt_of_le_of_ne hlam_nn fun h0 ↦ hnontriv ?_
    have hP0 : P tf = 0 := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).injective
      rw [hP_tf, ← h0]
      exact Prod.ext (by simp) (by simp)
    rw [← h0, hP0, norm_zero, add_zero]
  let p : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (WithLp.ofLp (P t)).1
  let p₀ : ℝ → ℝ := fun t ↦ (WithLp.ofLp (P t)).2
  let eProd : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] BolzaAugState d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
  let fstL := bolzaFstL d
  let sndL : BolzaAugState d →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ).comp
      (eProd.symm : BolzaAugState d →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ)
  have hadj_comp : ∀ s ∈ Icc 0 tf, ∀ q : BolzaAugState d,
      (Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint q =
        WithLp.toLp 2
          ((fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)).adjoint (WithLp.ofLp q).1 +
            (WithLp.ofLp q).2 • gradient (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s),
          0) := by
    intro s hs q
    have hxs_box : ∀ k : Fin d, x_of u_bar s k ∈ Ioo (-2 : ℝ) 2 := fun k ↦
      ⟨by linarith [(hx_box u_bar s hs k).1], by linarith [(hx_box u_bar s hs k).2]⟩
    have hf_fd : fderiv ℝ (fun y ↦ cutoffStateField f 2 (y, u_bar.rep s)) (x_of u_bar s) =
        fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s) := by
      rw [fderiv_cutoffStateField hf_c1 hR, hbox_id u_bar s hs,
        fderiv_boxCutoff_eq_id_of_mem_Ioo_box hR hxs_box, ContinuousLinearMap.comp_id]
    have hL_fd : fderiv ℝ (fun y ↦ L (boxCutoff 2 y, u_bar.rep s)) (x_of u_bar s) =
        fderiv ℝ (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s) := by
      rw [fderiv_cutoffLField hL_c1 hR, hbox_id u_bar s hs,
        fderiv_boxCutoff_eq_id_of_mem_Ioo_box hR hxs_box, ContinuousLinearMap.comp_id]
    have haug_fd : Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s =
        (eProd : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] BolzaAugState d).comp
          (((fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)).comp fstL).prod
            ((fderiv ℝ (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s)).comp fstL)) := by
      rw [Dynamics.controlJacobian_def, fderiv_cutoffBolzaAugField hf_c1 hL_c1 hR,
        haug_proj u_bar s hs]
      dsimp only [WithLp.ofLp_toLp]
      rw [hf_fd, hL_fd]
      rfl
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, haug_fd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eProd,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply, fstL,
      WithLp.prod_inner_apply, inner_zero_left, add_zero, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    rw [ContinuousLinearMap.adjoint_inner_left, ← InnerProductSpace.toDual_symm_apply]
    dsimp only [bolzaFstL]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_apply, ContinuousLinearMap.coe_fst']
    rw [real_inner_comm ((fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)) (WithLp.ofLp w).1)]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    dsimp only [gradient]
    ring
  have hint_P_all : IntegrableOn
      (fun s ↦ (Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint (P s)) (Icc 0 tf) := by
    have hcar := ODE.isCaratheodoryLipschitzOn_neg_adjoint htf.le
      (Dynamics.aestronglyMeasurable_controlJacobian haug_reg htf.le z₀ u_bar)
      (Dynamics.integrableOn_norm_controlJacobian haug_reg htf.le z₀ u_bar)
      (integrableOn_zero (μ := volume))
    have hint_all :=
      (hcar.integrableOn_comp (hP_ac.continuousOn.mono (by rw [uIcc_of_le htf.le]))).neg
    refine hint_all.congr_fun ?_ measurableSet_Icc
    intro s _; simp
  have hp₀_const : ∀ t ∈ Icc 0 tf, p₀ t = -lam := by
    intro t ht
    have hint : IntervalIntegrable
        (fun s ↦ (Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint (P s)) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hint_P_all.mono_set (Icc_subset_Icc_left ht.1))
    have hproj := congrArg sndL (hP_sol t ht)
    rw [map_add, ← sndL.intervalIntegral_comp_comm hint, hP_tf] at hproj
    have hzero : (∫ s in t..tf,
        (WithLp.ofLp
          ((Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint (P s))).2) = 0 := by
      conv_rhs => rw [← intervalIntegral.integral_zero (a := t) (b := tf) (μ := volume) (E := ℝ)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hst
      rw [uIoc_of_le ht.2] at hst
      rw [hadj_comp s ⟨ht.1.trans hst.1.le, hst.2⟩ (P s)]
    simp only [sndL, eProd, ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
      WithLp.prodContinuousLinearEquiv_apply] at hproj
    dsimp only [p₀]
    linarith [hzero]
  have hp_sol : ∀ t ∈ Icc 0 tf,
      p t = ∫ s in t..tf,
        ((fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)).adjoint (p s) -
          lam • gradient (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s)) := by
    intro t ht
    have hint : IntervalIntegrable
        (fun s ↦ (Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint (P s)) volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hint_P_all.mono_set (Icc_subset_Icc_left ht.1))
    have hproj := congrArg fstL (hP_sol t ht)
    have hcomm := fstL.intervalIntegral_comp_comm hint
    rw [map_add, ← hcomm, hP_tf] at hproj
    simp only [fstL, bolzaFstL, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      WithLp.prodContinuousLinearEquiv_apply, zero_add] at hproj
    dsimp only [p]
    rw [hproj]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hst
    rw [uIoc_of_le ht.2] at hst
    have hs : s ∈ Icc 0 tf := ⟨ht.1.trans hst.1.le, hst.2⟩
    have hp₀s : (P s).ofLp.2 = -lam := hp₀_const s hs
    rw [hadj_comp s hs (P s), hp₀s]
    dsimp only [p]
    simp only [neg_smul, sub_eq_add_neg]
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (-lam⁻¹) • p t
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  let rhs : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    (fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (x_of u_bar s)).adjoint (φ s) +
      gradient (fun y ↦ L (y, u_bar.rep s)) (x_of u_bar s)
  have hφ_sol : ∀ t ∈ Icc 0 tf, φ t = ∫ s in t..tf, rhs s := by
    intro t ht
    dsimp only [φ, rhs]
    rw [hp_sol t ht, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with s hst
    rw [uIoc_of_le ht.2] at hst
    simp only [map_smul, smul_sub, smul_smul]
    have hinv : -lam⁻¹ * lam = -1 := by field_simp [hlam_ne]
    rw [hinv, neg_one_smul]
    abel
  have hrhs_int : IntegrableOn rhs (Icc 0 tf) := by
    have hproj_int : IntegrableOn (fun s ↦ (-lam⁻¹) • fstL
        ((Dynamics.controlJacobian haug_reg htf.le z₀ u_bar s).adjoint (P s))) (Icc 0 tf) :=
      (fstL.integrable_comp hint_P_all).smul (-lam⁻¹)
    refine hproj_int.congr_fun ?_ measurableSet_Icc
    intro s hs
    dsimp only
    have hp₀s : (P s).ofLp.2 = -lam := hp₀_const s hs
    rw [hadj_comp s hs (P s), hp₀s]
    simp only [fstL, bolzaFstL, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
      WithLp.prodContinuousLinearEquiv_apply, neg_smul, smul_add, smul_neg,
      smul_smul, φ, p, rhs]
    have hinv : -lam⁻¹ * lam = -1 := by field_simp [hlam_ne]
    rw [hinv, neg_one_smul, add_comm, neg_neg, map_neg, map_smul, add_comm]
  refine ⟨φ, ?_, ?_, hφ_sol, ?_, ?_⟩
  · intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    have hball : Metric.ball (0 : ℝ) (ε * lam) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (mul_pos hε hlam_pos)
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (hP_ac hball) fun E hE ↦ hεU ?_
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)] at hE ⊢
    have hscale : ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2) ≤
        lam⁻¹ * ∑ i ∈ Finset.range E.1, dist (P (E.2 i).1) (P (E.2 i).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [φ, p]
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (inv_pos.mpr hlam_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hlam_pos.le)
      change ‖WithLp.fst (P (E.2 i).1 - P (E.2 i).2)‖ ≤ ‖P (E.2 i).1 - P (E.2 i).2‖
      rw [WithLp.prod_norm_eq_of_L2]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖WithLp.snd (P (E.2 i).1 - P (E.2 i).2)‖])
    calc ∑ i ∈ Finset.range E.1, dist (φ (E.2 i).1) (φ (E.2 i).2)
      _ ≤ lam⁻¹ * ∑ i ∈ Finset.range E.1, dist (P (E.2 i).1) (P (E.2 i).2) := hscale
      _ < lam⁻¹ * (ε * lam) := mul_lt_mul_of_pos_left hE (inv_pos.mpr hlam_pos)
      _ = ε := by field_simp [hlam_ne]
  · simp [φ, p, hP_tf]
  · refine ae_hasDerivAt_of_eq_sub_integral htf.le hrhs_int fun r hr ↦ ?_
    have htot := hφ_sol 0 (left_mem_Icc.mpr htf.le)
    have hftc : (∫ s in (0 : ℝ)..r, rhs s) + (∫ s in r..tf, rhs s) = ∫ s in (0 : ℝ)..tf, rhs s :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hrhs_int.mono_set (Icc_subset_Icc_right hr.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (hrhs_int.mono_set (Icc_subset_Icc_left hr.1)))
    calc φ r = ∫ s in r..tf, rhs s := hφ_sol r hr
      _ = (∫ s in (0 : ℝ)..tf, rhs s) - ∫ s in (0 : ℝ)..r, rhs s := eq_sub_of_add_eq' hftc
      _ = φ 0 - ∫ s in (0 : ℝ)..r, rhs s := by rw [← htot]
  · filter_upwards [hmax, ae_restrict_mem measurableSet_Icc] with t hmax_t ht v
    have h1 := hmax_t v
    rw [haug_proj u_bar t ht] at h1
    dsimp only [cutoffBolzaAugField] at h1
    rw [hbox_id u_bar t ht, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h1
    simp only [RCLike.inner_apply, RCLike.conj_to_real] at h1
    have hp_eq : p t = (-lam) • φ t := by
      dsimp only [φ]
      rw [smul_smul]
      have hmul : -lam * (-lam⁻¹) = 1 := by field_simp [hlam_ne]
      rw [hmul, one_smul]
    have hp0 := hp₀_const t ht
    have hL1 : inner ℝ (p t) (f (x_of u_bar t, v)) =
        (-lam) * inner ℝ (φ t) (f (x_of u_bar t, v)) := by
      rw [hp_eq, inner_smul_left, RCLike.conj_to_real]
    have hL2 : inner ℝ (p t) (f (x_of u_bar t, u_bar.rep t)) =
        (-lam) * inner ℝ (φ t) (f (x_of u_bar t, u_bar.rep t)) := by
      rw [hp_eq, inner_smul_left, RCLike.conj_to_real]
    change inner ℝ (p t) (f (x_of u_bar t, v)) + L (x_of u_bar t, v) * p₀ t ≤
      inner ℝ (p t) (f (x_of u_bar t, u_bar.rep t)) + L (x_of u_bar t, u_bar.rep t) * p₀ t at h1
    rw [hL1, hL2, hp0] at h1
    nlinarith

/-! ### `[0, 1]`-clamped quadratic Hamiltonian minimizers -/

private lemma projIcc_zero_one_eq_min_max (y : ℝ) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ) = min (max 0 y) 1 := by
  rcases le_total y 0 with hy0 | hy0
  · rw [Set.projIcc_of_le_left zero_le_one hy0, max_eq_left hy0, min_eq_left zero_le_one]
  · rcases le_total y 1 with hy1 | hy1
    · rw [Set.projIcc_of_mem zero_le_one ⟨hy0, hy1⟩, max_eq_right hy0, min_eq_left hy1]
    · have hy0' : (0 : ℝ) ≤ y := by linarith
      rw [Set.projIcc_of_right_le zero_le_one hy1, max_eq_right hy0', min_eq_right hy1]

/-- Any minimizer `v ∈ [0, 1]` of `w ↦ (B / 2) * w ^ 2 - a * w + c` (`0 < B`) satisfies
`v = min (max 0 (a / B)) 1`. -/
theorem eq_projIcc_of_isMinOn_quadHamiltonian {B a c v : ℝ} (hB : 0 < B)
    (hv : v ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun w : ℝ ↦ (B / 2) * w ^ 2 - a * w + c) (Icc 0 1) v) :
    v = min (max 0 (a / B)) 1 := by
  have hmin' : IsMinOn (Dynamics.quadControlObjective (B / 2) a c) (Icc 0 1) v := by
    intro w hw
    simpa [Dynamics.quadControlObjective_apply] using hmin hw
  have heq := Dynamics.eq_quadControlMinimizer_of_isMinOn zero_le_one (half_pos hB) hv hmin'
  rw [Dynamics.quadControlMinimizer_apply, projIcc_zero_one_eq_min_max] at heq
  have hdiv : a / (2 * (B / 2)) = a / B := by ring
  rwa [hdiv] at heq

/-- Any minimizer `(v₁, v₂) ∈ [0, 1] × [0, 1]` of
`w ↦ (B₁ / 2) * w.1 ^ 2 - a₁ * w.1 + ((B₂ / 2) * w.2 ^ 2 - a₂ * w.2) + c` (`0 < B₁, B₂`) satisfies
`v₁ = min (max 0 (a₁ / B₁)) 1` and `v₂ = min (max 0 (a₂ / B₂)) 1`. -/
theorem eq_projIcc_prod_of_isMinOn_quadHamiltonian {B₁ B₂ a₁ a₂ c v₁ v₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hv₁ : v₁ ∈ Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (fun w : ℝ × ℝ ↦
      (B₁ / 2) * w.1 ^ 2 - a₁ * w.1 + ((B₂ / 2) * w.2 ^ 2 - a₂ * w.2) + c)
      (Icc 0 1 ×ˢ Icc 0 1) (v₁, v₂)) :
    v₁ = min (max 0 (a₁ / B₁)) 1 ∧ v₂ = min (max 0 (a₂ / B₂)) 1 := by
  refine ⟨?_, ?_⟩
  · refine eq_projIcc_of_isMinOn_quadHamiltonian (c := (B₂ / 2) * v₂ ^ 2 - a₂ * v₂ + c)
      hB₁ hv₁ fun w₁ hw₁ ↦ ?_
    have h := hmin (mk_mem_prod hw₁ hv₂)
    rw [Set.mem_ofPred_eq] at h
    dsimp only at h ⊢
    calc (B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + ((B₂ / 2) * v₂ ^ 2 - a₂ * v₂ + c)
      _ = (B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + ((B₂ / 2) * v₂ ^ 2 - a₂ * v₂) + c := by ring
      _ ≤ (B₁ / 2) * w₁ ^ 2 - a₁ * w₁ + ((B₂ / 2) * v₂ ^ 2 - a₂ * v₂) + c := h
      _ = (B₁ / 2) * w₁ ^ 2 - a₁ * w₁ + ((B₂ / 2) * v₂ ^ 2 - a₂ * v₂ + c) := by ring
  · refine eq_projIcc_of_isMinOn_quadHamiltonian (c := (B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + c)
      hB₂ hv₂ fun w₂ hw₂ ↦ ?_
    have h := hmin (mk_mem_prod hv₁ hw₂)
    rw [Set.mem_ofPred_eq] at h
    dsimp only at h ⊢
    calc (B₂ / 2) * v₂ ^ 2 - a₂ * v₂ + ((B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + c)
      _ = (B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + ((B₂ / 2) * v₂ ^ 2 - a₂ * v₂) + c := by ring
      _ ≤ (B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + ((B₂ / 2) * w₂ ^ 2 - a₂ * w₂) + c := h
      _ = (B₂ / 2) * w₂ ^ 2 - a₂ * w₂ + ((B₁ / 2) * v₁ ^ 2 - a₁ * v₁ + c) := by ring

end Papers.arxiv_1908_07974
