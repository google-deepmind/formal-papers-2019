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
public import Papers.arxiv_1910_03435.Bifurcation
public import Papers.arxiv_1910_03435.Stability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Interval.Set.Basic

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Out-of-Phase Saddle-Node Fold Branch and Stability at Bifurcation Condition (3)

This module formalizes the out-of-phase saddle-node fold curve and stability classification at
bifurcation condition (3) from Section 3.1 of Isam Al-Darabsah and Sue Ann Campbell, *"A Phase
Model with Large Time Delayed Coupling"* (`arXiv:1910.03435v4`), in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_1910_03435.bif_condThree_saddleNode_branch`: implicit-function elimination of the
  out-of-phase locking system at Condition (3) yielding a local $C^3$ fold curve
  $\omega \mapsto (\tau(\omega), \psi(\omega))$.
- `Papers.arxiv_1910_03435.bif_condThree_branch_stability`: spectral stability and instability
  classification along the Condition (3) fold branch.

## Source correspondence

Corresponds to Section 3.1 (Condition (3) analysis) of `AC_I_arxiv_Final.tex`
(`arXiv:1910.03435v4`):
- `bif_condThree_saddleNode_branch`, `bif_condThree_branch_stability`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_1910_03435

/-! ### Section 3.1: Out-of-phase saddle-node branch and stability at condition (3) -/

/-- Out-of-phase saddle-node fold curve at bifurcation condition (3): for a $C^3$ interaction $H$
with $\Omega > 0$, $\varepsilon > 0$, $\tau^* > 0$, $1 + \varepsilon\omega^* \neq 0$,
$F(\tau^*, \omega^*, \psi^*) = F(\tau^*, \omega^*, -\psi^*) = 0$, Condition (3)
($a b \neq 0$ and $\eta^* = -(a+b)/(2 a b)$), and nondegenerate fold curvature
$b^3 H''(\psi^* - \omega^*\eta^* - \Omega\tau^*) +
a^3 H''(-\psi^* - \omega^*\eta^* - \Omega\tau^*) \neq 0$,
the implicit-function elimination $\psi = \Phi(\tau, \omega)$ of the second locking equation
yields a local $C^3$ out-of-phase fold curve $\omega \mapsto (\tau(\omega), \psi(\omega))$ near
$\omega^*$ with $\tau(\omega^*) = \tau^*$, $\psi(\omega^*) = \psi^*$, $\tau'(\omega^*) = 0$,
$\tau''(\omega^*) \neq 0$, and exact local equivalence with both locking equations. -/
theorem bif_condThree_saddleNode_branch {Ω ε τStar ωStar ψStar : ℝ} {H : ℝ → ℝ}
    (hΩ : 0 < Ω) (hτ : 0 < τStar) (hH_c3 : ContDiff ℝ 3 H)
    (hF₁ : bifContourF Ω ε ψStar H τStar ωStar = 0)
    (hF₂ : bifContourF Ω ε (-ψStar) H τStar ωStar = 0)
    (hcond : IsBifurcationCondThree Ω ε τStar ωStar ψStar H)
    (hω_ne : 1 + ε * ωStar ≠ 0)
    (hcurv :
      let η := ε * Ω * τStar
      let a := couplingSlopeA Ω η τStar H ωStar ψStar
      let b := couplingSlopeB Ω η τStar H ωStar ψStar
      b ^ 3 * iteratedDeriv 2 H (ψStar - ωStar * η - Ω * τStar) +
        a ^ 3 * iteratedDeriv 2 H (-ψStar - ωStar * η - Ω * τStar) ≠ 0) :
    ∃ δ > (0 : ℝ), ∃ ητ > (0 : ℝ), ∃ ηψ > (0 : ℝ),
      ∃ τCurve ψCurve : ℝ → ℝ,
        ContDiffOn ℝ 3 τCurve (Set.Ioo (ωStar - δ) (ωStar + δ)) ∧
        ContDiffOn ℝ 3 ψCurve (Set.Ioo (ωStar - δ) (ωStar + δ)) ∧
        τCurve ωStar = τStar ∧ ψCurve ωStar = ψStar ∧
        deriv τCurve ωStar = 0 ∧
        deriv (deriv τCurve) ωStar ≠ 0 ∧
        (∀ ω ∈ Set.Ioo (ωStar - δ) (ωStar + δ), 0 < τCurve ω) ∧
        (∀ τ ∈ Set.Ioo (τStar - ητ) (τStar + ητ),
          ∀ ω ∈ Set.Ioo (ωStar - δ) (ωStar + δ),
            ∀ ψ ∈ Set.Ioo (ψStar - ηψ) (ψStar + ηψ),
              (bifContourF Ω ε ψ H τ ω = 0 ∧ bifContourF Ω ε (-ψ) H τ ω = 0) ↔
                (τ = τCurve ω ∧ ψ = ψCurve ω)) := by
  let ηStar : ℝ := ε * Ω * τStar
  let a : ℝ := couplingSlopeA Ω ηStar τStar H ωStar ψStar
  let b : ℝ := couplingSlopeB Ω ηStar τStar H ωStar ψStar
  obtain ⟨hab_ne, hcond_eq⟩ := (isBifurcationCondThree_iff Ω ε τStar ωStar ψStar H).mp hcond
  have hab_ne' : a * b ≠ 0 := hab_ne
  have hcond_eq' : ηStar = -(a + b) / (2 * a * b) := hcond_eq
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_ne'
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_ne'
  have hsum_crit : a + b + 2 * ηStar * a * b = 0 := by
    rw [hcond_eq']
    field_simp
    ring
  have hηa_eq : 1 + ηStar * a = (b - a) / (2 * b) := by
    have hmul : (1 + ηStar * a) * (2 * b) = b - a := by
      have : 2 * ηStar * a * b = -(a + b) := by linarith
      linarith
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero hb_ne) hmul
  have hηb_eq : 1 + ηStar * b = (a - b) / (2 * a) := by
    have hmul : (1 + ηStar * b) * (2 * a) = a - b := by
      have : 2 * ηStar * a * b = -(a + b) := by linarith
      linarith
    exact eq_div_of_mul_eq (mul_ne_zero two_ne_zero ha_ne) hmul
  let F₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ bifContourF Ω ε q.2 H q.1.1 q.1.2
  let F₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ bifContourF Ω ε (-q.2) H q.1.1 q.1.2
  have hF₁_cd : ContDiff ℝ 3 F₁ := by
    change ContDiff ℝ 3 (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 - (1 / Ω) * H (q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1))
    exact (contDiff_snd.comp contDiff_fst).sub (contDiff_const.mul (hH_c3.comp
      ((contDiff_snd.sub ((contDiff_snd.comp contDiff_fst).mul
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))).sub
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))))
  have hF₂_cd : ContDiff ℝ 3 F₂ := by
    change ContDiff ℝ 3 (fun q : (ℝ × ℝ) × ℝ ↦
      q.1.2 - (1 / Ω) * H (-q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1))
    exact (contDiff_snd.comp contDiff_fst).sub (contDiff_const.mul (hH_c3.comp
      ((contDiff_snd.neg.sub ((contDiff_snd.comp contDiff_fst).mul
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))).sub
        (contDiff_const.mul (contDiff_fst.comp contDiff_fst)))))
  let q₀ : (ℝ × ℝ) × ℝ := ((τStar, ωStar), ψStar)
  have hF₂_q₀ : F₂ q₀ = 0 := hF₂
  have hH_c2 : ContDiff ℝ 2 H := hH_c3.of_le (by norm_num)
  have hH_c1 : ContDiff ℝ 1 H := hH_c3.of_le (by norm_num)
  have hF₂_at : ContDiffAt ℝ 3 F₂ q₀ := hF₂_cd.contDiffAt (n := 3)
  have hF₂_dψ : HasDerivAt (fun ψ ↦ F₂ ((τStar, ωStar), ψ)) b ψStar := by
    have harg :
        HasDerivAt (fun ψ : ℝ ↦ -ψ - ωStar * (ε * Ω * τStar) - Ω * τStar) (-1) ψStar := by
      simpa using (((hasDerivAt_id ψStar).neg.sub_const
        (ωStar * (ε * Ω * τStar))).sub_const (Ω * τStar))
    have hd := (hasDerivAt_const ψStar ωStar).sub
      (((hH_c1.differentiable one_ne_zero _).hasDerivAt.comp ψStar harg).const_mul (1 / Ω))
    refine hd.congr_deriv ?_
    dsimp [b]
    rw [couplingSlopeB_def]
    change 0 - 1 / Ω * (deriv H (-ψStar - ωStar * ηStar - Ω * τStar) * -1) =
      1 / Ω * deriv H (-ψStar - ωStar * ηStar - Ω * τStar)
    ring
  have hfderiv₂_inr :
      (fderiv ℝ F₂ q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
        b • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext_ring
    have hcomp : HasDerivAt (fun ψ ↦ F₂ ((τStar, ωStar), ψ))
        (fderiv ℝ F₂ q₀ ((0, 0), 1)) ψStar :=
      (hF₂_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt ψStar
        ((hasDerivAt_const ψStar (τStar, ωStar)).prodMk (hasDerivAt_id ψStar))
    have h0 : ((0 : ℝ × ℝ), (1 : ℝ)) = ((0, 0), 1) := rfl
    simpa [ContinuousLinearMap.inr_apply, h0] using hcomp.unique hF₂_dψ
  have hinv₂ : (fderiv ℝ F₂ q₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨Units.mk0 b hb_ne • ContinuousLinearEquiv.refl ℝ ℝ,
      by rw [hfderiv₂_inr]; exact ContinuousLinearMap.ext_ring (by simp)⟩
  obtain ⟨U₀, hU₀_open, hq₀_U₀, hΦ_cd⟩ :=
    hF₂_cd.contDiffOn.exists_isOpen_contDiffOn_implicitFunction
      isOpen_univ (Set.mem_univ q₀) (by decide) hinv₂
  let Φ : ℝ × ℝ → ℝ := hF₂_at.implicitFunction (by decide) hinv₂
  have hΦ₀ : Φ (τStar, ωStar) = ψStar := hF₂_at.implicitFunction_apply_self (by decide) hinv₂
  have hΦ_at : ContDiffAt ℝ 3 Φ (τStar, ωStar) := hΦ_cd.contDiffAt (hU₀_open.mem_nhds hq₀_U₀)
  have hev_iff₂ := hF₂_at.eventually_apply_eq_iff_implicitFunction (by decide) hinv₂
  have hF₂_ev : ∀ᶠ p in 𝓝 (τStar, ωStar), F₂ (p, Φ p) = 0 := by
    have htend : Filter.Tendsto (fun p : ℝ × ℝ ↦ (p, Φ p)) (𝓝 (τStar, ωStar)) (𝓝 q₀) := by
      simpa [q₀, hΦ₀] using (continuousAt_id.prodMk hΦ_at.continuousAt).tendsto
    filter_upwards [htend.eventually hev_iff₂] with p hp
    rw [hp.mpr rfl, hF₂_q₀]
  have hbox_cond : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (τStar, ωStar, ψStar),
      (p.1, p.2.1) ∈ U₀ ∧ F₂ ((p.1, p.2.1), Φ (p.1, p.2.1)) = 0 ∧
      (F₂ ((p.1, p.2.1), p.2.2) = 0 ↔ Φ (p.1, p.2.1) = p.2.2) := by
    have hmap : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ ((p.1, p.2.1), p.2.2))
        (τStar, ωStar, ψStar) :=
      (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).prodMk
        (continuousAt_snd.comp continuousAt_snd)
    have hmap2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1)) (τStar, ωStar, ψStar) :=
      continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
    exact (hmap2.tendsto.eventually (hU₀_open.mem_nhds hq₀_U₀)).and
      ((hmap2.tendsto.eventually hF₂_ev).and
        (hmap.tendsto.eventually (by simpa [hF₂_q₀] using hev_iff₂)))
  obtain ⟨r_b, hr_b_pos, hr_b_ball⟩ := Metric.mem_nhds_iff.mp hbox_cond
  let G : ℝ × ℝ → ℝ := fun p ↦ F₁ (p, Φ p)
  let V : Set (ℝ × ℝ) := Set.Ioo (τStar - r_b / 2) (τStar + r_b / 2) ×ˢ
    Set.Ioo (ωStar - r_b / 2) (ωStar + r_b / 2)
  have hV_open : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
  have hmem_V : (τStar, ωStar) ∈ V :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hV_U₀ : V ⊆ U₀ := fun p hp ↦ (hr_b_ball (a := (p.1, p.2, ψStar)) (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    dsimp only
    rw [sub_self, abs_zero]
    exact ⟨by rw [abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2],
      ⟨by rw [abs_lt]; constructor <;> linarith [hp.2.1, hp.2.2], hr_b_pos⟩⟩)).1
  have hG_cd : ContDiffOn ℝ 3 G V :=
    hF₁_cd.comp_contDiffOn (contDiffOn_id.prodMk (hΦ_cd.mono hV_U₀))
  have hG₀ : G (τStar, ωStar) = 0 := by simp only [G, F₁, hΦ₀]; exact hF₁
  let fst2 := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  let snd2 := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ
  have hd_F₁ : ∀ dτ dω dψ : ℝ,
      fderiv ℝ F₁ q₀ ((dτ, dω), dψ) =
        (Ω * (1 + ε * ωStar) * a) * dτ + (1 + ηStar * a) * dω - a * dψ := fun dτ dω dψ ↦ by
    have hL₁ : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
          (ε * Ω * ωStar + Ω) • fst2 - ηStar • snd2) q₀ := by
      have hm := (snd2.hasFDerivAt (x := q₀)).mul
        ((fst2.hasFDerivAt (x := q₀)).const_mul (ε * Ω))
      have hsub := (((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := q₀)).sub hm).sub
        ((fst2.hasFDerivAt (x := q₀)).const_mul Ω)
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [fst2, snd2])).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨⟨dt, dw⟩, dp⟩
      simp [fst2, snd2, q₀, ηStar]
      ring
    have hF₁_at := (snd2.hasFDerivAt (x := q₀)).sub
      (((hH_c1.differentiable one_ne_zero _).hasFDerivAt.comp q₀ hL₁).const_mul (1 / Ω))
    have hF₁_eq : F₁ =
        ⇑snd2 - fun y ↦
          1 / Ω * (H ∘ fun q : (ℝ × ℝ) × ℝ ↦ q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1) y := by
      ext q; simp [F₁, one_div, snd2]
    rw [hF₁_eq, hF₁_at.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderiv_eq_smul_deriv,
      smul_eq_mul, fst2, snd2, q₀, a, couplingSlopeA_def, ηStar]
    have hΩ_ne := hΩ.ne'
    field_simp
    ring
  have hd_F₂ : ∀ dτ dω dψ : ℝ,
      fderiv ℝ F₂ q₀ ((dτ, dω), dψ) =
        (Ω * (1 + ε * ωStar) * b) * dτ + (1 + ηStar * b) * dω + b * dψ := fun dτ dω dψ ↦ by
    have hL₂ : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ ↦ -q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1)
        (-ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ -
          (ε * Ω * ωStar + Ω) • fst2 - ηStar • snd2) q₀ := by
      have hm := (snd2.hasFDerivAt (x := q₀)).mul
        ((fst2.hasFDerivAt (x := q₀)).const_mul (ε * Ω))
      have hsub := ((((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := q₀)).neg).sub hm).sub
        ((fst2.hasFDerivAt (x := q₀)).const_mul Ω)
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
        simp [fst2, snd2])).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨⟨dt, dw⟩, dp⟩
      simp [fst2, snd2, q₀, ηStar]
      ring
    have hF₂_at' := (snd2.hasFDerivAt (x := q₀)).sub
      (((hH_c1.differentiable one_ne_zero _).hasFDerivAt.comp q₀ hL₂).const_mul (1 / Ω))
    have hF₂_eq : F₂ =
        ⇑snd2 - fun y ↦
          1 / Ω * (H ∘ fun q : (ℝ × ℝ) × ℝ ↦ -q.2 - q.1.2 * (ε * Ω * q.1.1) - Ω * q.1.1) y := by
      ext q; simp [F₂, one_div, snd2]
    rw [hF₂_eq, hF₂_at'.fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply, fderiv_eq_smul_deriv,
      smul_eq_mul, fst2, snd2, q₀, b, couplingSlopeB_def, ηStar]
    have hΩ_ne := hΩ.ne'
    field_simp
    ring
  have hΦ_deriv_zero : ∀ p : ℝ × ℝ,
      fderiv ℝ F₂ q₀ ((p.1, p.2), fderiv ℝ Φ (τStar, ωStar) p) = 0 := fun p ↦ by
    have hcomp : HasFDerivAt (fun x : ℝ × ℝ ↦ F₂ (x, Φ x))
        (fderiv ℝ F₂ q₀ ∘L ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod
          (fderiv ℝ Φ (τStar, ωStar))))
        (τStar, ωStar) := by
      have hpair : HasFDerivAt (fun x : ℝ × ℝ ↦ (x, Φ x))
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ Φ (τStar, ωStar)))
          (τStar, ωStar) :=
        ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasFDerivAt (x := (τStar, ωStar))).prodMk
          (hΦ_at.differentiableAt (by decide)).hasFDerivAt
      have hF₂_at' : HasFDerivAt F₂ (fderiv ℝ F₂ q₀) ((τStar, ωStar), Φ (τStar, ωStar)) := by
        rw [hΦ₀]; exact (hF₂_at.differentiableAt (by decide)).hasFDerivAt
      exact hF₂_at'.comp (τStar, ωStar) hpair
    have hev0 : (fun x : ℝ × ℝ ↦ F₂ (x, Φ x)) =ᶠ[𝓝 (τStar, ωStar)] fun _ ↦ (0 : ℝ) := hF₂_ev
    have h0 := (hasFDerivAt_const (0 : ℝ) (τStar, ωStar)).unique
      (hcomp.congr_of_eventuallyEq hev0.symm)
    simpa using (ContinuousLinearMap.ext_iff.mp h0 p).symm
  have hΦ_τ : deriv (fun τ ↦ Φ (τ, ωStar)) τStar = -Ω * (1 + ε * ωStar) := by
    have h0 := hΦ_deriv_zero (1, 0)
    rw [hd_F₂] at h0
    dsimp only at h0
    have hcomp : HasDerivAt (fun τ ↦ Φ (τ, ωStar)) (fderiv ℝ Φ (τStar, ωStar) (1, 0)) τStar :=
      (hΦ_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt τStar
        ((hasDerivAt_id τStar).prodMk (hasDerivAt_const τStar ωStar))
    rw [← hcomp.deriv] at h0
    have hmul : b * (deriv (fun τ ↦ Φ (τ, ωStar)) τStar + Ω * (1 + ε * ωStar)) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hb_ne]
  have hΦ_ω : deriv (fun ω ↦ Φ (τStar, ω)) ωStar = -(1 + ηStar * b) / b := by
    have h0 := hΦ_deriv_zero (0, 1)
    rw [hd_F₂] at h0
    dsimp only at h0
    have hcomp : HasDerivAt (fun ω ↦ Φ (τStar, ω)) (fderiv ℝ Φ (τStar, ωStar) (0, 1)) ωStar :=
      (hΦ_at.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt ωStar
        ((hasDerivAt_const ωStar τStar).prodMk (hasDerivAt_id ωStar))
    rw [← hcomp.deriv] at h0
    have hmul : b * deriv (fun ω ↦ Φ (τStar, ω)) ωStar + (1 + ηStar * b) = 0 := by linarith
    exact eq_div_of_mul_eq hb_ne (by linarith)
  have hΦ_ω_eq : deriv (fun ω ↦ Φ (τStar, ω)) ωStar = (b - a) / (2 * a * b) := by
    rw [hΦ_ω, hηb_eq]
    field_simp
    ring
  have hG_ω : deriv (fun ω ↦ G (τStar, ω)) ωStar = 0 := by
    have hφ_at : DifferentiableAt ℝ (fun ω ↦ Φ (τStar, ω)) ωStar :=
      (hΦ_at.comp ωStar (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
    have hpair : HasDerivAt (fun ω ↦ ((τStar, ω), Φ (τStar, ω)))
        ((0, 1), deriv (fun ω ↦ Φ (τStar, ω)) ωStar) ωStar :=
      ((hasDerivAt_const ωStar τStar).prodMk (hasDerivAt_id ωStar)).prodMk hφ_at.hasDerivAt
    have hc :=
      ((hF₁_cd.contDiffAt (n := 3)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        ωStar hpair
    have hcc : HasDerivAt (fun ω ↦ G (τStar, ω))
        (fderiv ℝ F₁ q₀ ((0, 1), deriv (fun ω ↦ Φ (τStar, ω)) ωStar)) ωStar := by
      simpa [G, q₀, hΦ₀, Function.comp_def] using hc
    rw [hcc.deriv, hd_F₁, hΦ_ω_eq, hηa_eq]
    field_simp
    ring
  have hG_τ : deriv (fun τ ↦ G (τ, ωStar)) τStar ≠ 0 := by
    have hφ_at : DifferentiableAt ℝ (fun τ ↦ Φ (τ, ωStar)) τStar :=
      (hΦ_at.comp τStar (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
    have hpair : HasDerivAt (fun τ ↦ ((τ, ωStar), Φ (τ, ωStar)))
        ((1, 0), deriv (fun τ ↦ Φ (τ, ωStar)) τStar) τStar :=
      ((hasDerivAt_id τStar).prodMk (hasDerivAt_const τStar ωStar)).prodMk hφ_at.hasDerivAt
    have hc :=
      ((hF₁_cd.contDiffAt (n := 3)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        τStar hpair
    have hcc : HasDerivAt (fun τ ↦ G (τ, ωStar))
        (fderiv ℝ F₁ q₀ ((1, 0), deriv (fun τ ↦ Φ (τ, ωStar)) τStar)) τStar := by
      simpa [G, q₀, hΦ₀, Function.comp_def] using hc
    rw [hcc.deriv, hd_F₁, hΦ_τ]
    have heq : (Ω * (1 + ε * ωStar) * a) * 1 + (1 + ηStar * a) * 0 -
        a * (-Ω * (1 + ε * ωStar)) = 2 * Ω * (1 + ε * ωStar) * a := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hΩ.ne') hω_ne) ha_ne
  have hG_ωω : deriv (deriv (fun ω ↦ G (τStar, ω))) ωStar ≠ 0 := by
    let φ : ℝ → ℝ := fun ω ↦ Φ (τStar, ω)
    have hφ_cd : ContDiffAt ℝ 3 φ ωStar := hΦ_at.comp ωStar (contDiffAt_const.prodMk contDiffAt_id)
    have hφ0 : φ ωStar = ψStar := hΦ₀
    have hdφ : deriv φ ωStar = (b - a) / (2 * a * b) := hΦ_ω_eq
    let α₁ : ℝ → ℝ := fun ω ↦ φ ω - ω * ηStar - Ω * τStar
    let α₂ : ℝ → ℝ := fun ω ↦ -φ ω - ω * ηStar - Ω * τStar
    have hα₁_cd : ContDiffAt ℝ 3 α₁ ωStar :=
      (hφ_cd.sub (contDiffAt_id.mul contDiffAt_const)).sub contDiffAt_const
    have hα₂_cd : ContDiffAt ℝ 3 α₂ ωStar :=
      (hφ_cd.neg.sub (contDiffAt_id.mul contDiffAt_const)).sub contDiffAt_const
    have hα₁_0 : α₁ ωStar = ψStar - ωStar * ηStar - Ω * τStar := by simp [α₁, hφ0]
    have hα₂_0 : α₂ ωStar = -ψStar - ωStar * ηStar - Ω * τStar := by simp [α₂, hφ0]
    have hα₁_d : deriv α₁ ωStar = 1 / a := by
      have hd : deriv α₁ ωStar = deriv φ ωStar - 1 * ηStar :=
        (((hφ_cd.differentiableAt (by decide)).hasDerivAt.sub
          ((hasDerivAt_id ωStar).mul_const ηStar)).sub_const (Ω * τStar)).deriv
      rw [hd, hdφ, hcond_eq']
      field_simp
      ring
    have hα₂_d : deriv α₂ ωStar = 1 / b := by
      have hd : deriv α₂ ωStar = -deriv φ ωStar - 1 * ηStar :=
        ((((hφ_cd.differentiableAt (by decide)).hasDerivAt.neg).sub
          ((hasDerivAt_id ωStar).mul_const ηStar)).sub_const (Ω * τStar)).deriv
      rw [hd, hdφ, hcond_eq']
      field_simp
      ring
    have hg₂_ev0 : (fun ω ↦ F₂ ((τStar, ω), φ ω)) =ᶠ[𝓝 ωStar] fun _ ↦ (0 : ℝ) := by
      have htend : Filter.Tendsto (fun ω ↦ (τStar, ω)) (𝓝 ωStar) (𝓝 (τStar, ωStar)) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      exact htend.eventually hF₂_ev
    have hg₂_d2_zero : deriv (deriv (fun ω ↦ ω - (1 / Ω) * H (α₂ ω))) ωStar = 0 := by
      have heq : (fun ω ↦ ω - (1 / Ω) * H (α₂ ω)) = fun ω ↦ F₂ ((τStar, ω), φ ω) :=
        funext fun ω ↦ by simp [F₂, bifContourF_apply, α₂, ηStar]
      rw [heq, hg₂_ev0.deriv.deriv_eq]
      simp [deriv_const']
    have hderiv_chain : ∀ (u : ℝ → ℝ) (hu : ContDiffAt ℝ 2 u ωStar),
        deriv (deriv (fun ω ↦ ω - (1 / Ω) * H (u ω))) ωStar =
          -(1 / Ω) * (iteratedDeriv 2 H (u ωStar) * (deriv u ωStar) ^ 2 +
            deriv H (u ωStar) * deriv (deriv u) ωStar) := by
      intro u hu
      have hu1_ev : ∀ᶠ ω in 𝓝 ωStar, HasDerivAt (fun x ↦ x - (1 / Ω) * H (u x))
          (1 - (1 / Ω) * (deriv H (u ω) * deriv u ω)) ω := by
        have hdiff_u : ∀ᶠ ω in 𝓝 ωStar, DifferentiableAt ℝ u ω :=
          (hu.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
        filter_upwards [hdiff_u] with ω hω
        exact (hasDerivAt_id ω).sub ((((hH_c1.differentiable one_ne_zero _).hasDerivAt).comp ω
          hω.hasDerivAt).const_mul (1 / Ω))
      have hev_d : deriv (fun x ↦ x - (1 / Ω) * H (u x)) =ᶠ[𝓝 ωStar]
          fun ω ↦ 1 - (1 / Ω) * (deriv H (u ω) * deriv u ω) :=
        hu1_ev.mono fun ω hω ↦ hω.deriv
      have hdH_at : DifferentiableAt ℝ (deriv H) (u ωStar) :=
        ((hH_c2.contDiffAt (n := 2)).derivWithin (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      have hdu_at : DifferentiableAt ℝ (deriv u) ωStar :=
        (hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hcomp_dH : HasDerivAt (fun ω ↦ deriv H (u ω))
          (deriv (deriv H) (u ωStar) * deriv u ωStar) ωStar :=
        hdH_at.hasDerivAt.comp ωStar (hu.differentiableAt (by decide)).hasDerivAt
      have hprod : HasDerivAt (fun ω ↦ 1 - (1 / Ω) * (deriv H (u ω) * deriv u ω))
          (-(1 / Ω) * ((deriv (deriv H) (u ωStar) * deriv u ωStar) * deriv u ωStar +
            deriv H (u ωStar) * deriv (deriv u) ωStar)) ωStar := by
        have h1 := (hasDerivAt_const ωStar 1).sub
          ((hcomp_dH.mul hdu_at.hasDerivAt).const_mul (1 / Ω))
        exact h1.congr_deriv (by ring)
      rw [hev_d.deriv_eq, hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      ring
    have hg₂_eq := hderiv_chain α₂ (hα₂_cd.of_le (by norm_num))
    rw [hg₂_d2_zero] at hg₂_eq
    have hg₁_eq := hderiv_chain α₁ (hα₁_cd.of_le (by norm_num))
    have hα₁_d2 : deriv (deriv α₁) ωStar = deriv (deriv φ) ωStar := by
      have hev : deriv α₁ =ᶠ[𝓝 ωStar] fun ω ↦ deriv φ ω - ηStar := by
        have hdiff_φ : ∀ᶠ ω in 𝓝 ωStar, DifferentiableAt ℝ φ ω :=
          (hφ_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
        filter_upwards [hdiff_φ] with ω hω
        exact (((hω.hasDerivAt.sub ((hasDerivAt_id ω).mul_const ηStar)).sub_const
          (Ω * τStar)).congr_deriv (by simp)).deriv
      rw [hev.deriv_eq]
      exact (((hφ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt.sub_const ηStar).deriv
    have hα₂_d2 : deriv (deriv α₂) ωStar = -deriv (deriv φ) ωStar := by
      have hev : deriv α₂ =ᶠ[𝓝 ωStar] fun ω ↦ -deriv φ ω - ηStar := by
        have hdiff_φ : ∀ᶠ ω in 𝓝 ωStar, DifferentiableAt ℝ φ ω :=
          (hφ_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
        filter_upwards [hdiff_φ] with ω hω
        exact (((hω.hasDerivAt.neg.sub ((hasDerivAt_id ω).mul_const ηStar)).sub_const
          (Ω * τStar)).congr_deriv (by simp)).deriv
      rw [hev.deriv_eq]
      exact ((((hφ_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).derivWithin (m := 1)
        (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt.neg).sub_const ηStar).deriv
    have ha_deriv : deriv H (α₁ ωStar) = Ω * a := by
      dsimp [a]
      rw [couplingSlopeA_def, hα₁_0]
      have hΩ_ne := hΩ.ne'
      field_simp
    have hb_deriv : deriv H (α₂ ωStar) = Ω * b := by
      dsimp [b]
      rw [couplingSlopeB_def, hα₂_0]
      have hΩ_ne := hΩ.ne'
      field_simp
    have hG_fn : (fun ω ↦ G (τStar, ω)) = fun ω ↦ ω - (1 / Ω) * H (α₁ ω) :=
      funext fun ω ↦ by simp [G, F₁, bifContourF_apply, α₁, φ, ηStar]
    rw [hG_fn, hg₁_eq, hα₁_d2, ha_deriv, hα₁_d]
    rw [hα₂_d2, hb_deriv, hα₂_d] at hg₂_eq
    have hΩ_ne := hΩ.ne'
    have hφ2_val : deriv (deriv φ) ωStar =
        iteratedDeriv 2 H (α₂ ωStar) / (Ω * b ^ 3) := by
      have hmul : b * (deriv (deriv φ) ωStar -
          iteratedDeriv 2 H (α₂ ωStar) / (Ω * b ^ 3)) = 0 := by
        have h1 : -(1 / Ω) * (iteratedDeriv 2 H (α₂ ωStar) * (1 / b) ^ 2 +
            (Ω * b) * (-deriv (deriv φ) ωStar)) =
            b * (deriv (deriv φ) ωStar -
              iteratedDeriv 2 H (α₂ ωStar) / (Ω * b ^ 3)) := by
          field_simp
          ring
        linarith [hg₂_eq]
      linarith [(mul_eq_zero.mp hmul).resolve_left hb_ne]
    rw [hφ2_val]
    have hG_eq : -(1 / Ω) * (iteratedDeriv 2 H (α₁ ωStar) * (1 / a) ^ 2 +
        (Ω * a) * (iteratedDeriv 2 H (α₂ ωStar) / (Ω * b ^ 3))) =
        -(b ^ 3 * iteratedDeriv 2 H (α₁ ωStar) + a ^ 3 * iteratedDeriv 2 H (α₂ ωStar)) /
          (Ω * a ^ 2 * b ^ 3) := by
      field_simp
    rw [hG_eq, hα₁_0, hα₂_0]
    exact div_ne_zero (neg_ne_zero.mpr hcurv)
      (mul_ne_zero (mul_ne_zero hΩ.ne' (pow_ne_zero 2 ha_ne)) (pow_ne_zero 3 hb_ne))
  obtain ⟨δ₁, hδ₁, ητ₁, hητ₁, hsub_V, τCurve, hτC, hτC0, hτC_mem, hiff_G, hd1, -, hd2_ne, -⟩ :=
    Bifurcation.exists_saddleNode_branch hV_open hmem_V (by norm_num : (2 : ℕ∞) ≤ 3)
      hG_cd hG₀ hG_ω hG_τ hG_ωω
  have hτC_cont : ContinuousAt τCurve ωStar :=
    hτC.continuousOn.continuousAt
      (Ioo_mem_nhds (sub_lt_self ωStar hδ₁) (lt_add_of_pos_right ωStar hδ₁))
  obtain ⟨rτ, hrτ_pos, hrτ_ball⟩ := Metric.mem_nhds_iff.mp
    (hτC_cont.eventually (lt_mem_nhds (hτC0.symm ▸ hτ)))
  let δ : ℝ := min (min δ₁ rτ) (r_b / 2)
  let ητ : ℝ := min ητ₁ (r_b / 2)
  let ηψ : ℝ := r_b / 2
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hrτ_pos) (half_pos hr_b_pos)
  have hητ_pos : 0 < ητ := lt_min hητ₁ (half_pos hr_b_pos)
  have hηψ_pos : 0 < ηψ := half_pos hr_b_pos
  have hsub_δ₁ : Set.Ioo (ωStar - δ) (ωStar + δ) ⊆ Set.Ioo (ωStar - δ₁) (ωStar + δ₁) :=
    fun ω hω ↦ ⟨by linarith [hω.1, min_le_left (min δ₁ rτ) (r_b / 2), min_le_left δ₁ rτ],
      by linarith [hω.2, min_le_left (min δ₁ rτ) (r_b / 2), min_le_left δ₁ rτ]⟩
  let ψCurve : ℝ → ℝ := fun ω ↦ Φ (τCurve ω, ω)
  have hτ_in_V : ∀ ω ∈ Set.Ioo (ωStar - δ) (ωStar + δ), (τCurve ω, ω) ∈ V := fun ω hω ↦
    hsub_V ⟨hτC_mem ω (hsub_δ₁ hω), hsub_δ₁ hω⟩
  refine ⟨δ, hδ_pos, ητ, hητ_pos, ηψ, hηψ_pos, τCurve, ψCurve, hτC.mono hsub_δ₁,
    (hΦ_cd.mono hV_U₀).comp ((hτC.mono hsub_δ₁).prodMk contDiffOn_id) hτ_in_V,
    hτC0, by dsimp [ψCurve]; rw [hτC0, hΦ₀], hd1, hd2_ne, fun ω hω ↦ ?_,
    fun τ hτ_in ω hω ψ hψ ↦ ?_⟩
  · refine hrτ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hω.1, min_le_left (min δ₁ rτ) (r_b / 2), min_le_right δ₁ rτ],
      by linarith [hω.2, min_le_left (min δ₁ rτ) (r_b / 2), min_le_right δ₁ rτ]⟩
  · have hbox : (τ, ω, ψ) ∈ Metric.ball (τStar, ωStar, ψStar) r_b := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
        Real.dist_eq, Real.dist_eq, Real.dist_eq]
      dsimp only
      exact ⟨by rw [abs_lt]; constructor <;>
          linarith [hτ_in.1, hτ_in.2, min_le_right ητ₁ (r_b / 2)],
        ⟨by rw [abs_lt]; constructor <;>
          linarith [hω.1, hω.2, min_le_right (min δ₁ rτ) (r_b / 2)],
         by rw [abs_lt]; constructor <;> linarith [hψ.1, hψ.2, show ηψ = r_b / 2 from rfl]⟩⟩
    have hcond_box := hr_b_ball hbox
    have hτ_in₁ : τ ∈ Set.Ioo (τStar - ητ₁) (τStar + ητ₁) :=
      ⟨by linarith [hτ_in.1, min_le_left ητ₁ (r_b / 2)],
       by linarith [hτ_in.2, min_le_left ητ₁ (r_b / 2)]⟩
    have hω_in₁ : ω ∈ Set.Ioo (ωStar - δ₁) (ωStar + δ₁) := hsub_δ₁ hω
    constructor
    · rintro ⟨hF₁_eq, hF₂_eq⟩
      have hψ_eq : Φ (τ, ω) = ψ := hcond_box.2.2.mp hF₂_eq
      have hG_eq : G (τ, ω) = 0 := by simpa [G, F₁, hψ_eq] using hF₁_eq
      have hτ_eq : τ = τCurve ω := (hiff_G τ hτ_in₁ ω hω_in₁).mp hG_eq
      exact ⟨hτ_eq, by dsimp [ψCurve]; rw [← hτ_eq, hψ_eq]⟩
    · rintro ⟨rfl, rfl⟩
      have hG_eq : G (τCurve ω, ω) = 0 := (hiff_G (τCurve ω) hτ_in₁ ω hω_in₁).mpr rfl
      have hF₂_eq : F₂ ((τCurve ω, ω), ψCurve ω) = 0 :=
        (hr_b_ball (a := (τCurve ω, ω, ψStar)) (by
          have hmemV := hτ_in_V ω hω
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff,
            Real.dist_eq, Real.dist_eq, Real.dist_eq]
          dsimp only
          rw [sub_self, abs_zero]
          exact ⟨by rw [abs_lt]; constructor <;> linarith [hmemV.1.1, hmemV.1.2],
            ⟨by rw [abs_lt]; constructor <;> linarith [hmemV.2.1, hmemV.2.2], hr_b_pos⟩⟩)).2.1
      exact ⟨by simpa [G, F₁, ψCurve] using hG_eq, by simpa [F₂, ψCurve] using hF₂_eq⟩

/-- Stability classification along the out-of-phase condition (3) fold branch:
given a smooth branch $\omega \mapsto (\tau(\omega), \psi(\omega))$ near $\omega^*$ with
$\tau(\omega^*) = \tau^* > 0$, $\psi(\omega^*) = \psi^*$, and condition (3) at
$(\tau^*, \omega^*, \psi^*)$:
1. if $a^* b^* > 0$ and $a^* + b^* < 0$, then every state in a neighborhood of $\omega^*$ is
   spectrally unstable with a strictly positive real characteristic root;
2. if $a^* b^* < 0$, $a^* + b^* > 0$, and $\frac{d}{d\omega}(a(\omega) + b(\omega) +
   2\eta(\omega) a(\omega) b(\omega))\big|_{\omega^*} \neq 0$, then one side of $\omega^*$ is
   spectrally stable while the other side is spectrally unstable with a strictly positive real
   characteristic root. -/
theorem bif_condThree_branch_stability {Ω ε τStar ωStar ψStar : ℝ} {H : ℝ → ℝ}
    {τCurve ψCurve : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hΩ : 0 < Ω) (hε : 0 < ε) (hτ : 0 < τStar)
    (hH_c2 : ContDiff ℝ 2 H)
    (hτC : ContDiffOn ℝ 2 τCurve (Set.Ioo (ωStar - δ) (ωStar + δ)))
    (hψC : ContDiffOn ℝ 2 ψCurve (Set.Ioo (ωStar - δ) (ωStar + δ)))
    (hτC0 : τCurve ωStar = τStar) (hψC0 : ψCurve ωStar = ψStar)
    (hcond : IsBifurcationCondThree Ω ε τStar ωStar ψStar H) :
    let ηFn : ℝ → ℝ := fun ω ↦ ε * Ω * τCurve ω
    let aFn : ℝ → ℝ := fun ω ↦ couplingSlopeA Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
    let bFn : ℝ → ℝ := fun ω ↦ couplingSlopeB Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
    let critFn : ℝ → ℝ := fun ω ↦ aFn ω + bFn ω + 2 * ηFn ω * aFn ω * bFn ω
    ((0 < aFn ωStar * bFn ωStar ∧ aFn ωStar + bFn ωStar < 0) →
      ∃ δ₁ ∈ Set.Ioo 0 δ, ∀ ω ∈ Set.Ioo (ωStar - δ₁) (ωStar + δ₁),
        0 < τCurve ω ∧
        ¬ Dynamics.IsSpectrallyStableDelayedPair (aFn ω) (bFn ω) (ηFn ω) ∧
        (∃ x : ℝ, 0 < x ∧ charQuasipoly (aFn ω) (bFn ω) (ηFn ω) (x : ℂ) = 0)) ∧
    ((aFn ωStar * bFn ωStar < 0 ∧ 0 < aFn ωStar + bFn ωStar ∧
        deriv critFn ωStar ≠ 0) →
      ∃ δ₁ ∈ Set.Ioo 0 δ,
        (∀ ω ∈ Set.Ioo (ωStar - δ₁) (ωStar + δ₁), 0 < τCurve ω) ∧
        ((0 < deriv critFn ωStar ∧
          (∀ ω ∈ Set.Ioo (ωStar - δ₁) ωStar,
            ∃ x : ℝ, 0 < x ∧ charQuasipoly (aFn ω) (bFn ω) (ηFn ω) (x : ℂ) = 0) ∧
          (∀ ω ∈ Set.Ioo ωStar (ωStar + δ₁),
            Dynamics.IsSpectrallyStableDelayedPair (aFn ω) (bFn ω) (ηFn ω))) ∨
         (deriv critFn ωStar < 0 ∧
          (∀ ω ∈ Set.Ioo (ωStar - δ₁) ωStar,
            Dynamics.IsSpectrallyStableDelayedPair (aFn ω) (bFn ω) (ηFn ω)) ∧
          (∀ ω ∈ Set.Ioo ωStar (ωStar + δ₁),
            ∃ x : ℝ, 0 < x ∧ charQuasipoly (aFn ω) (bFn ω) (ηFn ω) (x : ℂ) = 0)))) := by
  intro ηFn aFn bFn critFn
  have hIoo : Set.Ioo (ωStar - δ) (ωStar + δ) ∈ 𝓝 ωStar :=
    Ioo_mem_nhds (sub_lt_self ωStar hδ) (lt_add_of_pos_right ωStar hδ)
  have hτ_at : ContDiffAt ℝ 2 τCurve ωStar := hτC.contDiffAt hIoo
  have hψ_at : ContDiffAt ℝ 2 ψCurve ωStar := hψC.contDiffAt hIoo
  have hη_at : ContDiffAt ℝ 2 ηFn ωStar := (contDiffAt_const.mul hτ_at)
  have hθ₁_at : ContDiffAt ℝ 2 (fun ω ↦ ψCurve ω - ω * ηFn ω - Ω * τCurve ω) ωStar :=
    (hψ_at.sub (contDiffAt_id.mul hη_at)).sub (contDiffAt_const.mul hτ_at)
  have hθ₂_at : ContDiffAt ℝ 2 (fun ω ↦ -ψCurve ω - ω * ηFn ω - Ω * τCurve ω) ωStar :=
    (hψ_at.neg.sub (contDiffAt_id.mul hη_at)).sub (contDiffAt_const.mul hτ_at)
  have hdH_cont : Continuous (deriv H) := (hH_c2.of_le (by norm_num)).continuous_deriv_one
  have ha_cont : ContinuousAt aFn ωStar := by
    have hfun : aFn = fun ω ↦ (1 / Ω) * deriv H (ψCurve ω - ω * ηFn ω - Ω * τCurve ω) :=
      funext fun ω ↦ couplingSlopeA_def Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
    rw [hfun]
    exact continuousAt_const.mul (hdH_cont.continuousAt.comp hθ₁_at.continuousAt)
  have hb_cont : ContinuousAt bFn ωStar := by
    have hfun : bFn = fun ω ↦ (1 / Ω) * deriv H (-ψCurve ω - ω * ηFn ω - Ω * τCurve ω) :=
      funext fun ω ↦ couplingSlopeB_def Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
    rw [hfun]
    exact continuousAt_const.mul (hdH_cont.continuousAt.comp hθ₂_at.continuousAt)
  have hτ_cont : ContinuousAt τCurve ωStar := hτ_at.continuousAt
  have hcrit_at : ContDiffAt ℝ 1 critFn ωStar := by
    have hdH_cd : ContDiff ℝ 1 (deriv H) := hH_c2.deriv' (n := 1)
    have ha_cd : ContDiffAt ℝ 1 aFn ωStar := by
      have hfun : aFn = fun ω ↦ (1 / Ω) * deriv H (ψCurve ω - ω * ηFn ω - Ω * τCurve ω) :=
        funext fun ω ↦ couplingSlopeA_def Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
      rw [hfun]
      exact contDiffAt_const.mul
        ((hdH_cd.contDiffAt (n := 1)).comp ωStar (hθ₁_at.of_le (by norm_num)))
    have hb_cd : ContDiffAt ℝ 1 bFn ωStar := by
      have hfun : bFn = fun ω ↦ (1 / Ω) * deriv H (-ψCurve ω - ω * ηFn ω - Ω * τCurve ω) :=
        funext fun ω ↦ couplingSlopeB_def Ω (ηFn ω) (τCurve ω) H ω (ψCurve ω)
      rw [hfun]
      exact contDiffAt_const.mul
        ((hdH_cd.contDiffAt (n := 1)).comp ωStar (hθ₂_at.of_le (by norm_num)))
    exact (ha_cd.add hb_cd).add
      (((contDiffAt_const.mul (hη_at.of_le (by norm_num))).mul ha_cd).mul hb_cd)
  have hcrit0 : critFn ωStar = 0 := by
    obtain ⟨hab_ne, hη_eq⟩ := (isBifurcationCondThree_iff Ω ε τStar ωStar ψStar H).mp hcond
    have hη_val : ηFn ωStar = ε * Ω * τStar := by simp [ηFn, hτC0]
    have ha_eq : aFn ωStar = couplingSlopeA Ω (ε * Ω * τStar) τStar H ωStar ψStar := by
      simp [aFn, ηFn, hτC0, hψC0]
    have hb_eq : bFn ωStar = couplingSlopeB Ω (ε * Ω * τStar) τStar H ωStar ψStar := by
      simp [bFn, ηFn, hτC0, hψC0]
    have hab_star : aFn ωStar * bFn ωStar ≠ 0 := by rw [ha_eq, hb_eq]; exact hab_ne
    have ha0_ne : aFn ωStar ≠ 0 := left_ne_zero_of_mul hab_star
    have hb0_ne : bFn ωStar ≠ 0 := right_ne_zero_of_mul hab_star
    have hη_star : ηFn ωStar = -(aFn ωStar + bFn ωStar) / (2 * aFn ωStar * bFn ωStar) := by
      rw [hη_val, ha_eq, hb_eq]; exact hη_eq
    dsimp [critFn]
    have hmul : ηFn ωStar * (2 * aFn ωStar * bFn ωStar) = -(aFn ωStar + bFn ωStar) := by
      rw [hη_star]
      field_simp
    linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨hab_pos, hadd_neg⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
      (((hτ_cont.eventually (lt_mem_nhds (hτC0.symm ▸ hτ))).and
        ((ha_cont.mul hb_cont).eventually (lt_mem_nhds hab_pos))).and
        ((ha_cont.add hb_cont).eventually (gt_mem_nhds hadd_neg)))
    let δ₁ : ℝ := min (δ / 2) r
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ) hr_pos
    have hδ₁_lt : δ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun ω hω ↦ ?_⟩
    obtain ⟨⟨hτω_pos, hab_ω⟩, hadd_ω⟩ := hr_ball (show ω ∈ Metric.ball ωStar r by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hω.1, min_le_right (δ / 2) r],
        by linarith [hω.2, min_le_right (δ / 2) r]⟩)
    change 0 < aFn ω * bFn ω at hab_ω
    change aFn ω + bFn ω < 0 at hadd_ω
    have hη_pos : 0 < ηFn ω := mul_pos (mul_pos hε hΩ) hτω_pos
    obtain ⟨x, _, hx_pos, hx_root⟩ := prop_3_2_i hη_pos hab_ω hadd_ω
    have hno_stable : ¬ Dynamics.IsSpectrallyStableDelayedPair (aFn ω) (bFn ω) (ηFn ω) := by
      rw [section_3_isSpectrallyStable_iff hη_pos]
      exact fun h ↦ hadd_ω.asymm h.1
    exact ⟨hτω_pos, hno_stable, ⟨x, hx_pos, hx_root⟩⟩
  · rintro ⟨hab_neg, hadd_pos, hdcrit_ne⟩
    let dslopeCrit : ℝ → ℝ := dslope critFn ωStar
    have hds_cont : ContinuousAt dslopeCrit ωStar :=
      continuousAt_dslope_same.mpr (hcrit_at.differentiableAt one_ne_zero)
    have hds_eq : dslopeCrit ωStar = deriv critFn ωStar := by simp [dslopeCrit, dslope_same]
    have hds_sgn : 0 < deriv critFn ωStar * dslopeCrit ωStar := by
      rw [hds_eq]; exact mul_self_pos.mpr hdcrit_ne
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
      ((((hτ_cont.eventually (lt_mem_nhds (hτC0.symm ▸ hτ))).and
        ((ha_cont.mul hb_cont).eventually (gt_mem_nhds hab_neg))).and
        ((ha_cont.add hb_cont).eventually (lt_mem_nhds hadd_pos))).and
        ((continuousAt_const.mul hds_cont).eventually (lt_mem_nhds hds_sgn)))
    let δ₁ : ℝ := min (δ / 2) r
    have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ) hr_pos
    have hδ₁_lt : δ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hball_of_Ioo : ∀ ω ∈ Set.Ioo (ωStar - δ₁) (ωStar + δ₁),
        ω ∈ Metric.ball ωStar r := fun ω hω ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hω.1, min_le_right (δ / 2) r],
        by linarith [hω.2, min_le_right (δ / 2) r]⟩
    have hcrit_fac : ∀ ω : ℝ, critFn ω = (ω - ωStar) * dslopeCrit ω := fun ω ↦ by
      simpa [hcrit0] using (sub_smul_dslope critFn ωStar ω).symm
    refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun ω hω ↦ (hr_ball (hball_of_Ioo ω hω)).1.1.1, ?_⟩
    rcases lt_or_gt_of_ne hdcrit_ne with hdcrit_neg | hdcrit_pos
    · refine Or.inr ⟨hdcrit_neg, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
      · obtain ⟨⟨⟨hτω_pos, _⟩, hadd_ω⟩, _⟩ := hr_ball
          (hball_of_Ioo ω ⟨hω.1, lt_trans hω.2 (lt_add_of_pos_right ωStar hδ₁_pos)⟩)
        change 0 < aFn ω + bFn ω at hadd_ω
        have hds_prod := (hr_ball
          (hball_of_Ioo ω ⟨hω.1, lt_trans hω.2 (lt_add_of_pos_right ωStar hδ₁_pos)⟩)).2
        change 0 < deriv critFn ωStar * dslopeCrit ω at hds_prod
        have hds_neg : dslopeCrit ω < 0 := by nlinarith
        have hcrit_pos : 0 < critFn ω := by
          rw [hcrit_fac]
          exact mul_pos_of_neg_of_neg (sub_neg.mpr hω.2) hds_neg
        exact (section_3_isSpectrallyStable_iff (mul_pos (mul_pos hε hΩ) hτω_pos)).mpr
          ⟨hadd_ω, hcrit_pos⟩
      · obtain ⟨⟨⟨hτω_pos, hab_ω⟩, hadd_ω⟩, hds_prod⟩ := hr_ball
          (hball_of_Ioo ω ⟨lt_trans (sub_lt_self ωStar hδ₁_pos) hω.1, hω.2⟩)
        change aFn ω * bFn ω < 0 at hab_ω
        change 0 < aFn ω + bFn ω at hadd_ω
        change 0 < deriv critFn ωStar * dslopeCrit ω at hds_prod
        have hds_neg : dslopeCrit ω < 0 := by nlinarith
        have hcrit_neg : critFn ω < 0 := by
          rw [hcrit_fac]
          exact mul_neg_of_pos_of_neg (sub_pos.mpr hω.1) hds_neg
        exact prop_3_2_iii (mul_pos (mul_pos hε hΩ) hτω_pos) hab_ω hadd_ω hcrit_neg
    · refine Or.inl ⟨hdcrit_pos, fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
      · obtain ⟨⟨⟨hτω_pos, hab_ω⟩, hadd_ω⟩, hds_prod⟩ := hr_ball
          (hball_of_Ioo ω ⟨hω.1, lt_trans hω.2 (lt_add_of_pos_right ωStar hδ₁_pos)⟩)
        change aFn ω * bFn ω < 0 at hab_ω
        change 0 < aFn ω + bFn ω at hadd_ω
        change 0 < deriv critFn ωStar * dslopeCrit ω at hds_prod
        have hds_pos : 0 < dslopeCrit ω := by nlinarith
        have hcrit_neg : critFn ω < 0 := by
          rw [hcrit_fac]
          exact mul_neg_of_neg_of_pos (sub_neg.mpr hω.2) hds_pos
        exact prop_3_2_iii (mul_pos (mul_pos hε hΩ) hτω_pos) hab_ω hadd_ω hcrit_neg
      · obtain ⟨⟨⟨hτω_pos, _⟩, hadd_ω⟩, hds_prod⟩ := hr_ball
          (hball_of_Ioo ω ⟨lt_trans (sub_lt_self ωStar hδ₁_pos) hω.1, hω.2⟩)
        change 0 < aFn ω + bFn ω at hadd_ω
        change 0 < deriv critFn ωStar * dslopeCrit ω at hds_prod
        have hds_pos : 0 < dslopeCrit ω := by nlinarith
        have hcrit_pos : 0 < critFn ω := by
          rw [hcrit_fac]
          exact mul_pos (sub_pos.mpr hω.1) hds_pos
        exact (section_3_isSpectrallyStable_iff (mul_pos (mul_pos hε hΩ) hτω_pos)).mpr
          ⟨hadd_ω, hcrit_pos⟩

end Papers.arxiv_1910_03435
