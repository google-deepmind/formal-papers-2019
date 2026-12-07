module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Santiago Schnell, "The
   Quasi-Steady-State Approximations revisited: Timescales, small parameters, singularities, and
   normal forms in enzyme kinetic", arXiv:1911.03445 (v3), https://arxiv.org/abs/1911.03445, DOI:
   https://doi.org/10.1016/j.mbs.2020.108339. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.Fenichel.Defs
public import PaperLib.Dynamics.Flow.Fenichel.Persistence
public import Papers.arxiv_1911_03445.Basic
public import Papers.arxiv_1911_03445.MassActionDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scaling Analysis, Critical Manifolds, Fenichel Persistence, and Extended QSSA

Formalization of Sections 2.1--2.5 and 3.1--3.3 of Eilertsen and Schnell (`arXiv:1911.03445v3`):

1. **Initial-layer ODE and rapid-equilibrium solutions
   (`MMParams.initialLayerC`, `MMParams.rQSSAP`)**: exact solutions to Eqs. (9)--
   (10) and Eq. (23).
2. **Dimensionless systems (`MMParams.isMMTrajectory_iff_sbar_cbar_fast`,
   `MMParams.isMMTrajectory_sbar_cbar_slow`, `MMParams.isMMTrajectory_sbar_cbar_tD`)**: exact
   equivalences between `IsMMTrajectory` and the scaled $(\bar{s}, \bar{c})$ systems
   Eqs. (16a)--(16b), Eqs. (17a)--(17b), and
   Eqs. (18a)--(18b), together with the $k_2 = 0$ $s$-nullcline
   Eq. (19).
3. **Standard QSSA GSPT and Fenichel local persistence (`MMParams.sQSSAFastSlowField`,
   `MMParams.isNormallyHyperbolicEquilSet_sQSSACritSet`,
   `MMParams.fenichel_localPersistence_sQSSACritSet`)**: normal hyperbolicity of the critical
   manifold Eq. (44), first-order invariance expansion Eq. (43), and
   persistence of compact segments (such as $\bar{s} \in [0, 1]$) via
   `Dynamics.fenichel_criticalManifold_localPersistence_linearPerturb`.
4. **Extended QSSA invariance equation and fast-fiber Riccati equation
   (`MMParams.extendedQSSASlowDrift`, `MMParams.extendedQSSASlowDrift_eq_dimless`,
   `MMParams.riccatiBase_at_sigma_one`)**: exact first-order slow-manifold approximation
   Eq. (51) (and repaired Eq. (50)), pointwise comparison with Segel--Slemrod's
   Eq. (21), and fast-fiber Riccati base points
   $(\bar{s}^*, \bar{c}^*) = (\sqrt{2} - 1, 2 - \sqrt{2})$ at $\sigma = 1$ Eq. (54).

## Main declarations

* `Papers.arxiv_1911_03445.MMParams.initialLayerC`,
  `Papers.arxiv_1911_03445.MMParams.hasDerivAt_initialLayerC`:
  initial-layer complex transient Eq. (10).
* `Papers.arxiv_1911_03445.MMParams.isMMTrajectory_iff_sbar_cbar_fast`,
  `Papers.arxiv_1911_03445.MMParams.isMMTrajectory_sbar_cbar_slow`:
  dimensionless fast/slow ODEs.
* `Papers.arxiv_1911_03445.MMParams.isNormallyHyperbolicEquilSet_sQSSACritSet`,
  `Papers.arxiv_1911_03445.MMParams.fenichel_localPersistence_sQSSACritSet`:
  sQSSA critical-manifold normal hyperbolicity and local persistence (via
  `Dynamics.fenichel_criticalManifold_localPersistence_linearPerturb`).
* `Papers.arxiv_1911_03445.MMParams.extendedQSSASlowDrift_eq_dimless`,
  `Papers.arxiv_1911_03445.MMParams.riccatiBase_at_sigma_one`:
  extended QSSA invariance reduction and Riccati base points.

## Source correspondence

* Staged manuscript: `sm_6-preprint.tex` (`arXiv:1911.03445v3`).
* Section 2.1--2.5 (Eq. (9), Eq. (10), Eqs. (16a)--(17b),
  Eqs. (18a)--(19), Eq. (23)): initial-layer, dimensionless, and
  rQSSA exponential solutions.
* Section 3.1--3.3 (Eq. (43), Eq. (44), Eq. (47),
  Eq. (51), Eq. (53), Eq. (54)): sQSSA/extended-QSSA GSPT.

## Formalization notes

* Line 881 (Eq. (50) context), line 885 (Eq. (50)), and line 936 contain
  discrepancies treated in `Papers/arxiv_1911_03445/Errata.lean` and
  `README.md#formalization-notes`. Here we formalize the algebraically consistent statements.
-/

public section

namespace Papers.arxiv_1911_03445

open Dynamics Filter Set Topology

/-! ### 1. Planar Graph Submanifold & Normal Hyperbolicity Helper -/

section PlanarGraphHelper

/-- Explicit $1$-dimensional $C^r$ submanifold chart for a graph $\{(x, h(x)) \mid x \in U_0\}$
over an open set $U_0 \subseteq \mathbb{R}$, centered at $(x_0, h(x_0))$. -/
@[expose]
noncomputable def graphOnOpenSubmanifoldChart {r : ℕ∞} {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ r h U₀) {x₀ : ℝ} (hx₀ : x₀ ∈ U₀) :
    SubmanifoldChart r Set.univ {q : ℝ × ℝ | q.1 ∈ U₀ ∧ q.2 = h q.1} 1 (x₀, h x₀) :=
  let φ : (Fin 1 → ℝ) → ℝ × ℝ := fun u ↦ (x₀ + u 0, h (x₀ + u 0))
  let ψ : ℝ × ℝ → (Fin 1 → ℝ) := fun q _ ↦ q.1 - x₀
  let U : Set (Fin 1 → ℝ) := {u | x₀ + u 0 ∈ U₀}
  let W : Set (ℝ × ℝ) := U₀ ×ˢ Set.univ
  have hU_open : IsOpen U :=
    hU₀.preimage (continuous_const.add (continuous_apply 0))
  have hW_open : IsOpen W := hU₀.prod isOpen_univ
  have hφ_cd : ContDiffOn ℝ r φ U := by
    have h1 : ContDiffOn ℝ r (fun u : Fin 1 → ℝ ↦ x₀ + u 0) U :=
      (contDiff_const.add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff).contDiffOn
    exact h1.prodMk (hh.comp h1 fun _ hu ↦ hu)
  have hψ_cd : ContDiffOn ℝ r ψ W := by
    have h1 : ContDiff ℝ r (fun q : ℝ × ℝ ↦ q.1 - x₀) := contDiff_fst.sub contDiff_const
    exact (contDiff_pi.mpr fun _ ↦ h1).contDiffOn
  { U := U
    W := W
    φ := φ
    ψ := ψ
    isOpen_U := hU_open
    zero_mem_U := by simpa [U] using hx₀
    isOpen_W := hW_open
    center_mem_W := ⟨hx₀, mem_univ _⟩
    W_subset := subset_univ _
    contDiffOn_φ := hφ_cd
    φ_zero := by simp [φ]
    contDiffOn_ψ := hψ_cd
    ψ_center := by ext i; simp [ψ]
    image_φ := by
      ext ⟨x, y⟩
      simp only [mem_image, mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_univ, and_true,
        U, W, φ]
      constructor
      · rintro ⟨u, huU, hxy⟩
        have hx : x₀ + u 0 = x := congrArg Prod.fst hxy
        have hy : h (x₀ + u 0) = y := congrArg Prod.snd hxy
        rw [hx] at huU hy
        exact ⟨⟨huU, hy.symm⟩, huU⟩
      · rintro ⟨⟨hxU, hy⟩, -⟩
        refine ⟨fun _ ↦ x - x₀, by simpa using hxU, ?_⟩
        ext <;> simp [hy]
    left_inv := fun u _ ↦ by ext i; fin_cases i; simp [φ, ψ]
    right_inv := fun ⟨x, y⟩ ⟨⟨_, hy⟩, _⟩ ↦ by
      have hy' : y = h x := hy
      ext <;> simp [φ, ψ, hy'] }

/-- A $C^r$ graph $\{(x, h(x)) \mid x \in U_0\} \subseteq \mathbb{R} \times \mathbb{R}$ over an
open subset $U_0 \subseteq \mathbb{R}$ is a $1$-dimensional $C^r$ submanifold of $\mathbb{R}^2$. -/
theorem isCkSubmanifold_graph_on_open {r : ℕ∞} (hr : 1 ≤ r) {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ r h U₀) :
    IsCkSubmanifold r Set.univ {q : ℝ × ℝ | q.1 ∈ U₀ ∧ q.2 = h q.1} 1 := by
  refine ⟨hr, subset_univ _, ?_⟩
  rintro ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩
  change y₀ = h x₀ at hy₀
  subst hy₀
  exact ⟨graphOnOpenSubmanifoldChart hU₀ hh hx₀⟩

private lemma complexifiedSpectrum_vertical_scale_subset {a : ℝ} :
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap
    let N : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inr ℝ ℝ ℝ)
    let hN : ∀ w ∈ N, L w ∈ N := by
      rintro _ ⟨y, rfl⟩
      exact ⟨a * y, by ext <;> simp [L]⟩
    complexifiedSpectrum (L.restrict hN) ⊆ {(a : ℂ)} := by
  intro L N hN
  let e : ↥N ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.1.2
      invFun := fun r ↦ ⟨(0, r), ⟨r, rfl⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨r, hr⟩⟩ ↦ by
        rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e.conj (L.restrict hN) = (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    ext
    simp [e, L]
  rw [← complexifiedSpectrum_conj e, hconj]
  intro z hz
  rw [mem_complexifiedSpectrum_iff, spectrum.mem_iff] at hz
  have hbc : (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).baseChange ℂ =
      algebraMap ℂ (Module.End ℂ (TensorProduct ℝ ℂ ℝ)) (a : ℂ) := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      change c ⊗ₜ[ℝ] (a • x) = (a : ℂ) • (c ⊗ₜ[ℝ] x)
      rw [TensorProduct.tmul_smul, ← algebraMap_smul ℂ a (c ⊗ₜ[ℝ] x)]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
  rw [hbc, ← map_sub] at hz
  by_contra hne
  have hnz : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hne
  exact hz (IsUnit.map _ hnz.isUnit)

/-- **Planar Tikhonov Graph Criterion for Normal Hyperbolicity**: if $F(x, y) = (0, g(x, y))$ on
$\mathbb{R}^2$, $h \in C^1(U_0)$ satisfies $g(x, h(x)) = 0$ on open $U_0 \subseteq \mathbb{R}$,
and $\partial_y g(x, h(x)) \neq 0$ for all $x \in U_0$, then the graph
$\{(x, h(x)) \mid x \in U_0\}$ is a $1$-dimensional normally hyperbolic equilibrium submanifold for
$F$. -/
theorem isNormallyHyperbolicEquilSet_tikhonov_graph
    {g : ℝ → ℝ → ℝ} {U₀ : Set ℝ} (hU₀ : IsOpen U₀)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h U₀)
    (hg_smooth : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ g q.1 q.2) (U₀ ×ˢ Set.univ))
    (hg0 : ∀ x ∈ U₀, g x (h x) = 0)
    (hgy : ∀ x ∈ U₀, ∃ a : ℝ, a ≠ 0 ∧ HasDerivAt (g x) a (h x)) :
    IsNormallyHyperbolicEquilSet (fun q : ℝ × ℝ ↦ (0, g q.1 q.2))
      {q : ℝ × ℝ | q.1 ∈ U₀ ∧ q.2 = h q.1} 1 := by
  let F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (0, g q.1 q.2)
  let M : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ U₀ ∧ q.2 = h q.1}
  have hM_sub : IsCkSubmanifold 1 Set.univ M 1 :=
    isCkSubmanifold_graph_on_open le_rfl hU₀ hh
  have hF_diff : ∀ q ∈ M, F q = 0 ∧ DifferentiableAt ℝ F q := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change y = h x at hy
    subst hy
    have hq_mem : (x, h x) ∈ U₀ ×ˢ Set.univ := ⟨hx, mem_univ _⟩
    have hg_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ g q.1 q.2) (x, h x) :=
      (hg_smooth.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds hq_mem)).differentiableAt one_ne_zero
    exact ⟨by simp [F, hg0 x hx], (differentiableAt_const (0 : ℝ)).prodMk hg_diff⟩
  refine ⟨hM_sub, hF_diff, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change y = h x at hy
  subst hy
  obtain ⟨a, ha0, hga⟩ := hgy x hx
  have hh_diff : DifferentiableAt ℝ h x :=
    (hh.contDiffAt (hU₀.mem_nhds hx)).differentiableAt one_ne_zero
  let c := graphOnOpenSubmanifoldChart hU₀ hh hx
  let T := geomTangentSubspace (1 : WithTop ℕ∞) M (x, h x)
  let N : Submodule ℝ (ℝ × ℝ) := LinearMap.range (LinearMap.inr ℝ ℝ ℝ)
  have hT_eq : T = LinearMap.range (fderiv ℝ c.φ 0).toLinearMap :=
    c.geomTangentSubspace_eq_range_fderiv_φ le_rfl
  have hφ_deriv : HasFDerivAt c.φ
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).prod
        ((deriv h x) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)) 0 := by
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have h1 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ x + u 0) p₀ 0 :=
      ((hasFDerivAt_const x (0 : Fin 1 → ℝ)).add p₀.hasFDerivAt).congr_fderiv (zero_add _)
    have h2 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ h (x + u 0)) ((deriv h x) • p₀) 0 := by
      have hh0 : HasDerivAt h (deriv h x) (x + (0 : Fin 1 → ℝ) 0) := by
        simpa using hh_diff.hasDerivAt
      simpa [Function.comp_def, smul_eq_mul] using hh0.comp_hasFDerivAt 0 h1
    exact h1.prodMk h2
  have hT_disj : Disjoint T N := by
    rw [Submodule.disjoint_def]
    rintro ⟨w₁, w₂⟩ hwT ⟨y', hy'⟩
    rw [hT_eq, LinearMap.mem_range] at hwT
    rcases hwT with ⟨u, hu⟩
    rw [hφ_deriv.fderiv] at hu
    have hfst_u : u 0 = w₁ := congrArg Prod.fst hu
    have hfst_y : (0 : ℝ) = w₁ := congrArg Prod.fst hy'
    have hu0 : u = 0 := by
      ext i
      fin_cases i
      exact hfst_u.trans hfst_y.symm
    rw [← hu, hu0, map_zero]
  have hT_fin : Module.finrank ℝ T = 1 := c.finrank_geomTangentSubspace le_rfl
  have hN_fin : Module.finrank ℝ N = 1 := by
    have heq : N = LinearMap.range (LinearMap.inr ℝ ℝ ℝ) := rfl
    rw [heq, LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_self]
  have hTN_sup : T ⊔ N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T N
    rw [disjoint_iff.mp hT_disj, finrank_bot, add_zero, hT_fin, hN_fin] at hsum
    have hE : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    linarith
  have hcomp : IsCompl T N := ⟨hT_disj, codisjoint_iff.mpr hTN_sup⟩
  have hf_snd : ∀ v : ℝ, (fderiv ℝ F (x, h x)) (0, v) = (0, a * v) := fun v ↦ by
    have hF_diff_at : HasFDerivAt F (fderiv ℝ F (x, h x)) (x, h x) :=
      (hF_diff (x, h x) ⟨hx, rfl⟩).2.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (x, h x) + t • (0, v)) (0, v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), v)).const_add (x, h x)
    have hcomp_d : HasDerivAt (fun t : ℝ ↦ F ((x, h x) + t • (0, v)))
        ((fderiv ℝ F (x, h x)) (0, v)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (by simpa using hF_diff_at) hline
    have hline_g : HasDerivAt (fun t : ℝ ↦ g x (h x + t * v)) (a * v) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ h x + t * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add (h x)
      have hga' : HasDerivAt (g x) a (h x + (0 : ℝ) * v) := by simpa using hga
      exact (hga'.scomp (0 : ℝ) hlin).congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hpair : HasDerivAt (fun t : ℝ ↦ F ((x, h x) + t • (0, v))) (0, a * v) 0 := by
      have heq : (fun t : ℝ ↦ F ((x, h x) + t • (0, v))) = fun t ↦ (0, g x (h x + t * v)) := by
        ext t <;> simp [F, smul_eq_mul]
      rw [heq]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hline_g
    exact hcomp_d.unique hpair
  have hN_inv : ∀ w ∈ N, (fderiv ℝ F (x, h x)).toLinearMap w ∈ N := by
    rintro _ ⟨v, rfl⟩
    exact ⟨a * v, (hf_snd v).symm⟩
  refine ⟨N, hcomp, hN_inv, fun z hz ↦ ?_⟩
  let L₀ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →ₗ[ℝ] ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ).toLinearMap
  have hL₀ : ∀ w ∈ N, L₀ w ∈ N := by
    rintro _ ⟨v, rfl⟩
    exact ⟨a * v, by ext <;> simp [L₀]⟩
  have hrest : (fderiv ℝ F (x, h x)).toLinearMap.restrict hN_inv = L₀.restrict hL₀ := by
    ext ⟨w, hw⟩
    · rcases hw with ⟨v, rfl⟩
      exact congrArg Prod.fst (hf_snd v)
    · rcases hw with ⟨v, rfl⟩
      exact congrArg Prod.snd (hf_snd v)
  rw [hrest] at hz
  have hsub := complexifiedSpectrum_vertical_scale_subset (a := a) hz
  rw [mem_singleton_iff.mp hsub]
  simpa using ha0

end PlanarGraphHelper

namespace MMParams

/-! ### 2. Initial-Layer Solution, Rapid-Equilibrium Solution, and Scaled Systems -/

section InitialLayerAndScaled

variable (P : MMParams)

/-- Initial-layer linear approximation Eq. (10) to complex accumulation:
$c_{\mathrm{init}}(t) = \varepsilon_{SS} s_0 (1 - e^{-t/t_C})$. -/
@[expose]
noncomputable def initialLayerC (t : ℝ) : ℝ :=
  P.epsSS * P.s₀ * (1 - Real.exp (-t / P.tC))

lemma initialLayerC_def (t : ℝ) :
    P.initialLayerC t = P.epsSS * P.s₀ * (1 - Real.exp (-t / P.tC)) :=
  rfl

@[simp]
theorem initialLayerC_zero : P.initialLayerC 0 = 0 := by
  simp [initialLayerC]

/-- Exact initial-layer linear ODE Eqs. (9)--(10):
$\dot{c}_{\mathrm{init}} = k_1 (e_0 - c_{\mathrm{init}}) s_0 - (k_{-1} + k_2) c_{\mathrm{init}}$. -/
theorem hasDerivAt_initialLayerC (t : ℝ) :
    HasDerivAt P.initialLayerC
      (P.k₁ * (P.e₀ - P.initialLayerC t) * P.s₀ - (P.km₁ + P.k₂) * P.initialLayerC t) t := by
  have htC : P.tC ≠ 0 := P.tC_pos.ne'
  have harg : HasDerivAt (fun u : ℝ ↦ -u / P.tC) (-1 / P.tC) t := by
    simpa [neg_div] using ((hasDerivAt_id t).neg.div_const P.tC)
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u / P.tC))
      ((1 / P.tC) * Real.exp (-t / P.tC)) t := by
    have h := (Real.hasDerivAt_exp (-t / P.tC)).scomp t harg
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub h).congr_deriv (by ring)
  refine (hexp.const_mul (P.epsSS * P.s₀)).congr_deriv ?_
  have hk1KM := P.k₁_mul_KM
  have hsum : P.s₀ + P.KM ≠ 0 := (add_pos P.s₀_pos P.KM_pos).ne'
  have hsum' : P.KM + P.s₀ ≠ 0 := P.KM_add_s₀_pos.ne'
  rw [initialLayerC_def, epsSS_def, tC_def]
  set E := Real.exp (-t / (1 / (P.k₁ * (P.s₀ + P.KM))))
  have heq : (P.e₀ / (P.KM + P.s₀) * P.s₀ * (1 / (1 / (P.k₁ * (P.s₀ + P.KM))) * E)) =
      P.k₁ * (P.e₀ - P.e₀ / (P.KM + P.s₀) * P.s₀ * (1 - E)) * P.s₀ -
        (P.km₁ + P.k₂) * (P.e₀ / (P.KM + P.s₀) * P.s₀ * (1 - E)) := by
    field_simp [P.k₁_pos.ne', hsum, hsum']
    linear_combination -(P.e₀ * P.s₀ * (1 - E)) * hk1KM
  exact heq

/-- Rapid-equilibrium / rQSSA exponential product accumulation (Eq. (23), line 589):
$p_{\mathrm{rQ}}(t) = s_0 (1 - e^{-k_2 t})$. -/
@[expose]
noncomputable def rQSSAP (t : ℝ) : ℝ :=
  P.s₀ * (1 - Real.exp (-P.k₂ * t))

lemma rQSSAP_def (t : ℝ) : P.rQSSAP t = P.s₀ * (1 - Real.exp (-P.k₂ * t)) := rfl

@[simp]
theorem rQSSAP_zero : P.rQSSAP 0 = 0 := by simp [rQSSAP]

theorem hasDerivAt_rQSSAP (t : ℝ) :
    HasDerivAt P.rQSSAP (P.k₂ * (P.s₀ - P.rQSSAP t)) t := by
  have harg : HasDerivAt (fun u : ℝ ↦ -P.k₂ * u) (-P.k₂) t := by
    simpa using (hasDerivAt_id t).const_mul (-P.k₂)
  have hexp : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-P.k₂ * u))
      (P.k₂ * Real.exp (-P.k₂ * t)) t := by
    have h := (Real.hasDerivAt_exp (-P.k₂ * t)).scomp t harg
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub h).congr_deriv (by ring)
  refine (hexp.const_mul P.s₀).congr_deriv ?_
  rw [rQSSAP_def]
  ring

/-- Equivalence between the dimensional $(s, c)$ equations Eqs. (5a)--(5b) and the
dimensionless fast-time $(\bar{s}, \bar{c})$ equations Eqs. (16a)--(16b) with
$\tau = t / t_C$, $\bar{s}(\tau) = s(t_C \tau)/s_0$, and
$\bar{c}(\tau) = c(t_C \tau)/(\varepsilon_{SS} s_0)$. -/
theorem isMMTrajectory_iff_sbar_cbar_fast (s c p : ℝ → ℝ)
    (hp_deriv : ∀ t ≥ 0, HasDerivAt p (P.k₂ * c t) t) :
    IsMMTrajectory P s c p ↔
      ∀ tau ≥ 0,
        let sBar := fun u ↦ s (P.tC * u) / P.s₀
        let cBar := fun u ↦ c (P.tC * u) / (P.epsSS * P.s₀)
        HasDerivAt sBar
          (P.epsSS * (P.mu * cBar tau * sBar tau - sBar tau + P.alpha * P.beta * cBar tau)) tau ∧
        HasDerivAt cBar
          (sBar tau - P.mu * cBar tau * sBar tau - P.beta * cBar tau) tau := by
  have htC : 0 < P.tC := P.tC_pos
  have hs0 : P.s₀ ≠ 0 := P.s₀_pos.ne'
  have heps : P.epsSS ≠ 0 := P.epsSS_pos.ne'
  have hsum : P.KM + P.s₀ ≠ 0 := P.KM_add_s₀_pos.ne'
  have hkm_eq : P.km₁ + P.k₂ = P.k₁ * P.KM := P.k₁_mul_KM.symm
  constructor
  · intro h tau htau
    have ht : 0 ≤ P.tC * tau := mul_nonneg htC.le htau
    have htau_d : HasDerivAt (fun u : ℝ ↦ P.tC * u) P.tC tau := by
      simpa using (hasDerivAt_id tau).const_mul P.tC
    have hs_d := ((h.deriv_s (P.tC * tau) ht).scomp tau htau_d).div_const P.s₀
    have hc_d := ((h.deriv_c (P.tC * tau) ht).scomp tau htau_d).div_const (P.epsSS * P.s₀)
    refine ⟨hs_d.congr_deriv ?_, hc_d.congr_deriv ?_⟩
    · dsimp only
      set S := s (P.tC * tau)
      set C := c (P.tC * tau)
      change P.tC • (-P.k₁ * (P.e₀ - C) * S + P.km₁ * C) / P.s₀ =
        P.epsSS * (P.mu * (C / (P.epsSS * P.s₀)) * (S / P.s₀) - S / P.s₀ +
          P.alpha * P.beta * (C / (P.epsSS * P.s₀)))
      rw [P.mu_eq_div, P.alpha_eq_div, P.beta_eq_div, P.tC_def, P.epsSS_def, add_comm P.s₀ P.KM,
        hkm_eq, smul_eq_mul]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne', hs0, hsum]
      ring
    · dsimp only
      set S := s (P.tC * tau)
      set C := c (P.tC * tau)
      change P.tC • (P.k₁ * (P.e₀ - C) * S - (P.km₁ + P.k₂) * C) / (P.epsSS * P.s₀) =
        S / P.s₀ - P.mu * (C / (P.epsSS * P.s₀)) * (S / P.s₀) - P.beta * (C / (P.epsSS * P.s₀))
      rw [P.mu_eq_div, P.beta_eq_div, P.tC_def, P.epsSS_def, add_comm P.s₀ P.KM, hkm_eq,
        smul_eq_mul]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne', hs0, hsum]
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, hp_deriv⟩
    · have htau : 0 ≤ t / P.tC := div_nonneg ht htC.le
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / P.tC) (1 / P.tC) t := by
        simpa using (hasDerivAt_id t).div_const P.tC
      have hs_d := (((h (t / P.tC) htau).1).scomp t hdiv).const_mul P.s₀
      have hfn : (fun u ↦ P.s₀ * (((fun v ↦ s (P.tC * v) / P.s₀) ∘ fun v ↦ v / P.tC) u)) = s := by
        ext u; dsimp [Function.comp_def]; field_simp [htC.ne', hs0]
      rw [hfn] at hs_d
      refine hs_d.congr_deriv ?_
      have hmul : P.tC * (t / P.tC) = t := mul_div_cancel₀ t htC.ne'
      dsimp only
      rw [hmul, P.mu_eq_div, P.alpha_eq_div, P.beta_eq_div, P.tC_def, P.epsSS_def,
        add_comm P.s₀ P.KM, hkm_eq, smul_eq_mul]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne', hs0, hsum]
      ring
    · have htau : 0 ≤ t / P.tC := div_nonneg ht htC.le
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / P.tC) (1 / P.tC) t := by
        simpa using (hasDerivAt_id t).div_const P.tC
      have hc_d := (((h (t / P.tC) htau).2).scomp t hdiv).const_mul (P.epsSS * P.s₀)
      have hfn : (fun u ↦ (P.epsSS * P.s₀) *
          (((fun v ↦ c (P.tC * v) / (P.epsSS * P.s₀)) ∘ fun v ↦ v / P.tC) u)) = c := by
        ext u; dsimp [Function.comp_def]; field_simp [htC.ne', heps, hs0]
      rw [hfn] at hc_d
      refine hc_d.congr_deriv ?_
      have hmul : P.tC * (t / P.tC) = t := mul_div_cancel₀ t htC.ne'
      dsimp only
      rw [hmul, P.mu_eq_div, P.beta_eq_div, P.tC_def, P.epsSS_def, add_comm P.s₀ P.KM, hkm_eq,
        smul_eq_mul]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', P.e₀_pos.ne', hs0, hsum]

/-- Slow-time system Eqs. (17a)--(17b) with $T = \varepsilon_{SS} \tau$:
$\mathrm{d}\bar{s}/\mathrm{d}T = \mu \bar{c}\bar{s} - \bar{s} + \alpha\beta\bar{c}$ and
$\varepsilon_{SS}\,\mathrm{d}\bar{c}/\mathrm{d}T = \bar{s} - \mu \bar{c}\bar{s} - \beta\bar{c}$. -/
theorem isMMTrajectory_sbar_cbar_slow {s c p : ℝ → ℝ} (h : IsMMTrajectory P s c p) {T : ℝ}
    (hT : 0 ≤ T) :
    let sBar := fun u ↦ s (P.tC * (u / P.epsSS)) / P.s₀
    let cBar := fun u ↦ c (P.tC * (u / P.epsSS)) / (P.epsSS * P.s₀)
    HasDerivAt sBar (P.mu * cBar T * sBar T - sBar T + P.alpha * P.beta * cBar T) T ∧
    HasDerivAt (fun u ↦ P.epsSS * cBar u)
      (sBar T - P.mu * cBar T * sBar T - P.beta * cBar T) T := by
  have heps : P.epsSS ≠ 0 := P.epsSS_pos.ne'
  have htau : 0 ≤ T / P.epsSS := div_nonneg hT P.epsSS_pos.le
  have hfast := (P.isMMTrajectory_iff_sbar_cbar_fast s c p h.deriv_p).mp h (T / P.epsSS) htau
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / P.epsSS) (1 / P.epsSS) T := by
    simpa using (hasDerivAt_id T).div_const P.epsSS
  have hs_d := hfast.1.scomp T hdiv
  have hc_d := (hfast.2.scomp T hdiv).const_mul P.epsSS
  refine ⟨hs_d.congr_deriv ?_, hc_d.congr_deriv ?_⟩
  · dsimp only [Function.comp_def]; rw [smul_eq_mul]; field_simp [heps]
  · dsimp only [Function.comp_def]; rw [smul_eq_mul]; field_simp [heps]

/-- Depletion-timescale system Eqs. (18a)--(18b) with
$\bar{T} = t / t_{\mathcal{D}}$:
$\nu\beta\,\mathrm{d}\bar{s}/\mathrm{d}\bar{T} = \mu\bar{c}\bar{s} - \bar{s} + \alpha\beta\bar{c}$
and $\nu\beta\varepsilon_{SS}\,\mathrm{d}\bar{c}/\mathrm{d}\bar{T} =
\bar{s} - \mu\bar{c}\bar{s} - \beta\bar{c}$. -/
theorem isMMTrajectory_sbar_cbar_tD {s c p : ℝ → ℝ} (h : IsMMTrajectory P s c p) {Tbar : ℝ}
    (hT : 0 ≤ Tbar) :
    let sBar := fun u ↦ s (P.tD * u) / P.s₀
    let cBar := fun u ↦ c (P.tD * u) / (P.epsSS * P.s₀)
    HasDerivAt (fun u ↦ P.nu * P.beta * sBar u)
      (P.mu * cBar Tbar * sBar Tbar - sBar Tbar + P.alpha * P.beta * cBar Tbar) Tbar ∧
    HasDerivAt (fun u ↦ P.nu * P.beta * P.epsSS * cBar u)
      (sBar Tbar - P.mu * cBar Tbar * sBar Tbar - P.beta * cBar Tbar) Tbar := by
  have htD_eq : P.tD = P.tC / (P.nu * P.beta * P.epsSS) := by
    have hk1 := P.k₁_pos.ne'
    have hk2 := P.k₂_pos.ne'
    have he0 := P.e₀_pos.ne'
    have hsum := P.KM_add_s₀_pos.ne'
    have hkm_eq : P.km₁ + P.k₂ = P.k₁ * P.KM := P.k₁_mul_KM.symm
    rw [P.tD_def, P.tC_def, P.nu_def, P.beta_eq_div, P.epsSS_def, P.Vmax_def,
      add_comm P.s₀ P.KM, hkm_eq]
    field_simp [hk1, hk2, he0, hsum, P.KM_pos.ne']
  have hnb_pos : 0 < P.nu * P.beta := mul_pos P.nu_pos P.beta_pos
  have hT_nn : 0 ≤ Tbar / (P.nu * P.beta) := div_nonneg hT hnb_pos.le
  have harg : HasDerivAt (fun u : ℝ ↦ u / (P.nu * P.beta)) (1 / (P.nu * P.beta)) Tbar := by
    simpa using (hasDerivAt_id Tbar).div_const (P.nu * P.beta)
  have hslow := P.isMMTrajectory_sbar_cbar_slow h hT_nn
  have heq_t : ∀ u : ℝ, P.tC * ((u / (P.nu * P.beta)) / P.epsSS) = P.tD * u := fun u ↦ by
    rw [htD_eq]
    have hne : P.nu * P.beta * P.epsSS ≠ 0 := mul_ne_zero hnb_pos.ne' P.epsSS_pos.ne'
    field_simp [hnb_pos.ne', P.epsSS_pos.ne']
  have hs_d := (hslow.1.scomp Tbar harg).const_mul (P.nu * P.beta)
  have hc_d := (hslow.2.scomp Tbar harg).const_mul (P.nu * P.beta)
  have hfn_s : (fun u ↦ P.nu * P.beta * ((fun v ↦ s (P.tC * (v / P.epsSS)) / P.s₀) ∘
      (fun v ↦ v / (P.nu * P.beta))) u) =
      (fun u ↦ P.nu * P.beta * (s (P.tD * u) / P.s₀)) := by
    ext u; dsimp [Function.comp_def]; rw [heq_t]
  have hfn_c :
      (fun u ↦ P.nu * P.beta * ((fun v ↦ P.epsSS * (c (P.tC * (v / P.epsSS)) /
        (P.epsSS * P.s₀))) ∘ (fun v ↦ v / (P.nu * P.beta))) u) =
      (fun u ↦ P.nu * P.beta * P.epsSS * (c (P.tD * u) / (P.epsSS * P.s₀))) := by
    ext u; dsimp [Function.comp_def]; rw [heq_t]; ring
  rw [hfn_s] at hs_d
  rw [hfn_c] at hc_d
  refine ⟨hs_d.congr_deriv ?_, hc_d.congr_deriv ?_⟩
  · dsimp only [Function.comp_def]; rw [smul_eq_mul, heq_t Tbar, ← mul_assoc,
      mul_one_div_cancel hnb_pos.ne', one_mul]
  · dsimp only [Function.comp_def]; rw [smul_eq_mul, heq_t Tbar, ← mul_assoc,
      mul_one_div_cancel hnb_pos.ne', one_mul]

/-- Dimensional $s$-nullcline Eq. (19): when $k_2 = 0$ ($\nu = 0$, $\alpha = 1$), setting
the substrate drift to zero gives $c = e_0 s / (K_S + s)$. -/
theorem sNullcline_eq_iff {k₁ km₁ e₀ s c : ℝ} (hk₁ : 0 < k₁) (hden : 0 < km₁ / k₁ + s) :
    -k₁ * (e₀ - c) * s + km₁ * c = 0 ↔ c = e₀ * s / (km₁ / k₁ + s) := by
  have hk1' := hk₁.ne'
  have hden' := hden.ne'
  rw [eq_div_iff hden']
  have hid : k₁ * (km₁ / k₁) = km₁ := mul_div_cancel₀ _ hk1'
  constructor <;> intro h
  · apply mul_left_cancel₀ hk1'
    calc k₁ * (c * (km₁ / k₁ + s)) = (k₁ * (km₁ / k₁)) * c + k₁ * c * s := by ring
      _ = km₁ * c + k₁ * c * s := by rw [hid]
      _ = k₁ * (e₀ * s) + (-k₁ * (e₀ - c) * s + km₁ * c) := by ring
      _ = k₁ * (e₀ * s) := by rw [h, add_zero]
  · have hmul : k₁ * (c * (km₁ / k₁ + s)) = k₁ * (e₀ * s) := congrArg (k₁ * ·) h
    have hexp : km₁ * c + k₁ * c * s = k₁ * (e₀ * s) := by
      calc km₁ * c + k₁ * c * s = (k₁ * (km₁ / k₁)) * c + k₁ * c * s := by rw [hid]
        _ = k₁ * (c * (km₁ / k₁ + s)) := by ring
        _ = k₁ * (e₀ * s) := hmul
    linarith

end InitialLayerAndScaled

/-! ### 3. Standard QSSA GSPT: Critical Manifold Eq. (44) & Fenichel Persistence -/

section StandardQSSAGSPT

variable (P : MMParams)

/-- Fast-slow vector field Eqs. (16a)--(16b) in $(\bar{s}, \bar{c})$ coordinates
parameterized by $\varepsilon$. -/
@[expose]
noncomputable def sQSSAFastSlowField (eps : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (eps * (P.mu * q.2 * q.1 - q.1 + P.alpha * P.beta * q.2),
    q.1 - P.mu * q.2 * q.1 - P.beta * q.2)

/-- Zeroth-order sQSSA critical nullcline function Eq. (44):
$\bar{c}_0(\bar{s}) = \frac{\bar{s}(1 + \sigma)}{1 + \bar{s}\sigma}$. -/
@[expose]
noncomputable def sQSSACritFn (sBar : ℝ) : ℝ :=
  sBar * (1 + P.sigma) / (1 + sBar * P.sigma)

/-- Critical manifold $\mathcal{M}_0^{\varepsilon_{SS}} = \{(\bar{s}, \bar{c}) \in
(-1/\sigma, \infty) \times \mathbb{R} \mid
\bar{c} = \frac{\bar{s}(1 + \sigma)}{1 + \bar{s}\sigma}\}$
from Eq. (44). -/
@[expose]
def sQSSACritSet : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | -1 / P.sigma < q.1 ∧ q.2 = P.sQSSACritFn q.1}

lemma sQSSACritFn_def (sBar : ℝ) :
    P.sQSSACritFn sBar = sBar * (1 + P.sigma) / (1 + sBar * P.sigma) :=
  rfl

private theorem one_add_mul_sigma_pos {sBar : ℝ} (hs : -1 / P.sigma < sBar) :
    0 < 1 + sBar * P.sigma := by
  have h1 : -1 < sBar * P.sigma := by
    rw [div_lt_iff₀ P.sigma_pos] at hs
    linarith
  linarith

/-- Characterization of equilibria of the fast $\bar{c}$-equation on $\bar{s} > -1/\sigma$. -/
theorem sQSSACrit_zero_iff {sBar cBar : ℝ} (hs : -1 / P.sigma < sBar) :
    sBar - P.mu * cBar * sBar - P.beta * cBar = 0 ↔ cBar = P.sQSSACritFn sBar := by
  have hden : 1 + sBar * P.sigma ≠ 0 := (P.one_add_mul_sigma_pos hs).ne'
  have h1s : 1 + P.sigma ≠ 0 := (by linarith [P.sigma_pos])
  rw [sQSSACritFn_def, P.mu_def, P.beta_def, eq_div_iff hden]
  constructor <;> intro h
  · have h' : (1 + sBar * P.sigma) * cBar = sBar * (1 + P.sigma) := by
      apply mul_right_cancel₀ (inv_ne_zero h1s)
      field_simp [h1s] at h ⊢
      linarith
    linarith
  · field_simp [h1s]
    linarith

theorem contDiffOn_sQSSAFastSlowField (eps : ℝ) :
    ContDiff ℝ 2 (P.sQSSAFastSlowField eps) := by
  unfold sQSSAFastSlowField
  fun_prop

theorem contDiffOn_sQSSACritFn :
    ContDiffOn ℝ 2 P.sQSSACritFn (Ioi (-1 / P.sigma)) := by
  unfold sQSSACritFn
  refine (contDiffOn_id.mul contDiffOn_const).div
    (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const)) ?_
  intro x hx
  exact (P.one_add_mul_sigma_pos hx).ne'

/-- First-order invariance equation solution (Eq. (43), lines 836--840) for the
sQSSA slow manifold $\bar{c} = \bar{c}_0(\bar{s}) + \varepsilon \bar{c}_1(\bar{s}) + \dots$:
gives the exact first-order correction $\bar{c}_1(\bar{s}) =
\frac{\bar{c}_0'(\bar{s}) \, f(\bar{c}_0(\bar{s}), \bar{s})}{-(\mu\bar{s} + \beta)}$ satisfying
$\frac{\partial g}{\partial \bar{c}}(\bar{c}_0(\bar{s}), \bar{s})\,\bar{c}_1(\bar{s}) =
\bar{c}_0'(\bar{s})\,f(\bar{c}_0(\bar{s}), \bar{s})$. -/
@[expose]
noncomputable def sQSSAFirstOrderCorr (sBar : ℝ) : ℝ :=
  (P.beta * P.nu * (1 + P.sigma) * sBar) / ((1 + sBar * P.sigma) ^ 2 * (P.mu * sBar + P.beta) ^ 2)

theorem sQSSA_invariance_first_order {sBar : ℝ} (hs : -1 / P.sigma < sBar) :
    HasDerivAt P.sQSSACritFn ((1 + P.sigma) / (1 + sBar * P.sigma) ^ 2) sBar ∧
    -(P.mu * sBar + P.beta) * P.sQSSAFirstOrderCorr sBar =
      ((1 + P.sigma) / (1 + sBar * P.sigma) ^ 2) *
        (P.mu * P.sQSSACritFn sBar * sBar - sBar + P.alpha * P.beta * P.sQSSACritFn sBar) := by
  have hden : 1 + sBar * P.sigma ≠ 0 := (P.one_add_mul_sigma_pos hs).ne'
  have h1s : 1 + P.sigma ≠ 0 := (by linarith [P.sigma_pos])
  have hmu_beta : P.mu * sBar + P.beta = (1 + sBar * P.sigma) / (1 + P.sigma) := by
    rw [P.mu_def, P.beta_def]; field_simp [h1s]; ring
  have hmb_ne : P.mu * sBar + P.beta ≠ 0 := by
    rw [hmu_beta]
    exact div_ne_zero hden h1s
  refine ⟨?_, ?_⟩
  · have hnum : HasDerivAt (fun x : ℝ ↦ x * (1 + P.sigma)) (1 + P.sigma) sBar := by
      simpa using (hasDerivAt_id sBar).mul_const (1 + P.sigma)
    have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + x * P.sigma) P.sigma sBar := by
      simpa using ((hasDerivAt_id sBar).mul_const P.sigma).const_add 1
    exact (hnum.div hden_d hden).congr_deriv (by field_simp [hden]; ring)
  · have halpha : P.alpha = 1 - P.nu := by linarith [P.alpha_add_nu]
    have hlhs : -(P.mu * sBar + P.beta) * P.sQSSAFirstOrderCorr sBar =
        -(P.nu * (1 + P.sigma) * sBar) / (1 + sBar * P.sigma) ^ 3 := by
      rw [sQSSAFirstOrderCorr, hmu_beta, P.beta_def]
      field_simp [hden, h1s]
    have hrhs_inner :
        P.mu * P.sQSSACritFn sBar * sBar - sBar + P.alpha * P.beta * P.sQSSACritFn sBar =
          -(P.nu * sBar) / (1 + sBar * P.sigma) := by
      rw [sQSSACritFn_def, P.mu_def, P.beta_def, halpha, eq_div_iff hden]
      have h1 : 1 + P.sigma * sBar = 1 + sBar * P.sigma := by ring
      field_simp [hden, h1s]
      rw [h1]
      field_simp [hden]
      ring
    rw [hlhs, hrhs_inner]
    field_simp [hden]

/-- **Normal hyperbolicity of the sQSSA critical manifold Eq. (44)**:
$\mathcal{M}_0^{\varepsilon_{SS}}$ is a $1$-dimensional $C^2$ normally hyperbolic equilibrium
submanifold for `P.sQSSAFastSlowField 0`, with strictly negative transverse eigenvalue
$-(\bar{s}\sigma + 1) / (1 + \sigma) < 0$. -/
theorem isNormallyHyperbolicEquilSet_sQSSACritSet :
    IsNormallyHyperbolicEquilSet (P.sQSSAFastSlowField 0) P.sQSSACritSet 1 := by
  have heq : P.sQSSAFastSlowField 0 =
      fun q : ℝ × ℝ ↦ (0, q.1 - P.mu * q.2 * q.1 - P.beta * q.2) := by
    ext q <;> simp [sQSSAFastSlowField]
  rw [heq]
  have hmain : IsNormallyHyperbolicEquilSet
      (fun q : ℝ × ℝ ↦ (0, q.1 - P.mu * q.2 * q.1 - P.beta * q.2))
      {q : ℝ × ℝ | q.1 ∈ Ioi (-1 / P.sigma) ∧ q.2 = P.sQSSACritFn q.1} 1 := by
    refine isNormallyHyperbolicEquilSet_tikhonov_graph
      (g := fun x y ↦ x - P.mu * y * x - P.beta * y) isOpen_Ioi
      (P.contDiffOn_sQSSACritFn.of_le (by norm_num)) ?_ ?_ ?_
    · change ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ q.1 - P.mu * q.2 * q.1 - P.beta * q.2)
        (Ioi (-1 / P.sigma) ×ˢ Set.univ)
      fun_prop
    · intro x hx
      exact (P.sQSSACrit_zero_iff hx).mpr rfl
    · intro x hx
      refine ⟨-(P.mu * x + P.beta), ?_, ?_⟩
      · have hpos : 0 < P.mu * x + P.beta := by
          have h1s : 0 < 1 + P.sigma := by linarith [P.sigma_pos]
          have hden : 0 < 1 + x * P.sigma := P.one_add_mul_sigma_pos hx
          have heq_m : P.mu * x + P.beta = (1 + x * P.sigma) / (1 + P.sigma) := by
            rw [P.mu_def, P.beta_def]; field_simp [h1s.ne']; ring
          rw [heq_m]
          exact div_pos hden h1s
        linarith
      · have hc : HasDerivAt (fun y : ℝ ↦ x - P.mu * y * x - P.beta * y)
            (-(P.mu * x + P.beta)) (P.sQSSACritFn x) := by
          have h1 : HasDerivAt (fun y : ℝ ↦ x - P.mu * y * x) (-(P.mu * x)) (P.sQSSACritFn x) := by
            have hm : HasDerivAt (fun y : ℝ ↦ P.mu * y * x) (P.mu * x) (P.sQSSACritFn x) := by
              have hm0 := ((hasDerivAt_id (P.sQSSACritFn x)).const_mul P.mu).mul_const x
              exact hm0.congr_deriv (by ring)
            exact ((hasDerivAt_const _ x).fun_sub hm).congr_deriv (by ring)
          have h2 : HasDerivAt (fun y : ℝ ↦ P.beta * y) P.beta (P.sQSSACritFn x) := by
            simpa using (hasDerivAt_id (P.sQSSACritFn x)).const_mul P.beta
          exact (h1.fun_sub h2).congr_deriv (by ring)
        exact hc
  simpa [sQSSACritSet, mem_Ioi] using hmain

/-- **Fenichel Persistence of Compact Segments of the sQSSA Critical Manifold** (Section 3.2):
for any compact interval $[a, b] \subset (-1/\sigma, \infty)$ (for instance the physical
substrate range $[0, 1]$), the compact subset $K = \{(\bar{s}, \bar{c}_0(\bar{s})) \mid \bar{s} \in
[a, b]\}$ of $\mathcal{M}_0^{\varepsilon_{SS}}$ persists for all $|\varepsilon| \le \varepsilon_0$
as a $1$-dimensional $C^2$ locally flow-invariant slow manifold $M'_\varepsilon$ containing a
compact subset $K'_\varepsilon$ $C^2$-diffeomorphic to $K$. -/
theorem fenichel_localPersistence_sQSSACritSet {a b : ℝ} (ha : -1 / P.sigma < a) (hab : a ≤ b) :
    let K : Set (ℝ × ℝ) := (fun sBar ↦ (sBar, P.sQSSACritFn sBar)) '' Icc a b
    let R : ℝ := max |a| |b| * (1 + P.sigma) / (1 + a * P.sigma) + 1
    let Λ : Set (ℝ × ℝ) := Icc (a - (a - (-1 / P.sigma)) / 2) (b + 1) ×ˢ Icc (-R) R
    K ⊆ P.sQSSACritSet ∧
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| ≤ ε₀ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (P.sQSSAFastSlowField ε) ∧
        IsLocallyFlowInvariantSet (P.sQSSAFastSlowField ε) M' ∧
        IsCompact K' ∧
        K'.Nonempty ∧
        Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  intro K R Λ
  have hK_sub : K ⊆ P.sQSSACritSet := by
    rintro _ ⟨sBar, hsBar, rfl⟩
    exact ⟨lt_of_lt_of_le ha hsBar.1, rfl⟩
  refine ⟨hK_sub, ?_⟩
  have hM₀_sub : IsCkSubmanifold 2 Set.univ P.sQSSACritSet 1 := by
    simpa [sQSSACritSet, mem_Ioi] using
      isCkSubmanifold_graph_on_open (by norm_num) isOpen_Ioi P.contDiffOn_sQSSACritFn
  have hK_cont : ContinuousOn (fun sBar ↦ (sBar, P.sQSSACritFn sBar)) (Icc a b) :=
    continuousOn_id.prodMk (P.contDiffOn_sQSSACritFn.continuousOn.mono
      fun sBar hsBar ↦ lt_of_lt_of_le ha hsBar.1)
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn hK_cont
  have hΛ_comp : IsCompact Λ := isCompact_Icc.prod isCompact_Icc
  have hK_int : K ⊆ interior Λ := by
    rintro _ ⟨sBar, hsBar, rfl⟩
    have hint_eq : interior Λ =
        Ioo (a - (a - (-1 / P.sigma)) / 2) (b + 1) ×ˢ Ioo (-R) R := by
      dsimp [Λ]; rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint_eq]
    have hgap : 0 < a - (-1 / P.sigma) := sub_pos.mpr ha
    have hden_a : 0 < 1 + a * P.sigma := P.one_add_mul_sigma_pos ha
    have hden_s : 1 + a * P.sigma ≤ 1 + sBar * P.sigma := by
      nlinarith [P.sigma_pos, hsBar.1]
    have hs_abs : |sBar| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, hsBar.1, le_max_left |a| |b|],
             by linarith [le_abs_self b, hsBar.2, le_max_right |a| |b|]⟩
    have hval_lt : |P.sQSSACritFn sBar| < R := by
      have h1s : 0 ≤ 1 + P.sigma := by linarith [P.sigma_pos]
      have hden_pos : 0 < 1 + sBar * P.sigma := lt_of_lt_of_le hden_a hden_s
      rw [sQSSACritFn_def, abs_div, abs_mul, abs_of_nonneg h1s, abs_of_pos hden_pos]
      have hnum : |sBar| * (1 + P.sigma) ≤ max |a| |b| * (1 + P.sigma) :=
        mul_le_mul_of_nonneg_right hs_abs h1s
      have hfrac : |sBar| * (1 + P.sigma) / (1 + sBar * P.sigma) ≤
          max |a| |b| * (1 + P.sigma) / (1 + a * P.sigma) :=
        (div_le_div_iff₀ hden_pos hden_a).mpr (by nlinarith [mul_nonneg (abs_nonneg sBar) h1s])
      dsimp [R]
      linarith
    exact ⟨⟨by linarith [hsBar.1], by linarith [hsBar.2]⟩, abs_lt.mp hval_lt⟩
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (P.mu * q.2 * q.1 - q.1 + P.alpha * P.beta * q.2, 0)
  have hG_cd : ContDiffOn ℝ 2 G Set.univ := by
    have hcd : ContDiff ℝ 2 G := by unfold G; fun_prop
    exact hcd.contDiffOn
  have hF0_cd : ContDiffOn ℝ 2 (P.sQSSAFastSlowField 0) Set.univ :=
    (P.contDiffOn_sQSSAFastSlowField 0).contDiffOn
  obtain ⟨ε₀, hε₀, hpers⟩ := fenichel_criticalManifold_localPersistence_linearPerturb
    (by norm_num : 1 ≤ (2 : ℕ)) isOpen_univ hΛ_comp (subset_univ _) hF0_cd hG_cd
    hM₀_sub P.isNormallyHyperbolicEquilSet_sQSSACritSet hK_sub hK_comp hK_int
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  have hfield : (fun x ↦ P.sQSSAFastSlowField 0 x + ε • G x) = P.sQSSAFastSlowField ε := by
    ext q <;> simp [sQSSAFastSlowField, G]
  obtain ⟨M', K', h1, h2, h3, h4, h5, ⟨e⟩⟩ := hpers ε hε
  rw [hfield] at h3 h4
  have hK'_ne : K'.Nonempty :=
    let y := e ⟨(a, P.sQSSACritFn a), a, ⟨le_rfl, hab⟩, rfl⟩
    ⟨y.1, y.2⟩
  exact ⟨M', K', h1, h2, h3, h4, h5, hK'_ne, ⟨e⟩⟩

end StandardQSSAGSPT

/-! ### 4. Extended QSSA Invariance Equation & Fast-Fiber Riccati Base Points -/

section ExtendedQSSAGSPT

variable (P : MMParams)

/-- Dimensionless zeroth-order $s$-nullcline Eq. (47):
$\bar{c} = \frac{\bar{s}}{\alpha\beta + \mu\bar{s}}$. -/
@[expose]
noncomputable def sNullDimless (sBar : ℝ) : ℝ :=
  sBar / (P.alpha * P.beta + P.mu * sBar)

lemma sNullDimless_def (sBar : ℝ) :
    P.sNullDimless sBar = sBar / (P.alpha * P.beta + P.mu * sBar) :=
  rfl

/-- At $\bar{c} = \bar{s} / (\alpha\beta + \mu\bar{s})$, the $\bar{s}$-drift vanishes identically,
while the $\bar{c}$-drift equals $-\nu \beta \bar{c}$ (Section 3.3, lines 865--872). -/
theorem sNullDimless_zero_drift {sBar : ℝ} (hden : P.alpha * P.beta + P.mu * sBar ≠ 0) :
    P.mu * P.sNullDimless sBar * sBar - sBar + P.alpha * P.beta * P.sNullDimless sBar = 0 ∧
    sBar - P.mu * P.sNullDimless sBar * sBar - P.beta * P.sNullDimless sBar =
      -P.nu * P.beta * P.sNullDimless sBar := by
  rw [sNullDimless_def]
  have han : P.alpha + P.nu = 1 := P.alpha_add_nu
  have hden' : sBar * P.mu + P.alpha * P.beta ≠ 0 := by rwa [add_comm, mul_comm] at hden
  refine ⟨?_, ?_⟩
  · field_simp [hden, hden']; ring
  · have hα : P.alpha - 1 = -P.nu := by linarith
    have hlhs : sBar - P.mu * (sBar / (P.alpha * P.beta + P.mu * sBar)) * sBar -
        P.beta * (sBar / (P.alpha * P.beta + P.mu * sBar)) =
        (sBar * (P.alpha * P.beta + P.mu * sBar) - P.mu * (sBar * sBar) - P.beta * sBar) /
          (P.alpha * P.beta + P.mu * sBar) := by
      rw [add_comm (P.alpha * P.beta), mul_comm P.mu sBar]
      field_simp [hden']
    have hrhs : -P.nu * P.beta * (sBar / (P.alpha * P.beta + P.mu * sBar)) =
        -(P.nu * P.beta * sBar) / (P.alpha * P.beta + P.mu * sBar) := by
      ring
    rw [hlhs, hrhs]
    congr 1
    calc sBar * (P.alpha * P.beta + P.mu * sBar) - P.mu * (sBar * sBar) - P.beta * sBar
        = sBar * P.beta * (P.alpha - 1) := by ring
      _ = sBar * P.beta * (-P.nu) := by rw [hα]
      _ = -(P.nu * P.beta * sBar) := by ring

/-- Dimensional extended-QSSA slow-manifold drift (Eq. (51), line 893):
$\frac{\mathrm{d}s}{\mathrm{d}t} = -\frac{V s (s + K_S)}{e_0 K_S + (s + K_S)^2}$. -/
@[expose]
noncomputable def extendedQSSASlowDrift (s : ℝ) : ℝ :=
  -P.Vmax * s * (s + P.KS) / (P.e₀ * P.KS + (s + P.KS) ^ 2)

lemma extendedQSSASlowDrift_def (s : ℝ) :
    P.extendedQSSASlowDrift s = -P.Vmax * s * (s + P.KS) / (P.e₀ * P.KS + (s + P.KS) ^ 2) :=
  rfl

/-- Repaired dimensionless extended-QSSA drift (Eq. (50), line 885) in slow time
$T = \varepsilon_{SS} \tau = k_1 e_0 t$ (fixing the printed `2ε` to `ε` and including the
exact $\frac{e_0}{s_0}\theta$ coefficient $\frac{e_0}{K_S + s_0}$). -/
@[expose]
noncomputable def extendedQSSADimlessDrift (sBar : ℝ) : ℝ :=
  P.nuTilde *
    (((sBar - 1) * P.thetaExt + 1) * (P.thetaExt - 1) * sBar) /
    ((sBar - 1) ^ 2 * P.thetaExt ^ 2 +
      (2 * sBar - (P.e₀ / (P.KS + P.s₀)) - 2) * P.thetaExt + (P.e₀ / (P.KS + P.s₀)) + 1)

/-- Exact identity between the dimensionless extended-QSSA drift (repaired Eq. (50)) and
the dimensional slow-manifold equation (51) when $k_{-1} > 0$:
$\frac{1}{k_1 e_0 s_0} \dot{s}_{\kappa}(s_0 \bar{s}) =
\mathrm{extendedQSSADimlessDrift}(\bar{s})$. -/
theorem extendedQSSASlowDrift_eq_dimless (hkm₁ : 0 < P.km₁) (sBar : ℝ) :
    P.extendedQSSASlowDrift (P.s₀ * sBar) / (P.k₁ * P.e₀ * P.s₀) =
      P.extendedQSSADimlessDrift sBar := by
  have hKS_pos : 0 < P.KS := div_pos hkm₁ P.k₁_pos
  have ha_pos : 0 < P.alpha := by
    rw [P.alpha_eq_div]
    exact div_pos hkm₁ P.km₁_add_k₂_pos
  have hden1 : 0 < P.e₀ * P.KS + (P.s₀ * sBar + P.KS) ^ 2 := by positivity [P.e₀_pos]
  have hKS_eq : P.KS = P.alpha * P.KM := by
    rw [P.KS_def, P.KM_def, P.alpha_eq_div]
    have h1 := P.k₁_pos.ne'
    have h2 := P.km₁_add_k₂_pos.ne'
    field_simp
  have htheta_eq : P.thetaExt = P.s₀ / (P.s₀ + P.KS) := by
    rw [P.thetaExt_def, P.sigma_def, hKS_eq]
    have hKM := P.KM_pos.ne'
    have hden_t : P.s₀ + P.alpha * P.KM ≠ 0 := (by linarith [P.s₀_pos, mul_pos ha_pos P.KM_pos])
    field_simp
    ring
  have hKS_s0 : P.KS + P.s₀ ≠ 0 := (add_pos hKS_pos P.s₀_pos).ne'
  have hth_ne : P.s₀ + P.KS ≠ 0 := (add_pos P.s₀_pos hKS_pos).ne'
  have hden2 :
      (sBar - 1) ^ 2 * P.thetaExt ^ 2 +
        (2 * sBar - P.e₀ / (P.KS + P.s₀) - 2) * P.thetaExt +
        P.e₀ / (P.KS + P.s₀) + 1 =
      (P.e₀ * P.KS + (P.s₀ * sBar + P.KS) ^ 2) / (P.s₀ + P.KS) ^ 2 := by
    rw [htheta_eq]
    field_simp [hth_ne, hKS_s0]
    ring
  have hf1 : (sBar - 1) * P.thetaExt + 1 = (P.s₀ * sBar + P.KS) / (P.s₀ + P.KS) := by
    rw [htheta_eq]; field_simp [hth_ne]; ring
  have hf2 : P.thetaExt - 1 = -P.KS / (P.s₀ + P.KS) := by
    rw [htheta_eq]; field_simp [hth_ne]; ring
  have hnum_lhs : -P.Vmax * (P.s₀ * sBar) * (P.s₀ * sBar + P.KS) / (P.k₁ * P.e₀ * P.s₀) =
      -(P.k₂ / P.k₁) * sBar * (P.s₀ * sBar + P.KS) := by
    rw [P.Vmax_def]
    field_simp [P.k₁_pos.ne', P.e₀_pos.ne', P.s₀_pos.ne']
  have hnum_rhs :
      P.nuTilde * (((sBar - 1) * P.thetaExt + 1) * (P.thetaExt - 1) * sBar) *
          (P.s₀ + P.KS) ^ 2 =
        -(P.k₂ / P.k₁) * sBar * (P.s₀ * sBar + P.KS) := by
    rw [hf1, hf2, P.nuTilde_def]
    have hk1_ks : P.k₁ * P.KS = P.km₁ := P.k₁_mul_KS
    rw [← hk1_ks]
    field_simp [P.k₁_pos.ne', hKS_pos.ne', hth_ne]
  rw [extendedQSSASlowDrift, extendedQSSADimlessDrift, hden2, div_div, mul_comm (P.e₀ * P.KS + _),
    ← div_div, hnum_lhs, div_div_eq_mul_div, hnum_rhs]

/-- Exact pointwise characterization of when the first-order extended-QSSA slow-manifold drift
Eq. (51) coincides with the sQSSA Michaelis--Menten drift $-V s / (K_M + s)$ for
$s > 0$: equality holds at most at the unique positive value where
$(s + K_S)(k_2/k_1) = e_0 K_S$. -/
theorem extendedQSSASlowDrift_eq_neg_michaelisMentenRate_iff {s : ℝ} (hs : 0 < s) :
    P.extendedQSSASlowDrift s = -P.michaelisMentenRate s ↔
      (s + P.KS) * (P.k₂ / P.k₁) = P.e₀ * P.KS := by
  have hden1 : 0 < P.e₀ * P.KS + (s + P.KS) ^ 2 := by
    have hKS : 0 ≤ P.KS := P.KS_nonneg
    positivity [P.e₀_pos]
  have hden2 : 0 < P.KM + s := add_pos P.KM_pos hs
  have hV_s : P.Vmax * s ≠ 0 := (mul_pos P.Vmax_pos hs).ne'
  have hKM_sub : P.KM - P.KS = P.k₂ / P.k₁ := by
    rw [P.KM_def, P.KS_def]
    field_simp [P.k₁_pos.ne']
    ring
  rw [extendedQSSASlowDrift, michaelisMentenRate_def]
  rw [show -(P.Vmax * s / (P.KM + s)) = (-P.Vmax * s) / (P.KM + s) by ring]
  rw [div_eq_div_iff hden1.ne' hden2.ne']
  constructor
  · intro heq
    have hpoly : (s + P.KS) * (P.KM + s) = P.e₀ * P.KS + (s + P.KS) ^ 2 := by
      apply mul_left_cancel₀ hV_s
      linarith
    rw [← hKM_sub]
    linarith
  · intro hzero
    rw [← hKM_sub] at hzero
    have hpoly : (s + P.KS) * (P.KM + s) = P.e₀ * P.KS + (s + P.KS) ^ 2 := by linarith
    calc (-P.Vmax * s * (s + P.KS)) * (P.KM + s)
        = -(P.Vmax * s) * ((s + P.KS) * (P.KM + s)) := by ring
      _ = -(P.Vmax * s) * (P.e₀ * P.KS + (s + P.KS) ^ 2) := by rw [hpoly]
      _ = (-P.Vmax * s) * (P.e₀ * P.KS + (s + P.KS) ^ 2) := by ring

/-- **Extended QSSA vs Segel--Slemrod Eq. (21) discrepancy** (Section 3.3): the first-order
slow-manifold drift Eq. (51) is never identically equal on $(0, \infty)$ to the sQSSA /
Segel--Slemrod Michaelis--Menten drift $-V s / (K_M + s)$. In fact, they can agree at most at a
single positive substrate concentration. -/
theorem extendedQSSASlowDrift_ne_of_ne {s : ℝ} (hs : 0 < s)
    (hne : (s + P.KS) * (P.k₂ / P.k₁) ≠ P.e₀ * P.KS) :
    P.extendedQSSASlowDrift s ≠ -P.michaelisMentenRate s :=
  mt (P.extendedQSSASlowDrift_eq_neg_michaelisMentenRate_iff hs).mp hne

theorem extendedQSSASlowDrift_ne_neg_michaelisMentenRate :
    ¬ Set.EqOn P.extendedQSSASlowDrift (fun s ↦ -P.michaelisMentenRate s) (Set.Ioi 0) := by
  intro heq
  let s₁ : ℝ := P.e₀ * P.KS / (P.k₂ / P.k₁) + 1
  have hs1 : 0 < s₁ := by
    have h1 : 0 ≤ P.e₀ * P.KS / (P.k₂ / P.k₁) :=
      div_nonneg (mul_nonneg P.e₀_pos.le P.KS_nonneg) (div_pos P.k₂_pos P.k₁_pos).le
    dsimp [s₁]
    linarith
  have h1 := (P.extendedQSSASlowDrift_eq_neg_michaelisMentenRate_iff hs1).mp (heq hs1)
  have hpos1 : 0 < P.k₂ / P.k₁ := div_pos P.k₂_pos P.k₁_pos
  have hLHS : P.e₀ * P.KS < (s₁ + P.KS) * (P.k₂ / P.k₁) := by
    dsimp [s₁]
    have hmul : (P.e₀ * P.KS / (P.k₂ / P.k₁)) * (P.k₂ / P.k₁) = P.e₀ * P.KS :=
      div_mul_cancel₀ _ hpos1.ne'
    nlinarith [P.KS_nonneg]
  linarith

/-- Fast-fiber Riccati equation (Eq. (54), line 918) under total-substrate conservation
$\bar{s} + \bar{c} = 1$ (Eq. (53), line 913) at $\nu = 0$ ($\alpha = 1$). -/
theorem fastFiber_riccati_drift {sBar cBar : ℝ} (htot : sBar + cBar = 1) :
    sBar - P.mu * cBar * sBar - P.beta * cBar = 1 - 2 * cBar + P.mu * cBar ^ 2 := by
  have hs : sBar = 1 - cBar := by linarith
  have hb : P.beta = 1 - P.mu := by rw [P.mu_def]; ring
  rw [hs, hb]
  ring

/-- Base point $\bar{c}^* = \frac{2 - \sqrt{4(1 - \mu)}}{2\mu}$ of the zeroth-order fast
fiber (Eq. (54), line 931). -/
@[expose]
noncomputable def riccatiBaseC : ℝ :=
  (2 - Real.sqrt (4 * (1 - P.mu))) / (2 * P.mu)

/-- Slow-variable coordinate $\bar{s}^* = 1 - \bar{c}^*$ of the zeroth-order fast-fiber base
point (Eq. (54), line 931). -/
@[expose]
noncomputable def riccatiBaseS : ℝ :=
  1 - P.riccatiBaseC

theorem riccatiBaseC_eq_root :
    1 - 2 * P.riccatiBaseC + P.mu * P.riccatiBaseC ^ 2 = 0 ∧
    0 < P.riccatiBaseC ∧ P.riccatiBaseC < 1 ∧ 0 < P.riccatiBaseS := by
  have hmu_pos : 0 < P.mu := P.mu_pos
  have hmu_lt : P.mu < 1 := P.mu_lt_one
  have hrad_pos : 0 < 4 * (1 - P.mu) := by linarith
  have hsq : Real.sqrt (4 * (1 - P.mu)) ^ 2 = 4 * (1 - P.mu) := Real.sq_sqrt hrad_pos.le
  have hroot : 1 - 2 * P.riccatiBaseC + P.mu * P.riccatiBaseC ^ 2 = 0 := by
    rw [riccatiBaseC]
    field_simp [hmu_pos.ne']
    nlinarith [hsq]
  have hlt2 : Real.sqrt (4 * (1 - P.mu)) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt hrad_pos.le (by linarith)
  have hpos_c : 0 < P.riccatiBaseC := by
    rw [riccatiBaseC]
    exact div_pos (by linarith) (by positivity)
  have hlt1 : P.riccatiBaseC < 1 := by
    rw [riccatiBaseC, div_lt_one (by positivity)]
    have hgt : 2 - 2 * P.mu < Real.sqrt (4 * (1 - P.mu)) := by
      rcases le_or_gt 0 (2 - 2 * P.mu) with hnn | hneg
      · rw [← Real.sqrt_sq hnn]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        nlinarith [sq_pos_of_pos hmu_pos]
      · exact hneg.trans_le (Real.sqrt_nonneg _)
    linarith
  exact ⟨hroot, hpos_c, hlt1, by rw [riccatiBaseS]; linarith⟩

/-- At $\sigma = 1$ ($\beta = \mu = 1/2$), the Riccati base point (Eq. (54), lines
933--935) equals $(\bar{s}^*, \bar{c}^*) = (\sqrt{2} - 1, 2 - \sqrt{2})$. -/
theorem riccatiBase_at_sigma_one (hσ : P.sigma = 1) :
    P.riccatiBaseC = 2 - Real.sqrt 2 ∧ P.riccatiBaseS = Real.sqrt 2 - 1 := by
  have hmu : P.mu = 1 / 2 := by
    rw [P.mu_def, P.beta_def, hσ]
    norm_num
  have hrad : 4 * (1 - P.mu) = 2 := by rw [hmu]; norm_num
  have hc : P.riccatiBaseC = 2 - Real.sqrt 2 := by
    rw [riccatiBaseC, hrad, hmu]
    ring
  exact ⟨hc, by rw [riccatiBaseS, hc]; ring⟩

/-- Timescale-separation parameter $\varepsilon_T$ is strictly dominated by $\varepsilon_{SS}$,
bounded by $\nu$, and when $\varepsilon_{SS} \ge 1$ strictly dominated by $1/\varepsilon_{SS}$
(Section 2.5, line 707: $\varepsilon_{SS} \ll 1$, $\nu \ll 1$, or $1 \ll \varepsilon_{SS}$ all
imply $\varepsilon_T \ll 1$). -/
theorem epsT_lt_epsSS : P.epsT < P.epsSS := by
  have hlam_s0 : P.lam / P.s₀ < P.epsSS := by
    have hprod : P.lam * P.hPlus 0 = P.e₀ * P.s₀ := by
      simpa using P.hMinus_mul_hPlus 0
    have hsum : P.lam + P.hPlus 0 = P.e₀ + P.KM + P.s₀ := by
      simpa using P.hMinus_add_hPlus 0
    have hhPlus_gt : P.KM + P.s₀ < P.hPlus 0 := by linarith [P.lam_lt_e0]
    have hhPlus_pos : 0 < P.hPlus 0 := by linarith [P.KM_add_s₀_pos]
    rw [P.epsSS_def, div_lt_div_iff₀ P.s₀_pos P.KM_add_s₀_pos]
    calc P.lam * (P.KM + P.s₀) < P.lam * P.hPlus 0 :=
          mul_lt_mul_of_pos_left hhPlus_gt P.lam_pos
      _ = P.e₀ * P.s₀ := hprod
  have hk2_le : P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) < 1 := by
    have hdisc_gt : P.KM ^ 2 < P.nullclineDisc 0 := by
      rw [P.nullclineDisc_def]
      have hpos1 : 0 < 2 * P.KM * (P.e₀ + P.s₀) := by positivity [P.KM_pos, P.e₀_pos, P.s₀_pos]
      have hid : (P.e₀ + P.KM + P.s₀ - 0) ^ 2 - 4 * P.e₀ * (P.s₀ - 0) =
          P.KM ^ 2 + 2 * P.KM * (P.e₀ + P.s₀) + (P.e₀ - P.s₀) ^ 2 := by ring
      linarith [sq_nonneg (P.e₀ - P.s₀)]
    have hKM_lt : P.KM < Real.sqrt (P.nullclineDisc 0) := by
      rw [← Real.sqrt_sq P.KM_pos.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
    have hk2_le_KM : P.k₂ ≤ P.k₁ * P.KM := by
      rw [P.k₁_mul_KM]
      linarith [P.km₁_nonneg]
    have hden_pos : 0 < P.k₁ * Real.sqrt (P.nullclineDisc 0) :=
      mul_pos P.k₁_pos (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0))
    rw [div_lt_one hden_pos]
    exact lt_of_le_of_lt hk2_le_KM (mul_lt_mul_of_pos_left hKM_lt P.k₁_pos)
  have hepsT_eq : P.epsT = (P.lam / P.s₀) * (P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0))) := by
    rw [P.epsT_def, P.tCStar_def, P.tP_def]
    have hs0 := P.s₀_pos.ne'
    have hk2 := P.k₂_pos.ne'
    have hlam := P.lam_pos.ne'
    have hk1 := P.k₁_pos.ne'
    have hsqrt := (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)).ne'
    field_simp
  rw [hepsT_eq]
  have h1 : (P.lam / P.s₀) * (P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0))) < P.lam / P.s₀ := by
    simpa using mul_lt_mul_of_pos_left hk2_le (div_pos P.lam_pos P.s₀_pos)
  exact h1.trans hlam_s0

theorem epsT_le_nu : P.epsT ≤ P.nu := by
  have h1 : P.epsT ≤ P.epsL := P.epsT_le_epsD.trans P.epsD_le_epsL
  have h2 : P.epsL ≤ 1 / (1 + P.kappa) := by
    rw [P.epsL_def]
    have heta : P.eta / (1 + P.eta) ≤ 1 :=
      (div_le_one (by linarith [P.eta_pos])).mpr (by linarith)
    have heps : P.epsBar / (1 + P.epsBar) ≤ 1 :=
      (div_le_one (by linarith [P.epsBar_pos])).mpr (by linarith)
    have hkap_nn : 0 ≤ 1 / (1 + P.kappa) := by positivity [P.kappa_nonneg]
    have heta_nn : 0 ≤ P.eta / (1 + P.eta) := by positivity [P.eta_pos]
    have heps_nn : 0 ≤ P.epsBar / (1 + P.epsBar) := by positivity [P.epsBar_pos]
    calc (P.eta / (1 + P.eta)) * (1 / (1 + P.kappa)) * (P.epsBar / (1 + P.epsBar))
        ≤ 1 * (1 / (1 + P.kappa)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right heta hkap_nn) heps heps_nn (by positivity)
      _ = 1 / (1 + P.kappa) := by ring
  rw [← P.nu_eq_one_div_one_add_kappa] at h2
  exact h1.trans h2

theorem epsT_lt_inv_epsSS (heps : 1 ≤ P.epsSS) : P.epsT < 1 / P.epsSS := by
  have he0_ge : P.KM + P.s₀ ≤ P.e₀ := (one_le_div P.KM_add_s₀_pos).mp heps
  have hs0_lt : P.s₀ < P.e₀ := by linarith [P.KM_pos]
  have hbase_pos : 0 < P.e₀ + P.KM - P.s₀ := by linarith [P.KM_pos]
  have hdisc_gt : (P.e₀ + P.KM - P.s₀) ^ 2 < P.nullclineDisc 0 := by
    rw [P.nullclineDisc_def]
    have h4 : 0 < 4 * P.KM * P.s₀ := by positivity [P.KM_pos, P.s₀_pos]
    have hid : (P.e₀ + P.KM + P.s₀ - 0) ^ 2 - 4 * P.e₀ * (P.s₀ - 0) -
        (P.e₀ + P.KM - P.s₀) ^ 2 = 4 * P.KM * P.s₀ := by ring
    linarith
  have hsqrt_gt : P.e₀ + P.KM - P.s₀ < Real.sqrt (P.nullclineDisc 0) := by
    rw [← Real.sqrt_sq hbase_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_gt
  have hepsT_eq : P.epsT = (P.lam / P.s₀) * (P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0))) := by
    rw [P.epsT_def, P.tCStar_def, P.tP_def]
    have hs0 := P.s₀_pos.ne'
    have hk2 := P.k₂_pos.ne'
    have hlam := P.lam_pos.ne'
    have hk1 := P.k₁_pos.ne'
    have hsqrt := (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)).ne'
    field_simp
  have hlam_le : P.lam / P.s₀ < 1 := (div_lt_one P.s₀_pos).mpr P.lam_lt_s0
  have hk2_le : P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) < P.KM / (P.e₀ + P.KM - P.s₀) := by
    have hk2_le_KM : P.k₂ ≤ P.k₁ * P.KM := by
      rw [P.k₁_mul_KM]
      linarith [P.km₁_nonneg]
    have h1 : P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) ≤
        P.KM / Real.sqrt (P.nullclineDisc 0) := by
      rw [div_le_div_iff₀ (mul_pos P.k₁_pos (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)))
        (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0))]
      nlinarith [Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)]
    have h2 : P.KM / Real.sqrt (P.nullclineDisc 0) < P.KM / (P.e₀ + P.KM - P.s₀) :=
      div_lt_div_of_pos_left P.KM_pos hbase_pos hsqrt_gt
    exact h1.trans_lt h2
  have hfrac_le : P.KM / (P.e₀ + P.KM - P.s₀) ≤ 1 / P.epsSS := by
    rw [P.epsSS_def, one_div_div, div_le_div_iff₀ hbase_pos P.e₀_pos]
    nlinarith [P.KM_pos, P.s₀_pos, hs0_lt]
  rw [hepsT_eq]
  have hpos_r : 0 < P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) :=
    div_pos P.k₂_pos (mul_pos P.k₁_pos (Real.sqrt_pos.mpr (P.nullclineDisc_pos 0)))
  calc (P.lam / P.s₀) * (P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)))
      < 1 * (P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0))) :=
        mul_lt_mul_of_pos_right hlam_le hpos_r
    _ = P.k₂ / (P.k₁ * Real.sqrt (P.nullclineDisc 0)) := one_mul _
    _ < P.KM / (P.e₀ + P.KM - P.s₀) := hk2_le
    _ ≤ 1 / P.epsSS := hfrac_le

end ExtendedQSSAGSPT

end MMParams

end Papers.arxiv_1911_03445
