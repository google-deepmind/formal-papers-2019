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

public import Papers.arxiv_1911_03445.ScalingGSPT

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tikhonov--Fenichel Parameter Manifolds, rQSSA Persistence, and Transcritical Normal Form

Formalization of Sections 4.1--4.3 and 5.1 of Eilertsen and Schnell (`arXiv:1911.03445v3`):

1. **Tikhonov--Fenichel parameter manifolds (`MMParams.rQSSASPField`, `MMParams.sQSSAK1Field`,
   `MMParams.sQSSASPDimlessField`)**: normal hyperbolicity and local Fenichel persistence of
   $s = 0$ for $p > s_0 - e_0$ at $k_{-1} = k_2 = 0$ Eqs. (62a)--(62b), $c = 0$
   at $k_1 = 0$ (repaired Eqs. (65a)--(65b)), and $\bar{p} = 1 - \bar{s}$ on
   $\bar{s} > -1/\sigma$ at $\varepsilon_{SS} = 0$ for the dimensionless $(\bar{s}, \bar{p})$
   system Eqs. (67a)--(67b).
2. **Reverse QSSA in $(\bar{p}, \hat{c})$ coordinates, transcritical singularity, and normal form
   (`rQSSAPCFastField`, `not_isCkSubmanifold_rQSSACritSetOne`, `rQSSATranscritical_normalForm`)**:
   normal hyperbolicity and local persistence of $1 - \hat{c} - \bar{p} = 0$ for $s_0 < e_0$,
   failure of the $e_0 = s_0$ critical set Eq. (93) and $e_0 < s_0$ crossing to be $C^1$
   submanifolds, stability exchange across $\bar{p} = 0$, and exact transformation to the
   transcritical normal form Eq. (97).

## Source correspondence

* Staged manuscript: `sm_6-preprint.tex` (`arXiv:1911.03445v3`).
* Section 4.1--4.3 (Eqs. (62a)--(62b), Eqs. (67a)--(67b)):
  TFP critical manifolds and $(\bar{s}, \bar{p})$ scaling, persistence via
  `MMParams.isNormallyHyperbolicEquilSet_sQSSASPDimless` and
  `MMParams.fenichel_localPersistence_sQSSASPDimless`.
* Section 5.1 (Eq. (93), Eqs. (96a)--(97)): rQSSA
  $(\bar{p}, \hat{c})$ persistence, transcritical singularity, and normal form.

## Formalization notes

* Lines 1181--1182 (Eqs. (65a)--(65b)) contain reversed signs on the linear
  $c$ terms; see `Papers/arxiv_1911_03445/Errata.lean` and `README.md#formalization-notes`.
  Here we formalize the mass-action consistent system.
-/

public section

namespace Papers.arxiv_1911_03445

open Dynamics Filter Set Topology

private lemma complexifiedSpectrum_span_singleton_of_smul
    {v₀ : ℝ × ℝ} (hv₀ : v₀ ≠ 0) {L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)} {a : ℝ}
    (ha : a ≠ 0) (hLv₀ : L v₀ = a • v₀) :
    let N : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₀}
    let hN : ∀ w ∈ N, L w ∈ N := by
      rintro w hw
      rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨a * t, by rw [map_smul, hLv₀, smul_smul, mul_comm]⟩
    (∀ z ∈ complexifiedSpectrum (L.restrict hN), z.re ≠ 0) ∧
      Module.finrank ℝ N = 1 := by
  intro N hN
  refine ⟨fun z hz ↦ ?_, finrank_span_singleton hv₀⟩
  have hsq_pos : 0 < v₀.1 ^ 2 + v₀.2 ^ 2 := by
    by_contra hle
    have hle' : v₀.1 ^ 2 + v₀.2 ^ 2 ≤ 0 := not_lt.mp hle
    have h1 : v₀.1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v₀.1, sq_nonneg v₀.2])
    have h2 : v₀.2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v₀.1, sq_nonneg v₀.2])
    exact hv₀ (Prod.ext h1 h2)
  have hsq_ne : v₀.1 ^ 2 + v₀.2 ^ 2 ≠ 0 := hsq_pos.ne'
  let e : ↥N ≃ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ (v₀.1 * w.1.1 + v₀.2 * w.1.2) / (v₀.1 ^ 2 + v₀.2 ^ 2)
      invFun := fun r ↦ ⟨r • v₀, Submodule.smul_mem _ r (Submodule.subset_span (mem_singleton _))⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hsq_ne]
      right_inv := fun r ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        field_simp [hsq_ne]
      map_add' := fun x y ↦ by
        change (v₀.1 * (x.1.1 + y.1.1) + v₀.2 * (x.1.2 + y.1.2)) / (v₀.1 ^ 2 + v₀.2 ^ 2) =
          (v₀.1 * x.1.1 + v₀.2 * x.1.2) / (v₀.1 ^ 2 + v₀.2 ^ 2) +
            (v₀.1 * y.1.1 + v₀.2 * y.1.2) / (v₀.1 ^ 2 + v₀.2 ^ 2)
        ring
      map_smul' := fun r x ↦ by
        change (v₀.1 * (r * x.1.1) + v₀.2 * (r * x.1.2)) / (v₀.1 ^ 2 + v₀.2 ^ 2) =
          r * ((v₀.1 * x.1.1 + v₀.2 * x.1.2) / (v₀.1 ^ 2 + v₀.2 ^ 2))
        ring }
  have hconj : e.conj (L.restrict hN) = (a • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    ext
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.restrict_apply,
      LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_coe,
      id_eq, smul_eq_mul, mul_one, e]
    change (v₀.1 * (L ((1 : ℝ) • v₀)).1 + v₀.2 * (L ((1 : ℝ) • v₀)).2) /
      (v₀.1 ^ 2 + v₀.2 ^ 2) = a
    rw [one_smul, hLv₀, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
    field_simp [hsq_ne]
  rw [← complexifiedSpectrum_conj e, hconj] at hz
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
  have hz_eq : z = (a : ℂ) := by
    by_contra hne
    exact hz (IsUnit.map _ (sub_ne_zero.mpr hne).isUnit)
  rw [hz_eq]
  simpa using ha

private theorem localPersistence_linearPerturb_nonempty
    {F₀ G : (ℝ × ℝ) → (ℝ × ℝ)} {Ffam : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {M₀ K Λ : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ K)
    (hΛ_comp : IsCompact Λ)
    (hF₀_cd : ContDiff ℝ 2 F₀) (hG_cd : ContDiff ℝ 2 G)
    (hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1)
    (hM₀_nh : IsNormallyHyperbolicEquilSet F₀ M₀ 1)
    (hK_sub : K ⊆ M₀) (hK_comp : IsCompact K) (hK_int : K ⊆ interior Λ)
    (hfield : ∀ eps : ℝ, (fun x ↦ F₀ x + eps • G x) = Ffam eps) :
    ∃ ε₀ > (0 : ℝ), ∀ eps : ℝ, |eps| ≤ ε₀ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (Ffam eps) ∧
        IsLocallyFlowInvariantSet (Ffam eps) M' ∧
        IsCompact K' ∧
        K'.Nonempty ∧
        Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  obtain ⟨ε₀, hε₀, hpers⟩ := fenichel_criticalManifold_localPersistence_linearPerturb
    (by norm_num : 1 ≤ (2 : ℕ)) isOpen_univ hΛ_comp (subset_univ _)
    hF₀_cd.contDiffOn hG_cd.contDiffOn hM₀_sub hM₀_nh hK_sub hK_comp hK_int
  refine ⟨ε₀, hε₀, fun eps heps ↦ ?_⟩
  obtain ⟨M', K', h1, h2, h3, h4, h5, ⟨e⟩⟩ := hpers eps heps
  rw [hfield eps] at h3 h4
  let y := e ⟨x₀, hx₀⟩
  exact ⟨M', K', h1, h2, h3, h4, h5, ⟨y.1, y.2⟩, ⟨e⟩⟩

namespace MMParams

/-! ### 5. Tikhonov--Fenichel Parameter Manifolds (Section 4.1--4.3) -/

section TikhonovFenichelParameters

variable (P : MMParams)

/-- Reverse-QSSA Tikhonov--Fenichel parameter vector field Eqs. (62a)--(62b) in
$(s, p)$ coordinates with perturbation parameters $(\varepsilon_1, \varepsilon_2)$ scaling
$k_{-1} = \varepsilon_1 k_{-1}^\star$ and $k_2 = \varepsilon_2 k_2^\star$. -/
@[expose]
noncomputable def rQSSASPField (eps1 eps2 : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-P.k₁ * (P.e₀ - (P.s₀ - q.1 - q.2)) * q.1 + eps1 * (P.s₀ - q.1 - q.2),
    eps2 * (P.s₀ - q.1 - q.2))

/-- Equivalence between `IsMMTrajectory` with total substrate $s(0)+c(0)+p(0) = s_0$ and the
$(s, p)$ ODE system Eqs. (61a)--(61b) (`P.rQSSASPField P.km₁ P.k₂`). -/
theorem isMMTrajectory_iff_sp_field {s c p : ℝ → ℝ} (hc_def : ∀ t ≥ 0, c t = P.s₀ - s t - p t) :
    IsMMTrajectory P s c p ↔
      (∀ t ≥ 0, HasDerivAt s ((P.rQSSASPField P.km₁ P.k₂ (s t, p t)).1) t) ∧
      (∀ t ≥ 0, HasDerivAt p ((P.rQSSASPField P.km₁ P.k₂ (s t, p t)).2) t) ∧
      (∀ t ≥ 0, HasDerivAt c (P.k₁ * (P.e₀ - c t) * s t - (P.km₁ + P.k₂) * c t) t) := by
  constructor
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, h.deriv_c⟩
    · refine (h.deriv_s t ht).congr_deriv ?_
      simp [rQSSASPField, hc_def t ht]
    · refine (h.deriv_p t ht).congr_deriv ?_
      simp [rQSSASPField, hc_def t ht]
  · rintro ⟨hs, hp, hc⟩
    refine ⟨fun t ht ↦ ?_, hc, fun t ht ↦ ?_⟩
    · refine (hs t ht).congr_deriv ?_
      simp [rQSSASPField, hc_def t ht]
    · refine (hp t ht).congr_deriv ?_
      simp [rQSSASPField, hc_def t ht]

theorem contDiff_rQSSASPField (eps1 eps2 : ℝ) : ContDiff ℝ 2 (P.rQSSASPField eps1 eps2) := by
  unfold rQSSASPField
  fun_prop

/-- **Normal hyperbolicity of the rQSSA $(s, p)$ critical manifold** (Section 4.2, lines
1146--1152): at $\varepsilon_1 = \varepsilon_2 = 0$ ($k_{-1} = k_2 = 0$), the half-line
$\mathcal{M}_0^{(s,p)} = \{(0, p) \mid p > s_0 - e_0\}$ is a $1$-dimensional $C^2$ normally
hyperbolic equilibrium manifold for `P.rQSSASPField 0 0`, with strictly negative transverse
eigenvalue $-k_1 (e_0 - (s_0 - p)) < 0$. (In particular, when $s_0 < e_0$, this holds on all of
$p \ge 0$.) -/
theorem isNormallyHyperbolicEquilSet_rQSSASP :
    IsNormallyHyperbolicEquilSet (P.rQSSASPField 0 0)
      {q : ℝ × ℝ | P.s₀ - P.e₀ < q.2 ∧ q.1 = 0} 1 := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | P.s₀ - P.e₀ < q.2 ∧ q.1 = 0}
  let swap : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let M' : Set (ℝ × ℝ) := {q : ℝ × ℝ | P.s₀ - P.e₀ < q.1 ∧ q.2 = 0}
  let g : ℝ → ℝ → ℝ := fun p s ↦ -P.k₁ * (P.e₀ - (P.s₀ - s - p)) * s
  have hM'_nh : IsNormallyHyperbolicEquilSet (fun q : ℝ × ℝ ↦ (0, g q.1 q.2)) M' 1 := by
    have hmain : IsNormallyHyperbolicEquilSet (fun q : ℝ × ℝ ↦ (0, g q.1 q.2))
        {q : ℝ × ℝ | q.1 ∈ Ioi (P.s₀ - P.e₀) ∧ q.2 = 0} 1 := by
      refine isNormallyHyperbolicEquilSet_tikhonov_graph
        (g := fun p s ↦ -P.k₁ * (P.e₀ - (P.s₀ - s - p)) * s)
        isOpen_Ioi (contDiffOn_const (c := (0 : ℝ))) ?_ ?_ ?_
      · change ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ -P.k₁ * (P.e₀ - (P.s₀ - q.2 - q.1)) * q.2)
          (Ioi (P.s₀ - P.e₀) ×ˢ Set.univ)
        fun_prop
      · intro p _
        simp
      · intro p (hp : P.s₀ - P.e₀ < p)
        refine ⟨-P.k₁ * (P.e₀ - (P.s₀ - p)), ?_, ?_⟩
        · have hpos : 0 < P.e₀ - (P.s₀ - p) := by linarith
          nlinarith [P.k₁_pos]
        · have h1 : HasDerivAt (fun s : ℝ ↦ -P.k₁ * (P.e₀ - (P.s₀ - s - p))) (-P.k₁) 0 := by
            have hlin : HasDerivAt (fun s : ℝ ↦ P.e₀ - (P.s₀ - s - p)) 1 0 := by
              have ha : HasDerivAt (fun s : ℝ ↦ P.s₀ - s - p) (-1) 0 := by
                simpa using ((hasDerivAt_const (0 : ℝ) P.s₀).fun_sub (hasDerivAt_id 0)).sub_const p
              exact ((hasDerivAt_const (0 : ℝ) P.e₀).fun_sub ha).congr_deriv (by ring)
            exact (hlin.const_mul (-P.k₁)).congr_deriv (by ring)
          have hmul : HasDerivAt (fun s : ℝ ↦ -P.k₁ * (P.e₀ - (P.s₀ - s - p)) * s)
              (-P.k₁ * (P.e₀ - (P.s₀ - p))) 0 :=
            (h1.fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
          exact hmul
    simpa [M', mem_Ioi] using hmain
  have hS_eq : S = swap '' M' := by
    ext ⟨s, p⟩
    simp only [S, M', swap, mem_image, Prod.exists, ContinuousLinearEquiv.prodComm_apply,
      Prod.swap_prod_mk, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨p, s, ⟨h1, h2⟩, by simp [h2]⟩
    · rintro ⟨a, b, ⟨h1, h2⟩, rfl, rfl⟩
      exact ⟨h1, h2⟩
  have hF_conj : P.rQSSASPField 0 0 =
      fun q ↦ swap ((fun q' : ℝ × ℝ ↦ (0, g q'.1 q'.2)) (swap.symm q)) := by
    ext q <;> simp [rQSSASPField, g, swap]
  have hM'_sub : IsCkSubmanifold 1 Set.univ M' 1 := by
    simpa [M', mem_Ioi] using isCkSubmanifold_graph_on_open le_rfl isOpen_Ioi contDiffOn_const
  change IsNormallyHyperbolicEquilSet (P.rQSSASPField 0 0) S 1
  rw [hS_eq, hF_conj]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨le_rfl, subset_univ _, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c⟩ := hM'_sub.2.2 q hq
    refine ⟨{
      U := c.U
      W := swap '' c.W
      φ := fun u ↦ swap (c.φ u)
      ψ := fun y ↦ c.ψ (swap.symm y)
      isOpen_U := c.isOpen_U
      zero_mem_U := c.zero_mem_U
      isOpen_W := swap.toHomeomorph.isOpen_image.mpr c.isOpen_W
      center_mem_W := ⟨q, c.center_mem_W, rfl⟩
      W_subset := subset_univ _
      contDiffOn_φ := swap.contDiff.comp_contDiffOn c.contDiffOn_φ
      φ_zero := by simp [c.φ_zero]
      contDiffOn_ψ := c.contDiffOn_ψ.comp swap.symm.contDiff.contDiffOn
        (fun y ⟨z, hz, hy⟩ ↦ by simpa [← hy] using hz)
      ψ_center := by simp [c.ψ_center]
      image_φ := by
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hmem : c.φ u ∈ M' ∩ c.W := by rw [← c.image_φ]; exact ⟨u, hu, rfl⟩
          exact ⟨⟨c.φ u, hmem.1, rfl⟩, ⟨c.φ u, hmem.2, rfl⟩⟩
        · rintro ⟨⟨z, hzM, hz⟩, ⟨w, hwW, hw⟩⟩
          have hzw : z = w := swap.injective (hz.trans hw.symm)
          subst hzw
          have hmem : z ∈ c.φ '' c.U := by rw [c.image_φ]; exact ⟨hzM, hwW⟩
          rcases hmem with ⟨u, hu, hzu⟩
          exact ⟨u, hu, by dsimp; rw [hzu, hz]⟩
      left_inv := fun u hu ↦ by simp [c.left_inv u hu]
      right_inv := fun y ⟨⟨z, hzM, hz⟩, ⟨w, hwW, hw⟩⟩ ↦ by
        have hzw : z = w := swap.injective (hz.trans hw.symm)
        subst hzw
        rw [← hz]
        simp [c.right_inv z ⟨hzM, hwW⟩] }⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hq' := hM'_nh.2.1 q hq
    refine ⟨by simp [hq'.1], ?_⟩
    have hq'' : DifferentiableAt ℝ (fun q' : ℝ × ℝ ↦ ((0 : ℝ), g q'.1 q'.2))
        (swap.symm (swap q)) := by
      simpa using hq'.2
    have hcomp_d : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ ((0 : ℝ), g (swap.symm x).1 (swap.symm x).2))
        (swap q) :=
      hq''.comp (swap q) swap.symm.differentiableAt
    exact swap.differentiableAt.comp (swap q) hcomp_d
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨N, hcomp, hN_inv, hN_spec⟩ := hM'_nh.2.2 q hq
    let F' : ℝ × ℝ → ℝ × ℝ := fun q' ↦ (0, g q'.1 q'.2)
    let T := geomTangentSubspace (1 : WithTop ℕ∞) M' q
    let T' := geomTangentSubspace (1 : WithTop ℕ∞) (swap '' M') (swap q)
    let N' : Submodule ℝ (ℝ × ℝ) := N.map (swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    have hT'_eq : T' = T.map (swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
      have hcv : curveVelocitySet (1 : WithTop ℕ∞) (swap '' M') (swap q) =
          swap '' curveVelocitySet (1 : WithTop ℕ∞) M' q := by
        ext w
        simp only [mem_curveVelocitySet_iff, mem_image]
        constructor
        · rintro ⟨γ, hγ_cd, hγ0, hγM, hγd⟩
          refine ⟨swap.symm w, ⟨fun t ↦ swap.symm (γ t),
            swap.symm.contDiff.comp hγ_cd, by simp [hγ0], ?_, ?_⟩, by simp⟩
          · filter_upwards [hγM] with t ht
            rcases ht with ⟨z, hz, hzt⟩
            simpa [← hzt] using hz
          · exact swap.symm.hasFDerivAt.comp_hasDerivAt 0 hγd
        · rintro ⟨v, ⟨γ, hγ_cd, hγ0, hγM, hγd⟩, rfl⟩
          refine ⟨fun t ↦ swap (γ t), swap.contDiff.comp hγ_cd, by simp [hγ0], ?_, ?_⟩
          · filter_upwards [hγM] with t ht
            exact ⟨γ t, ht, rfl⟩
          · exact swap.hasFDerivAt.comp_hasDerivAt 0 hγd
      change Submodule.span ℝ (curveVelocitySet (1 : WithTop ℕ∞) (swap '' M') (swap q)) =
        Submodule.map (swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
          (Submodule.span ℝ (curveVelocitySet (1 : WithTop ℕ∞) M' q))
      rw [hcv, Submodule.map_span]
      rfl
    have hcomp' : IsCompl T' N' := by
      rw [hT'_eq]
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
        have hvw' : w = v := swap.injective hvw
        have hv0 : v = 0 := Submodule.disjoint_def.mp hcomp.disjoint v hv (hvw' ▸ hw)
        simp [hv0]
      · rw [codisjoint_iff, eq_top_iff]
        rintro y _
        have hy : swap.symm y ∈ T ⊔ N := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hy with ⟨t, ht, n, hn, htn⟩
        refine Submodule.mem_sup.mpr ⟨swap t, ⟨t, ht, rfl⟩, swap n, ⟨n, hn, rfl⟩, ?_⟩
        rw [← map_add, htn]
        simp
    have hfderiv_conj :
        (fderiv ℝ (fun x ↦ swap (F' (swap.symm x))) (swap q)).toLinearMap =
          (swap : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp
            ((fderiv ℝ F' q).toLinearMap.comp (swap.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) := by
      have hF'_diff : DifferentiableAt ℝ F' q := (hM'_nh.2.1 q hq).2
      have h1 : HasFDerivAt (fun x ↦ swap (F' (swap.symm x)))
          (swap.toContinuousLinearMap.comp
            ((fderiv ℝ F' q).comp swap.symm.toContinuousLinearMap)) (swap q) := by
        have hsymm : HasFDerivAt (fun x : ℝ × ℝ ↦ swap.symm x)
            swap.symm.toContinuousLinearMap (swap q) := swap.symm.hasFDerivAt
        have hmid : HasFDerivAt F' (fderiv ℝ F' q) (swap.symm (swap q)) := by
          simpa using hF'_diff.hasFDerivAt
        exact swap.hasFDerivAt.comp (swap q) (hmid.comp (swap q) hsymm)
      ext <;> simp [h1.fderiv]
    have hN'_inv : ∀ w ∈ N',
        (fderiv ℝ (fun x ↦ swap (F' (swap.symm x))) (swap q)).toLinearMap w ∈ N' := by
      rintro _ ⟨v, hv, rfl⟩
      rw [hfderiv_conj]
      refine ⟨(fderiv ℝ F' q).toLinearMap v, hN_inv v hv, ?_⟩
      simp
    refine ⟨N', hcomp', hN'_inv, fun z hz ↦ ?_⟩
    let eN : ↥N ≃ₗ[ℝ] ↥N' :=
      { toFun := fun v ↦ ⟨swap v.1, ⟨v.1, v.2, rfl⟩⟩
        invFun := fun w ↦ ⟨swap.symm w.1, by
          rcases w.2 with ⟨v, hv, hvw⟩
          simpa [← hvw] using hv⟩
        left_inv := fun v ↦ by ext <;> simp
        right_inv := fun w ↦ by ext <;> simp
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
    have hconj : eN.conj ((fderiv ℝ F' q).toLinearMap.restrict hN_inv) =
        (fderiv ℝ (fun x ↦ swap (F' (swap.symm x))) (swap q)).toLinearMap.restrict hN'_inv := by
      ext ⟨w, hw⟩
      · rcases hw with ⟨v, hv, rfl⟩
        simp [eN, hfderiv_conj]
      · rcases hw with ⟨v, hv, rfl⟩
        simp [eN, hfderiv_conj]
    rw [← hconj, complexifiedSpectrum_conj] at hz
    exact hN_spec z hz

/-- **Local Fenichel persistence of the rQSSA $(s, p)$ critical manifold** (Section 4.2,
lines 1146--1156): for any compact product interval $[a, b] \subset (s_0 - e_0, \infty)$ (in
particular $[0, s_0]$ whenever $s_0 < e_0$), the compact critical segment
$K = \{(0, p) \mid p \in [a, b]\}$ persists for all small $(\varepsilon_1, \varepsilon_2)$ as a
$1$-dimensional $C^2$ locally flow-invariant slow manifold $M'$ containing a compact $K'$
subspace $C^2$-diffeomorphic to $K$. -/
theorem fenichel_localPersistence_rQSSASP {a b : ℝ} (ha : P.s₀ - P.e₀ < a) (hab : a ≤ b) :
    let M₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | P.s₀ - P.e₀ < q.2 ∧ q.1 = 0}
    let K : Set (ℝ × ℝ) := (fun p ↦ ((0 : ℝ), p)) '' Icc a b
    let Λ : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (a - (a - (P.s₀ - P.e₀)) / 2) (b + 1)
    K ⊆ M₀ ∧
    ∃ δ > (0 : ℝ), ∀ eps1 eps2 : ℝ, |eps1| ≤ δ → |eps2| ≤ δ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (P.rQSSASPField eps1 eps2) ∧
        IsLocallyFlowInvariantSet (P.rQSSASPField eps1 eps2) M' ∧
        IsCompact K' ∧ K'.Nonempty ∧ Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  intro M₀ K Λ
  have hK_sub : K ⊆ M₀ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨lt_of_lt_of_le ha hp.1, rfl⟩
  refine ⟨hK_sub, ?_⟩
  let swap : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let M'₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ∈ Ioi (P.s₀ - P.e₀) ∧ q.2 = 0}
  have hM'₀_sub : IsCkSubmanifold 2 Set.univ M'₀ 1 :=
    isCkSubmanifold_graph_on_open (by norm_num) isOpen_Ioi contDiffOn_const
  have hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1 := by
    have hM₀_eq : M₀ = swap '' M'₀ := by
      ext ⟨s, p⟩
      simp only [M₀, M'₀, swap, mem_image, Prod.exists, ContinuousLinearEquiv.prodComm_apply,
        Prod.swap_prod_mk, Set.mem_ofPred_eq, mem_Ioi, Prod.mk.injEq]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨p, s, ⟨h1, h2⟩, by simp [h2]⟩
      · rintro ⟨x, y, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨h1, h2⟩
    rw [hM₀_eq]
    refine ⟨by norm_num, subset_univ _, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨c⟩ := hM'₀_sub.2.2 q hq
    refine ⟨{
      U := c.U
      W := swap '' c.W
      φ := fun u ↦ swap (c.φ u)
      ψ := fun y ↦ c.ψ (swap.symm y)
      isOpen_U := c.isOpen_U
      zero_mem_U := c.zero_mem_U
      isOpen_W := swap.toHomeomorph.isOpen_image.mpr c.isOpen_W
      center_mem_W := ⟨q, c.center_mem_W, rfl⟩
      W_subset := subset_univ _
      contDiffOn_φ := swap.contDiff.comp_contDiffOn c.contDiffOn_φ
      φ_zero := by simp [c.φ_zero]
      contDiffOn_ψ := c.contDiffOn_ψ.comp swap.symm.contDiff.contDiffOn
        (fun y ⟨z, hz, hy⟩ ↦ by simpa [← hy] using hz)
      ψ_center := by simp [c.ψ_center]
      image_φ := by
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          have hmem : c.φ u ∈ M'₀ ∩ c.W := by rw [← c.image_φ]; exact ⟨u, hu, rfl⟩
          exact ⟨⟨c.φ u, hmem.1, rfl⟩, ⟨c.φ u, hmem.2, rfl⟩⟩
        · rintro ⟨⟨z, hzM, hz⟩, ⟨w, hwW, hw⟩⟩
          have hzw : z = w := swap.injective (hz.trans hw.symm)
          subst hzw
          have hmem : z ∈ c.φ '' c.U := by rw [c.image_φ]; exact ⟨hzM, hwW⟩
          rcases hmem with ⟨u, hu, hzu⟩
          exact ⟨u, hu, by dsimp; rw [hzu, hz]⟩
      left_inv := fun u hu ↦ by simp [c.left_inv u hu]
      right_inv := fun y ⟨⟨z, hzM, hz⟩, ⟨w, hwW, hw⟩⟩ ↦ by
        have hzw : z = w := swap.injective (hz.trans hw.symm)
        subst hzw
        rw [← hz]
        simp [c.right_inv z ⟨hzM, hwW⟩] }⟩
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_const.prodMk continuousOn_id)
  have hΛ_comp : IsCompact Λ := isCompact_Icc.prod isCompact_Icc
  have hK_int : K ⊆ interior Λ := by
    rintro _ ⟨p, hp, rfl⟩
    have hint : interior Λ =
        Ioo (-1 : ℝ) 1 ×ˢ Ioo (a - (a - (P.s₀ - P.e₀)) / 2) (b + 1) := by
      dsimp [Λ]; rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint]
    have hgap : 0 < a - (P.s₀ - P.e₀) := sub_pos.mpr ha
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩
  obtain ⟨θ, hθ, hpers⟩ := fenichel_criticalManifold_localPersistence_invariantSubmanifold
    (by norm_num : 1 ≤ (2 : ℕ)) isOpen_univ hΛ_comp (subset_univ _)
    (P.contDiff_rQSSASPField 0 0).contDiffOn hM₀_sub P.isNormallyHyperbolicEquilSet_rQSSASP
    hK_sub hK_comp hK_int
  let G₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (P.s₀ - q.1 - q.2, 0)
  let G₂ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (0, P.s₀ - q.1 - q.2)
  have hG₁_cd : ContDiffOn ℝ 1 G₁ Set.univ := by
    have hcd : ContDiff ℝ 1 G₁ := by unfold G₁; fun_prop
    exact hcd.contDiffOn
  have hG₂_cd : ContDiffOn ℝ 1 G₂ Set.univ := by
    have hcd : ContDiff ℝ 1 G₂ := by unfold G₂; fun_prop
    exact hcd.contDiffOn
  have hF₀_cd : ContDiffOn ℝ 1 (P.rQSSASPField 0 0) Set.univ :=
    (P.contDiff_rQSSASPField 0 0).contDiffOn.of_le (by norm_num)
  obtain ⟨C₁, hC₁, hcl₁⟩ := isC1CloseOn_add_smul_of_isCompact hΛ_comp isOpen_univ (subset_univ _)
    hF₀_cd hG₁_cd
  obtain ⟨C₂, hC₂, hcl₂⟩ := isC1CloseOn_add_smul_of_isCompact hΛ_comp isOpen_univ (subset_univ _)
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ × ℝ ↦ (0 : ℝ × ℝ)) Set.univ) hG₂_cd
  refine ⟨θ / (2 * (C₁ + C₂ + 1)), div_pos hθ (by positivity), fun eps1 eps2 he1 he2 ↦ ?_⟩
  have h1 : IsC1CloseOn (P.rQSSASPField 0 0) (fun x ↦ P.rQSSASPField 0 0 x + eps1 • G₁ x) Λ
      (C₁ * |eps1|) := hcl₁ eps1
  have h2 : IsC1CloseOn (fun x ↦ P.rQSSASPField 0 0 x + eps1 • G₁ x)
      (fun x ↦ (P.rQSSASPField 0 0 x + eps1 • G₁ x) + eps2 • G₂ x) Λ (C₂ * |eps2|) := by
    have hraw := hcl₂ eps2
    refine ⟨mul_nonneg hC₂ (abs_nonneg eps2), fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hv := hraw.norm_sub_le hx
      simpa [add_assoc] using hv
    · have hd := hraw.norm_fderiv_sub_le hx
      have hG₂_diff : DifferentiableAt ℝ G₂ x := by unfold G₂; fun_prop
      have hF₁_diff : DifferentiableAt ℝ (fun x ↦ P.rQSSASPField 0 0 x + eps1 • G₁ x) x := by
        unfold rQSSASPField G₁; fun_prop
      have hG₂'_diff : DifferentiableAt ℝ (fun x ↦ eps2 • G₂ x) x :=
        hG₂_diff.const_smul eps2
      have hfd1 : fderiv ℝ (fun y ↦ (P.rQSSASPField 0 0 y + eps1 • G₁ y) + eps2 • G₂ y) x =
          fderiv ℝ (fun y ↦ P.rQSSASPField 0 0 y + eps1 • G₁ y) x +
            fderiv ℝ (fun y ↦ eps2 • G₂ y) x := fderiv_add hF₁_diff hG₂'_diff
      have hfd2 : fderiv ℝ (fun y ↦ (0 : ℝ × ℝ) + eps2 • G₂ y) x =
          fderiv ℝ (fun y ↦ eps2 • G₂ y) x := by
        simp [zero_add]
      rw [hfd1, sub_add_cancel_left]
      rw [hfd2, fderiv_const_apply, zero_sub, norm_neg] at hd
      simpa [norm_neg] using hd
  have htri : IsC1CloseOn (P.rQSSASPField 0 0) (P.rQSSASPField eps1 eps2) Λ
      (C₁ * |eps1| + C₂ * |eps2|) := by
    have hsum := h1.add h2
    have hfield : (fun x ↦ (P.rQSSASPField 0 0 x + eps1 • G₁ x) + eps2 • G₂ x) =
        P.rQSSASPField eps1 eps2 := by
      ext x <;> simp [rQSSASPField, G₁, G₂]
    rwa [hfield] at hsum
  have hclose : IsC1CloseOn (P.rQSSASPField 0 0) (P.rQSSASPField eps1 eps2) Λ θ := by
    refine htri.mono_radius ?_
    have hle1 : C₁ * |eps1| ≤ C₁ * (θ / (2 * (C₁ + C₂ + 1))) :=
      mul_le_mul_of_nonneg_left he1 hC₁
    have hle2 : C₂ * |eps2| ≤ C₂ * (θ / (2 * (C₁ + C₂ + 1))) :=
      mul_le_mul_of_nonneg_left he2 hC₂
    have hsum_le : (C₁ + C₂) * (θ / (2 * (C₁ + C₂ + 1))) ≤ θ / 2 := by
      have hden_pos : 0 < 2 * (C₁ + C₂ + 1) := by positivity
      have hle_c : C₁ + C₂ ≤ C₁ + C₂ + 1 := by linarith
      calc (C₁ + C₂) * (θ / (2 * (C₁ + C₂ + 1)))
          ≤ (C₁ + C₂ + 1) * (θ / (2 * (C₁ + C₂ + 1))) :=
            mul_le_mul_of_nonneg_right hle_c (div_nonneg hθ.le hden_pos.le)
        _ = θ / 2 := by field_simp
    linarith
  obtain ⟨M', K', hM'1, hM'2, hM'3, hM'4, hM'5, ⟨e⟩, -⟩ :=
    hpers (P.rQSSASPField eps1 eps2) (P.contDiff_rQSSASPField eps1 eps2).contDiffOn hclose
  have hK'_ne : K'.Nonempty :=
    let y := e ⟨(0, a), a, ⟨le_rfl, hab⟩, rfl⟩
    ⟨y.1, y.2⟩
  exact ⟨M', K', hM'1, hM'2, hM'3, hM'4, hM'5, hK'_ne, ⟨e⟩⟩

/-- Standard-QSSA Tikhonov--Fenichel vector field (repaired Eqs. (65a)--(65b), lines
1181--1182) with $k_1 = \varepsilon$:
$\dot{s} = -\varepsilon (e_0 - c) s + k_{-1} c$,
$\dot{c} = \varepsilon (e_0 - c) s - (k_{-1} + k_2) c$.
(The source manuscript prints reversed signs on the linear $c$ terms; see `Errata.lean`.) -/
@[expose]
def sQSSAK1Field (eps : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-eps * (P.e₀ - q.2) * q.1 + P.km₁ * q.2,
    eps * (P.e₀ - q.2) * q.1 - (P.km₁ + P.k₂) * q.2)

lemma sQSSAK1Field_def (eps : ℝ) (q : ℝ × ℝ) :
    P.sQSSAK1Field eps q =
      (-eps * (P.e₀ - q.2) * q.1 + P.km₁ * q.2,
        eps * (P.e₀ - q.2) * q.1 - (P.km₁ + P.k₂) * q.2) :=
  rfl

theorem contDiff_sQSSAK1Field (eps : ℝ) : ContDiff ℝ 2 (P.sQSSAK1Field eps) := by
  unfold sQSSAK1Field
  fun_prop

/-- **Normal hyperbolicity of the sQSSA TFP critical manifold $c = 0$** (Section 4.2, lines
1185--1188): at $\varepsilon = 0$ ($k_1 = 0$), the $s$-axis $\{(s, 0) \mid s \in \mathbb{R}\}$ is a
$1$-dimensional $C^2$ normally hyperbolic equilibrium manifold for `P.sQSSAK1Field 0`, with
invariant transverse eigenspace spanned by $(k_{-1}, -(k_{-1} + k_2))$ and strictly negative
eigenvalue $-(k_{-1} + k_2) < 0$. -/
theorem isNormallyHyperbolicEquilSet_sQSSAK1 :
    IsNormallyHyperbolicEquilSet (P.sQSSAK1Field 0)
      (graphSet (fun _ : ℝ ↦ (0 : ℝ))) 1 := by
  let M : Set (ℝ × ℝ) := graphSet (fun _ : ℝ ↦ (0 : ℝ))
  have hM_sub : IsCkSubmanifold 1 Set.univ M 1 :=
    (Module.finrank_self ℝ) ▸ isCkSubmanifold_graphSet le_rfl contDiff_const
  have hF_eq : P.sQSSAK1Field 0 = fun q : ℝ × ℝ ↦ (P.km₁ * q.2, -(P.km₁ + P.k₂) * q.2) := by
    ext q
    · simp [sQSSAK1Field]
    · simp [sQSSAK1Field]; ring
  have hF_diff : ∀ q ∈ M, P.sQSSAK1Field 0 q = 0 ∧ DifferentiableAt ℝ (P.sQSSAK1Field 0) q := by
    rintro ⟨s, c⟩ hc
    rw [mem_graphSet_iff] at hc
    dsimp only at hc
    subst hc
    refine ⟨by simp [sQSSAK1Field], (P.contDiff_sQSSAK1Field 0).differentiable (by decide) _⟩
  refine ⟨hM_sub, hF_diff, ?_⟩
  rintro ⟨s, c⟩ hc
  rw [mem_graphSet_iff] at hc
  dsimp only at hc
  subst hc
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (P.km₁ • LinearMap.snd ℝ ℝ ℝ).prod (-(P.km₁ + P.k₂) • LinearMap.snd ℝ ℝ ℝ)
  have hfderiv : (fderiv ℝ (P.sQSSAK1Field 0) (s, 0)).toLinearMap = L := by
    have hlin : HasFDerivAt (P.sQSSAK1Field 0) L.toContinuousLinearMap (s, 0) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ P.km₁ * q.2)
          (P.km₁ • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul P.km₁
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ -(P.km₁ + P.k₂) * q.2)
          (-(P.km₁ + P.k₂) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_mul (-(P.km₁ + P.k₂))
      have heq_f : P.sQSSAK1Field 0 = fun q : ℝ × ℝ ↦ (P.km₁ * q.2, -(P.km₁ + P.k₂) * q.2) := hF_eq
      rw [heq_f]
      exact h1.prodMk h2
    ext <;> simp [hlin.fderiv, L]
  let T := geomTangentSubspace (1 : WithTop ℕ∞) M (s, 0)
  let v₀ : ℝ × ℝ := (P.km₁, -(P.km₁ + P.k₂))
  let N : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₀}
  have hT_eq : T = LinearMap.range (LinearMap.inl ℝ ℝ ℝ) := by
    have heq : T = LinearMap.range ((ContinuousLinearMap.id ℝ ℝ).prod
        (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) s)).toLinearMap :=
      geomTangentSubspace_graphSet le_rfl contDiff_const s
    rw [heq]
    ext ⟨a, b⟩
    simp
  have hv₀_snd : v₀.2 ≠ 0 := by
    dsimp [v₀]
    linarith [P.km₁_add_k₂_pos]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀_snd (congrArg Prod.snd h)
  have hT_disj : Disjoint T N := by
    rw [Submodule.disjoint_def]
    rintro ⟨w₁, w₂⟩ hwT hwN
    rw [hT_eq, LinearMap.mem_range] at hwT
    rcases hwT with ⟨a, ha⟩
    rw [Submodule.mem_span_singleton] at hwN
    rcases hwN with ⟨t, ht⟩
    have hw2_0 : (0 : ℝ) = w₂ := congrArg Prod.snd ha
    have ht_eq : t * v₀.2 = w₂ := by simpa [smul_eq_mul] using congrArg Prod.snd ht
    have ht0 : t = 0 := mul_eq_zero.mp (by linarith) |>.resolve_right hv₀_snd
    subst ht0
    simpa using ht.symm
  have hLv₀ : L v₀ = -(P.km₁ + P.k₂) • v₀ := by
    ext <;> simp [L, v₀, mul_comm]
  have hspec := complexifiedSpectrum_span_singleton_of_smul hv₀_ne (a := -(P.km₁ + P.k₂))
    (by linarith [P.km₁_add_k₂_pos]) hLv₀
  have hT_fin : Module.finrank ℝ T = 1 := by
    rw [hT_eq, LinearMap.finrank_range_of_inj LinearMap.inl_injective, Module.finrank_self]
  have hTN_sup : T ⊔ N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T N
    rw [disjoint_iff.mp hT_disj, finrank_bot, add_zero, hT_fin, hspec.2] at hsum
    have hE : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    linarith
  have hN_inv : ∀ w ∈ N, (fderiv ℝ (P.sQSSAK1Field 0) (s, 0)).toLinearMap w ∈ N := by
    rw [hfderiv]
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨-(P.km₁ + P.k₂) * t, by rw [map_smul, hLv₀, smul_smul, mul_comm]⟩
  refine ⟨N, ⟨hT_disj, codisjoint_iff.mpr hTN_sup⟩, hN_inv, fun z hz ↦ ?_⟩
  have hrestrict : (fderiv ℝ (P.sQSSAK1Field 0) (s, 0)).toLinearMap.restrict hN_inv =
      L.restrict (fun w hw ↦ by
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        exact Submodule.mem_span_singleton.mpr
          ⟨-(P.km₁ + P.k₂) * t, by rw [map_smul, hLv₀, smul_smul, mul_comm]⟩) := by
    ext ⟨w, hw⟩ <;> simp [hfderiv]
  rw [hrestrict] at hz
  exact hspec.1 z hz

/-- **Local Fenichel persistence of the sQSSA TFP critical manifold $c = 0$** (Section 4.2,
lines 1185--1188): every compact segment $[a, b] \times \{0\}$ persists for small
$k_1 = \varepsilon$ as a $1$-dimensional $C^2$ locally flow-invariant slow manifold. -/
theorem fenichel_localPersistence_sQSSAK1 {a b : ℝ} (hab : a ≤ b) :
    let M₀ : Set (ℝ × ℝ) := graphSet (fun _ : ℝ ↦ (0 : ℝ))
    let K : Set (ℝ × ℝ) := (fun s ↦ (s, (0 : ℝ))) '' Icc a b
    let Λ : Set (ℝ × ℝ) := Icc (a - 1) (b + 1) ×ˢ Icc (-1) 1
    K ⊆ M₀ ∧
    ∃ ε₀ > (0 : ℝ), ∀ eps : ℝ, |eps| ≤ ε₀ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (P.sQSSAK1Field eps) ∧
        IsLocallyFlowInvariantSet (P.sQSSAK1Field eps) M' ∧
        IsCompact K' ∧ K'.Nonempty ∧ Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  intro M₀ K Λ
  have hK_sub : K ⊆ M₀ := by
    rintro _ ⟨s, _, rfl⟩
    exact mem_graphSet_iff.mpr rfl
  refine ⟨hK_sub, ?_⟩
  have hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1 := by
    simpa [M₀, Module.finrank_self] using
      isCkSubmanifold_graphSet (k := 2) (E₁ := ℝ) (E₂ := ℝ) (by norm_num) contDiff_const
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk continuousOn_const)
  have hΛ_comp : IsCompact Λ := isCompact_Icc.prod isCompact_Icc
  have hK_int : K ⊆ interior Λ := by
    rintro _ ⟨s, hs, rfl⟩
    have hint : interior Λ = Ioo (a - 1) (b + 1) ×ˢ Ioo (-1 : ℝ) 1 := by
      dsimp [Λ]; rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by norm_num, by norm_num⟩⟩
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-(P.e₀ - q.2) * q.1, (P.e₀ - q.2) * q.1)
  have hG_cd : ContDiff ℝ 2 G := by unfold G; fun_prop
  refine localPersistence_linearPerturb_nonempty ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hΛ_comp
    (P.contDiff_sQSSAK1Field 0) hG_cd hM₀_sub P.isNormallyHyperbolicEquilSet_sQSSAK1
    hK_sub hK_comp hK_int fun eps ↦ ?_
  ext q <;> (simp [sQSSAK1Field, G]; ring)

/-- Dimensionless $(\bar{s}, \bar{p})$ fast-slow vector field Eqs. (67a)--(67b)
from Section 4.3 (lines 1234--1236). -/
@[expose]
noncomputable def sQSSASPDimlessField (eps : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-eps * q.1 + P.mu * q.1 * (1 - q.1 - q.2) + P.alpha * P.beta * (1 - q.1 - q.2),
    P.beta * (1 - P.alpha) * (1 - q.1 - q.2))

theorem contDiff_sQSSASPDimlessField (eps : ℝ) :
    ContDiff ℝ 2 (P.sQSSASPDimlessField eps) := by
  unfold sQSSASPDimlessField
  fun_prop

theorem isMMTrajectory_iff_sbar_pbar_fast (s c p : ℝ → ℝ)
    (hc_def : ∀ t ≥ 0, c t = P.s₀ - s t - p t) :
    IsMMTrajectory P s c p ↔
      (∀ tau ≥ 0,
        let sBar := fun u ↦ s (P.tC * u) / P.s₀
        let pBar := fun u ↦ p (P.tC * u) / P.s₀
        HasDerivAt sBar ((P.sQSSASPDimlessField P.epsSS (sBar tau, pBar tau)).1) tau ∧
        HasDerivAt pBar ((P.sQSSASPDimlessField P.epsSS (sBar tau, pBar tau)).2) tau) ∧
      (∀ t ≥ 0, HasDerivAt c (P.k₁ * (P.e₀ - c t) * s t - (P.km₁ + P.k₂) * c t) t) := by
  have htC : 0 < P.tC := P.tC_pos
  have hs0 : P.s₀ ≠ 0 := P.s₀_pos.ne'
  have hsum : P.KM + P.s₀ ≠ 0 := P.KM_add_s₀_pos.ne'
  have hkm_eq : P.km₁ + P.k₂ = P.k₁ * P.KM := P.k₁_mul_KM.symm
  constructor
  · intro h
    refine ⟨fun tau htau ↦ ?_, h.deriv_c⟩
    have ht : 0 ≤ P.tC * tau := mul_nonneg htC.le htau
    have htau_d : HasDerivAt (fun u : ℝ ↦ P.tC * u) P.tC tau := by
      simpa using (hasDerivAt_id tau).const_mul P.tC
    have hs_d := ((h.deriv_s (P.tC * tau) ht).scomp tau htau_d).div_const P.s₀
    have hp_d := ((h.deriv_p (P.tC * tau) ht).scomp tau htau_d).div_const P.s₀
    refine ⟨hs_d.congr_deriv ?_, hp_d.congr_deriv ?_⟩
    · dsimp [sQSSASPDimlessField]
      rw [hc_def (P.tC * tau) ht, P.epsSS_def, P.mu_eq_div, P.alpha_eq_div, P.beta_eq_div,
        P.tC_def, add_comm P.s₀ P.KM, hkm_eq]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', hs0, hsum]
      ring
    · dsimp [sQSSASPDimlessField]
      rw [hc_def (P.tC * tau) ht, P.alpha_eq_div, P.beta_eq_div, P.tC_def, add_comm P.s₀ P.KM,
        hkm_eq]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', hs0, hsum]
      rw [← hkm_eq]
      ring
  · rintro ⟨hsp, hc⟩
    refine ⟨fun t ht ↦ ?_, hc, fun t ht ↦ ?_⟩
    · have htau : 0 ≤ t / P.tC := div_nonneg ht htC.le
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / P.tC) (1 / P.tC) t := by
        simpa using (hasDerivAt_id t).div_const P.tC
      have hs_d := (((hsp (t / P.tC) htau).1).scomp t hdiv).const_mul P.s₀
      have hfn : (fun u ↦ P.s₀ * (((fun v ↦ s (P.tC * v) / P.s₀) ∘ fun v ↦ v / P.tC) u)) = s := by
        ext u; dsimp [Function.comp_def]; field_simp [htC.ne', hs0]
      rw [hfn] at hs_d
      refine hs_d.congr_deriv ?_
      have hmul : P.tC * (t / P.tC) = t := mul_div_cancel₀ t htC.ne'
      dsimp [sQSSASPDimlessField]
      rw [hmul, hc_def t ht, P.epsSS_def, P.mu_eq_div, P.alpha_eq_div, P.beta_eq_div, P.tC_def,
        add_comm P.s₀ P.KM, hkm_eq]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', hs0, hsum]
      ring
    · have htau : 0 ≤ t / P.tC := div_nonneg ht htC.le
      have hdiv : HasDerivAt (fun u : ℝ ↦ u / P.tC) (1 / P.tC) t := by
        simpa using (hasDerivAt_id t).div_const P.tC
      have hp_d := (((hsp (t / P.tC) htau).2).scomp t hdiv).const_mul P.s₀
      have hfn : (fun u ↦ P.s₀ * (((fun v ↦ p (P.tC * v) / P.s₀) ∘ fun v ↦ v / P.tC) u)) = p := by
        ext u; dsimp [Function.comp_def]; field_simp [htC.ne', hs0]
      rw [hfn] at hp_d
      refine hp_d.congr_deriv ?_
      have hmul : P.tC * (t / P.tC) = t := mul_div_cancel₀ t htC.ne'
      dsimp [sQSSASPDimlessField]
      rw [hmul, hc_def t ht, P.alpha_eq_div, P.beta_eq_div, P.tC_def, add_comm P.s₀ P.KM,
        hkm_eq]
      field_simp [P.k₁_pos.ne', P.KM_pos.ne', hs0, hsum]
      rw [← hkm_eq]
      ring

/-- **Normal hyperbolicity of the dimensionless $(\bar{s}, \bar{p})$ critical manifold**
(Section 4.3, lines 1234--1240): at $\varepsilon_{SS} = 0$, the critical manifold
$\{(\bar{s}, 1 - \bar{s}) \mid \bar{s} > -1/\sigma\}$ is a $1$-dimensional $C^2$ normally
hyperbolic equilibrium manifold for `P.sQSSASPDimlessField 0`, with transverse eigenvector
$(\mu \bar{s} + \alpha \beta, \beta \nu)$ and strictly negative eigenvalue
$-(\mu \bar{s} + \beta) = -(\bar{s}\sigma + 1)/(1 + \sigma) < 0$. -/
theorem isNormallyHyperbolicEquilSet_sQSSASPDimless :
    IsNormallyHyperbolicEquilSet (P.sQSSASPDimlessField 0)
      {q : ℝ × ℝ | -1 / P.sigma < q.1 ∧ q.2 = 1 - q.1} 1 := by
  let M₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | -1 / P.sigma < q.1 ∧ q.2 = 1 - q.1}
  have hM₀_sub : IsCkSubmanifold 1 Set.univ M₀ 1 := by
    simpa [M₀, mem_Ioi] using isCkSubmanifold_graph_on_open (r := 1) le_rfl isOpen_Ioi
      (U₀ := Ioi (-1 / P.sigma)) (h := fun x : ℝ ↦ 1 - x) (contDiffOn_const.sub contDiffOn_id)
  have hF_diff : ∀ q ∈ M₀, P.sQSSASPDimlessField 0 q = 0 ∧
      DifferentiableAt ℝ (P.sQSSASPDimlessField 0) q := by
    rintro ⟨sBar, pBar⟩ ⟨_, hp⟩
    change pBar = 1 - sBar at hp
    subst hp
    refine ⟨?_, (P.contDiff_sQSSASPDimlessField 0).differentiable (by decide) _⟩
    ext <;> simp [sQSSASPDimlessField]
  refine ⟨hM₀_sub, hF_diff, ?_⟩
  rintro ⟨sBar, pBar⟩ ⟨hsBar, hp⟩
  change pBar = 1 - sBar at hp
  subst hp
  have h1s : 0 < 1 + P.sigma := by linarith [P.sigma_pos]
  have hden : 0 < 1 + sBar * P.sigma := by
    have h1 : -1 < sBar * P.sigma := by rw [div_lt_iff₀ P.sigma_pos] at hsBar; linarith
    linarith
  have hmu_beta_pos : 0 < P.mu * sBar + P.beta := by
    have heq : P.mu * sBar + P.beta = (1 + sBar * P.sigma) / (1 + P.sigma) := by
      rw [P.mu_def, P.beta_def]; field_simp [h1s.ne']; ring
    rw [heq]
    exact div_pos hden h1s
  let v₀ : ℝ × ℝ := (P.mu * sBar + P.alpha * P.beta, P.beta * P.nu)
  have hν_eq : 1 - P.alpha = P.nu := by linarith [P.alpha_add_nu]
  have hv₀_sum : v₀.1 + v₀.2 = P.mu * sBar + P.beta := by
    dsimp [v₀]
    have han := P.alpha_add_nu
    calc P.mu * sBar + P.alpha * P.beta + P.beta * P.nu
        = P.mu * sBar + P.beta * (P.alpha + P.nu) := by ring
      _ = P.mu * sBar + P.beta := by rw [han, mul_one]
  have hv₀_sum_ne : v₀.1 + v₀.2 ≠ 0 := by linarith
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv₀_sum_ne (by simp [h])
  let sumCLM : (ℝ × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let L_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -(sumCLM.smulRight v₀)
  have hL_fderiv : fderiv ℝ (P.sQSSASPDimlessField 0) (sBar, 1 - sBar) = L_clm := by
    let φ : (ℝ × ℝ) → ℝ := fun q ↦ 1 - q.1 - q.2
    let ψ₁ : (ℝ × ℝ) → ℝ := fun q ↦ P.mu * q.1 + P.alpha * P.beta
    have hφ_at : HasFDerivAt φ (-sumCLM) (sBar, 1 - sBar) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ)
          (sBar, 1 - sBar) :=
        ((hasFDerivAt_const (1 : ℝ) (sBar, 1 - sBar)).fun_sub
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv (zero_sub _)
      have h2 := h1.fun_sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact h2.congr_fderiv (by simp [sumCLM, sub_eq_add_neg, add_comm])
    have hψ₁_at : HasFDerivAt ψ₁ (P.mu • ContinuousLinearMap.fst ℝ ℝ ℝ) (sBar, 1 - sBar) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul P.mu).add_const (P.alpha * P.beta)
    have hf1_at : HasFDerivAt (fun q ↦ ψ₁ q * φ q) (v₀.1 • (-sumCLM)) (sBar, 1 - sBar) := by
      have hmul := hψ₁_at.mul hφ_at
      have hφ0 : φ (sBar, 1 - sBar) = 0 := by simp [φ]
      rw [hφ0, zero_smul, add_zero] at hmul
      exact hmul
    have hf2_at : HasFDerivAt (fun q ↦ P.beta * (1 - P.alpha) * φ q)
        (v₀.2 • (-sumCLM)) (sBar, 1 - sBar) :=
      (hφ_at.const_mul (P.beta * (1 - P.alpha))).congr_fderiv (by dsimp [v₀]; rw [hν_eq])
    have hpair := hf1_at.prodMk hf2_at
    have hF_eq : P.sQSSASPDimlessField 0 =
        fun q : ℝ × ℝ ↦ (ψ₁ q * φ q, P.beta * (1 - P.alpha) * φ q) := by
      ext q
      · simp [sQSSASPDimlessField, φ, ψ₁]; ring
      · simp [sQSSASPDimlessField, φ]
    rw [hF_eq]
    refine hpair.fderiv.trans ?_
    ext <;> simp [L_clm, sumCLM]
  let c := graphOnOpenSubmanifoldChart (r := 1) isOpen_Ioi
    (U₀ := Ioi (-1 / P.sigma)) (h := fun x : ℝ ↦ 1 - x)
    (contDiffOn_const.sub contDiffOn_id) hsBar
  have hM₀_eq : M₀ = {q : ℝ × ℝ | q.1 ∈ Ioi (-1 / P.sigma) ∧ q.2 = 1 - q.1} := by
    ext q; rfl
  let T := geomTangentSubspace (1 : WithTop ℕ∞) M₀ (sBar, 1 - sBar)
  have hT_eq : T = LinearMap.range (fderiv ℝ c.φ 0).toLinearMap := by
    dsimp [T]
    rw [hM₀_eq]
    exact c.geomTangentSubspace_eq_range_fderiv_φ le_rfl
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hφ_deriv : HasFDerivAt c.φ (p₀.prod (-p₀)) 0 := by
    have h1 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ sBar + u 0) p₀ 0 :=
      ((hasFDerivAt_const sBar (0 : Fin 1 → ℝ)).add p₀.hasFDerivAt).congr_fderiv (zero_add _)
    have h2 : HasFDerivAt (fun u : Fin 1 → ℝ ↦ 1 - (sBar + u 0)) (-p₀) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : Fin 1 → ℝ)).fun_sub h1).congr_fderiv (zero_sub _)
    exact h1.prodMk h2
  let N : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {v₀}
  have hT_disj : Disjoint T N := by
    rw [Submodule.disjoint_def]
    rintro ⟨w₁, w₂⟩ hwT hwN
    rw [hT_eq, LinearMap.mem_range] at hwT
    rcases hwT with ⟨u, hu⟩
    rw [hφ_deriv.fderiv] at hu
    have hsum_w : w₁ + w₂ = 0 := by
      have h1 : u 0 = w₁ := congrArg Prod.fst hu
      have h2 : -(u 0) = w₂ := congrArg Prod.snd hu
      linarith
    rcases Submodule.mem_span_singleton.mp hwN with ⟨t, ht⟩
    have hsum_t : t * (v₀.1 + v₀.2) = w₁ + w₂ := by
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      linarith
    have ht0 : t = 0 := mul_eq_zero.mp (by linarith) |>.resolve_right hv₀_sum_ne
    subst ht0
    simpa using ht.symm
  have hLv₀ : L_clm.toLinearMap v₀ = -(P.mu * sBar + P.beta) • v₀ := by
    ext <;> (simp [L_clm, sumCLM, hv₀_sum]; ring)
  have hspec := complexifiedSpectrum_span_singleton_of_smul hv₀_ne (a := -(P.mu * sBar + P.beta))
    (by linarith) hLv₀
  have hT_fin : Module.finrank ℝ T = 1 := by
    have hT_sub : T = geomTangentSubspace (1 : WithTop ℕ∞)
        {q : ℝ × ℝ | q.1 ∈ Ioi (-1 / P.sigma) ∧ q.2 = 1 - q.1} (sBar, 1 - sBar) := by
      dsimp [T]; rw [hM₀_eq]
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hT_sub)).trans
      (c.finrank_geomTangentSubspace le_rfl)
  have hTN_sup : T ⊔ N = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq T N
    rw [disjoint_iff.mp hT_disj, finrank_bot, add_zero, hT_fin, hspec.2] at hsum
    have hE : Module.finrank ℝ (ℝ × ℝ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    linarith
  have hN_inv : ∀ w ∈ N,
      (fderiv ℝ (P.sQSSASPDimlessField 0) (sBar, 1 - sBar)).toLinearMap w ∈ N := by
    rw [hL_fderiv]
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨-(P.mu * sBar + P.beta) * t, by rw [map_smul, hLv₀, smul_smul, mul_comm]⟩
  refine ⟨N, ⟨hT_disj, codisjoint_iff.mpr hTN_sup⟩, hN_inv, fun z hz ↦ ?_⟩
  have hrestrict : (fderiv ℝ (P.sQSSASPDimlessField 0) (sBar, 1 - sBar)).toLinearMap.restrict
      hN_inv = L_clm.toLinearMap.restrict (fun w hw ↦ by
        rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
        exact Submodule.mem_span_singleton.mpr
          ⟨-(P.mu * sBar + P.beta) * t, by rw [map_smul, hLv₀, smul_smul, mul_comm]⟩) := by
    ext ⟨w, hw⟩ <;> simp [hL_fderiv]
  rw [hrestrict] at hz
  exact hspec.1 z hz

/-- **Local Fenichel persistence of the dimensionless $(\bar{s}, \bar{p})$ critical manifold**
(Section 4.3, lines 1234--1242): any compact segment $\{(\bar{s}, 1 - \bar{s}) \mid \bar{s} \in
[a, b]\}$ with $-1/\sigma < a \le b$ (in particular the physical triangle segment $[0, 1]$)
persists for all $|\varepsilon_{SS}| \le \varepsilon_0$ as a $1$-dimensional $C^2$ locally
flow-invariant slow manifold. -/
theorem fenichel_localPersistence_sQSSASPDimless {a b : ℝ} (ha : -1 / P.sigma < a) (hab : a ≤ b) :
    let M₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | -1 / P.sigma < q.1 ∧ q.2 = 1 - q.1}
    let K : Set (ℝ × ℝ) := (fun sBar ↦ (sBar, 1 - sBar)) '' Icc a b
    let Λ : Set (ℝ × ℝ) :=
      Icc (a - (a - (-1 / P.sigma)) / 2) (b + 1) ×ˢ Icc (1 - b - 1) (1 - a + 1)
    K ⊆ M₀ ∧
    ∃ ε₀ > (0 : ℝ), ∀ eps : ℝ, |eps| ≤ ε₀ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (P.sQSSASPDimlessField eps) ∧
        IsLocallyFlowInvariantSet (P.sQSSASPDimlessField eps) M' ∧
        IsCompact K' ∧ K'.Nonempty ∧ Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  intro M₀ K Λ
  have hK_sub : K ⊆ M₀ := by
    rintro _ ⟨sBar, hsBar, rfl⟩
    exact ⟨lt_of_lt_of_le ha hsBar.1, rfl⟩
  refine ⟨hK_sub, ?_⟩
  have hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1 := by
    simpa [M₀, mem_Ioi] using isCkSubmanifold_graph_on_open (r := 2) (by norm_num) isOpen_Ioi
      (U₀ := Ioi (-1 / P.sigma)) (h := fun x : ℝ ↦ 1 - x) (contDiffOn_const.sub contDiffOn_id)
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
  have hΛ_comp : IsCompact Λ := isCompact_Icc.prod isCompact_Icc
  have hK_int : K ⊆ interior Λ := by
    rintro _ ⟨sBar, hsBar, rfl⟩
    have hint : interior Λ =
        Ioo (a - (a - (-1 / P.sigma)) / 2) (b + 1) ×ˢ Ioo (1 - b - 1) (1 - a + 1) := by
      dsimp [Λ]; rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint]
    have hgap : 0 < a - (-1 / P.sigma) := sub_pos.mpr ha
    exact ⟨⟨by linarith [hsBar.1], by linarith [hsBar.2]⟩,
           ⟨by linarith [hsBar.2], by linarith [hsBar.1]⟩⟩
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (-q.1, 0)
  have hG_cd : ContDiff ℝ 2 G := by unfold G; fun_prop
  refine localPersistence_linearPerturb_nonempty ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hΛ_comp
    (P.contDiff_sQSSASPDimlessField 0) hG_cd hM₀_sub P.isNormallyHyperbolicEquilSet_sQSSASPDimless
    hK_sub hK_comp hK_int fun eps ↦ ?_
  ext q
  · simp [sQSSASPDimlessField, G]; ring
  · simp [sQSSASPDimlessField, G]

end TikhonovFenichelParameters

end MMParams

/-! ### 6. Reverse QSSA in $(\bar{p}, \hat{c})$ Coordinates, Transcritical Singularity & Normal Form
-/

section ReverseQSSABifurcation

/-- Fast-timescale $(\bar{p}, \hat{c})$ vector field Eqs. (96a)--(96b)
parameterized by $\ell = s_0 / e_0$, $\varepsilon^* = K_M / e_0$, and $\nu$:
$\mathrm{d}\bar{p}/\mathrm{d}\tau^* = \varepsilon^* \nu \hat{c}$,
$\mathrm{d}\hat{c}/\mathrm{d}\tau^* =
(1 - \ell\hat{c})(1 - \hat{c} - \bar{p}) - \varepsilon^* \hat{c}$. -/
@[expose]
def rQSSAPCFastField (ell epsStar nu : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (epsStar * nu * q.2, (1 - ell * q.2) * (1 - q.2 - q.1) - epsStar * q.2)

theorem contDiff_rQSSAPCFastField (ell epsStar nu : ℝ) :
    ContDiff ℝ 2 (rQSSAPCFastField ell epsStar nu) := by
  unfold rQSSAPCFastField
  fun_prop

/-- Exact equivalence between `IsPCTrajectory` and the $(\bar{p}, \hat{c})$ fast-time system
Eqs. (96a)--(96b) with $\bar{p} = p/s_0$, $\hat{c} = c/s_0$, and
$\tau^* = \tilde{T}/(\varepsilon^* \nu) = k_1 e_0 t$ (Section 5.1, lines 1379--1380 &
1414--1415). -/
theorem MMParams.isPCTrajectory_iff_pbar_chat_fast (P : MMParams) (p c : ℝ → ℝ) :
    IsPCTrajectory P p c ↔
      ∀ tauStar ≥ 0,
        let pBar := fun u ↦ p (u / (P.k₁ * P.e₀)) / P.s₀
        let cHat := fun u ↦ c (u / (P.k₁ * P.e₀)) / P.s₀
        HasDerivAt pBar
          ((rQSSAPCFastField P.ell P.epsStar P.nu (pBar tauStar, cHat tauStar)).1) tauStar ∧
        HasDerivAt cHat
          ((rQSSAPCFastField P.ell P.epsStar P.nu (pBar tauStar, cHat tauStar)).2) tauStar := by
  have hk1e0 : 0 < P.k₁ * P.e₀ := mul_pos P.k₁_pos P.e₀_pos
  have hs0 : P.s₀ ≠ 0 := P.s₀_pos.ne'
  have he0 : P.e₀ ≠ 0 := P.e₀_pos.ne'
  have hkm2 : P.km₁ + P.k₂ ≠ 0 := P.km₁_add_k₂_pos.ne'
  constructor
  · intro h tauStar htau
    have ht : 0 ≤ tauStar / (P.k₁ * P.e₀) := div_nonneg htau hk1e0.le
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / (P.k₁ * P.e₀)) (1 / (P.k₁ * P.e₀)) tauStar := by
      simpa using (hasDerivAt_id tauStar).div_const (P.k₁ * P.e₀)
    have hp_d := ((h.deriv_p (tauStar / (P.k₁ * P.e₀)) ht).scomp tauStar hdiv).div_const P.s₀
    have hc_d := ((h.deriv_c (tauStar / (P.k₁ * P.e₀)) ht).scomp tauStar hdiv).div_const P.s₀
    refine ⟨hp_d.congr_deriv ?_, hc_d.congr_deriv ?_⟩
    · dsimp [rQSSAPCFastField]
      rw [P.epsStar_def, P.nu_def, P.KM_def]
      field_simp [P.k₁_pos.ne', P.k₂_pos.ne', he0, hs0, hkm2]
    · dsimp [rQSSAPCFastField]
      rw [P.ell_def, P.epsStar_def, P.KM_def]
      field_simp [P.k₁_pos.ne', he0, hs0]
  · intro h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have htau : 0 ≤ P.k₁ * P.e₀ * t := mul_nonneg hk1e0.le ht
      have hmul_d : HasDerivAt (fun u : ℝ ↦ P.k₁ * P.e₀ * u) (P.k₁ * P.e₀) t := by
        simpa using (hasDerivAt_id t).const_mul (P.k₁ * P.e₀)
      have hc_d := (((h (P.k₁ * P.e₀ * t) htau).2).scomp t hmul_d).const_mul P.s₀
      have hfn : (fun u ↦ P.s₀ * (((fun v ↦ c (v / (P.k₁ * P.e₀)) / P.s₀) ∘
          fun v ↦ P.k₁ * P.e₀ * v) u)) = c := by
        ext u; dsimp [Function.comp_def]
        rw [mul_comm (P.k₁ * P.e₀) u, mul_div_cancel_right₀ _ hk1e0.ne', mul_div_cancel₀ _ hs0]
      rw [hfn] at hc_d
      refine hc_d.congr_deriv ?_
      have heq_t : P.k₁ * P.e₀ * t / (P.k₁ * P.e₀) = t := mul_div_cancel_left₀ t hk1e0.ne'
      dsimp [rQSSAPCFastField]
      rw [heq_t, P.ell_def, P.epsStar_def, P.KM_def]
      field_simp [P.k₁_pos.ne', he0, hs0]
    · have htau : 0 ≤ P.k₁ * P.e₀ * t := mul_nonneg hk1e0.le ht
      have hmul_d : HasDerivAt (fun u : ℝ ↦ P.k₁ * P.e₀ * u) (P.k₁ * P.e₀) t := by
        simpa using (hasDerivAt_id t).const_mul (P.k₁ * P.e₀)
      have hp_d := (((h (P.k₁ * P.e₀ * t) htau).1).scomp t hmul_d).const_mul P.s₀
      have hfn : (fun u ↦ P.s₀ * (((fun v ↦ p (v / (P.k₁ * P.e₀)) / P.s₀) ∘
          fun v ↦ P.k₁ * P.e₀ * v) u)) = p := by
        ext u; dsimp [Function.comp_def]
        rw [mul_comm (P.k₁ * P.e₀) u, mul_div_cancel_right₀ _ hk1e0.ne', mul_div_cancel₀ _ hs0]
      rw [hfn] at hp_d
      refine hp_d.congr_deriv ?_
      have heq_t : P.k₁ * P.e₀ * t / (P.k₁ * P.e₀) = t := mul_div_cancel_left₀ t hk1e0.ne'
      dsimp [rQSSAPCFastField]
      rw [heq_t, P.epsStar_def, P.nu_def, P.KM_def]
      field_simp [P.k₁_pos.ne', P.k₂_pos.ne', he0, hs0, hkm2]

/-- **Normal hyperbolicity of the rQSSA $(\bar{p}, \hat{c})$ critical manifold when $s_0 < e_0$**
(Section 5.1, lines 1387--1391): for $\ell = s_0/e_0 < 1$, the critical curve
$\mathcal{M}_0 = \{(\bar{p}, 1 - \bar{p}) \mid \bar{p} > 1 - 1/\ell\}$ is a $1$-dimensional $C^2$
normally hyperbolic equilibrium manifold for `rQSSAPCFastField ell 0 nu`, with strictly negative
transverse eigenvalue $-(1 - \ell(1 - \bar{p})) < 0$. -/
theorem isNormallyHyperbolicEquilSet_rQSSAPC {ell nu : ℝ} (hell_pos : 0 < ell) :
    IsNormallyHyperbolicEquilSet (rQSSAPCFastField ell 0 nu)
      {q : ℝ × ℝ | 1 - 1 / ell < q.1 ∧ q.2 = 1 - q.1} 1 := by
  have heq : rQSSAPCFastField ell 0 nu =
      fun q : ℝ × ℝ ↦ (0, (1 - ell * q.2) * (1 - q.2 - q.1)) := by
    ext q <;> simp [rQSSAPCFastField]
  rw [heq]
  have hmain : IsNormallyHyperbolicEquilSet
      (fun q : ℝ × ℝ ↦ (0, (1 - ell * q.2) * (1 - q.2 - q.1)))
      {q : ℝ × ℝ | q.1 ∈ Ioi (1 - 1 / ell) ∧ q.2 = 1 - q.1} 1 := by
    refine isNormallyHyperbolicEquilSet_tikhonov_graph
      (g := fun p c ↦ (1 - ell * c) * (1 - c - p)) isOpen_Ioi
      (contDiffOn_const.sub contDiffOn_id) ?_ ?_ ?_
    · change ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (1 - ell * q.2) * (1 - q.2 - q.1))
        (Ioi (1 - 1 / ell) ×ˢ Set.univ)
      fun_prop
    · intro pBar _
      ring
    · intro pBar (hp : 1 - 1 / ell < pBar)
      refine ⟨-(1 - ell * (1 - pBar)), ?_, ?_⟩
      · have h1 : 1 - pBar < 1 / ell := by linarith
        have h2 : ell * (1 - pBar) < 1 := by
          have := (lt_div_iff₀ hell_pos).mp h1
          linarith
        linarith
      · have hlin1 : HasDerivAt (fun y : ℝ ↦ 1 - ell * y) (-ell) (1 - pBar) := by
          simpa using (hasDerivAt_const (1 - pBar) (1 : ℝ)).fun_sub
            ((hasDerivAt_id (1 - pBar)).const_mul ell)
        have hlin2 : HasDerivAt (fun y : ℝ ↦ 1 - y - pBar) (-1) (1 - pBar) := by
          simpa using ((hasDerivAt_const (1 - pBar) (1 : ℝ)).fun_sub
            (hasDerivAt_id (1 - pBar))).sub_const pBar
        have hprod := hlin1.mul hlin2
        have hval : 1 - (1 - pBar) - pBar = 0 := by ring
        rw [hval] at hprod
        exact hprod.congr_deriv (by ring)
  simpa [mem_Ioi] using hmain

/-- **Local Fenichel persistence of the rQSSA $(\bar{p}, \hat{c})$ critical manifold for
$s_0 < e_0$** (Section 5.1, line 1392): any compact segment $\{(\bar{p}, 1 - \bar{p}) \mid
\bar{p} \in [a, b]\}$ with $1 - 1/\ell < a \le b$ (in particular $[0, 1]$ when $s_0 < e_0$,
where $1 - 1/\ell < 0$) persists for small $\varepsilon^*$ as a $1$-dimensional $C^2$ locally
flow-invariant slow manifold. -/
theorem fenichel_localPersistence_rQSSAPC {ell nu a b : ℝ} (hell_pos : 0 < ell)
    (ha : 1 - 1 / ell < a) (hab : a ≤ b) :
    let M₀ : Set (ℝ × ℝ) := {q : ℝ × ℝ | 1 - 1 / ell < q.1 ∧ q.2 = 1 - q.1}
    let K : Set (ℝ × ℝ) := (fun pBar ↦ (pBar, 1 - pBar)) '' Icc a b
    let Λ : Set (ℝ × ℝ) := Icc (a - (a - (1 - 1 / ell)) / 2) (b + 1) ×ˢ Icc (1 - b - 1) (1 - a + 1)
    K ⊆ M₀ ∧
    ∃ ε₀ > (0 : ℝ), ∀ epsStar : ℝ, |epsStar| ≤ ε₀ →
      ∃ M' K' : Set (ℝ × ℝ),
        K' ⊆ M' ∧
        M' ⊆ interior Λ ∧
        IsCkInvariantSubmanifold 2 Set.univ M' 1 (rQSSAPCFastField ell epsStar nu) ∧
        IsLocallyFlowInvariantSet (rQSSAPCFastField ell epsStar nu) M' ∧
        IsCompact K' ∧ K'.Nonempty ∧ Nonempty (SubspaceCkDiffeomorph 2 K K') := by
  intro M₀ K Λ
  have hK_sub : K ⊆ M₀ := by
    rintro _ ⟨pBar, hp, rfl⟩
    exact ⟨lt_of_lt_of_le ha hp.1, rfl⟩
  refine ⟨hK_sub, ?_⟩
  have hM₀_sub : IsCkSubmanifold 2 Set.univ M₀ 1 := by
    have hg := isCkSubmanifold_graph_on_open (r := 2) (by norm_num) isOpen_Ioi
      (U₀ := Ioi (1 - 1 / ell)) (h := fun x : ℝ ↦ 1 - x) (contDiffOn_const.sub contDiffOn_id)
    simpa [M₀, mem_Ioi] using hg
  have hK_comp : IsCompact K := isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
  have hΛ_comp : IsCompact Λ := isCompact_Icc.prod isCompact_Icc
  have hK_int : K ⊆ interior Λ := by
    rintro _ ⟨pBar, hp, rfl⟩
    have hint : interior Λ =
        Ioo (a - (a - (1 - 1 / ell)) / 2) (b + 1) ×ˢ Ioo (1 - b - 1) (1 - a + 1) := by
      dsimp [Λ]; rw [interior_prod_eq, interior_Icc, interior_Icc]
    rw [hint]
    have hgap : 0 < a - (1 - 1 / ell) := sub_pos.mpr ha
    exact ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩,
           ⟨by linarith [hp.2], by linarith [hp.1]⟩⟩
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ (nu * q.2, -q.2)
  have hG_cd : ContDiff ℝ 2 G := by unfold G; fun_prop
  refine localPersistence_linearPerturb_nonempty ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hΛ_comp
    (contDiff_rQSSAPCFastField ell 0 nu) hG_cd hM₀_sub
    (isNormallyHyperbolicEquilSet_rQSSAPC hell_pos) hK_sub hK_comp hK_int fun epsStar ↦ ?_
  ext q <;> (simp [rQSSAPCFastField, G]; ring)

/-- Critical set (Eq. (93), line 1402) of the rQSSA in $\mathbb{R}^2_+$ when $e_0 = s_0$
($\ell = 1$, $\varepsilon^* = 0$): $\mathcal{M}_0 = \{(\bar{p}, \hat{c}) \in \mathbb{R}^2_+ \mid
(1 - \hat{c})(1 - \hat{c} - \bar{p}) = 0\}$. -/
@[expose]
def rQSSACritSetOne : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (1 - q.2) * (1 - q.2 - q.1) = 0}

/-- Unrestricted planar critical set $\{(\bar{p}, \hat{c}) \in \mathbb{R}^2 \mid
(1 - \hat{c})(1 - \hat{c} - \bar{p}) = 0\}$ at $\ell = 1$. -/
@[expose]
def rQSSACritSetOneFull : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (1 - q.2) * (1 - q.2 - q.1) = 0}

/-- **Failure of the $e_0 = s_0$ critical set Eq. (93) to be a $1$-dimensional $C^1$
submanifold at $(\bar{p}, \hat{c}) = (0, 1)$** (Section 5.1, lines 1404--1406). -/
theorem not_isCkSubmanifold_rQSSACritSetOne :
    ¬ IsCkSubmanifold 1 Set.univ rQSSACritSetOne 1 := by
  intro h
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ rQSSACritSetOne := by
    simp [rQSSACritSetOne]
  obtain ⟨c⟩ := h.2.2 (0, 1) h01
  let e₁ : Fin 1 → ℝ := fun _ ↦ 1
  let γ : ℝ → ℝ × ℝ := fun t ↦ c.φ (t • e₁)
  let v : ℝ × ℝ := fderiv ℝ c.φ 0 e₁
  have hv_ne : v ≠ 0 := by
    intro hv0
    have he1_ne : e₁ ≠ 0 := fun h0 ↦ by simpa [e₁] using congrFun h0 0
    exact he1_ne (c.injective_fderiv_φ le_rfl (by simpa [v] using hv0))
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt (by decide)
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • e₁) e₁ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₁
    have hφ' : HasFDerivAt c.φ (fderiv ℝ c.φ 0) ((0 : ℝ) • e₁) := by
      simpa using hφ_diff.hasFDerivAt
    exact hφ'.comp_hasDerivAt 0 hline
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ rQSSACritSetOne := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • e₁) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hU : ∀ᶠ t in 𝓝 (0 : ℝ), t • e₁ ∈ c.U :=
      hcont.eventually (by simpa using c.isOpen_U.mem_nhds c.zero_mem_U)
    filter_upwards [hU] with t ht
    have hmem : γ t ∈ c.φ '' c.U := ⟨t • e₁, ht, rfl⟩
    rw [c.image_φ] at hmem
    exact hmem.1
  have hγ1_min : IsLocalMin (fun t : ℝ ↦ (γ t).1) 0 := by
    filter_upwards [hγ_mem] with t ht
    have h0 : (γ 0).1 = 0 := by simp [γ, c.φ_zero]
    rw [h0]
    exact ht.1
  have hv1 : v.1 = 0 :=
    hγ1_min.hasDerivAt_eq_zero
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv)
  have hv2 : v.2 ≠ 0 := fun hv2_0 ↦ hv_ne (Prod.ext hv1 hv2_0)
  have hγ2_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (γ t).2 ≠ 1 := by
    have hslope : Tendsto (fun t : ℝ ↦ ((γ t).2 - 1) / t) (𝓝[≠] 0) (𝓝 v.2) := by
      have hd2 : HasDerivAt (fun t : ℝ ↦ (γ t).2) v.2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
      have h0 : (γ 0).2 = 1 := by simp [γ, c.φ_zero]
      simpa [slope, vsub_eq_sub, div_eq_inv_mul, h0] using hasDerivAt_iff_tendsto_slope_zero.mp hd2
    filter_upwards [hslope.eventually (isOpen_ne.mem_nhds hv2), self_mem_nhdsWithin] with t ht htnz
    intro heq1
    apply ht
    simp [heq1]
  have hγ_diag : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2 = 1 - (γ t).1 := by
    have hnh : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (γ t).2 = 1 - (γ t).1 := by
      filter_upwards [hγ2_ne, hγ_mem.filter_mono nhdsWithin_le_nhds] with t htne htmem
      have hprod := htmem.2.2
      have h1ne : 1 - (γ t).2 ≠ 0 := sub_ne_zero.mpr htne.symm
      have hlin0 : 1 - (γ t).2 - (γ t).1 = 0 := (mul_eq_zero.mp hprod).resolve_left h1ne
      linarith
    rw [eventually_nhdsWithin_iff] at hnh
    filter_upwards [hnh] with t ht
    by_cases h0 : t = 0
    · subst h0; simp [γ, c.φ_zero]
    · exact ht h0
  have hd2_a : HasDerivAt (fun t : ℝ ↦ (γ t).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hd2_b : HasDerivAt (fun t : ℝ ↦ 1 - (γ t).1) (-v.1) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ (γ t).1) v.1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hd1).congr_deriv (by ring)
  have hv2_eq : v.2 = -v.1 :=
    (hd2_a.congr_of_eventuallyEq (EventuallyEq.symm hγ_diag)).unique hd2_b
  rw [hv1, neg_zero] at hv2_eq
  exact hv2 hv2_eq

theorem not_isCkSubmanifold_rQSSACritSetOneFull :
    ¬ IsCkSubmanifold 1 Set.univ rQSSACritSetOneFull 1 := by
  intro h
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ rQSSACritSetOneFull := by simp [rQSSACritSetOneFull]
  have he1 : ((1 : ℝ), (0 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) rQSSACritSetOneFull (0, 1) :=
    ⟨fun t ↦ (t, 1), contDiff_id.prodMk contDiff_const, rfl,
      Eventually.of_forall fun t ↦ by simp [rQSSACritSetOneFull],
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))⟩
  have he2 :
      ((1 : ℝ), (-1 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) rQSSACritSetOneFull (0, 1) := by
    have hdx : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id (0 : ℝ)
    have hdy : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
    exact ⟨fun t ↦ (t, 1 - t), contDiff_id.prodMk (contDiff_const.sub contDiff_id), by simp,
      Eventually.of_forall fun t ↦ by simp [rQSSACritSetOneFull],
      hdx.prodMk hdy⟩
  have htop : geomTangentSubspace (1 : WithTop ℕ∞) rQSSACritSetOneFull (0, 1) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hcomb : (a, b) = (a + b) • ((1 : ℝ), (0 : ℝ)) + (-b) • ((1 : ℝ), (-1 : ℝ)) := by
      ext <;> simp
    rw [hcomb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (a + b) (subset_geomTangentSubspace _ rQSSACritSetOneFull (0, 1) he1))
      (Submodule.smul_mem _ (-b) (subset_geomTangentSubspace _ rQSSACritSetOneFull (0, 1) he2))
  have hfin := h.finrank_geomTangentSubspace h01
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at hfin
  norm_num at hfin

/-- **Loss of normal hyperbolicity and exchange of stability across $(\bar{p}, \hat{c}) = (0, 1)$**
(Section 5.1, lines 1407--1411) and **exact transcritical normal form Eq. (97)** (lines
1429--1432): under $u = 1 - \hat{c}$, $\mathrm{d}\hat{c}/\mathrm{d}\tau^* =
(1 - \hat{c})(1 - \hat{c} - \bar{p})$ transforms identically to
$\mathrm{d}u/\mathrm{d}\tau^* = \bar{p} u - u^2$. -/
theorem rQSSATranscritical_loss_and_stability_exchange (pBar : ℝ) :
    let g : ℝ → ℝ → ℝ := fun p c ↦ (1 - c) * (1 - c - p)
    HasDerivAt (g pBar) pBar 1 ∧
    HasDerivAt (g pBar) (-pBar) (1 - pBar) ∧
    HasDerivAt (g 0) 0 1 := by
  intro g
  have hg_at : ∀ p c : ℝ, HasDerivAt (g p) (2 * c + p - 2) c := fun p c ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c := by
      simpa using (hasDerivAt_const c (1 : ℝ)).fun_sub (hasDerivAt_id c)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x - p) (-1) c := by
      simpa using h1.sub_const p
    exact (h1.mul h2).congr_deriv (by ring)
  exact ⟨(hg_at pBar 1).congr_deriv (by ring),
         (hg_at pBar (1 - pBar)).congr_deriv (by ring),
         (hg_at 0 1).congr_deriv (by ring)⟩

theorem rQSSATranscritical_normalForm {cHat : ℝ → ℝ} (pBar : ℝ) {τ : ℝ} :
    let u : ℝ → ℝ := fun s ↦ 1 - cHat s
    (HasDerivAt cHat ((1 - cHat τ) * (1 - cHat τ - pBar)) τ ↔
      HasDerivAt u (pBar * u τ - (u τ) ^ 2) τ) := by
  intro u
  constructor
  · intro hc
    have hu := (hasDerivAt_const τ (1 : ℝ)).fun_sub hc
    refine hu.congr_deriv ?_
    dsimp [u]
    ring
  · intro hu
    have hc_eq : cHat = fun s ↦ 1 - u s := by ext s; dsimp [u]; ring
    rw [hc_eq]
    have hc := (hasDerivAt_const τ (1 : ℝ)).fun_sub hu
    refine hc.congr_deriv ?_
    dsimp [u]
    ring

/-- For $e_0 < s_0$ ($\ell > 1$, Figure 8, lines 1439--1455), the two critical branches $\hat{c} =
1/\ell$ and $\hat{c} = 1 - \bar{p}$ cross transversely in the positive quadrant at
$(\bar{p}^*, \hat{c}^*) = (1 - 1/\ell, 1/\ell)$, where normal hyperbolicity fails and the critical
set fails to be a $1$-dimensional $C^1$ submanifold. -/
theorem not_isCkSubmanifold_rQSSACritSet_of_gt {ell : ℝ} (hell : 1 < ell) :
    let M : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (1 - ell * q.2) * (1 - q.2 - q.1) = 0}
    let q₀ : ℝ × ℝ := (1 - 1 / ell, 1 / ell)
    q₀ ∈ M ∧
    HasDerivAt (fun cHat : ℝ ↦ (1 - ell * cHat) * (1 - cHat - q₀.1)) 0 q₀.2 ∧
    ¬ IsCkSubmanifold 1 Set.univ M 1 := by
  intro M q₀
  have h1_pos : 0 < 1 - 1 / ell := sub_pos.mpr (div_lt_one (by linarith) |>.mpr hell)
  have h2_pos : 0 < 1 / ell := one_div_pos.mpr (by linarith)
  have hq₀_mem : q₀ ∈ M := by
    refine ⟨h1_pos.le, h2_pos.le, ?_⟩
    dsimp [q₀]
    have hl : ell ≠ 0 := by linarith
    field_simp
    ring
  have hd0 : HasDerivAt (fun cHat : ℝ ↦ (1 - ell * cHat) * (1 - cHat - q₀.1)) 0 q₀.2 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - ell * x) (-ell) q₀.2 := by
      simpa using (hasDerivAt_const q₀.2 (1 : ℝ)).fun_sub ((hasDerivAt_id q₀.2).const_mul ell)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x - q₀.1) (-1) q₀.2 := by
      simpa using ((hasDerivAt_const q₀.2 (1 : ℝ)).fun_sub (hasDerivAt_id q₀.2)).sub_const q₀.1
    refine (h1.mul h2).congr_deriv ?_
    dsimp [q₀]
    have hl : ell ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hq₀_mem, hd0, fun hsub ↦ ?_⟩
  have hl : ell ≠ 0 := by linarith
  have he1 : ((1 : ℝ), (0 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) M q₀ := by
    have hdx : HasDerivAt (fun t : ℝ ↦ q₀.1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add q₀.1
    have hdy : HasDerivAt (fun _ : ℝ ↦ q₀.2) 0 0 := hasDerivAt_const (0 : ℝ) q₀.2
    refine ⟨fun t ↦ (q₀.1 + t, q₀.2), (contDiff_const.add contDiff_id).prodMk contDiff_const,
      by simp [q₀], ?_, hdx.prodMk hdy⟩
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 - 1 / ell := by
      rw [Metric.eventually_nhds_iff]
      exact ⟨1 - 1 / ell, h1_pos, fun t ht ↦ by rw [Real.dist_eq, sub_zero] at ht; exact ht⟩
    filter_upwards [hball] with t ht
    refine ⟨?_, h2_pos.le, ?_⟩
    · dsimp [q₀]; linarith [(abs_lt.mp ht).1]
    · dsimp [q₀]; rw [mul_div_cancel₀ _ hl, sub_self, zero_mul]
  have he2 : ((1 : ℝ), (-1 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) M q₀ := by
    let r : ℝ := min (1 - 1 / ell) (1 / ell)
    have hr : 0 < r := lt_min h1_pos h2_pos
    have hdx : HasDerivAt (fun t : ℝ ↦ q₀.1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add q₀.1
    have hdy : HasDerivAt (fun t : ℝ ↦ q₀.2 - t) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q₀.2).fun_sub (hasDerivAt_id (0 : ℝ))
    refine ⟨fun t ↦ (q₀.1 + t, q₀.2 - t),
      (contDiff_const.add contDiff_id).prodMk (contDiff_const.sub contDiff_id),
      by simp [q₀], ?_, hdx.prodMk hdy⟩
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < r := by
      rw [Metric.eventually_nhds_iff]
      exact ⟨r, hr, fun t ht ↦ by rw [Real.dist_eq, sub_zero] at ht; exact ht⟩
    filter_upwards [hball] with t ht
    have h1 := (abs_lt.mp ht).1
    have h2 := (abs_lt.mp ht).2
    refine ⟨?_, ?_, ?_⟩
    · dsimp [q₀]; linarith [min_le_left (1 - 1 / ell) (1 / ell)]
    · dsimp [q₀]; linarith [min_le_right (1 - 1 / ell) (1 / ell)]
    · dsimp [q₀]
      have h0 : 1 - (1 / ell - t) - (1 - 1 / ell + t) = 0 := by ring
      rw [h0, mul_zero]
  have htop : geomTangentSubspace (1 : WithTop ℕ∞) M q₀ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hcomb : (a, b) = (a + b) • ((1 : ℝ), (0 : ℝ)) + (-b) • ((1 : ℝ), (-1 : ℝ)) := by
      ext <;> simp
    rw [hcomb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (a + b) (subset_geomTangentSubspace _ M q₀ he1))
      (Submodule.smul_mem _ (-b) (subset_geomTangentSubspace _ M q₀ he2))
  have hfin := hsub.finrank_geomTangentSubspace hq₀_mem
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at hfin
  norm_num at hfin

end ReverseQSSABifurcation

end Papers.arxiv_1911_03445
