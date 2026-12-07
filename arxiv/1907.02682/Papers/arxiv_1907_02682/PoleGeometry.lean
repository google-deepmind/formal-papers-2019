module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   "Extension property of continuous functions in a Riemannain manifold with a pole",
   arXiv:1907.02682, https://arxiv.org/abs/1907.02682v3. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.Riemannian.SpaceForm
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment

import PaperLib.Geometry.Riemannian.ConjugateIndex
import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance

/-!
# Star Bodies, Riemannian Poles, and Geodesic Convexity

This module develops the geometric foundations for continuous boundary-to-domain extensions on
Euclidean convex/star-shaped sets and on Riemannian manifolds with a pole (`arXiv:1907.02682`):

- **Ambient star-body homeomorphisms and ray-interiority**: for any star body $L \subseteq E$ in a
  real normed space, `starBodyAmbientHomeomorph` bundles the radial scaling maps into an ambient
  homeomorphism $E \simeq_t E$ carrying $\overline{B}(0, 1)$, $B(0, 1)$, and $S(0, 1)$ onto $L$,
  $\mathrm{int}(L)$, and $\partial L$. Conversely, `isStarBody_of_ray_mem_interior` proves that any
  compact star-shaped neighborhood $L$ of $0$ whose half-open radial segments $[0, 1) \cdot x$ lie
  in $\mathrm{int}(L)$ has continuous radial function and is therefore a star body, yielding
  `isStarBody_of_isCompact_convex` for every compact convex neighborhood of $0$.
- **Riemannian poles**: `IsPole I M o` formalizes the condition that $\exp_o : T_o M \to M$ is a
  global $C^\infty$ diffeomorphism, proves equivalence with `IsNormalDomain I M o Set.univ`,
  deduces properness and completeness (`IsPole.properSpace`, `IsPole.completeSpace`), radial
  distance preservation (`IsPole.dist_riemannianExp_eq_norm`), minimality and uniqueness of
  geodesics starting at $o$ (`IsPole.isGeodesicSegment_maximalGeodesic`,
  `IsPole.eqOn_maximalGeodesic_of_isGeodesicSegment`), and instantiates both flat Euclidean models
  (`isPole_model_space`) and negatively curved hyperbolic upper half-space models
  (`isPole_upperHalfSpaceOrigin`, `isPole_hyperbolicPlaneOrigin`).
- **Geodesic convexity and tangent star-body homeomorphisms**: `IsGeodesicallyConvex` and
  `IsWeaklyGeodesicallyConvex` formalize geodesic convexity on metric/Riemannian spaces, with
  equivalence to linear convexity on real inner product spaces (`isGeodesicallyConvex_iff_convex`).
  Combining Brouwer invariance of domain on boundaryless manifolds
  (`isOpen_image_of_continuousOn_injOn_manifold`) with absence of conjugate and cut points strictly
  before a minimizing endpoint (`isLocalDiffeomorphAt_riemannianExp_of_lt_minimizing`,
  `eventually_dist_riemannianExp_eq_norm_of_lt_minimizing`), we prove that for any compact
  geodesically convex set $V \subseteq M$ on a complete Riemannian manifold with
  $p_0 \in \mathrm{int}(V)$, the minimizing tangent preimage `tangentMinPreimage I M p₀ V` is a star
  body homeomorphic to $V$ via $\exp_{p_0}$ in a manner preserving interior and frontier
  (`exists_starBody_homeomorph_of_isGeodesicallyConvex`), together with the pole-centered companion
  `isStarBody_preimage_riemannianExp_of_isPole` under `IsWeaklyGeodesicallyConvex`.

## Main declarations

- `Papers.arxiv_1907_02682.starBodyAmbientHomeomorph`,
  `Papers.arxiv_1907_02682.starBodyAmbientHomeomorph_image_closedBall`,
  `Papers.arxiv_1907_02682.starBodyAmbientHomeomorph_image_ball`,
  `Papers.arxiv_1907_02682.starBodyAmbientHomeomorph_image_sphere`,
  `Papers.arxiv_1907_02682.isStarBody_of_ray_mem_interior`,
  `Papers.arxiv_1907_02682.isStarBody_of_isCompact_convex`
- `Papers.arxiv_1907_02682.IsPole`, `Papers.arxiv_1907_02682.IsPole.diffeomorph`,
  `Papers.arxiv_1907_02682.IsPole.homeomorph`,
  `Papers.arxiv_1907_02682.IsPole.expDomain_eq_univ`,
  `Papers.arxiv_1907_02682.IsPole.properSpace`,
  `Papers.arxiv_1907_02682.IsPole.completeSpace`,
  `Papers.arxiv_1907_02682.isPole_iff_isNormalDomain_univ`,
  `Papers.arxiv_1907_02682.IsPole.dist_riemannianExp_eq_norm`,
  `Papers.arxiv_1907_02682.IsPole.isGeodesicSegment_maximalGeodesic`,
  `Papers.arxiv_1907_02682.IsPole.eqOn_maximalGeodesic_of_isGeodesicSegment`,
  `Papers.arxiv_1907_02682.isPole_model_space`,
  `Papers.arxiv_1907_02682.isPole_upperHalfSpaceOrigin`,
  `Papers.arxiv_1907_02682.isPole_hyperbolicPlaneOrigin`
- `Papers.arxiv_1907_02682.IsGeodesicallyConvex`,
  `Papers.arxiv_1907_02682.IsWeaklyGeodesicallyConvex`,
  `Papers.arxiv_1907_02682.isGeodesicallyConvex_iff_convex`,
  `Papers.arxiv_1907_02682.isOpen_image_of_continuousOn_injOn_manifold`,
  `Papers.arxiv_1907_02682.tangentMinPreimage`,
  `Papers.arxiv_1907_02682.isStarBody_tangentMinPreimage`,
  `Papers.arxiv_1907_02682.tangentMinPreimageHomeomorph`,
  `Papers.arxiv_1907_02682.exists_starBody_homeomorph_of_isGeodesicallyConvex`,
  `Papers.arxiv_1907_02682.isStarBody_preimage_riemannianExp_of_isPole`

## Source correspondence

- `fixedpoint.tex` (`arXiv:1907.02682v3`):
  - Section 1, lines 49–50: preliminary definitions and properties of Euclidean convex sets,
    geodesic convex subsets of Riemannian manifolds (`IsGeodesicallyConvex`,
    `IsWeaklyGeodesicallyConvex`, `isGeodesicallyConvex_iff_convex`), poles (`IsPole`,
    `isPole_iff_isNormalDomain_univ`), completeness of manifolds with a pole
    (`IsPole.completeSpace`, `IsPole.properSpace`), and minimality of radial geodesics from a pole
    (`IsPole.isGeodesicSegment_maximalGeodesic`,
    `IsPole.eqOn_maximalGeodesic_of_isGeodesicSegment`).
  - Section 2, , ,  (lines 83–113): radial homeomorphism
    between star-shaped/convex bodies and the unit disc (`starBodyAmbientHomeomorph`,
    `isStarBody_of_ray_mem_interior`, `isStarBody_of_isCompact_convex`) and tangent star-body
    preimages of compact geodesically convex domains (`isStarBody_tangentMinPreimage`,
    `exists_starBody_homeomorph_of_isGeodesicallyConvex`,
    `isStarBody_preimage_riemannianExp_of_isPole`).

## Formalization Notes

See `README.md#formalization-notes` for discussion of interior-point hypotheses (`0 ∈ int L`,
`o ∈ int V` vs. general `p₀ ∈ int V`) needed for nondegenerate boundary/interior topological
splitting.
-/

@[expose] public section
noncomputable section

open Bundle Filter Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_1907_02682

/-! ### Part 1: Star-body ambient homeomorphism and ray-interiority criterion -/

section StarBody

private lemma ne_zero_of_mem_unitSphere {E : Type*} [NormedAddCommGroup E]
    {u : E} (hu : u ∈ sphere (0 : E) 1) : u ≠ 0 := by
  intro h0
  exact zero_ne_one (by simpa [h0] using mem_sphere_zero_iff_norm.mp hu : (0 : ℝ) = 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient radial homeomorphism $E \simeq_t E$ associated to a star body $L \subseteq E$,
carrying $\overline{B}(0, 1)$ onto $L$, $B(0, 1)$ onto $\mathrm{int}(L)$, and $S(0, 1)$ onto
$\partial L$. -/
def starBodyAmbientHomeomorph {L : Set E} (hL : Convex.IsStarBody L) : E ≃ₜ E where
  toFun := Convex.radialScaleFromBall L
  invFun := Convex.radialScaleToBall L
  left_inv := hL.radialScaleToBall_radialScaleFromBall
  right_inv := hL.radialScaleFromBall_radialScaleToBall
  continuous_toFun := hL.continuous_radialScaleFromBall
  continuous_invFun := hL.continuous_radialScaleToBall

@[simp, grind =]
theorem starBodyAmbientHomeomorph_apply {L : Set E} (hL : Convex.IsStarBody L) (x : E) :
    starBodyAmbientHomeomorph hL x = Convex.radialScaleFromBall L x :=
  rfl

@[simp, grind =]
theorem starBodyAmbientHomeomorph_symm_apply {L : Set E} (hL : Convex.IsStarBody L) (y : E) :
    (starBodyAmbientHomeomorph hL).symm y = Convex.radialScaleToBall L y :=
  rfl

/-- `starBodyAmbientHomeomorph` fixes the origin $0 \in E$. -/
theorem starBodyAmbientHomeomorph_zero {L : Set E} (hL : Convex.IsStarBody L) :
    starBodyAmbientHomeomorph hL 0 = 0 :=
  Convex.radialScaleFromBall_zero L

/-- The inverse of `starBodyAmbientHomeomorph` fixes the origin $0 \in E$. -/
theorem starBodyAmbientHomeomorph_symm_zero {L : Set E} (hL : Convex.IsStarBody L) :
    (starBodyAmbientHomeomorph hL).symm 0 = 0 :=
  Convex.radialScaleToBall_zero L

/-- Positive homogeneity of `starBodyAmbientHomeomorph` for scalars $t \ge 0$. -/
theorem starBodyAmbientHomeomorph_smul {L : Set E} (hL : Convex.IsStarBody L) {t : ℝ}
    (ht : 0 ≤ t) (x : E) :
    starBodyAmbientHomeomorph hL (t • x) = t • starBodyAmbientHomeomorph hL x :=
  Convex.radialScaleFromBall_smul L ht x

/-- `starBodyAmbientHomeomorph hL` maps the closed unit ball $\overline{B}(0, 1)$ onto $L$. -/
theorem starBodyAmbientHomeomorph_image_closedBall {L : Set E} (hL : Convex.IsStarBody L) :
    starBodyAmbientHomeomorph hL '' closedBall (0 : E) 1 = L := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hL.mapsTo_radialScaleFromBall hx
  · intro y hy
    exact ⟨(starBodyAmbientHomeomorph hL).symm y, hL.mapsTo_radialScaleToBall hy,
      (starBodyAmbientHomeomorph hL).apply_symm_apply y⟩

/-- `starBodyAmbientHomeomorph hL` maps the open unit ball $B(0, 1)$ onto $\mathrm{int}(L)$. -/
theorem starBodyAmbientHomeomorph_image_ball {L : Set E} (hL : Convex.IsStarBody L) :
    starBodyAmbientHomeomorph hL '' ball (0 : E) 1 = interior L := by
  rw [← interior_closedBall (0 : E) one_ne_zero, (starBodyAmbientHomeomorph hL).image_interior,
    starBodyAmbientHomeomorph_image_closedBall]

/-- `starBodyAmbientHomeomorph hL` maps the unit sphere $S(0, 1)$ onto $\partial L$. -/
theorem starBodyAmbientHomeomorph_image_sphere {L : Set E} (hL : Convex.IsStarBody L) :
    starBodyAmbientHomeomorph hL '' sphere (0 : E) 1 = frontier L := by
  rw [← frontier_closedBall (0 : E) one_ne_zero, (starBodyAmbientHomeomorph hL).image_frontier,
    starBodyAmbientHomeomorph_image_closedBall]

private lemma homeomorph_symm_image_of_image_eq {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) {s : Set α} {t : Set β} (h : e '' s = t) :
    e.symm '' t = s := by
  subst h
  ext x
  refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rwa [e.symm_apply_apply]

/-- `(starBodyAmbientHomeomorph hL).symm` maps $L$ onto $\overline{B}(0, 1)$. -/
theorem starBodyAmbientHomeomorph_symm_image {L : Set E} (hL : Convex.IsStarBody L) :
    (starBodyAmbientHomeomorph hL).symm '' L = closedBall (0 : E) 1 :=
  homeomorph_symm_image_of_image_eq _ (starBodyAmbientHomeomorph_image_closedBall hL)

/-- `(starBodyAmbientHomeomorph hL).symm` maps $\mathrm{int}(L)$ onto $B(0, 1)$. -/
theorem starBodyAmbientHomeomorph_symm_image_interior {L : Set E} (hL : Convex.IsStarBody L) :
    (starBodyAmbientHomeomorph hL).symm '' interior L = ball (0 : E) 1 :=
  homeomorph_symm_image_of_image_eq _ (starBodyAmbientHomeomorph_image_ball hL)

/-- `(starBodyAmbientHomeomorph hL).symm` maps $\partial L$ onto $S(0, 1)$. -/
theorem starBodyAmbientHomeomorph_symm_image_frontier {L : Set E} (hL : Convex.IsStarBody L) :
    (starBodyAmbientHomeomorph hL).symm '' frontier L = sphere (0 : E) 1 :=
  homeomorph_symm_image_of_image_eq _ (starBodyAmbientHomeomorph_image_sphere hL)

/-- **Ray-interiority criterion for star bodies**: if $L \subseteq E$ is compact, star-shaped at
$0$, contains $0$ in its interior, and satisfies $t x \in \mathrm{int}(L)$ whenever $x \in L$ and
$t \in [0, 1)$, then $L$ has continuous radial function on $S(0, 1)$ and is a star body. -/
theorem isStarBody_of_ray_mem_interior {L : Set E} (hK : IsCompact L)
    (hstar : StarConvex ℝ (0 : E) L) (h0 : (0 : E) ∈ interior L)
    (hray : ∀ x ∈ L, ∀ t ∈ Ico (0 : ℝ) 1, t • x ∈ interior L) :
    Convex.IsStarBody L where
  isCompact := hK
  starConvex := hstar
  zero_mem_interior := h0
  continuous_radialFun := by
    rw [continuous_iff_continuousAt]
    intro u₀
    rw [ContinuousAt, tendsto_order]
    have h0L : (0 : E) ∈ L := interior_subset h0
    have hu₀ : u₀.1 ≠ 0 := ne_zero_of_mem_unitSphere u₀.2
    set r₀ := Convex.radialFun L u₀.1
    have hr₀_pos : 0 < r₀ := Convex.radialFun_pos_of_zero_mem_interior hK h0 hu₀
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases ha0 : a < 0
      · exact Eventually.of_forall fun u ↦ ha0.trans_le (Convex.radialFun_nonneg L u.1)
      · have ha_nonneg : 0 ≤ a := not_lt.mp ha0
        set c := (a + r₀) / 2
        have hc_pos : 0 < c := by dsimp [c]; linarith
        have hac : a < c := by dsimp [c]; linarith
        have hcr₀ : c < r₀ := by dsimp [c]; linarith
        have ht_mem : c / r₀ ∈ Ico (0 : ℝ) 1 :=
          ⟨div_nonneg hc_pos.le hr₀_pos.le, (div_lt_one hr₀_pos).mpr hcr₀⟩
        have hc_int : c • u₀.1 ∈ interior L := by
          have h := hray (r₀ • u₀.1) (Convex.radialFun_smul_mem hK h0L hu₀) (c / r₀) ht_mem
          rwa [smul_smul, div_mul_cancel₀ _ hr₀_pos.ne'] at h
        have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ c • u.1) :=
          continuous_const.smul continuous_subtype_val
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hc_int)] with u hu_int
        have hu : u.1 ≠ 0 := ne_zero_of_mem_unitSphere u.2
        have hle : c ≤ Convex.radialFun L u.1 :=
          (Convex.smul_mem_iff_le_radialFun hK hstar h0L hu hc_pos.le).mp (interior_subset hu_int)
        exact hac.trans_le hle
    · set c := (r₀ + b) / 2
      have hc_pos : 0 < c := by dsimp [c]; linarith
      have hr₀c : r₀ < c := by dsimp [c]; linarith
      have hcb : c < b := by dsimp [c]; linarith
      have hc_not_mem : c • u₀.1 ∈ Lᶜ := fun hmem ↦
        hr₀c.not_ge ((Convex.smul_mem_iff_le_radialFun hK hstar h0L hu₀ hc_pos.le).mp hmem)
      have hcont : Continuous (fun u : sphere (0 : E) 1 ↦ c • u.1) :=
        continuous_const.smul continuous_subtype_val
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hc_not_mem)] with u hu_not_mem
      have hu : u.1 ≠ 0 := ne_zero_of_mem_unitSphere u.2
      have hlt : Convex.radialFun L u.1 < c := not_le.mp fun hle ↦
        hu_not_mem ((Convex.smul_mem_iff_le_radialFun hK hstar h0L hu hc_pos.le).mpr hle)
      exact hlt.trans hcb

/-- Every compact convex set $K \subseteq E$ containing $0$ in its interior is a star body. -/
theorem isStarBody_of_isCompact_convex {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) : Convex.IsStarBody K := by
  refine isStarBody_of_ray_mem_interior hK (hconv.starConvex (interior_subset h0)) h0
    fun x hx t ht ↦ ?_
  have hmem := hconv.add_smul_sub_mem_interior hx h0 ⟨sub_pos.mpr ht.2, sub_le_self 1 ht.1⟩
  have heq : x + (1 - t) • ((0 : E) - x) = t • x := by module
  rwa [heq] at hmem

end StarBody

/-! ### Part 2: Riemannian poles and preliminary theorems -/

section PoleDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A point $o \in M$ of a smooth Riemannian manifold is a *pole* if there exists a global
$C^\infty$ diffeomorphism $T_o M \simeq_m^\infty M$ whose underlying map is
`riemannianExp I M o`. -/
def IsPole (o : M) : Prop :=
  ∃ e : TangentSpace I o ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I o), I⟯ M,
    ∀ v : TangentSpace I o, e v = TauCeti.Manifold.riemannianExp I M o v

/-- Definitional unfolding of `IsPole`. -/
theorem isPole_def (o : M) :
    IsPole I M o ↔
      ∃ e : TangentSpace I o ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I o), I⟯ M,
        ∀ v : TangentSpace I o, e v = TauCeti.Manifold.riemannianExp I M o v :=
  Iff.rfl

namespace IsPole

variable {I M}

/-- Chosen global $C^\infty$ diffeomorphism $T_o M \simeq_m^\infty M$ realizing $\exp_o$ at a pole
$o \in M$. -/
def diffeomorph {o : M} (ho : IsPole I M o) :
    TangentSpace I o ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I o), I⟯ M :=
  ho.choose

@[simp, grind =]
theorem diffeomorph_apply {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    ho.diffeomorph v = TauCeti.Manifold.riemannianExp I M o v :=
  ho.choose_spec v

/-- Global homeomorphism $T_o M \simeq_t M$ induced by $\exp_o$ at a pole $o \in M$. -/
def homeomorph {o : M} (ho : IsPole I M o) : TangentSpace I o ≃ₜ M :=
  ho.diffeomorph.toHomeomorph

@[simp, grind =]
theorem homeomorph_apply {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    ho.homeomorph v = TauCeti.Manifold.riemannianExp I M o v :=
  ho.diffeomorph_apply v

@[simp, grind =]
theorem riemannianExp_diffeomorph_symm {o : M} (ho : IsPole I M o) (q : M) :
    TauCeti.Manifold.riemannianExp I M o (ho.diffeomorph.symm q) = q := by
  rw [← ho.diffeomorph_apply, ho.diffeomorph.apply_symm_apply]

@[simp, grind =]
theorem diffeomorph_symm_riemannianExp {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    ho.diffeomorph.symm (TauCeti.Manifold.riemannianExp I M o v) = v := by
  rw [← ho.diffeomorph_apply, ho.diffeomorph.symm_apply_apply]

@[simp, grind =]
theorem riemannianExp_homeomorph_symm {o : M} (ho : IsPole I M o) (q : M) :
    TauCeti.Manifold.riemannianExp I M o (ho.homeomorph.symm q) = q :=
  ho.riemannianExp_diffeomorph_symm q

@[simp, grind =]
theorem homeomorph_symm_riemannianExp {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    ho.homeomorph.symm (TauCeti.Manifold.riemannianExp I M o v) = v :=
  ho.diffeomorph_symm_riemannianExp v

/-- At a pole $o \in M$, `riemannianExp I M o` is injective on $T_o M$. -/
theorem injective_riemannianExp {o : M} (ho : IsPole I M o) :
    Injective (TauCeti.Manifold.riemannianExp I M o) := by
  have heq : TauCeti.Manifold.riemannianExp I M o = ho.diffeomorph :=
    funext fun v ↦ (ho.diffeomorph_apply v).symm
  rw [heq]
  exact ho.diffeomorph.injective

/-- At a pole $o \in M$, `riemannianExp I M o` is surjective onto $M$. -/
theorem surjective_riemannianExp {o : M} (ho : IsPole I M o) :
    Surjective (TauCeti.Manifold.riemannianExp I M o) := by
  have heq : TauCeti.Manifold.riemannianExp I M o = ho.diffeomorph :=
    funext fun v ↦ (ho.diffeomorph_apply v).symm
  rw [heq]
  exact ho.diffeomorph.surjective

section BoundarylessT2

variable [I.Boundaryless] [T2Space M]

/-- At a pole $o \in M$, the natural domain of $\exp_o$ is the entire tangent space $T_o M$. -/
theorem expDomain_eq_univ {o : M} (ho : IsPole I M o) :
    TauCeti.Manifold.expDomain I M o = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  by_contra hv
  have h1 : (1 : ℝ) ∉ TauCeti.Manifold.geodesicInterval I M o v :=
    mt TauCeti.Manifold.mem_expDomain_iff.mpr hv
  have hexp_v : TauCeti.Manifold.riemannianExp I M o v = o := by
    rw [TauCeti.Manifold.riemannianExp_def, TauCeti.Manifold.maximalGeodesic_eq_of_not_mem h1]
  have hv0 : v = 0 := ho.injective_riemannianExp
    (hexp_v.trans (TauCeti.Manifold.riemannianExp_zero o).symm)
  exact hv (hv0 ▸ TauCeti.Manifold.zero_mem_expDomain o)

/-- If $o \in M$ is a pole, then the entire tangent space $T_o M$ is a normal domain at $o$. -/
theorem isNormalDomain_univ {o : M} (ho : IsPole I M o) :
    TauCeti.Manifold.IsNormalDomain I M o univ := by
  have heq : TauCeti.Manifold.riemannianExp I M o = ho.diffeomorph :=
    funext fun v ↦ (ho.diffeomorph_apply v).symm
  refine ⟨isOpen_univ, mem_univ 0, starConvex_univ 0, ho.expDomain_eq_univ.symm ▸ Subset.rfl,
    ho.injective_riemannianExp.injOn, ?_⟩
  rw [heq]
  exact fun v ↦ ho.diffeomorph.isLocalDiffeomorph v.1

@[simp, grind =]
theorem diffeomorph_symm_self {o : M} (ho : IsPole I M o) :
    ho.diffeomorph.symm o = 0 := by
  simpa only [TauCeti.Manifold.riemannianExp_zero] using ho.diffeomorph_symm_riemannianExp 0

@[simp, grind =]
theorem homeomorph_symm_self {o : M} (ho : IsPole I M o) :
    ho.homeomorph.symm o = 0 :=
  ho.diffeomorph_symm_self

end BoundarylessT2

end IsPole

end PoleDef

/-! ### Metric and geodesic consequences of a Riemannian pole -/

private lemma riemannianExp_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {a b : M} (hab : a = b) (x : TangentSpace I a) :
    TauCeti.Manifold.riemannianExp I M b (cast (congrArg (TangentSpace I) hab) x) =
      TauCeti.Manifold.riemannianExp I M a x := by
  subst hab; rfl

private lemma norm_cast_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {a b : M} (hab : a = b) (x : TangentSpace I a) :
    ‖cast (congrArg (TangentSpace I) hab) x‖ = ‖x‖ := by
  subst hab; rfl

private lemma smul_cast_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {a b : M} (hab : a = b) (c : ℝ) (x : TangentSpace I a) :
    c • cast (congrArg (TangentSpace I) hab) x =
      cast (congrArg (TangentSpace I) hab) (c • x) := by
  subst hab; rfl

section PoleMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a boundaryless smooth Riemannian manifold whose distance is the Riemannian distance, a point
$o \in M$ is a pole if and only if `Set.univ` is a normal domain at $o$. -/
theorem isPole_iff_isNormalDomain_univ {o : M} :
    IsPole I M o ↔ TauCeti.Manifold.IsNormalDomain I M o univ := by
  refine ⟨IsPole.isNormalDomain_univ, fun h ↦ ?_⟩
  have hexp : TauCeti.Manifold.expDomain I M o = univ :=
    eq_univ_of_forall fun v ↦ h.subset_expDomain (mem_univ v)
  have hinj : Injective (TauCeti.Manifold.riemannianExp I M o) := injOn_univ.mp h.injOn
  have hsurj : Surjective (TauCeti.Manifold.riemannianExp I M o) := fun q ↦
    let ⟨v, hv, _⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp q
    ⟨v, hv⟩
  have hld : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I o) I ∞
      (TauCeti.Manifold.riemannianExp I M o) :=
    fun v ↦ h.isLocalDiffeomorphOn ⟨v, mem_univ v⟩
  exact ⟨hld.diffeomorphOfBijective ⟨hinj, hsurj⟩,
    fun v ↦ congrFun (hld.coe_diffeomorphOfBijective ⟨hinj, hsurj⟩) v⟩

namespace IsPole

variable {I M}

/-- A Riemannian manifold admitting a pole is a proper metric space (closed bounded sets are
compact). -/
theorem properSpace {o : M} (ho : IsPole I M o) : ProperSpace M :=
  TauCeti.Manifold.properSpace_of_expDomain_eq_univ ho.expDomain_eq_univ

/-- A Riemannian manifold admitting a pole is automatically complete as a metric space. -/
theorem completeSpace {o : M} (ho : IsPole I M o) : CompleteSpace M := by
  let _ : ProperSpace M := ho.properSpace
  exact complete_of_proper

/-- At a pole $o \in M$, the distance from $o$ to $\exp_o(v)$ equals $\|v\|$ for every
$v \in T_o M$. -/
theorem dist_riemannianExp_eq_norm {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    dist o (TauCeti.Manifold.riemannianExp I M o v) = ‖v‖ := by
  have hed := ho.isNormalDomain_univ.edist_riemannianExp_eq (subset_univ _)
    (mem_closedBall_zero_iff.mpr (le_refl ‖v‖))
  rw [dist_edist, hed, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg v)]

/-- Every geodesic starting from a pole $o \in M$ is minimizing: for every $v \in T_o M$, the
maximal geodesic $t \mapsto \exp_o(t v)$ on $[0, 1]$ is a metric geodesic segment from $o$ to
$\exp_o(v)$. -/
theorem isGeodesicSegment_maximalGeodesic {o : M} (ho : IsPole I M o) (v : TangentSpace I o) :
    TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M o v) o
      (TauCeti.Manifold.riemannianExp I M o v) :=
  TauCeti.Manifold.isGeodesicSegment_maximalGeodesic (ho.dist_riemannianExp_eq_norm v).symm.le

/-- Broken radial geodesics through an intermediate point of an all-time unit-speed geodesic cannot
realize endpoint distance unless they continue without a corner. -/
private theorem riemannianExp_eq_maximalGeodesic_add {p : M} {u : TangentSpace I p}
    (hu : TauCeti.Manifold.geodesicInterval I M p u = univ) (hu1 : ‖u‖ = 1) {s : ℝ} (hs : 0 < s)
    {z : TangentSpace I (TauCeti.Manifold.maximalGeodesic I M p u s)}
    (hz : z ∈ TauCeti.Manifold.expDomain I M (TauCeti.Manifold.maximalGeodesic I M p u s))
    (hdist : s + ‖z‖ ≤
      dist p (TauCeti.Manifold.riemannianExp I M (TauCeti.Manifold.maximalGeodesic I M p u s) z)) :
    TauCeti.Manifold.riemannianExp I M (TauCeti.Manifold.maximalGeodesic I M p u s) z =
      TauCeti.Manifold.maximalGeodesic I M p u (s + ‖z‖) := by
  set V := TauCeti.Manifold.curveVelocityWithin I (TauCeti.Manifold.maximalGeodesic I M p u)
    (TauCeti.Manifold.geodesicInterval I M p u) s
  have hsJ : s ∈ TauCeti.Manifold.geodesicInterval I M p u := hu ▸ mem_univ s
  have hexp (τ : ℝ) :
      TauCeti.Manifold.riemannianExp I M (TauCeti.Manifold.maximalGeodesic I M p u s) (τ • V) =
        TauCeti.Manifold.maximalGeodesic I M p u (s + τ) := by
    rw [TauCeti.Manifold.riemannianExp_smul,
      ← TauCeti.Manifold.maximalGeodesic_add hsJ (hu ▸ mem_univ _)]
  have hV : ‖V‖ = 1 := (TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic hsJ).trans hu1
  have hback : (-s) • V ∈
      TauCeti.Manifold.expDomain I M (TauCeti.Manifold.maximalGeodesic I M p u s) := by
    rw [← TauCeti.Manifold.mem_geodesicInterval_iff_smul_mem_expDomain,
      TauCeti.Manifold.mem_geodesicInterval_maximalGeodesic_iff hsJ, hu]
    exact mem_univ _
  have hray : SameRay ℝ ((-s) • V) (-z) := by
    by_contra h
    have hlt := TauCeti.Manifold.dist_riemannianExp_lt_norm_add_norm hback hz h
    rw [hexp, add_neg_cancel, TauCeti.Manifold.maximalGeodesic_zero, norm_smul, hV, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hs] at hlt
    linarith
  have hVz : SameRay ℝ V z := by
    rw [neg_smul, sameRay_neg_iff] at hray
    simpa [inv_smul_smul₀ hs.ne'] using hray.pos_smul_left (inv_pos.mpr hs)
  have hz' : z = ‖z‖ • V := by simpa [hV] using hVz.norm_smul_eq
  rw [hz', hexp, norm_smul, hV, mul_one, norm_norm]

/-- **Uniqueness of minimizing geodesic segments from a pole**: if $o \in M$ is a pole and $\gamma$
is any metric geodesic segment from $o$ to $\exp_o(v)$, then $\gamma$ agrees with
`maximalGeodesic I M o v` on $[0, 1]$. -/
theorem eqOn_maximalGeodesic_of_isGeodesicSegment {o : M} (ho : IsPole I M o)
    {v : TangentSpace I o} {γ : ℝ → M}
    (hγ : TauCeti.IsGeodesicSegment γ o (TauCeti.Manifold.riemannianExp I M o v)) :
    EqOn γ (TauCeti.Manifold.maximalGeodesic I M o v) (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hγ.source, TauCeti.Manifold.maximalGeodesic_zero]
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [hγ.target, TauCeti.Manifold.riemannianExp_def]
  by_cases hv0 : v = 0
  · subst hv0
    have hd : dist o (γ t) = 0 := by
      rw [hγ.dist_source_apply ht, TauCeti.Manifold.riemannianExp_zero, dist_self, mul_zero]
    rw [(dist_eq_zero.mp hd).symm, TauCeti.Manifold.maximalGeodesic_zero_velocity]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set w : TangentSpace I o := ho.diffeomorph.symm (γ t)
    have hw_exp : TauCeti.Manifold.riemannianExp I M o w = γ t :=
      ho.riemannianExp_diffeomorph_symm (γ t)
    have hw_norm : ‖w‖ = t * ‖v‖ := by
      rw [← ho.dist_riemannianExp_eq_norm w, hw_exp, hγ.dist_source_apply ht,
        ho.dist_riemannianExp_eq_norm v]
    have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact mul_pos ht0 hv_pos
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
    set u : TangentSpace I o := ‖w‖⁻¹ • w
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw0
    have hu_int : TauCeti.Manifold.geodesicInterval I M o u = univ := by
      rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, ho.expDomain_eq_univ,
        preimage_univ]
    have hγt_eq : TauCeti.Manifold.maximalGeodesic I M o u ‖w‖ = γ t := by
      rw [← TauCeti.Manifold.riemannianExp_smul, smul_inv_smul₀ hw_pos.ne', hw_exp]
    have hexp_γt : TauCeti.Manifold.expDomain I M (γ t) = univ :=
      (TauCeti.Manifold.expDomain_eq_univ_iff_forall o).mp ho.expDomain_eq_univ (γ t)
    obtain ⟨z, hz_exp, hz_norm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_γt
      (TauCeti.Manifold.riemannianExp I M o v)
    have hz_len : ‖z‖ = (1 - t) * ‖v‖ := by
      rw [hz_norm, hγ.dist_apply_target ht, ho.dist_riemannianExp_eq_norm v]
    have hsum : ‖w‖ + ‖z‖ = ‖v‖ := by rw [hw_norm, hz_len]; ring
    let z' : TangentSpace I (TauCeti.Manifold.maximalGeodesic I M o u ‖w‖) :=
      cast (congrArg (TangentSpace I) hγt_eq.symm) z
    have hz'_exp : TauCeti.Manifold.riemannianExp I M
        (TauCeti.Manifold.maximalGeodesic I M o u ‖w‖) z' =
        TauCeti.Manifold.riemannianExp I M o v :=
      (riemannianExp_cast hγt_eq.symm z).trans hz_exp
    have hz'_norm : ‖z'‖ = ‖z‖ := norm_cast_tangentSpace hγt_eq.symm z
    have hz'_dom : z' ∈ TauCeti.Manifold.expDomain I M
        (TauCeti.Manifold.maximalGeodesic I M o u ‖w‖) := by
      have hdom := (TauCeti.Manifold.expDomain_eq_univ_iff_forall o).mp ho.expDomain_eq_univ
        (TauCeti.Manifold.maximalGeodesic I M o u ‖w‖)
      exact hdom ▸ mem_univ z'
    have hdist_ge : ‖w‖ + ‖z'‖ ≤ dist o (TauCeti.Manifold.riemannianExp I M
        (TauCeti.Manifold.maximalGeodesic I M o u ‖w‖) z') := by
      rw [hz'_norm, hsum, hz'_exp, ho.dist_riemannianExp_eq_norm v]
    have hno_corner := riemannianExp_eq_maximalGeodesic_add hu_int hu1 hw_pos hz'_dom hdist_ge
    rw [hz'_exp, hz'_norm, hsum, ← TauCeti.Manifold.riemannianExp_smul] at hno_corner
    have hv_eq : v = ‖v‖ • u := ho.injective_riemannianExp hno_corner
    have hw_eq : w = t • v := by
      calc w = ‖w‖ • u := (smul_inv_smul₀ hw_pos.ne' w).symm
        _ = (t * ‖v‖) • u := by rw [hw_norm]
        _ = t • (‖v‖ • u) := mul_smul t ‖v‖ u
        _ = t • v := by rw [← hv_eq]
    rw [← hw_exp, hw_eq, TauCeti.Manifold.riemannianExp_smul]

end IsPole

end PoleMetric

/-! ### Concrete flat and negatively curved Riemannian pole witnesses -/

section PoleWitnesses

/-- Every point $o$ of a finite-dimensional real inner product space $F$ is a Riemannian pole. -/
theorem isPole_model_space {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (o : F) :
    IsPole 𝓘(ℝ, F) F o :=
  (isPole_iff_isNormalDomain_univ 𝓘(ℝ, F) F).mpr
    (TauCeti.Manifold.isNormalDomain_model_space o isOpen_univ (mem_univ 0) (starConvex_univ 0))

/-- In the hyperbolic upper half-space `TauCeti.UpperHalfSpace E` over any finite-dimensional real
inner product space $E$ (constant sectional curvature $-1$ when $\dim E \ge 1$), the canonical
origin `(0, 1)` (`TauCeti.upperHalfSpaceOrigin E`) is a Riemannian pole. -/
theorem isPole_upperHalfSpaceOrigin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    IsPole 𝓘(ℝ, WithLp 2 (E × ℝ)) (TauCeti.UpperHalfSpace E) (TauCeti.upperHalfSpaceOrigin E) := by
  let _ : MetricSpace (TauCeti.UpperHalfSpace E) :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (TauCeti.UpperHalfSpace E)
  exact (isPole_iff_isNormalDomain_univ 𝓘(ℝ, WithLp 2 (E × ℝ)) (TauCeti.UpperHalfSpace E)).mpr
    TauCeti.isNormalDomain_univ_upperHalfSpace

/-- Concrete $2$-dimensional negatively curved pole witness: `(0, 1)` is a pole of the Poincaré
upper half-plane $\mathbb{H}^2 = \mathrm{UpperHalfSpace}(\mathbb{R}^1)$ of constant sectional
curvature $-1$. -/
theorem isPole_hyperbolicPlaneOrigin :
    IsPole 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
      (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
      (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1))) :=
  isPole_upperHalfSpaceOrigin

end PoleWitnesses

/-! ### Part 3: Geodesic convexity, manifold invariance of domain, and tangent star bodies -/

section GeodesicConvexity

/-- A subset $V$ of a metric space $M$ is *geodesically convex* if any two points $x, y \in V$ are
connected by a unique metric geodesic segment on $[0, 1]$ and that minimizing segment lies entirely
in $V$. -/
def IsGeodesicallyConvex {M : Type*} [MetricSpace M] (V : Set M) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V,
    (∃ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y) ∧
    (∀ γ₁ γ₂ : ℝ → M, TauCeti.IsGeodesicSegment γ₁ x y →
      TauCeti.IsGeodesicSegment γ₂ x y → EqOn γ₁ γ₂ (Icc 0 1)) ∧
    (∀ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V)

/-- Definitional unfolding of `IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvex_def {M : Type*} [MetricSpace M] (V : Set M) :
    IsGeodesicallyConvex V ↔
      ∀ x ∈ V, ∀ y ∈ V,
        (∃ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y) ∧
        (∀ γ₁ γ₂ : ℝ → M, TauCeti.IsGeodesicSegment γ₁ x y →
          TauCeti.IsGeodesicSegment γ₂ x y → EqOn γ₁ γ₂ (Icc 0 1)) ∧
        (∀ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V) :=
  Iff.rfl

/-- A subset $V$ of a metric space $M$ is *weakly geodesically convex* (totally convex with respect
to minimizing segments) if every metric geodesic segment connecting two points of $V$ maps $[0, 1]$
into $V$. -/
def IsWeaklyGeodesicallyConvex {M : Type*} [MetricSpace M] (V : Set M) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V

/-- Definitional unfolding of `IsWeaklyGeodesicallyConvex`. -/
theorem isWeaklyGeodesicallyConvex_def {M : Type*} [MetricSpace M] (V : Set M) :
    IsWeaklyGeodesicallyConvex V ↔
      ∀ x ∈ V, ∀ y ∈ V, ∀ γ : ℝ → M, TauCeti.IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V :=
  Iff.rfl

/-- Every geodesically convex subset is weakly geodesically convex. -/
theorem IsGeodesicallyConvex.isWeaklyGeodesicallyConvex {M : Type*} [MetricSpace M] {V : Set M}
    (hV : IsGeodesicallyConvex V) : IsWeaklyGeodesicallyConvex V :=
  fun x hx y hy ↦ (hV x hx y hy).2.2

/-- In any real inner product space $F$, geodesic convexity coincides with ordinary linear convexity
`Convex ℝ V`. -/
theorem isGeodesicallyConvex_iff_convex {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V : Set F} :
    IsGeodesicallyConvex V ↔ Convex ℝ V := by
  refine ⟨fun hV x hx y hy a b ha hb hab ↦ ?_, fun hV x hx y hy ↦ ?_⟩
  · have hmem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hmap := (hV x hx y hy).2.2 (AffineMap.lineMap x y) (TauCeti.isGeodesicSegment_lineMap x y)
      hmem
    have heq : AffineMap.lineMap x y b = a • x + b • y := by
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    rwa [heq] at hmap
  · refine ⟨⟨AffineMap.lineMap x y, TauCeti.isGeodesicSegment_lineMap x y⟩,
      fun γ₁ γ₂ hγ₁ hγ₂ t ht ↦ (hγ₁.eq_lineMap ht).trans (hγ₂.eq_lineMap ht).symm,
      fun γ hγ t ht ↦ ?_⟩
    rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_module]
    exact hV hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end GeodesicConvexity

/-! ### Manifold invariance of domain for boundaryless charted manifolds -/

section ManifoldInvariance

/-- Recharts a topological space `N` charted on `H` along a model homeomorphism `H ≃ₜ H'`. -/
@[instance_reducible]
private def chartedSpaceOfModelHomeomorph {H H' N : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H N] (eH : H ≃ₜ H') :
    ChartedSpace H' N where
  atlas := (fun e : OpenPartialHomeomorph N H ↦ e.trans eH.toOpenPartialHomeomorph) '' atlas H N
  chartAt x := (chartAt H x).trans eH.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source H x, trivial⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H x)

/-- Homeomorphism `H ≃ₜ EuclideanSpace ℝ (Fin n)` for a boundaryless model with corners over an
`n`-dimensional real normed space `E`. -/
private def modelHomeomorphEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] {n : ℕ} (hn : Module.finrank ℝ E = n) :
    H ≃ₜ EuclideanSpace ℝ (Fin n) :=
  let eI : H ≃ₜ E :=
    { toFun := I
      invFun := I.symm
      left_inv := I.left_inv
      right_inv := fun y ↦ I.right_inv (I.range_eq_univ.symm ▸ mem_univ y)
      continuous_toFun := I.continuous
      continuous_invFun := I.continuous_symm }
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((Module.finBasisOfFinrankEq ℝ E hn).equivFun.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  eI.trans eE.toHomeomorph

/-- **Local invariance of domain on boundaryless manifolds of equal finite dimension**: if $N_1$ and
$N_2$ are charted over boundaryless models $I_1$ and $I_2$ whose model vector spaces $E_1, E_2$
have equal finite real dimension, then any map $g : N_1 \to N_2$ that is continuous and injective on
an open set $U \subseteq N_1$ maps $U$ onto an open subset $g(U) \subseteq N_2$. -/
theorem isOpen_image_of_continuousOn_injOn_manifold
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [I₂.Boundaryless]
    {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
    (hdim : Module.finrank ℝ E₁ = Module.finrank ℝ E₂)
    {U : Set N₁} (hU : IsOpen U) {g : N₁ → N₂}
    (hg_cont : ContinuousOn g U) (hg_inj : InjOn g U) :
    IsOpen (g '' U) := by
  set n := Module.finrank ℝ E₁
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁ :=
    chartedSpaceOfModelHomeomorph (modelHomeomorphEuclidean I₁ rfl)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂ :=
    chartedSpaceOfModelHomeomorph (modelHomeomorphEuclidean I₂ hdim.symm)
  exact ChartedSpace.isOpen_image_of_continuousOn_injOn n hU hg_cont hg_inj

end ManifoldInvariance

/-! ### Tangent star-body preimage of a compact geodesically convex set -/

section TangentMinPreimageDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The minimizing tangent preimage
$\{v \in T_{p_0} M \mid \exp_{p_0}(v) \in V \text{ and } d(p_0, \exp_{p_0}(v)) = \|v\|\}$
of a subset $V \subseteq M$ at a base point $p_0 \in M$. -/
def tangentMinPreimage (p₀ : M) (V : Set M) : Set (TangentSpace I p₀) :=
  {v : TangentSpace I p₀ |
    TauCeti.Manifold.riemannianExp I M p₀ v ∈ V ∧
      dist p₀ (TauCeti.Manifold.riemannianExp I M p₀ v) = ‖v‖}

/-- Definitional unfolding of `tangentMinPreimage`. -/
theorem tangentMinPreimage_def (p₀ : M) (V : Set M) :
    tangentMinPreimage I M p₀ V =
      {v : TangentSpace I p₀ |
        TauCeti.Manifold.riemannianExp I M p₀ v ∈ V ∧
          dist p₀ (TauCeti.Manifold.riemannianExp I M p₀ v) = ‖v‖} :=
  rfl

variable {I M} in
@[simp, grind =]
theorem mem_tangentMinPreimage {p₀ : M} {V : Set M} {v : TangentSpace I p₀} :
    v ∈ tangentMinPreimage I M p₀ V ↔
      TauCeti.Manifold.riemannianExp I M p₀ v ∈ V ∧
        dist p₀ (TauCeti.Manifold.riemannianExp I M p₀ v) = ‖v‖ :=
  Iff.rfl

end TangentMinPreimageDef

section TangentStarBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- At a pole $o \in M$, every tangent vector is minimizing, so `tangentMinPreimage I M o V`
coincides with the full exponential preimage `(riemannianExp I M o) ⁻¹' V`. -/
theorem tangentMinPreimage_eq_preimage_of_isPole {o : M} (ho : IsPole I M o) (V : Set M) :
    tangentMinPreimage I M o V = TauCeti.Manifold.riemannianExp I M o ⁻¹' V := by
  ext v
  simp [ho.dist_riemannianExp_eq_norm v]

/-- If $V \subseteq M$ is weakly geodesically convex and $p_0 \in V$, then
`tangentMinPreimage I M p₀ V` is star-shaped at $0 \in T_{p_0} M$. -/
theorem starConvex_tangentMinPreimage {p₀ : M} {V : Set M}
    (hV_wconv : IsWeaklyGeodesicallyConvex V) (hp₀ : p₀ ∈ V) :
    StarConvex ℝ (0 : TangentSpace I p₀) (tangentMinPreimage I M p₀ V) := by
  rw [starConvex_zero_iff]
  intro v hv t ht0 ht1
  refine ⟨?_, TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hv.2 ⟨ht0, ht1⟩⟩
  have hseg := TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hv.2.symm.le
  simpa only [TauCeti.Manifold.riemannianExp_smul] using hV_wconv p₀ hp₀ _ hv.1 _ hseg ⟨ht0, ht1⟩

section CompleteMinimizingOpenness

variable [CompleteSpace M]

/-- Strictly before a minimizing endpoint $\exp_q(w_0)$ ($d(q, \exp_q(w_0)) = \|w_0\|$,
$0 \le \tau < 1$), `riemannianExp I M q` is a $C^\infty$ local diffeomorphism at $\tau w_0$. -/
theorem isLocalDiffeomorphAt_riemannianExp_of_lt_minimizing {q : M} {w₀ : TangentSpace I q}
    (hmin : dist q (TauCeti.Manifold.riemannianExp I M q w₀) = ‖w₀‖) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞
      (TauCeti.Manifold.riemannianExp I M q) (τ • w₀) := by
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · simpa using TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero (I := I) (M := M) q
  by_cases hw₀ : w₀ = 0
  · simpa [hw₀] using TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_zero (I := I) (M := M) q
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  set u : TangentSpace I q := ‖w₀‖⁻¹ • w₀
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw₀
  have hr_pos : 0 < τ * ‖w₀‖ := mul_pos hτ_pos hw₀_pos
  have hrr' : τ * ‖w₀‖ < ‖w₀‖ := mul_lt_of_lt_one_left hw₀_pos hτ1
  have hmin_u : dist q (TauCeti.Manifold.riemannianExp I M q (‖w₀‖ • u)) = ‖w₀‖ := by
    rwa [smul_inv_smul₀ hw₀_pos.ne']
  have hinj := TauCeti.Manifold.injective_mfderiv_riemannianExp_of_lt_minimizing hu1 hr_pos hrr'
    hmin_u
  have hsmul : (τ * ‖w₀‖) • u = τ • w₀ := by
    rw [mul_smul, smul_inv_smul₀ hw₀_pos.ne']
  rw [hsmul] at hinj
  have hdom : τ • w₀ ∈ TauCeti.Manifold.expDomain I M q := by
    rw [TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) q]
    exact mem_univ _
  exact TauCeti.Manifold.isLocalDiffeomorphAt_riemannianExp_of_injective_mfderiv hdom hinj

/-- **Local openness of the minimizing property strictly before a minimizing endpoint**: on a
complete Riemannian manifold, if $d(q, \exp_q(w_0)) = \|w_0\|$ and $0 \le \tau < 1$, then
$d(q, \exp_q(w)) = \|w\|$ holds for all $w$ in a neighborhood of $\tau w_0$ in $T_q M$. -/
theorem eventually_dist_riemannianExp_eq_norm_of_lt_minimizing {q : M} {w₀ : TangentSpace I q}
    (hmin : dist q (TauCeti.Manifold.riemannianExp I M q w₀) = ‖w₀‖) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    ∀ᶠ w in 𝓝 (τ • w₀), dist q (TauCeti.Manifold.riemannianExp I M q w) = ‖w‖ := by
  have hzero_case : ∀ᶠ w in 𝓝 (0 : TangentSpace I q),
      dist q (TauCeti.Manifold.riemannianExp I M q w) = ‖w‖ := by
    obtain ⟨R, hR, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) q
    filter_upwards [Metric.ball_mem_nhds (0 : TangentSpace I q) hR] with w hw
    have hed := hU.edist_riemannianExp_eq_of_mem_ball Subset.rfl hw
    rw [dist_edist, hed, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg w)]
  rcases hτ0.eq_or_lt with rfl | hτ_pos
  · simpa using hzero_case
  by_cases hw₀ : w₀ = 0
  · simpa [hw₀] using hzero_case
  by_contra hnot
  let _ : FiniteDimensional ℝ (TangentSpace I q) := inferInstanceAs (FiniteDimensional ℝ E)
  have hexp_univ : TauCeti.Manifold.expDomain I M q = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) q
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M q) := by
    rw [← continuousOn_univ, ← hexp_univ]
    exact TauCeti.Manifold.continuousOn_riemannianExp q
  have hex_seq : ∀ n : ℕ, ∃ w ∈ ball (τ • w₀) (1 / ((n : ℝ) + 1)),
      dist q (TauCeti.Manifold.riemannianExp I M q w) ≠ ‖w‖ := by
    intro n
    by_contra hn
    push Not at hn
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds _ (by positivity)) hn)
  choose wSeq hwSeq_ball hwSeq_ne using hex_seq
  have hwSeq_tendsto : Tendsto wSeq atTop (𝓝 (τ • w₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (mem_ball.mp (hwSeq_ball n)).trans ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      |>.trans_lt hN)
  have hwSeq_lt : ∀ n : ℕ, dist q (TauCeti.Manifold.riemannianExp I M q (wSeq n)) < ‖wSeq n‖ :=
    fun n ↦ lt_of_le_of_ne (TauCeti.Manifold.dist_riemannianExp_le q (wSeq n)) (hwSeq_ne n)
  choose zSeq hzSeq_exp hzSeq_norm using fun n ↦
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_univ
      (TauCeti.Manifold.riemannianExp I M q (wSeq n))
  have hzSeq_mem : ∀ n : ℕ, zSeq n ∈ closedBall (0 : TangentSpace I q) (‖τ • w₀‖ + 1) := by
    intro n
    rw [mem_closedBall_zero_iff, hzSeq_norm n]
    have hlt := (hwSeq_lt n).le
    have hwn : ‖wSeq n‖ ≤ ‖τ • w₀‖ + 1 / ((n : ℝ) + 1) := by
      have h := norm_sub_norm_le (wSeq n) (τ • w₀)
      have hb : ‖wSeq n - τ • w₀‖ < 1 / ((n : ℝ) + 1) := by
        simpa [dist_eq_norm] using mem_ball.mp (hwSeq_ball n)
      linarith
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity)
    linarith
  obtain ⟨zLim, -, φ, hφ_mono, hz_subseq⟩ :=
    (isCompact_closedBall (0 : TangentSpace I q) (‖τ • w₀‖ + 1)).tendsto_subseq hzSeq_mem
  have hw_subseq : Tendsto (wSeq ∘ φ) atTop (𝓝 (τ • w₀)) :=
    hwSeq_tendsto.comp hφ_mono.tendsto_atTop
  have hzLim_exp : TauCeti.Manifold.riemannianExp I M q zLim =
      TauCeti.Manifold.riemannianExp I M q (τ • w₀) := by
    refine tendsto_nhds_unique ((hexp_cont.tendsto zLim).comp hz_subseq) ?_
    have heq : (TauCeti.Manifold.riemannianExp I M q ∘ zSeq ∘ φ) =
        (TauCeti.Manifold.riemannianExp I M q ∘ wSeq ∘ φ) :=
      funext fun n ↦ hzSeq_exp (φ n)
    rw [heq]
    exact (hexp_cont.tendsto (τ • w₀)).comp hw_subseq
  have hτ_min : dist q (TauCeti.Manifold.riemannianExp I M q (τ • w₀)) = ‖τ • w₀‖ :=
    TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hmin ⟨hτ_pos.le, hτ1.le⟩
  have hzLim_norm : ‖zLim‖ = ‖τ • w₀‖ := by
    have h1 : Tendsto (fun n ↦ ‖zSeq (φ n)‖) atTop (𝓝 ‖zLim‖) := hz_subseq.norm
    have h2 : Tendsto (fun n ↦ dist q (TauCeti.Manifold.riemannianExp I M q (wSeq (φ n)))) atTop
        (𝓝 (dist q (TauCeti.Manifold.riemannianExp I M q (τ • w₀)))) :=
      (continuous_const.dist hexp_cont).tendsto (τ • w₀) |>.comp hw_subseq
    have heq : (fun n ↦ ‖zSeq (φ n)‖) =
        fun n ↦ dist q (TauCeti.Manifold.riemannianExp I M q (wSeq (φ n))) :=
      funext fun n ↦ hzSeq_norm (φ n)
    rw [heq] at h1
    rw [hτ_min] at h2
    exact tendsto_nhds_unique h1 h2
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  set r := ‖τ • w₀‖ with hr_def
  have hr_eq : r = τ * ‖w₀‖ := by rw [hr_def, norm_smul, Real.norm_of_nonneg hτ_pos.le]
  have hr_pos : 0 < r := by rw [hr_eq]; exact mul_pos hτ_pos hw₀_pos
  have hrr' : r < ‖w₀‖ := by rw [hr_eq]; exact mul_lt_of_lt_one_left hw₀_pos hτ1
  have hzLim_ne : zLim ≠ 0 := norm_ne_zero_iff.mp (hzLim_norm.trans_gt hr_pos).ne'
  set u : TangentSpace I q := ‖w₀‖⁻¹ • w₀
  set u' : TangentSpace I q := ‖zLim‖⁻¹ • zLim
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw₀
  have hu'1 : ‖u'‖ = 1 := norm_smul_inv_norm hzLim_ne
  have hu_int : TauCeti.Manifold.geodesicInterval I M q u = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  have hu'_int : TauCeti.Manifold.geodesicInterval I M q u' = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  have hp_u : TauCeti.Manifold.maximalGeodesic I M q u r =
      TauCeti.Manifold.riemannianExp I M q (τ • w₀) := by
    rw [← TauCeti.Manifold.riemannianExp_smul, hr_eq, mul_smul, smul_inv_smul₀ hw₀_pos.ne']
  have hp_u' : TauCeti.Manifold.maximalGeodesic I M q u' r =
      TauCeti.Manifold.riemannianExp I M q (τ • w₀) := by
    rw [← TauCeti.Manifold.riemannianExp_smul, ← hzLim_norm,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hzLim_ne), hzLim_exp]
  have hp_eq : TauCeti.Manifold.maximalGeodesic I M q u' r =
      TauCeti.Manifold.maximalGeodesic I M q u r := hp_u'.trans hp_u.symm
  set p₁ := TauCeti.Manifold.maximalGeodesic I M q u r
  set V_u := TauCeti.Manifold.curveVelocityWithin I (TauCeti.Manifold.maximalGeodesic I M q u)
    (TauCeti.Manifold.geodesicInterval I M q u) r
  set V_u' := TauCeti.Manifold.curveVelocityWithin I (TauCeti.Manifold.maximalGeodesic I M q u')
    (TauCeti.Manifold.geodesicInterval I M q u') r
  have hVu_norm : ‖V_u‖ = 1 :=
    (TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic (hu_int ▸ mem_univ r)).trans hu1
  have hVu'_norm : ‖V_u'‖ = 1 :=
    (TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic (hu'_int ▸ mem_univ r)).trans hu'1
  let W_fwd : TangentSpace I (TauCeti.Manifold.maximalGeodesic I M q u' r) :=
    cast (congrArg (TangentSpace I) hp_eq.symm) ((‖w₀‖ - r) • V_u)
  have hW_fwd_exp : TauCeti.Manifold.riemannianExp I M
      (TauCeti.Manifold.maximalGeodesic I M q u' r) W_fwd =
      TauCeti.Manifold.riemannianExp I M q w₀ := by
    rw [riemannianExp_cast hp_eq.symm, TauCeti.Manifold.riemannianExp_smul,
      ← TauCeti.Manifold.maximalGeodesic_add (hu_int ▸ mem_univ r) (hu_int ▸ mem_univ _),
      add_sub_cancel, ← TauCeti.Manifold.riemannianExp_smul, smul_inv_smul₀ hw₀_pos.ne']
  have hW_fwd_norm : ‖W_fwd‖ = ‖w₀‖ - r := by
    rw [norm_cast_tangentSpace hp_eq.symm, norm_smul, hVu_norm, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hrr'.le)]
  have hexp_p₁ : TauCeti.Manifold.expDomain I M
      (TauCeti.Manifold.maximalGeodesic I M q u' r) = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) _
  have hray_vel : SameRay ℝ ((-r) • V_u') (-W_fwd) := by
    by_contra hnr
    have hback_exp : TauCeti.Manifold.riemannianExp I M
        (TauCeti.Manifold.maximalGeodesic I M q u' r) ((-r) • V_u') = q := by
      rw [TauCeti.Manifold.riemannianExp_smul,
        ← TauCeti.Manifold.maximalGeodesic_add (hu'_int ▸ mem_univ r) (hu'_int ▸ mem_univ _),
        add_neg_cancel, TauCeti.Manifold.maximalGeodesic_zero]
    have hlt := TauCeti.Manifold.dist_riemannianExp_lt_norm_add_norm
      (hexp_p₁ ▸ mem_univ ((-r) • V_u')) (hexp_p₁ ▸ mem_univ W_fwd) hnr
    rw [hback_exp, hW_fwd_exp, hmin, norm_smul, hVu'_norm, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_pos hr_pos, hW_fwd_norm] at hlt
    linarith
  have hV_ray : SameRay ℝ V_u' W_fwd := by
    rw [neg_smul, sameRay_neg_iff] at hray_vel
    simpa [inv_smul_smul₀ hr_pos.ne'] using hray_vel.pos_smul_left (inv_pos.mpr hr_pos)
  have hW_eq : W_fwd = (‖w₀‖ - r) • V_u' := by
    have h := hV_ray.norm_smul_eq
    rwa [hVu'_norm, one_smul, hW_fwd_norm] at h
  have hgeo_eq : ∀ t : ℝ, TauCeti.Manifold.maximalGeodesic I M q u' t =
      TauCeti.Manifold.maximalGeodesic I M q u t := by
    intro t
    have h1 : TauCeti.Manifold.maximalGeodesic I M q u' t =
        TauCeti.Manifold.riemannianExp I M (TauCeti.Manifold.maximalGeodesic I M q u' r)
          ((t - r) • V_u') := by
      rw [TauCeti.Manifold.riemannianExp_smul,
        ← TauCeti.Manifold.maximalGeodesic_add (hu'_int ▸ mem_univ r) (hu'_int ▸ mem_univ _),
        add_sub_cancel]
    have h2 : TauCeti.Manifold.maximalGeodesic I M q u t =
        TauCeti.Manifold.riemannianExp I M p₁ ((t - r) • V_u) := by
      rw [TauCeti.Manifold.riemannianExp_smul,
        ← TauCeti.Manifold.maximalGeodesic_add (hu_int ▸ mem_univ r) (hu_int ▸ mem_univ _),
        add_sub_cancel]
    have hsub_pos : 0 < ‖w₀‖ - r := sub_pos.mpr hrr'
    have hV_cast : V_u' = cast (congrArg (TangentSpace I) hp_eq.symm) V_u := by
      apply smul_right_injective _ hsub_pos.ne'
      change (‖w₀‖ - r) • V_u' = (‖w₀‖ - r) • cast (congrArg (TangentSpace I) hp_eq.symm) V_u
      rw [← hW_eq, smul_cast_tangentSpace hp_eq.symm]
    have hsmul_eq : (t - r) • V_u' =
        cast (congrArg (TangentSpace I) hp_eq.symm) ((t - r) • V_u) := by
      rw [hV_cast, smul_cast_tangentSpace hp_eq.symm]
    rw [h1, h2, hsmul_eq, riemannianExp_cast hp_eq.symm]
  obtain ⟨R, hR, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) q
  set δ := R / 2
  have hδ_pos : 0 < δ := half_pos hR
  have hδ_lt : δ < R := half_lt_self hR
  have hu'_eq_u : u' = u := by
    have hexp_δ : TauCeti.Manifold.riemannianExp I M q (δ • u') =
        TauCeti.Manifold.riemannianExp I M q (δ • u) := by
      rw [TauCeti.Manifold.riemannianExp_smul, TauCeti.Manifold.riemannianExp_smul, hgeo_eq δ]
    have hmem_u' : δ • u' ∈ ball (0 : TangentSpace I q) R := by
      rw [mem_ball_zero_iff, norm_smul, hu'1, mul_one, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt
    have hmem_u : δ • u ∈ ball (0 : TangentSpace I q) R := by
      rw [mem_ball_zero_iff, norm_smul, hu1, mul_one, Real.norm_of_nonneg hδ_pos.le]
      exact hδ_lt
    exact smul_right_injective _ hδ_pos.ne' (hU.injOn hmem_u' hmem_u hexp_δ)
  have hzLim_eq : zLim = τ • w₀ := by
    calc zLim = ‖zLim‖ • u' := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hzLim_ne) zLim).symm
      _ = r • u := by rw [hzLim_norm, hu'_eq_u]
      _ = (τ * ‖w₀‖) • u := by rw [hr_eq]
      _ = τ • w₀ := by rw [mul_smul, smul_inv_smul₀ hw₀_pos.ne']
  rw [hzLim_eq] at hz_subseq
  have hld := isLocalDiffeomorphAt_riemannianExp_of_lt_minimizing hmin hτ_pos.le hτ1
  have htgt : hld.localInverse.target ∈ 𝓝 (τ • w₀) :=
    hld.localInverse.open_target.mem_nhds hld.localInverse_mem_target
  obtain ⟨k, hkz, hkw⟩ := ((hz_subseq.eventually htgt).and (hw_subseq.eventually htgt)).exists
  dsimp only [Function.comp_apply] at hkz hkw
  have hzw_eq : zSeq (φ k) = wSeq (φ k) := by
    rw [← hld.localInverse_left_inv hkz, ← hld.localInverse_left_inv hkw, hzSeq_exp (φ k)]
  exact (hwSeq_lt (φ k)).ne (by rw [← hzSeq_norm (φ k), hzw_eq])

/-- Core ray-interiority lemma on a complete Riemannian manifold: if $V$ is weakly geodesically
convex, $p_0 \in \mathrm{int}(V)$, $\exp_{p_0}(v) \in V$, and `maximalGeodesic I M p₀ v` is the
unique metric geodesic segment from $p_0$ to $\exp_{p_0}(v)$, then
$\exp_{p_0}(t v) \in \mathrm{int}(V)$ for every $t \in [0, 1)$. -/
private theorem riemannianExp_smul_mem_interior_of_weaklyGeodesicallyConvex
    {p₀ : M} {V : Set M} (hV_wconv : IsWeaklyGeodesicallyConvex V) (hp₀ : p₀ ∈ interior V)
    {v : TangentSpace I p₀} (hvV : TauCeti.Manifold.riemannianExp I M p₀ v ∈ V)
    (huniq : ∀ γ : ℝ → M,
      TauCeti.IsGeodesicSegment γ p₀ (TauCeti.Manifold.riemannianExp I M p₀ v) →
        EqOn γ (TauCeti.Manifold.maximalGeodesic I M p₀ v) (Icc 0 1))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    TauCeti.Manifold.riemannianExp I M p₀ (t • v) ∈ interior V := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using hp₀
  by_cases hv0 : v = 0
  · simpa [hv0] using hp₀
  set q := TauCeti.Manifold.riemannianExp I M p₀ v
  have hexp_q : TauCeti.Manifold.expDomain I M q = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) q
  have hexp_q_cont : Continuous (TauCeti.Manifold.riemannianExp I M q) := by
    rw [← continuousOn_univ, ← hexp_q]
    exact TauCeti.Manifold.continuousOn_riemannianExp q
  obtain ⟨w₀, hw₀_exp, hw₀_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_q p₀
  have hw₀_min : dist q (TauCeti.Manifold.riemannianExp I M q w₀) = ‖w₀‖ := by
    rw [hw₀_exp, hw₀_norm]
  have hseg_qp₀ : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M q w₀) q p₀ := by
    simpa [hw₀_exp] using TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hw₀_min.symm.le
  have hrev_eq : EqOn (fun s ↦ TauCeti.Manifold.maximalGeodesic I M q w₀ (1 - s))
      (TauCeti.Manifold.maximalGeodesic I M p₀ v) (Icc 0 1) :=
    huniq _ hseg_qp₀.reverse
  have hpoint_eq : TauCeti.Manifold.riemannianExp I M q ((1 - t) • w₀) =
      TauCeti.Manifold.riemannianExp I M p₀ (t • v) := by
    rw [TauCeti.Manifold.riemannianExp_smul, TauCeti.Manifold.riemannianExp_smul]
    exact hrev_eq ⟨ht0.le, ht.2.le⟩
  have hray_cont : Continuous (fun τ : ℝ ↦ TauCeti.Manifold.riemannianExp I M q (τ • w₀)) :=
    hexp_q_cont.comp (continuous_id.smul continuous_const)
  have h1_int : TauCeti.Manifold.riemannianExp I M q ((1 : ℝ) • w₀) ∈ interior V := by
    simpa [one_smul, hw₀_exp] using hp₀
  have hnhds_1 :
      {τ : ℝ | TauCeti.Manifold.riemannianExp I M q (τ • w₀) ∈ interior V} ∈ 𝓝 (1 : ℝ) :=
    hray_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h1_int)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp hnhds_1
  set τ₁ := max ((2 - t) / 2) (1 - η / 2)
  have hτ₁_gt : 1 - t < τ₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hτ₁_lt1 : τ₁ < 1 := max_lt (by linarith) (by linarith)
  have hτ₁_pos : 0 < τ₁ := (sub_pos.mpr ht.2).trans hτ₁_gt
  have hτ₁_ball : τ₁ ∈ ball (1 : ℝ) η := by
    rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hτ₁_lt1)]
    have hge : 1 - η / 2 ≤ τ₁ := le_max_right _ _
    linarith
  have hτ₁_int : TauCeti.Manifold.riemannianExp I M q (τ₁ • w₀) ∈ interior V := hη_sub hτ₁_ball
  have hmin_nhds := eventually_dist_riemannianExp_eq_norm_of_lt_minimizing hw₀_min hτ₁_pos.le
    hτ₁_lt1
  have hint_nhds : {w : TangentSpace I q | TauCeti.Manifold.riemannianExp I M q w ∈ interior V} ∈
      𝓝 (τ₁ • w₀) :=
    hexp_q_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hτ₁_int)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hmin_nhds.and hint_nhds)
  set α := (1 - t) / τ₁
  have hα_pos : 0 < α := div_pos (sub_pos.mpr ht.2) hτ₁_pos
  have hα_lt1 : α < 1 := (div_lt_one hτ₁_pos).mpr hτ₁_gt
  have hball_V : ∀ z ∈ ball ((1 - t) • w₀) (α * δ),
      TauCeti.Manifold.riemannianExp I M q z ∈ V := by
    intro z hz
    set w := α⁻¹ • z
    have hw_ball : w ∈ ball (τ₁ • w₀) δ := by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have heq : α⁻¹ • z - τ₁ • w₀ = α⁻¹ • (z - (1 - t) • w₀) := by
        rw [smul_sub, smul_smul, inv_div, div_mul_cancel₀ _ (sub_pos.mpr ht.2).ne']
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      exact (inv_mul_lt_iff₀ hα_pos).mpr hz
    obtain ⟨hw_min, hw_int⟩ := hδ_sub hw_ball
    have hseg_w := TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hw_min.symm.le
    have hmem_V := hV_wconv q hvV _ (interior_subset hw_int) _ hseg_w ⟨hα_pos.le, hα_lt1.le⟩
    rwa [← TauCeti.Manifold.riemannianExp_smul, show α • w = z from smul_inv_smul₀ hα_pos.ne' z]
      at hmem_V
  have hld := isLocalDiffeomorphAt_riemannianExp_of_lt_minimizing hw₀_min
    (sub_pos.mpr ht.2).le (by linarith : 1 - t < 1)
  rw [← hpoint_eq, mem_interior_iff_mem_nhds]
  have hinv_ball : ∀ᶠ y in 𝓝 (TauCeti.Manifold.riemannianExp I M q ((1 - t) • w₀)),
      hld.localInverse y ∈ ball ((1 - t) • w₀) (α * δ) := by
    refine hld.continuousAt_localInverse.preimage_mem_nhds ?_
    rw [hld.localInverse_left_inv hld.localInverse_mem_target]
    exact Metric.ball_mem_nhds _ (mul_pos hα_pos hδ_pos)
  filter_upwards [hinv_ball,
    hld.localInverse_open_source.mem_nhds hld.localInverse_mem_source] with y hy_ball hy_src
  rw [← hld.localInverse_right_inv hy_src]
  exact hball_V _ hy_ball

/-- On a complete Riemannian manifold, if $V$ is geodesically convex with $p_0 \in \mathrm{int}(V)$
and $v \in \mathrm{tangentMinPreimage}\; I\; M\; p_0\; V$, then
$\exp_{p_0}(t v) \in \mathrm{int}(V)$ for every $t \in [0, 1)$. -/
theorem riemannianExp_smul_mem_interior_of_isGeodesicallyConvex {p₀ : M} {V : Set M}
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ interior V)
    {v : TangentSpace I p₀} (hv : v ∈ tangentMinPreimage I M p₀ V) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    TauCeti.Manifold.riemannianExp I M p₀ (t • v) ∈ interior V :=
  riemannianExp_smul_mem_interior_of_weaklyGeodesicallyConvex hV_conv.isWeaklyGeodesicallyConvex hp₀
    hv.1 (fun γ hγ ↦ (hV_conv p₀ (interior_subset hp₀) _ hv.1).2.1 γ _ hγ
      (TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hv.2.symm.le)) ht

/-- On a complete Riemannian manifold, if $p_0 \in \mathrm{int}(V)$, then $0$ lies in the interior
of `tangentMinPreimage I M p₀ V`. -/
theorem zero_mem_interior_tangentMinPreimage {p₀ : M} {V : Set M} (hp₀ : p₀ ∈ interior V) :
    (0 : TangentSpace I p₀) ∈ interior (tangentMinPreimage I M p₀ V) := by
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M p₀) := by
    rw [← continuousOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀]
    exact TauCeti.Manifold.continuousOn_riemannianExp p₀
  have h0_int : TauCeti.Manifold.riemannianExp I M p₀ 0 ∈ interior V := by simpa using hp₀
  have hv_V : ∀ᶠ w in 𝓝 (0 : TangentSpace I p₀),
      TauCeti.Manifold.riemannianExp I M p₀ w ∈ interior V :=
    hexp_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0_int)
  have hv_min : ∀ᶠ w in 𝓝 (0 : TangentSpace I p₀),
      dist p₀ (TauCeti.Manifold.riemannianExp I M p₀ w) = ‖w‖ := by
    simpa using eventually_dist_riemannianExp_eq_norm_of_lt_minimizing
      (I := I) (q := p₀) (w₀ := 0) (by simp) le_rfl zero_lt_one
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hv_V, hv_min] with w hwV hw_min
  exact ⟨interior_subset hwV, hw_min⟩

/-- On a complete Riemannian manifold, for a geodesically convex set $V$ with
$p_0 \in \mathrm{int}(V)$, every half-open radial ray $t v$ ($v \in \mathrm{tangentMinPreimage}$,
$t \in [0, 1)$) lies in `interior (tangentMinPreimage I M p₀ V)`. -/
theorem smul_mem_interior_tangentMinPreimage {p₀ : M} {V : Set M}
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ interior V)
    {v : TangentSpace I p₀} (hv : v ∈ tangentMinPreimage I M p₀ V) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    t • v ∈ interior (tangentMinPreimage I M p₀ V) := by
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M p₀) := by
    rw [← continuousOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀]
    exact TauCeti.Manifold.continuousOn_riemannianExp p₀
  have htv_int : TauCeti.Manifold.riemannianExp I M p₀ (t • v) ∈ interior V :=
    riemannianExp_smul_mem_interior_of_isGeodesicallyConvex hV_conv hp₀ hv ht
  have hv_V : ∀ᶠ w in 𝓝 (t • v), TauCeti.Manifold.riemannianExp I M p₀ w ∈ interior V :=
    hexp_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds htv_int)
  have hv_min : ∀ᶠ w in 𝓝 (t • v),
      dist p₀ (TauCeti.Manifold.riemannianExp I M p₀ w) = ‖w‖ :=
    eventually_dist_riemannianExp_eq_norm_of_lt_minimizing hv.2 ht.1 ht.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hv_V, hv_min] with w hwV hw_min
  exact ⟨interior_subset hwV, hw_min⟩

/-- On a complete Riemannian manifold, the minimizing tangent preimage of any compact set
$V \subseteq M$ is compact in $T_{p_0} M$. -/
theorem isCompact_tangentMinPreimage {p₀ : M} {V : Set M} (hV_cpt : IsCompact V) :
    IsCompact (tangentMinPreimage I M p₀ V) := by
  let _ : FiniteDimensional ℝ (TangentSpace I p₀) := inferInstanceAs (FiniteDimensional ℝ E)
  have hexp_univ : TauCeti.Manifold.expDomain I M p₀ = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M p₀) := by
    rw [← continuousOn_univ, ← hexp_univ]
    exact TauCeti.Manifold.continuousOn_riemannianExp p₀
  have hclosed : IsClosed (tangentMinPreimage I M p₀ V) :=
    (hV_cpt.isClosed.preimage hexp_cont).inter
      (TauCeti.Manifold.isClosed_setOf_dist_riemannianExp_eq_norm hexp_univ)
  obtain ⟨R, hR⟩ := hV_cpt.isBounded.subset_closedBall p₀
  have hbdd : Bornology.IsBounded (tangentMinPreimage I M p₀ V) :=
    (isBounded_closedBall (x := (0 : TangentSpace I p₀)) (r := R)).subset fun v hv ↦ by
      rw [mem_closedBall_zero_iff, ← hv.2, ← dist_comm]
      exact mem_closedBall.mp (hR hv.1)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- **Star-body theorem for minimizing tangent preimages**: on a complete Riemannian manifold, for
any compact geodesically convex set $V \subseteq M$ and any interior point
$p_0 \in \mathrm{int}(V)$, `tangentMinPreimage I M p₀ V` is a star body in $T_{p_0} M$. -/
theorem isStarBody_tangentMinPreimage {p₀ : M} {V : Set M} (hV_cpt : IsCompact V)
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ interior V) :
    Convex.IsStarBody (tangentMinPreimage I M p₀ V) :=
  isStarBody_of_ray_mem_interior (isCompact_tangentMinPreimage hV_cpt)
    (starConvex_tangentMinPreimage hV_conv.isWeaklyGeodesicallyConvex (interior_subset hp₀))
    (zero_mem_interior_tangentMinPreimage hp₀)
    (fun _ hv _ ht ↦ smul_mem_interior_tangentMinPreimage hV_conv hp₀ hv ht)

/-- On a complete Riemannian manifold, if $V \subseteq M$ is geodesically convex with $p_0 \in V$,
then `riemannianExp I M p₀` restricts to a bijection from `tangentMinPreimage I M p₀ V` onto $V$. -/
theorem bijOn_riemannianExp_tangentMinPreimage {p₀ : M} {V : Set M}
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V) :
    BijOn (TauCeti.Manifold.riemannianExp I M p₀) (tangentMinPreimage I M p₀ V) V := by
  refine ⟨fun _ hv ↦ hv.1, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_, fun q hq ↦ ?_⟩
  · have hseg₁ := TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hv₁.2.symm.le
    have hseg₂ : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M p₀ v₂) p₀
        (TauCeti.Manifold.riemannianExp I M p₀ v₁) := by
      rw [heq]
      exact TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hv₂.2.symm.le
    have heq_on := (hV_conv p₀ hp₀ _ hv₁.1).2.1 _ _ hseg₁ hseg₂
    have hnorm_eq : ‖v₁‖ = ‖v₂‖ := by rw [← hv₁.2, heq, hv₂.2]
    by_cases hv₁0 : v₁ = 0
    · subst hv₁0
      exact (norm_eq_zero.mp (hnorm_eq.symm.trans norm_zero)).symm
    · have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁0
      obtain ⟨R, hR, hU⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p₀
      set s := min (1 / 2) (R / (2 * ‖v₁‖))
      have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
      have hs_le1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hs_norm : s * ‖v₁‖ < R := by
        calc s * ‖v₁‖ ≤ R / (2 * ‖v₁‖) * ‖v₁‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hv₁_pos.le
          _ = R / 2 := by field_simp [hv₁_pos.ne']
          _ < R := half_lt_self hR
      have hb₁ : s • v₁ ∈ ball (0 : TangentSpace I p₀) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact hs_norm
      have hb₂ : s • v₂ ∈ ball (0 : TangentSpace I p₀) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le, ← hnorm_eq]
        exact hs_norm
      have hs_exp : TauCeti.Manifold.riemannianExp I M p₀ (s • v₁) =
          TauCeti.Manifold.riemannianExp I M p₀ (s • v₂) := by
        simpa only [TauCeti.Manifold.riemannianExp_smul] using heq_on ⟨hs_pos.le, hs_le1⟩
      exact smul_right_injective _ hs_pos.ne' (hU.injOn hb₁ hb₂ hs_exp)
  · obtain ⟨v, hv_exp, hv_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
        (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀) q
    exact ⟨v, ⟨hv_exp.symm ▸ hq, by rw [hv_exp, hv_norm]⟩, hv_exp⟩

/-- Canonical homeomorphism `tangentMinPreimage I M p₀ V ≃ₜ V` induced by `riemannianExp I M p₀` for
a compact geodesically convex set $V \subseteq M$ containing $p_0$. -/
def tangentMinPreimageHomeomorph {p₀ : M} {V : Set M} (hV_cpt : IsCompact V)
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V) :
    tangentMinPreimage I M p₀ V ≃ₜ V := by
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M p₀) := by
    rw [← continuousOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀]
    exact TauCeti.Manifold.continuousOn_riemannianExp p₀
  let _ : CompactSpace (tangentMinPreimage I M p₀ V) :=
    isCompact_iff_compactSpace.mp (isCompact_tangentMinPreimage (I := I) hV_cpt)
  exact Continuous.homeoOfEquivCompactToT2
    (f := (bijOn_riemannianExp_tangentMinPreimage (I := I) hV_conv hp₀).equiv)
    ((hexp_cont.comp continuous_subtype_val).subtype_mk fun x ↦ x.2.1)

@[simp, grind =]
theorem coe_tangentMinPreimageHomeomorph_apply {p₀ : M} {V : Set M} (hV_cpt : IsCompact V)
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V)
    (x : tangentMinPreimage I M p₀ V) :
    (tangentMinPreimageHomeomorph (I := I) hV_cpt hV_conv hp₀ x : M) =
      TauCeti.Manifold.riemannianExp I M p₀ x.1 :=
  rfl

@[simp, grind =]
theorem riemannianExp_coe_tangentMinPreimageHomeomorph_symm {p₀ : M} {V : Set M}
    (hV_cpt : IsCompact V) (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V) (y : V) :
    TauCeti.Manifold.riemannianExp I M p₀
      ((tangentMinPreimageHomeomorph (I := I) hV_cpt hV_conv hp₀).symm y).1 = y.1 :=
  congrArg Subtype.val
    ((tangentMinPreimageHomeomorph (I := I) hV_cpt hV_conv hp₀).apply_symm_apply y)

/-- `riemannianExp I M p₀` maps `interior (tangentMinPreimage I M p₀ V)` onto `interior V` for any
compact geodesically convex set $V \subseteq M$ containing $p_0$. -/
theorem riemannianExp_image_interior_tangentMinPreimage {p₀ : M} {V : Set M} (hV_cpt : IsCompact V)
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V) :
    TauCeti.Manifold.riemannianExp I M p₀ '' interior (tangentMinPreimage I M p₀ V) =
      interior V := by
  classical
  set W₀ := tangentMinPreimage I M p₀ V
  have hbij := bijOn_riemannianExp_tangentMinPreimage (I := I) hV_conv hp₀
  have hexp_cont : Continuous (TauCeti.Manifold.riemannianExp I M p₀) := by
    rw [← continuousOn_univ, ← TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p₀]
    exact TauCeti.Manifold.continuousOn_riemannianExp p₀
  have hdim : Module.finrank ℝ (TangentSpace I p₀) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) p₀
  refine Subset.antisymm ?_ ?_
  · have hopen : IsOpen (TauCeti.Manifold.riemannianExp I M p₀ '' interior W₀) :=
      isOpen_image_of_continuousOn_injOn_manifold 𝓘(ℝ, TangentSpace I p₀) I hdim isOpen_interior
        hexp_cont.continuousOn (hbij.injOn.mono interior_subset)
    refine interior_maximal ?_ hopen
    rintro _ ⟨v, hv, rfl⟩
    exact (interior_subset hv).1
  · let φ := tangentMinPreimageHomeomorph (I := I) hV_cpt hV_conv hp₀
    let ψ : M → TangentSpace I p₀ := fun q ↦ if hq : q ∈ V then (φ.symm ⟨q, hq⟩).1 else 0
    have hψ_cont : ContinuousOn ψ (interior V) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (interior V).domRestrict ψ =
          fun z : interior V ↦ (φ.symm ⟨z.1, interior_subset z.2⟩).1 := by
        ext z
        simp [ψ, interior_subset z.2]
      rw [heq]
      exact continuous_subtype_val.comp
        (φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hψ_inj : InjOn ψ (interior V) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h₁ : q₁ ∈ V := interior_subset hq₁
      have h₂ : q₂ ∈ V := interior_subset hq₂
      simp only [ψ, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (φ.symm.injective (Subtype.ext heq))
    have hψ_open : IsOpen (ψ '' interior V) :=
      isOpen_image_of_continuousOn_injOn_manifold I 𝓘(ℝ, TangentSpace I p₀) hdim.symm
        isOpen_interior hψ_cont hψ_inj
    have hψ_sub_int : ψ '' interior V ⊆ interior W₀ := by
      refine interior_maximal ?_ hψ_open
      rintro _ ⟨q, hq, rfl⟩
      have hqV : q ∈ V := interior_subset hq
      simp [ψ, hqV]
    intro q hq
    have hqV : q ∈ V := interior_subset hq
    refine ⟨ψ q, hψ_sub_int ⟨q, hq, rfl⟩, ?_⟩
    simp [ψ, hqV, φ]

/-- `riemannianExp I M p₀` maps `frontier (tangentMinPreimage I M p₀ V)` onto `frontier V` for any
compact geodesically convex set $V \subseteq M$ containing $p_0$. -/
theorem riemannianExp_image_frontier_tangentMinPreimage {p₀ : M} {V : Set M} (hV_cpt : IsCompact V)
    (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ V) :
    TauCeti.Manifold.riemannianExp I M p₀ '' frontier (tangentMinPreimage I M p₀ V) =
      frontier V := by
  set W₀ := tangentMinPreimage I M p₀ V
  have hbij := bijOn_riemannianExp_tangentMinPreimage (I := I) hV_conv hp₀
  have hint_eq := riemannianExp_image_interior_tangentMinPreimage (I := I) hV_cpt hV_conv hp₀
  have hW₀_fr : frontier W₀ = W₀ \ interior W₀ :=
    (isCompact_tangentMinPreimage (I := I) hV_cpt).isClosed.frontier_eq
  have hV_fr : frontier V = V \ interior V := hV_cpt.isClosed.frontier_eq
  rw [hW₀_fr, hV_fr]
  ext q
  constructor
  · rintro ⟨v, ⟨hvW, hv_not_int⟩, rfl⟩
    refine ⟨hvW.1, fun hq_int ↦ hv_not_int ?_⟩
    rw [← hint_eq] at hq_int
    obtain ⟨v', hv'_int, hv'_eq⟩ := hq_int
    exact (hbij.injOn hvW (interior_subset hv'_int) hv'_eq.symm) ▸ hv'_int
  · rintro ⟨hqV, hq_not_int⟩
    obtain ⟨v, hvW, rfl⟩ := hbij.surjOn hqV
    refine ⟨v, ⟨hvW, fun hv_int ↦ hq_not_int ?_⟩, rfl⟩
    rw [← hint_eq]
    exact ⟨v, hv_int, rfl⟩

/-- **Core geometric bridge for compact geodesically convex domains**: on a complete Riemannian
manifold $M$, if $V \subseteq M$ is compact and geodesically convex with $p_0 \in \mathrm{int}(V)$,
then $W_0 = \mathrm{tangentMinPreimage}\; I\; M\; p_0\; V$ is a star body in $T_{p_0} M$ admitting
a homeomorphism $\varphi : W_0 \simeq_t V$ (`riemannianExp I M p₀` on $W_0$) that carries the
ambient interior and frontier of $W_0$ onto $\mathrm{int}(V)$ and $\partial V$. -/
theorem exists_starBody_homeomorph_of_isGeodesicallyConvex {p₀ : M} {V : Set M}
    (hV_cpt : IsCompact V) (hV_conv : IsGeodesicallyConvex V) (hp₀ : p₀ ∈ interior V) :
    Convex.IsStarBody (tangentMinPreimage I M p₀ V) ∧
      ∃ φ : tangentMinPreimage I M p₀ V ≃ₜ V,
        (∀ x : tangentMinPreimage I M p₀ V,
          (φ x : M) = TauCeti.Manifold.riemannianExp I M p₀ x.1) ∧
        (fun x : tangentMinPreimage I M p₀ V ↦ (φ x : M)) ''
            {x : tangentMinPreimage I M p₀ V |
              x.1 ∈ interior (tangentMinPreimage I M p₀ V)} = interior V ∧
        (fun x : tangentMinPreimage I M p₀ V ↦ (φ x : M)) ''
            {x : tangentMinPreimage I M p₀ V |
              x.1 ∈ frontier (tangentMinPreimage I M p₀ V)} = frontier V := by
  have hp₀V : p₀ ∈ V := interior_subset hp₀
  let φ := tangentMinPreimageHomeomorph (I := I) hV_cpt hV_conv hp₀V
  refine ⟨isStarBody_tangentMinPreimage hV_cpt hV_conv hp₀, φ, fun _ ↦ rfl, ?_, ?_⟩
  · rw [← riemannianExp_image_interior_tangentMinPreimage (I := I) hV_cpt hV_conv hp₀V]
    ext q
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x.1, hx, hq⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, interior_subset hv⟩, hv, hq⟩⟩
  · have hfr_sub : frontier (tangentMinPreimage I M p₀ V) ⊆ tangentMinPreimage I M p₀ V :=
      (isCompact_tangentMinPreimage (I := I) hV_cpt).isClosed.frontier_subset
    rw [← riemannianExp_image_frontier_tangentMinPreimage (I := I) hV_cpt hV_conv hp₀V]
    ext q
    simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x.1, hx, hq⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hfr_sub hv⟩, hv, hq⟩⟩

end CompleteMinimizingOpenness

/-! ### Pole-centered star-body preimage under weak geodesic convexity -/

section PoleStarBody

/-- At a pole $o \in M$, if $V \subseteq M$ is weakly geodesically convex with
$o \in \mathrm{int}(V)$, every half-open radial geodesic segment $\exp_o(t v)$
($v \in \exp_o^{-1}(V)$, $t \in [0, 1)$) lies in $\mathrm{int}(V)$. -/
theorem riemannianExp_smul_mem_interior_of_isPole {o : M} (ho : IsPole I M o) {V : Set M}
    (hV_wconv : IsWeaklyGeodesicallyConvex V) (ho_int : o ∈ interior V)
    {v : TangentSpace I o} (hv : v ∈ TauCeti.Manifold.riemannianExp I M o ⁻¹' V) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    TauCeti.Manifold.riemannianExp I M o (t • v) ∈ interior V := by
  let _ : CompleteSpace M := ho.completeSpace
  exact riemannianExp_smul_mem_interior_of_weaklyGeodesicallyConvex hV_wconv ho_int hv
    (fun _ hγ ↦ ho.eqOn_maximalGeodesic_of_isGeodesicSegment hγ) ht

/-- **Pole-centered star-body preimage theorem**: if $(M, o)$ is a Riemannian manifold with a pole
$o$ and $V \subseteq M$ is a bounded closed weakly geodesically convex subset with
$o \in \mathrm{int}(V)$, then $\exp_o^{-1}(V) \subseteq T_o M$ is a star body, and the global
homeomorphism `ho.homeomorph` ($\exp_o$) maps $\exp_o^{-1}(V)$, $\mathrm{int}(\exp_o^{-1}(V))$, and
$\partial(\exp_o^{-1}(V))$ onto $V$, $\mathrm{int}(V)$, and $\partial V$. -/
theorem isStarBody_preimage_riemannianExp_of_isPole {o : M} (ho : IsPole I M o) {V : Set M}
    (hV_bdd : Bornology.IsBounded V) (hV_closed : IsClosed V)
    (hV_wconv : IsWeaklyGeodesicallyConvex V) (ho_int : o ∈ interior V) :
    Convex.IsStarBody (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) ∧
      ho.homeomorph '' (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) = V ∧
      ho.homeomorph '' interior (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) = interior V ∧
      ho.homeomorph '' frontier (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) = frontier V := by
  let _ : ProperSpace M := ho.properSpace
  let _ : CompleteSpace M := ho.completeSpace
  have hV_cpt : IsCompact V := Metric.isCompact_of_isClosed_isBounded hV_closed hV_bdd
  have hexp_eq : TauCeti.Manifold.riemannianExp I M o = ho.homeomorph :=
    funext fun v ↦ (ho.homeomorph_apply v).symm
  set V₀ : Set (TangentSpace I o) := TauCeti.Manifold.riemannianExp I M o ⁻¹' V
  have hV₀_eq_symm : V₀ = ho.homeomorph.symm '' V := by
    ext v
    refine ⟨fun hv ↦ ⟨ho.homeomorph v, ?_, ho.homeomorph.symm_apply_apply v⟩, ?_⟩
    · simpa [V₀] using hv
    · rintro ⟨q, hq, rfl⟩
      simpa [V₀] using hq
  have hV₀_cpt : IsCompact V₀ := by
    rw [hV₀_eq_symm]
    exact hV_cpt.image ho.homeomorph.symm.continuous
  have hV₀_star : StarConvex ℝ (0 : TangentSpace I o) V₀ := by
    dsimp only [V₀]
    rw [← tangentMinPreimage_eq_preimage_of_isPole ho V]
    exact starConvex_tangentMinPreimage hV_wconv (interior_subset ho_int)
  have h0_int : (0 : TangentSpace I o) ∈ interior V₀ := by
    have hpre : ho.homeomorph ⁻¹' interior V = interior V₀ := by
      simpa only [V₀, hexp_eq] using ho.homeomorph.preimage_interior V
    rw [← hpre, mem_preimage, ho.homeomorph_apply, TauCeti.Manifold.riemannianExp_zero]
    exact ho_int
  have hray : ∀ v ∈ V₀, ∀ t ∈ Ico (0 : ℝ) 1, t • v ∈ interior V₀ := by
    intro v hv t ht
    have hpre : ho.homeomorph ⁻¹' interior V = interior V₀ := by
      simpa only [V₀, hexp_eq] using ho.homeomorph.preimage_interior V
    rw [← hpre, mem_preimage, ho.homeomorph_apply]
    exact riemannianExp_smul_mem_interior_of_isPole ho hV_wconv ho_int hv ht
  have himg_V : ho.homeomorph '' V₀ = V := by
    rw [hV₀_eq_symm]
    exact ho.homeomorph.toEquiv.image_symm_image V
  refine ⟨isStarBody_of_ray_mem_interior hV₀_cpt hV₀_star h0_int hray, himg_V, ?_, ?_⟩
  · rw [ho.homeomorph.image_interior, himg_V]
  · rw [ho.homeomorph.image_frontier, himg_V]

end PoleStarBody

end TangentStarBody

end Papers.arxiv_1907_02682
end
