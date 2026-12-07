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

public import Papers.arxiv_1907_02682.DiscExtension
public import Papers.arxiv_1907_02682.PoleGeometry

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Continuous Extensions Without Interior Fixed Points on Riemannian Manifolds with a Pole

This module establishes the main manifold extension theorem and concrete intended-domain witnesses
for Absos Ali Shaikh and Chandan Kumar Mondal, *"Extension property of continuous functions in a
Riemannain manifold with a pole"* (`arXiv:1907.02682v3`), under standard Lean axioms:

1. **Pole-Centered Weak-Convexity Extension (`thm1_3_of_pole_mem_interior`)**:
   On a boundaryless smooth Riemannian manifold $(M, o)$ with a pole $o$, if $V \subseteq M$ is
   bounded, closed, and weakly geodesically convex with $o \in \mathrm{int}(V)$, then
   $V_0 = \exp_o^{-1}(V) \subseteq T_o M$ is a star body
   (`isStarBody_preimage_riemannianExp_of_isPole`), and every continuous boundary self-map
   $f : \partial V \to \partial V$ admitting a fixed point extends to a continuous self-map
   $H : V \to V$ without fixed points in $\mathrm{int}(V)$.
2. **General-Dimension and $2$-Dimensional Main Theorems (`thm1_3_general_dim`, `thm1_3`)**:
   On any boundaryless smooth Riemannian manifold $(M, o)$ with a pole $o$ (in arbitrary finite
   dimension in `thm1_3_general_dim`, and with exact $2$-dimensional binder
   `Module.finrank ℝ E = 2` matching the source statement in `thm1_3`), for every bounded closed
   geodesically convex subset $V \subseteq M$ containing $o$, every continuous map
   $f : \partial V \to \partial V$ with a fixed point extends to a continuous map $H : V \to V$
   without fixed points in $\mathrm{int}(V)$ — even when $o$ lies on $\partial V$ rather than
   $\mathrm{int}(V)$.
3. **Intermediate Proof-Step Counterexample (`thm1_3_proof_step_codomain_counterexample`)**:
   Demonstrates on $(M, o) = (\mathbb{R}^2, 0)$ with $V = \overline{B}(0, 1)$ and
   $f = \mathrm{id}_{\partial V}$ that the intermediate map $g' : V_0 \to \partial V_0$ in line 103
   of `fixedpoint.tex` cannot exist continuously (Brouwer no-retraction), whereas the stated main
   conclusion $H : V \to V$ without interior fixed points holds.
4. **Intended-Domain Joint Non-Vacuity Witnesses**:
   - `thm1_3_euclidean_interior_pole_nonvacuous`: $2$-dimensional Euclidean disc with interior pole
     $o = 0 \in \mathrm{int}(V)$ and non-identity boundary reflection `planarDiscFrontierReflect`.
   - `thm1_3_euclidean_boundary_pole_nonvacuous`: $2$-dimensional Euclidean disc with boundary pole
     $o = (1, 0) \in \partial V$ ($o \notin \mathrm{int}(V)$, $\mathrm{int}(V) \neq \emptyset$).
   - `thm1_3_hyperbolicPlane_pole_witness`: $2$-dimensional Poincaré upper half-plane
     $\mathbb{H}^2 = \mathrm{UpperHalfSpace}(\mathbb{R}^1)$ of constant sectional curvature $-1$
     on the closed hyperbolic disc $V = \overline{B}(o, 1)$ with interior pole
     $o = (0, 1) \in \mathrm{int}(V)$ ($\mathrm{int}(V) \neq \emptyset$) and non-identity
     horizontal-reflection boundary involution, exercising both `thm1_3` and
     `thm1_3_of_pole_mem_interior`.
   - `thm1_3_hyperbolicPlane_boundary_pole_witness`: $2$-dimensional closed hyperbolic disc
     $V = \overline{B}(o, 1) \subseteq \mathbb{H}^2$ ($\mathrm{int}(V) \neq \emptyset$, constant
     sectional curvature $-1$) with a boundary pole $o' \in \partial V$
     ($o' \notin \mathrm{int}(V)$), exercising the nonempty-interior boundary-pole star-body branch
     of `thm1_3` on a curved manifold.

## Main declarations

- `Papers.arxiv_1907_02682.thm1_3_of_pole_mem_interior`: pole-centered extension theorem under
  `IsWeaklyGeodesicallyConvex V` and `o ∈ interior V`.
- `Papers.arxiv_1907_02682.thm1_3_general_dim`: general finite-dimensional Riemannian manifold
  extension theorem for bounded closed geodesically convex $V \subseteq M$ with $o \in V$.
- `Papers.arxiv_1907_02682.thm1_3`: exact $2$-dimensional main theorem matching the hypotheses and
  conclusion of the source statement.
- `Papers.arxiv_1907_02682.thm1_3_proof_step_codomain_counterexample`: counterexample to the
  intermediate boundary-codomain step $g' : V_0 \to \partial V_0$ alongside validity of
  $H : V \to V$.
- `Papers.arxiv_1907_02682.planarDiscFrontierReflect`,
  `Papers.arxiv_1907_02682.thm1_3_euclidean_interior_pole_nonvacuous`,
  `Papers.arxiv_1907_02682.thm1_3_euclidean_boundary_pole_nonvacuous`,
  `Papers.arxiv_1907_02682.thm1_3_hyperbolicPlane_pole_witness`,
  `Papers.arxiv_1907_02682.thm1_3_hyperbolicPlane_boundary_pole_witness`: concrete flat and
  negatively curved $2$-dimensional Riemannian manifold witnesses.

## Source correspondence

- `fixedpoint.tex` (`arXiv:1907.02682v3`):
  - Section 1, Theorem 1.3 (, lines 62–64): `thm1_3` (exact $2$-dimensional statement)
    and `thm1_3_general_dim` (arbitrary finite dimension).
  - Section 2, Proof of Theorem 1.3 (lines 102–113): `thm1_3_of_pole_mem_interior` (formalizing the
    pole-centered tangent preimage $V_0 = \exp_o^{-1}(V)$ when $o \in \mathrm{int}(V)$) and
    `thm1_3_proof_step_codomain_counterexample` (analyzing line 103's $g' : V_0 \to \partial V_0$
    step vs. lines 112–113's $H : V \to V$).

## Formalization Notes

- In `arXiv:1907.02682v3` (`fixedpoint.tex`, line 103), the proof of Theorem 1.3 invokes Corollary
  1.2.1 to obtain $g' : V_0 \to \partial V_0$ with $g'|_{\partial V_0} = g$ before setting
  $H = \exp_o \circ g' \circ \exp_o^{-1} : V \to V$ in lines 112–113. For
  $f = \mathrm{id}_{\partial V}$ on $V = \overline{B}(0, 1) \subseteq \mathbb{R}^2$, no continuous
  map $g' : V_0 \to \partial V_0$ fixing $\partial V_0$ exists
  (`thm1_3_proof_step_codomain_counterexample`); replacing the intermediate codomain $\partial V_0$
  by $V_0$ (with no fixed points in $\mathrm{int}(V_0)$) via the Brown–Greene chordal extension
  yields the stated conclusion $H : V \to V$ without interior fixed points (`thm1_3`,
  `thm1_3_of_pole_mem_interior`).
- In `arXiv:1907.02682v3` (`fixedpoint.tex`, lines 62–64 and 102), Theorem 1.3 assumes $o \in V$
  while the proof treats $\partial V_0$ via radial projection from the focus $0 \in T_o M$, which
  requires $0 \in \mathrm{int}(V_0)$ (i.e. $o \in \mathrm{int}(V)$) when $\mathrm{int}(V) \neq
  \emptyset$. Theorem 1.3 itself remains valid for all $o \in V$, including $o \in \partial V$
  (`thm1_3_euclidean_boundary_pole_nonvacuous`), by centering the minimizing tangent star-body
  homeomorphism at an interior point $p_0 \in \mathrm{int}(V)$ when $\mathrm{int}(V)$ is nonempty.
-/

public section
noncomputable section

open Bundle CovariantDerivative Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1907_02682

/-! ### 1. Conjugating Closed-Ball Extensions Across Star-Body Homeomorphisms -/

section StarBodyConjugation

/-- Given a star body $L \subseteq F$ in a real inner product space $F$ and a homeomorphism
$\varphi : L \simeq_t V$ onto a closed subset $V \subseteq X$ carrying $L \cap \mathrm{int}(L)$ onto
$\mathrm{int}(V)$ and $L \cap \partial L$ onto $\partial V$, any continuous self-map of
$S(0, 1) \subseteq F$ conjugate to $f : \partial V \to \partial V$ transfers a closed-ball extension
without open-ball fixed points to a continuous self-map $H : V \to V$ extending $f$ without fixed
points in $\mathrm{int}(V)$. -/
private theorem exists_extension_of_starBody_homeomorph_via
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Set F} (hL : Convex.IsStarBody L)
    {X : Type*} [TopologicalSpace X] {V : Set X} (hV_closed : IsClosed V)
    (φ : L ≃ₜ V)
    (hφ_int : (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ interior L} = interior V)
    (hφ_fr : (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ frontier L} = frontier V)
    (ballExt : ∀ (f₀ : sphere (0 : F) 1 → sphere (0 : F) 1), Continuous f₀ →
      (∃ p₀ : sphere (0 : F) 1, f₀ p₀ = p₀) →
      ∃ G₀ : closedBall (0 : F) 1 → closedBall (0 : F) 1,
        Continuous G₀ ∧
          (∀ u : sphere (0 : F) 1, (G₀ ⟨u.1, sphere_subset_closedBall u.2⟩).1 = (f₀ u).1) ∧
          ∀ w : closedBall (0 : F) 1, w.1 ∈ ball (0 : F) 1 → G₀ w ≠ w)
    (f : frontier V → frontier V) (hf : Continuous f) (hfix : ∃ p : frontier V, f p = p) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z := by
  let Ψ₀ : F ≃ₜ F := starBodyAmbientHomeomorph hL
  have hΨ₀_cb : ∀ u : closedBall (0 : F) 1, Ψ₀ u.1 ∈ L := fun u ↦ by
    rw [← starBodyAmbientHomeomorph_image_closedBall hL]
    exact ⟨u.1, u.2, rfl⟩
  have hΨ₀_symm_L : ∀ x : L, Ψ₀.symm x.1 ∈ closedBall (0 : F) 1 := fun x ↦ by
    rw [← starBodyAmbientHomeomorph_symm_image hL]
    exact ⟨x.1, x.2, rfl⟩
  let eL : closedBall (0 : F) 1 ≃ₜ L :=
    { toFun := fun u ↦ ⟨Ψ₀ u.1, hΨ₀_cb u⟩
      invFun := fun x ↦ ⟨Ψ₀.symm x.1, hΨ₀_symm_L x⟩
      left_inv := fun u ↦ Subtype.ext (Ψ₀.symm_apply_apply u.1)
      right_inv := fun x ↦ Subtype.ext (Ψ₀.apply_symm_apply x.1)
      continuous_toFun := (Ψ₀.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Ψ₀.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let Ψ : closedBall (0 : F) 1 ≃ₜ V := eL.trans φ
  have htoBdry_mem : ∀ u : sphere (0 : F) 1,
      (Ψ ⟨u.1, sphere_subset_closedBall u.2⟩).1 ∈ frontier V := by
    intro u
    rw [← hφ_fr]
    refine ⟨eL ⟨u.1, sphere_subset_closedBall u.2⟩, ?_, rfl⟩
    change Ψ₀ u.1 ∈ frontier L
    rw [← starBodyAmbientHomeomorph_image_sphere hL]
    exact ⟨u.1, u.2, rfl⟩
  have hfromBdry_mem : ∀ q : frontier V,
      (Ψ.symm ⟨q.1, hV_closed.frontier_subset q.2⟩).1 ∈ sphere (0 : F) 1 := by
    intro q
    have hq_img : q.1 ∈ (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ frontier L} :=
      hφ_fr.symm ▸ q.2
    rcases hq_img with ⟨x, hx_fr, hxq⟩
    have hφ_symm : φ.symm ⟨q.1, hV_closed.frontier_subset q.2⟩ = x :=
      φ.symm_apply_eq.mpr (Subtype.ext hxq.symm)
    change Ψ₀.symm (φ.symm ⟨q.1, hV_closed.frontier_subset q.2⟩).1 ∈ sphere (0 : F) 1
    rw [hφ_symm, ← starBodyAmbientHomeomorph_symm_image_frontier hL]
    exact ⟨x.1, hx_fr, rfl⟩
  let toBdry : sphere (0 : F) 1 → frontier V :=
    fun u ↦ ⟨(Ψ ⟨u.1, sphere_subset_closedBall u.2⟩).1, htoBdry_mem u⟩
  let fromBdry : frontier V → sphere (0 : F) 1 :=
    fun q ↦ ⟨(Ψ.symm ⟨q.1, hV_closed.frontier_subset q.2⟩).1, hfromBdry_mem q⟩
  have htoBdry_cont : Continuous toBdry :=
    (continuous_subtype_val.comp
      (Ψ.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hfromBdry_cont : Continuous fromBdry :=
    (continuous_subtype_val.comp
      (Ψ.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hto_from : ∀ q : frontier V, toBdry (fromBdry q) = q := by
    intro q
    apply Subtype.ext
    change (Ψ ⟨(Ψ.symm ⟨q.1, hV_closed.frontier_subset q.2⟩).1, _⟩).1 = q.1
    exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨q.1, hV_closed.frontier_subset q.2⟩)
  let f₀ : sphere (0 : F) 1 → sphere (0 : F) 1 := fun u ↦ fromBdry (f (toBdry u))
  have hf₀_cont : Continuous f₀ := hfromBdry_cont.comp (hf.comp htoBdry_cont)
  rcases hfix with ⟨p, hfp⟩
  have hf₀_fix : ∃ p₀ : sphere (0 : F) 1, f₀ p₀ = p₀ := by
    refine ⟨fromBdry p, ?_⟩
    dsimp [f₀]
    rw [hto_from p, hfp]
  obtain ⟨G₀, hG₀_cont, hG₀_sph, hG₀_no_fix⟩ := ballExt f₀ hf₀_cont hf₀_fix
  let H : V → V := fun z ↦ Ψ (G₀ (Ψ.symm z))
  refine ⟨H, Ψ.continuous.comp (hG₀_cont.comp Ψ.symm.continuous), fun x ↦ ?_, fun z hz hHz ↦ ?_⟩
  · let u : sphere (0 : F) 1 := fromBdry x
    have hsymm_x : Ψ.symm ⟨x.1, hV_closed.frontier_subset x.2⟩ =
        ⟨u.1, sphere_subset_closedBall u.2⟩ := rfl
    have hG₀_val : G₀ (Ψ.symm ⟨x.1, hV_closed.frontier_subset x.2⟩) =
        Ψ.symm ⟨(f x).1, hV_closed.frontier_subset (f x).2⟩ := by
      apply Subtype.ext
      rw [hsymm_x, hG₀_sph u]
      dsimp [f₀, u]
      rw [hto_from x]
    dsimp [H]
    rw [hG₀_val, Ψ.apply_symm_apply]
  · have hz_img : z.1 ∈ (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ interior L} :=
      hφ_int.symm ▸ hz
    rcases hz_img with ⟨x, hx_int, hxz⟩
    have hφ_symm : φ.symm z = x := φ.symm_apply_eq.mpr (Subtype.ext hxz.symm)
    have hmem_ball : (Ψ.symm z).1 ∈ ball (0 : F) 1 := by
      change Ψ₀.symm (φ.symm z).1 ∈ ball (0 : F) 1
      rw [hφ_symm, ← starBodyAmbientHomeomorph_symm_image_interior hL]
      exact ⟨x.1, hx_int, rfl⟩
    have hG₀_fix : G₀ (Ψ.symm z) = Ψ.symm z := by
      have h1 := congrArg Ψ.symm hHz
      simpa [H] using h1
    exact hG₀_no_fix (Ψ.symm z) hmem_ball hG₀_fix

/-- General-dimension star-body conjugation using `brown_greene_closedBall`. -/
private theorem exists_extension_of_starBody_homeomorph
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Set F} (hL : Convex.IsStarBody L)
    {X : Type*} [TopologicalSpace X] {V : Set X} (hV_closed : IsClosed V)
    (φ : L ≃ₜ V)
    (hφ_int : (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ interior L} = interior V)
    (hφ_fr : (fun x : L ↦ (φ x : X)) '' {x : L | x.1 ∈ frontier L} = frontier V)
    (f : frontier V → frontier V) (hf : Continuous f) (hfix : ∃ p : frontier V, f p = p) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z :=
  exists_extension_of_starBody_homeomorph_via hL hV_closed φ hφ_int hφ_fr
    (fun f₀ hf₀ hfix₀ ↦ brown_greene_closedBall f₀ hf₀ hfix₀) f hf hfix

/-- $2$-dimensional closed-ball extension in any real inner product space $F$ with
$\dim_{\mathbb{R}} F = 2$, deduced directly from the planar disc theorem `thm1_1_repaired` via an
orthonormal linear isometry $F \simeq_{\ell i} \mathbb{R}^2$. -/
private theorem closedBall_extension_of_finrank_eq_two
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (hdimF : Module.finrank ℝ F = 2)
    (f₀ : sphere (0 : F) 1 → sphere (0 : F) 1) (hf₀ : Continuous f₀)
    (hfix₀ : ∃ p₀ : sphere (0 : F) 1, f₀ p₀ = p₀) :
    ∃ G₀ : closedBall (0 : F) 1 → closedBall (0 : F) 1,
      Continuous G₀ ∧
        (∀ u : sphere (0 : F) 1, (G₀ ⟨u.1, sphere_subset_closedBall u.2⟩).1 = (f₀ u).1) ∧
        ∀ w : closedBall (0 : F) 1, w.1 ∈ ball (0 : F) 1 → G₀ w ≠ w := by
  let iso : F ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((stdOrthonormalBasis ℝ F).reindex (finCongr hdimF)).repr
  let toSph : sphere (0 : F) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun u ↦ ⟨iso u.1, by
      rw [mem_sphere_zero_iff_norm, iso.norm_map]
      exact mem_sphere_zero_iff_norm.mp u.2⟩
  let fromSph : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : F) 1 :=
    fun y ↦ ⟨iso.symm y.1, by
      rw [mem_sphere_zero_iff_norm, iso.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp y.2⟩
  have hfrom_to : ∀ u : sphere (0 : F) 1, fromSph (toSph u) = u :=
    fun u ↦ Subtype.ext (iso.symm_apply_apply u.1)
  let toCB : closedBall (0 : F) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun w ↦ ⟨iso w.1, by
      rw [mem_closedBall_zero_iff, iso.norm_map]
      exact mem_closedBall_zero_iff.mp w.2⟩
  let fromCB : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : F) 1 :=
    fun y ↦ ⟨iso.symm y.1, by
      rw [mem_closedBall_zero_iff, iso.symm.norm_map]
      exact mem_closedBall_zero_iff.mp y.2⟩
  have htoSph_cont : Continuous toSph :=
    (iso.continuous.comp continuous_subtype_val).subtype_mk _
  have hfromSph_cont : Continuous fromSph :=
    (iso.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have htoCB_cont : Continuous toCB :=
    (iso.continuous.comp continuous_subtype_val).subtype_mk _
  have hfromCB_cont : Continuous fromCB :=
    (iso.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let f₂ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun y ↦ toSph (f₀ (fromSph y))
  rcases hfix₀ with ⟨p₀, hfp₀⟩
  have hf₂_fix : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f₂ q = q := by
    refine ⟨toSph p₀, ?_⟩
    dsimp [f₂]
    rw [hfrom_to p₀, hfp₀]
  obtain ⟨G₂, hG₂_cont, hG₂_sph, hG₂_no_fix⟩ :=
    thm1_1_repaired f₂ (htoSph_cont.comp (hf₀.comp hfromSph_cont)) hf₂_fix
  refine ⟨fun w ↦ fromCB (G₂ (toCB w)), hfromCB_cont.comp (hG₂_cont.comp htoCB_cont),
    fun u ↦ ?_, fun w hw hfix_w ↦ ?_⟩
  · have hcb : toCB ⟨u.1, sphere_subset_closedBall u.2⟩ =
        ⟨(toSph u).1, sphere_subset_closedBall (toSph u).2⟩ := rfl
    change iso.symm (G₂ (toCB ⟨u.1, sphere_subset_closedBall u.2⟩)).1 = (f₀ u).1
    rw [hcb, hG₂_sph (toSph u)]
    dsimp [f₂]
    rw [hfrom_to u]
    exact iso.symm_apply_apply (f₀ u).1
  · have hw_int : (toCB w).1 ∈ interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_ball_zero_iff]
      change ‖iso w.1‖ < 1
      rw [iso.norm_map]
      exact mem_ball_zero_iff.mp hw
    have hG₂_fix : G₂ (toCB w) = toCB w := by
      apply Subtype.ext
      have h1 := congrArg (fun x : closedBall (0 : F) 1 ↦ iso x.1) hfix_w
      simpa [fromCB, toCB] using h1
    exact hG₂_no_fix (toCB w) hw_int hG₂_fix

/-- Degenerate-interior extension: if $V$ is closed and $\mathrm{int}(V) = \emptyset$, then
$\partial V = V$ and any continuous $f : \partial V \to \partial V$ transports directly to a
continuous self-map $H : V \to V$ vacuously free of interior fixed points. -/
private theorem exists_extension_of_interior_eq_empty
    {X : Type*} [TopologicalSpace X] {V : Set X} (hV_closed : IsClosed V)
    (hint : interior V = ∅) (f : frontier V → frontier V) (hf : Continuous f) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z := by
  have hfr_eq : frontier V = V := by
    rw [hV_closed.frontier_eq, hint, sdiff_empty]
  let toFr : V → frontier V := fun z ↦ ⟨z.1, hfr_eq.symm ▸ z.2⟩
  have htoFr_cont : Continuous toFr := continuous_subtype_val.subtype_mk _
  let H : V → V := fun z ↦ ⟨(f (toFr z)).1, hV_closed.frontier_subset (f (toFr z)).2⟩
  refine ⟨H, (continuous_subtype_val.comp (hf.comp htoFr_cont)).subtype_mk _, fun _ ↦ rfl,
    fun z hz ↦ ?_⟩
  rw [hint] at hz
  exact False.elim hz

end StarBodyConjugation

/-! ### 2. Main Extension Theorems on Riemannian Manifolds with a Pole -/

section ManifoldExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Helper restricting `ho.homeomorph` to a homeomorphism $\exp_o^{-1}(V) \simeq_t V$ preserving
interior and frontier when $o \in \mathrm{int}(V)$ and $V$ is bounded, closed, and weakly
geodesically convex. -/
private theorem pole_interior_starBody_bridge {o : M} (ho : IsPole I M o) {V : Set M}
    (hV_bdd : Bornology.IsBounded V) (hV_closed : IsClosed V)
    (hV_wconv : IsWeaklyGeodesicallyConvex V) (ho_int : o ∈ interior V) :
    Convex.IsStarBody (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) ∧
      ∃ φ₀ : (TauCeti.Manifold.riemannianExp I M o ⁻¹' V) ≃ₜ V,
        (fun x : TauCeti.Manifold.riemannianExp I M o ⁻¹' V ↦ (φ₀ x : M)) ''
            {x | x.1 ∈ interior (TauCeti.Manifold.riemannianExp I M o ⁻¹' V)} = interior V ∧
        (fun x : TauCeti.Manifold.riemannianExp I M o ⁻¹' V ↦ (φ₀ x : M)) ''
            {x | x.1 ∈ frontier (TauCeti.Manifold.riemannianExp I M o ⁻¹' V)} = frontier V := by
  obtain ⟨hV₀, himg_V, himg_int, himg_fr⟩ :=
    isStarBody_preimage_riemannianExp_of_isPole ho hV_bdd hV_closed hV_wconv ho_int
  set V₀ : Set (TangentSpace I o) := TauCeti.Manifold.riemannianExp I M o ⁻¹' V
  have htoV : ∀ x : V₀, ho.homeomorph x.1 ∈ V := fun x ↦ by
    rw [← himg_V]
    exact ⟨x.1, x.2, rfl⟩
  have hfromV : ∀ y : V, ho.homeomorph.symm y.1 ∈ V₀ := fun y ↦ by
    have hy : y.1 ∈ ho.homeomorph '' V₀ := himg_V.symm ▸ y.2
    rcases hy with ⟨v, hv, hvy⟩
    rwa [← hvy, ho.homeomorph.symm_apply_apply]
  let φ₀ : V₀ ≃ₜ V :=
    { toFun := fun x ↦ ⟨ho.homeomorph x.1, htoV x⟩
      invFun := fun y ↦ ⟨ho.homeomorph.symm y.1, hfromV y⟩
      left_inv := fun x ↦ Subtype.ext (ho.homeomorph.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ho.homeomorph.apply_symm_apply y.1)
      continuous_toFun := (ho.homeomorph.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (ho.homeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨hV₀, φ₀, ?_, ?_⟩
  · rw [← himg_int]
    ext q
    simp only [mem_image, mem_ofPred_eq, φ₀]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x.1, hx, hq⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, interior_subset hv⟩, hv, hq⟩⟩
  · have hfr_sub : frontier V₀ ⊆ V₀ := hV₀.isCompact.isClosed.frontier_subset
    rw [← himg_fr]
    ext q
    simp only [mem_image, mem_ofPred_eq, φ₀]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x.1, hx, hq⟩,
      fun ⟨v, hv, hq⟩ ↦ ⟨⟨v, hfr_sub hv⟩, hv, hq⟩⟩

/-- **Pole-centered weak-convexity extension theorem**: if $(M, o)$ is a boundaryless smooth
Riemannian manifold with a pole $o$, and $V \subseteq M$ is a bounded closed weakly geodesically
convex subset containing $o$ in its interior $\mathrm{int}(V)$, then every continuous map
$f : \partial V \to \partial V$ admitting at least one fixed point extends to a continuous map
$H : V \to V$ without fixed points in $\mathrm{int}(V)$. -/
theorem thm1_3_of_pole_mem_interior {o : M} (ho : IsPole I M o)
    {V : Set M} (hV_bdd : Bornology.IsBounded V) (hV_closed : IsClosed V)
    (hV_wconv : IsWeaklyGeodesicallyConvex V) (ho_int : o ∈ interior V)
    (f : frontier V → frontier V) (hf : Continuous f) (hfix : ∃ p : frontier V, f p = p) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z := by
  obtain ⟨hV₀, φ₀, hφ₀_int, hφ₀_fr⟩ :=
    pole_interior_starBody_bridge ho hV_bdd hV_closed hV_wconv ho_int
  exact exists_extension_of_starBody_homeomorph hV₀ hV_closed φ₀ hφ₀_int hφ₀_fr f hf hfix

/-- **General-dimension Riemannian manifold extension theorem**: suppose $(M, o)$ is a boundaryless
smooth Riemannian manifold of arbitrary finite dimension with a pole $o$, and $V \subseteq M$ is a
bounded closed geodesically convex subset such that $o \in V$. Then any continuous function
$f : \partial V \to \partial V$ with a fixed point extends to a continuous function $H : V \to V$
without any fixed point in $\mathrm{int}(V)$. -/
theorem thm1_3_general_dim {o : M} (ho : IsPole I M o)
    {V : Set M} (hV_bdd : Bornology.IsBounded V) (hV_closed : IsClosed V)
    (hV_conv : IsGeodesicallyConvex V) (hoV : o ∈ V)
    (f : frontier V → frontier V) (hf : Continuous f) (hfix : ∃ p : frontier V, f p = p) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z := by
  have ho_split : o ∈ interior V ∪ frontier V := by
    rw [← closure_eq_interior_union_frontier, hV_closed.closure_eq]
    exact hoV
  rcases ho_split with ho_int | _ho_fr
  · exact thm1_3_of_pole_mem_interior ho hV_bdd hV_closed hV_conv.isWeaklyGeodesicallyConvex
      ho_int f hf hfix
  · let _ : ProperSpace M := ho.properSpace
    let _ : CompleteSpace M := ho.completeSpace
    have hV_cpt : IsCompact V := Metric.isCompact_of_isClosed_isBounded hV_closed hV_bdd
    by_cases hint : (interior V).Nonempty
    · rcases hint with ⟨p₀, hp₀⟩
      obtain ⟨hW₀, φ, -, hφ_int, hφ_fr⟩ :=
        exists_starBody_homeomorph_of_isGeodesicallyConvex (I := I) hV_cpt hV_conv hp₀
      exact exists_extension_of_starBody_homeomorph hW₀ hV_closed φ hφ_int hφ_fr f hf hfix
    · exact exists_extension_of_interior_eq_empty hV_closed (not_nonempty_iff_eq_empty.mp hint) f hf

/-- **Main extension theorem on a $2$-dimensional Riemannian manifold with a pole**: suppose
$(M, o)$ is a $2$-dimensional smooth boundaryless Riemannian manifold with a pole $o$ and
$V \subseteq M$ is a bounded closed geodesically convex subset with boundary $\partial V$ such that
$o \in V$. Then any continuous function $f : \partial V \to \partial V$ admitting a fixed point can
be extended to a continuous function $H : V \to V$ without any fixed point in $\mathrm{int}(V)$. -/
theorem thm1_3 (hdim : Module.finrank ℝ E = 2) {o : M} (ho : IsPole I M o)
    {V : Set M} (hV_bdd : Bornology.IsBounded V) (hV_closed : IsClosed V)
    (hV_conv : IsGeodesicallyConvex V) (hoV : o ∈ V)
    (f : frontier V → frontier V) (hf : Continuous f) (hfix : ∃ p : frontier V, f p = p) :
    ∃ H : V → V,
      Continuous H ∧
        (∀ x : frontier V, (H ⟨x.1, hV_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : V, z.1 ∈ interior V → H z ≠ z := by
  have ho_split : o ∈ interior V ∪ frontier V := by
    rw [← closure_eq_interior_union_frontier, hV_closed.closure_eq]
    exact hoV
  rcases ho_split with ho_int | _ho_fr
  · let _ : FiniteDimensional ℝ (TangentSpace I o) := inferInstanceAs (FiniteDimensional ℝ E)
    have hdim_o : Module.finrank ℝ (TangentSpace I o) = 2 :=
      (TauCeti.finrank_tangentSpace (I := I) o).trans hdim
    obtain ⟨hV₀, φ₀, hφ₀_int, hφ₀_fr⟩ :=
      pole_interior_starBody_bridge ho hV_bdd hV_closed hV_conv.isWeaklyGeodesicallyConvex ho_int
    exact exists_extension_of_starBody_homeomorph_via hV₀ hV_closed φ₀ hφ₀_int hφ₀_fr
      (closedBall_extension_of_finrank_eq_two hdim_o) f hf hfix
  · let _ : ProperSpace M := ho.properSpace
    let _ : CompleteSpace M := ho.completeSpace
    have hV_cpt : IsCompact V := Metric.isCompact_of_isClosed_isBounded hV_closed hV_bdd
    by_cases hint : (interior V).Nonempty
    · rcases hint with ⟨p₀, hp₀⟩
      let _ : FiniteDimensional ℝ (TangentSpace I p₀) := inferInstanceAs (FiniteDimensional ℝ E)
      have hdim_p₀ : Module.finrank ℝ (TangentSpace I p₀) = 2 :=
        (TauCeti.finrank_tangentSpace (I := I) p₀).trans hdim
      obtain ⟨hW₀, φ, -, hφ_int, hφ_fr⟩ :=
        exists_starBody_homeomorph_of_isGeodesicallyConvex (I := I) hV_cpt hV_conv hp₀
      exact exists_extension_of_starBody_homeomorph_via hW₀ hV_closed φ hφ_int hφ_fr
        (closedBall_extension_of_finrank_eq_two hdim_p₀) f hf hfix
    · exact exists_extension_of_interior_eq_empty hV_closed (not_nonempty_iff_eq_empty.mp hint) f hf

end ManifoldExtension

/-! ### 3. Intermediate Proof-Step Codomain Counterexample on $(\mathbb{R}^2, 0)$ -/

/-- No star body $L \subseteq F$ in a finite-dimensional real normed space admits a continuous
retraction onto its topological boundary $\partial L$. -/
private theorem not_exists_continuous_retraction_starBody_frontier
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Set F} (hL : Convex.IsStarBody L) :
    ¬ ∃ g' : L → frontier L,
      Continuous g' ∧ ∀ (q : frontier L) (hq : q.1 ∈ L), g' ⟨q.1, hq⟩ = q := by
  rintro ⟨g', hg'_cont, hg'_ret⟩
  let Ψ₀ : F ≃ₜ F := starBodyAmbientHomeomorph hL
  have htoL : ∀ u : closedBall (0 : F) 1, Ψ₀ u.1 ∈ L := fun u ↦ by
    rw [← starBodyAmbientHomeomorph_image_closedBall hL]
    exact ⟨u.1, u.2, rfl⟩
  have hfromFr : ∀ q : frontier L, Ψ₀.symm q.1 ∈ sphere (0 : F) 1 := fun q ↦ by
    rw [← starBodyAmbientHomeomorph_symm_image_frontier hL]
    exact ⟨q.1, q.2, rfl⟩
  let G : closedBall (0 : F) 1 → sphere (0 : F) 1 :=
    fun u ↦ ⟨Ψ₀.symm (g' ⟨Ψ₀ u.1, htoL u⟩).1, hfromFr (g' ⟨Ψ₀ u.1, htoL u⟩)⟩
  have hG_cont : Continuous G :=
    (Ψ₀.symm.continuous.comp
      (continuous_subtype_val.comp
        (hg'_cont.comp ((Ψ₀.continuous.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _
  refine not_exists_continuous_retraction_closedBall_sphere ⟨G, hG_cont, fun u ↦ ?_⟩
  have hu_fr : Ψ₀ u.1 ∈ frontier L := by
    rw [← starBodyAmbientHomeomorph_image_sphere hL]
    exact ⟨u.1, u.2, rfl⟩
  apply Subtype.ext
  change Ψ₀.symm (g' ⟨(⟨Ψ₀ u.1, hu_fr⟩ : frontier L).1, _⟩).1 = u.1
  rw [hg'_ret ⟨Ψ₀ u.1, hu_fr⟩ _, Ψ₀.symm_apply_apply]

/-- On the $2$-dimensional Riemannian manifold $M = \mathbb{R}^2$ with pole $o = 0$ and bounded
closed geodesically convex domain $V = \overline{B}(0, 1)$ ($o \in \mathrm{int}(V)$), for the
identity boundary map $f = \mathrm{id}_{\partial V}$:
1. All manifold, pole, convexity, interiority, and boundary fixed-point hypotheses hold, and the
   tangent preimage $V_0 = \exp_0^{-1}(V)$ is closed.
2. There exists **no** continuous map $g' : V_0 \to \partial V_0$ agreeing on $\partial V_0$ with
   the conjugated map $g = \exp_0^{-1} \circ \mathrm{id}_{\partial V} \circ \exp_0 =
   \mathrm{id}_{\partial V_0}$.
3. Nevertheless, a continuous extension $H : V \to V$ without fixed points in $\mathrm{int}(V)$
   exists. -/
theorem thm1_3_proof_step_codomain_counterexample :
    let V : Set (EuclideanSpace ℝ (Fin 2)) :=
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let V₀ : Set (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))) :=
      TauCeti.Manifold.riemannianExp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) 0 ⁻¹' V
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 ∧
      Bornology.IsBounded V ∧
      IsClosed V ∧
      IsGeodesicallyConvex V ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior V ∧
      Continuous (id : frontier V → frontier V) ∧
      (∃ p : frontier V, id p = p) ∧
      IsClosed V₀ ∧
      (¬ ∃ g' : V₀ → frontier V₀,
        Continuous g' ∧ ∀ (q : frontier V₀) (hq : q.1 ∈ V₀), g' ⟨q.1, hq⟩ = q) ∧
      (∃ H : V → V,
        Continuous H ∧
          (∀ x : frontier V, (H ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩).1 = x.1) ∧
          ∀ z : V, z.1 ∈ interior V → H z ≠ z) := by
  intro V V₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ho : IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 :=
    isPole_model_space 0
  have hV_bdd : Bornology.IsBounded V := isBounded_closedBall
  have hV_closed : IsClosed V := isClosed_closedBall
  have hV_conv : IsGeodesicallyConvex V :=
    isGeodesicallyConvex_iff_convex.mpr (convex_closedBall 0 1)
  have ho_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior V := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact mem_ball_self zero_lt_one
  have hp_fr : planarUnitVec ∈ frontier V := by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact planarUnitVec_mem_sphere
  have hfix : ∃ p : frontier V, id p = p := ⟨⟨planarUnitVec, hp_fr⟩, rfl⟩
  obtain ⟨hV₀, -, -, -⟩ :=
    isStarBody_preimage_riemannianExp_of_isPole ho hV_bdd hV_closed
      hV_conv.isWeaklyGeodesicallyConvex ho_int
  let _ : FiniteDimensional ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  refine ⟨hdim, ho, hV_bdd, hV_closed, hV_conv, ho_int, continuous_id, hfix,
    hV₀.isCompact.isClosed, not_exists_continuous_retraction_starBody_frontier hV₀,
    thm1_3 hdim ho hV_bdd hV_closed hV_conv (interior_subset ho_int) id continuous_id hfix⟩

/-! ### 4. Intended-Domain Non-Vacuity Witnesses (Flat & Negatively Curved Surfaces) -/

section Witnesses

/-- Horizontal-axis reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ transported to the topological
boundary $\partial \overline{B}(0, 1)$ of the closed unit disc in $\mathbb{R}^2$. -/
def planarDiscFrontierReflect
    (x : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨(planarSphereReflect
      ⟨x.1, (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).subset x.2⟩).1,
    (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset
      (planarSphereReflect
        ⟨x.1, (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).subset x.2⟩).2⟩

/-- Definitional unfolding of `planarDiscFrontierReflect`. -/
lemma planarDiscFrontierReflect_def
    (x : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    planarDiscFrontierReflect x =
      ⟨(planarSphereReflect
          ⟨x.1, (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).subset x.2⟩).1,
        (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset
          (planarSphereReflect
            ⟨x.1,
              (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).subset x.2⟩).2⟩ := by
  rfl

/-- Ambient vector formula for `planarDiscFrontierReflect`. -/
@[simp, grind =]
lemma coe_planarDiscFrontierReflect
    (x : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    (planarDiscFrontierReflect x).1 = WithLp.toLp 2 ![x.1.ofLp 0, -x.1.ofLp 1] := by
  exact coe_planarSphereReflect
    ⟨x.1, (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).subset x.2⟩

private lemma continuous_planarDiscFrontierReflect :
    Continuous planarDiscFrontierReflect :=
  (continuous_subtype_val.comp
    (continuous_planarSphereReflect.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

private lemma planarDiscFrontierReflect_ne_id :
    planarDiscFrontierReflect ≠ id := by
  intro h
  refine planarSphereReflect_ne_id ?_
  ext u : 1
  have hu_fr : u.1 ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset u.2
  have hval := congrArg Subtype.val (congrFun h ⟨u.1, hu_fr⟩)
  rw [coe_planarDiscFrontierReflect] at hval
  exact Subtype.ext ((coe_planarSphereReflect u).trans hval)

private lemma exists_fixedPt_planarDiscFrontierReflect :
    ∃ p : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      planarDiscFrontierReflect p = p := by
  have hp_fr : planarUnitVec ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero).symm.subset
      planarUnitVec_mem_sphere
  refine ⟨⟨planarUnitVec, hp_fr⟩, Subtype.ext ?_⟩
  ext i
  fin_cases i <;> simp [planarUnitVec_def]

/-- **Witness A (Flat $2$-dimensional manifold, interior pole $o = 0 \in \mathrm{int}(V)$)**:
on $M = \mathbb{R}^2$ with pole $o = 0$, $V = \overline{B}(0, 1)$, and non-identity boundary
reflection `planarDiscFrontierReflect`, all hypotheses of `thm1_3` hold simultaneously with
nonempty interior and $o \in \mathrm{int}(V)$, yielding a continuous interior-fixed-point-free
extension $H : V \to V$. -/
theorem thm1_3_euclidean_interior_pole_nonvacuous :
    let V : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 ∧
      Bornology.IsBounded V ∧
      IsClosed V ∧
      IsGeodesicallyConvex V ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior V ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
      (interior V).Nonempty ∧
      planarDiscFrontierReflect ≠ id ∧
      Continuous planarDiscFrontierReflect ∧
      (∃ p : frontier V, planarDiscFrontierReflect p = p) ∧
      (∃ H : V → V,
        Continuous H ∧
          (∀ x : frontier V,
            (H ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩).1 =
              (planarDiscFrontierReflect x).1) ∧
          ∀ z : V, z.1 ∈ interior V → H z ≠ z) := by
  intro V
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ho : IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 :=
    isPole_model_space 0
  have hV_conv : IsGeodesicallyConvex V :=
    isGeodesicallyConvex_iff_convex.mpr (convex_closedBall 0 1)
  have ho_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior V := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact mem_ball_self zero_lt_one
  exact ⟨hdim, ho, isBounded_closedBall, isClosed_closedBall, hV_conv, ho_int,
    mem_closedBall_self zero_le_one, ⟨0, ho_int⟩, planarDiscFrontierReflect_ne_id,
    continuous_planarDiscFrontierReflect, exists_fixedPt_planarDiscFrontierReflect,
    thm1_3 hdim ho isBounded_closedBall isClosed_closedBall hV_conv
      (mem_closedBall_self zero_le_one) planarDiscFrontierReflect
      continuous_planarDiscFrontierReflect exists_fixedPt_planarDiscFrontierReflect⟩

/-- **Witness B (Flat $2$-dimensional manifold, boundary pole $o = (1, 0) \in \partial V$)**:
on $M = \mathbb{R}^2$ with $V = \overline{B}(0, 1)$ and pole $o = (1, 0) \in \partial V$
($o \notin \mathrm{int}(V)$, while $\mathrm{int}(V)$ is nonempty), all hypotheses of `thm1_3` hold
simultaneously and yield a continuous extension $H : V \to V$ without interior fixed points. -/
theorem thm1_3_euclidean_boundary_pole_nonvacuous :
    let V : Set (EuclideanSpace ℝ (Fin 2)) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) planarUnitVec ∧
      Bornology.IsBounded V ∧
      IsClosed V ∧
      IsGeodesicallyConvex V ∧
      planarUnitVec ∈ frontier V ∧
      planarUnitVec ∉ interior V ∧
      planarUnitVec ∈ V ∧
      (interior V).Nonempty ∧
      planarDiscFrontierReflect ≠ id ∧
      Continuous planarDiscFrontierReflect ∧
      (∃ p : frontier V, planarDiscFrontierReflect p = p) ∧
      (∃ H : V → V,
        Continuous H ∧
          (∀ x : frontier V,
            (H ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩).1 =
              (planarDiscFrontierReflect x).1) ∧
          ∀ z : V, z.1 ∈ interior V → H z ≠ z) := by
  intro V
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ho : IsPole 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) planarUnitVec :=
    isPole_model_space planarUnitVec
  have hV_conv : IsGeodesicallyConvex V :=
    isGeodesicallyConvex_iff_convex.mpr (convex_closedBall 0 1)
  have ho_fr : planarUnitVec ∈ frontier V := by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact planarUnitVec_mem_sphere
  have ho_not_int : planarUnitVec ∉ interior V := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_ball_zero_iff,
      norm_planarUnitVec]
    exact lt_irrefl 1
  have hoV : planarUnitVec ∈ V := sphere_subset_closedBall planarUnitVec_mem_sphere
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior V := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact mem_ball_self zero_lt_one
  exact ⟨hdim, ho, isBounded_closedBall, isClosed_closedBall, hV_conv, ho_fr, ho_not_int, hoV,
    ⟨0, h0_int⟩, planarDiscFrontierReflect_ne_id, continuous_planarDiscFrontierReflect,
    exists_fixedPt_planarDiscFrontierReflect,
    thm1_3 hdim ho isBounded_closedBall isClosed_closedBall hV_conv hoV planarDiscFrontierReflect
      continuous_planarDiscFrontierReflect exists_fixedPt_planarDiscFrontierReflect⟩

/-! #### Hyperbolic Plane Closed-Disc Geodesic Convexity and Curved Surface Witnesses -/

/-- Any smooth Riemannian self-isometry $\Psi$ of a boundaryless $C^\infty$ Riemannian manifold
carries a pole $o$ to a pole $\Psi(o)$, since $\exp_{\Psi(o)} \circ d\Psi_o = \Psi \circ \exp_o$. -/
private theorem isPole_map_riemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {o : M} (ho : IsPole I M o) (Ψ : TauCeti.RiemannianIsometry I I M M) :
    IsPole I M (Ψ o) := by
  let L : TangentSpace I o ≃L[ℝ] TangentSpace I (Ψ o) :=
    Ψ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) o
  let eL : TangentSpace I (Ψ o) ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I (Ψ o)), 𝓘(ℝ, TangentSpace I o)⟯
      TangentSpace I o :=
    { toEquiv := L.symm.toEquiv
      contMDiff_toFun := L.symm.contDiff.contMDiff
      contMDiff_invFun := L.contDiff.contMDiff }
  refine ⟨eL.trans (ho.diffeomorph.trans Ψ.toDiffeomorph), fun w ↦ ?_⟩
  have hLw : mfderiv I I Ψ o (L.symm w) = w := by
    have hcoe := DFunLike.congr_fun
      (Ψ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := o)) (L.symm w)
    exact hcoe.symm.trans (L.apply_symm_apply w)
  change Ψ (ho.diffeomorph (L.symm w)) = TauCeti.Manifold.riemannianExp I M (Ψ o) w
  rw [ho.diffeomorph_apply, ← Ψ.riemannianExp_mfderiv o (L.symm w), hLw]

private lemma fst_coe_upperHalfSpaceOrigin {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] :
    (TauCeti.upperHalfSpaceOrigin E₀ : WithLp 2 (E₀ × ℝ)).fst = 0 := by
  have hc := TauCeti.coe_riemannianExp_upperHalfSpace
    (0 : TangentSpace 𝓘(ℝ, WithLp 2 (E₀ × ℝ)) (TauCeti.upperHalfSpaceOrigin E₀))
  dsimp only at hc
  rw [TauCeti.Manifold.riemannianExp_zero] at hc
  simpa using congrArg WithLp.fst hc

/-- Canonical similarity of `UpperHalfSpace E₀` sending `(0, 1)` to `x`. -/
private def upperHalfSpaceSimilarityTo {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] (x : TauCeti.UpperHalfSpace E₀) :
    TauCeti.Isom 𝓘(ℝ, WithLp 2 (E₀ × ℝ)) (TauCeti.UpperHalfSpace E₀) :=
  TauCeti.UpperHalfSpace.similarity x.height x.height_pos (.refl ℝ E₀)
    (x : WithLp 2 (E₀ × ℝ)).fst

private theorem upperHalfSpaceSimilarityTo_origin {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] (x : TauCeti.UpperHalfSpace E₀) :
    upperHalfSpaceSimilarityTo x (TauCeti.upperHalfSpaceOrigin E₀) = x :=
  TauCeti.UpperHalfSpace.ext_fst_height
    (by simp [upperHalfSpaceSimilarityTo, fst_coe_upperHalfSpaceOrigin])
    (by simp [upperHalfSpaceSimilarityTo])

/-- Every point of `UpperHalfSpace E₀` is a pole. -/
private theorem isPole_upperHalfSpace {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] (x : TauCeti.UpperHalfSpace E₀) :
    IsPole 𝓘(ℝ, WithLp 2 (E₀ × ℝ)) (TauCeti.UpperHalfSpace E₀) x := by
  rw [← upperHalfSpaceSimilarityTo_origin x]
  exact isPole_map_riemannianIsometry (isPole_upperHalfSpaceOrigin (E := E₀))
    (upperHalfSpaceSimilarityTo x)

/-- Exact hyperbolic cosh-distance formula from `o = (0, 1)` on `UpperHalfSpace E₀`:
$\cosh d(o, q) = (\|\mathrm{fst}(q)\|^2 + \mathrm{height}(q)^2 + 1) / (2\,\mathrm{height}(q))$. -/
private theorem cosh_dist_upperHalfSpaceOrigin {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] :
    let J := 𝓘(ℝ, WithLp 2 (E₀ × ℝ))
    let _ : MetricSpace (TauCeti.UpperHalfSpace E₀) :=
      TauCeti.MetricSpace.ofRiemannianMetric J (TauCeti.UpperHalfSpace E₀)
    ∀ q : TauCeti.UpperHalfSpace E₀,
      Real.cosh (dist (TauCeti.upperHalfSpaceOrigin E₀) q) =
        (‖(q : WithLp 2 (E₀ × ℝ)).fst‖ ^ 2 + q.height ^ 2 + 1) / (2 * q.height) := by
  intro J _ q
  set o := TauCeti.upperHalfSpaceOrigin E₀
  have ho : IsPole J (TauCeti.UpperHalfSpace E₀) o := isPole_upperHalfSpaceOrigin (E := E₀)
  obtain ⟨v, hv⟩ := ho.surjective_riemannianExp q
  set w : WithLp 2 (E₀ × ℝ) := tangentSpaceCastModel J o v
  have hdist : dist o q = ‖w‖ := by
    rw [← hv, ho.dist_riemannianExp_eq_norm, TauCeti.UpperHalfSpace.norm_def,
      TauCeti.height_upperHalfSpaceOrigin, div_one]
  set f := TauCeti.curvatureCosine (-‖w‖ ^ 2) 1
  set g := TauCeti.curvatureSine (-‖w‖ ^ 2) 1
  set D := f - w.snd * g
  have hcoe : (q : WithLp 2 (E₀ × ℝ)) = WithLp.toLp 2 ((g / D) • w.fst, 1 / D) := by
    rw [← hv]
    exact TauCeti.coe_riemannianExp_upperHalfSpace v
  have hfst : (q : WithLp 2 (E₀ × ℝ)).fst = (g / D) • w.fst := by
    simpa using congrArg WithLp.fst hcoe
  have hheight : q.height = 1 / D := by
    rw [← TauCeti.UpperHalfSpace.snd_coe]
    simpa using congrArg WithLp.snd hcoe
  have hDpos : 0 < D := one_div_pos.mp (hheight ▸ q.height_pos)
  have hDne : D ≠ 0 := hDpos.ne'
  have hfg : f ^ 2 - ‖w‖ ^ 2 * g ^ 2 = 1 := by
    linarith [TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq (-‖w‖ ^ 2) 1]
  have hnorm : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + w.snd ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w
  have hf_cosh : f = Real.cosh ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
    · dsimp [f]
      rw [← h0]
      simp
    · dsimp [f]
      rw [TauCeti.curvatureCosine_of_neg (neg_lt_zero.mpr (pow_pos hpos 2)), neg_neg,
        Real.sqrt_sq hpos.le, mul_one]
  rw [hdist, ← hf_cosh, hfst, hheight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hnum : g ^ 2 * ‖w.fst‖ ^ 2 + 1 + D ^ 2 = 2 * D * f := by
    dsimp [D]
    nlinarith [hfg, hnorm]
  field_simp [hDne]
  linarith [hnum]

/-- Algebraic nonnegativity of the exponential coefficients $A \pm B$ for hyperbolic distance from
`o = (0, 1)` along an arbitrary similarity-shifted radial geodesic. -/
private theorem similarity_cosh_coeff_nonneg {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] {c : ℝ} (hc : 0 < c) (b x₁ : E₀) (x₂ : ℝ)
    (hunit : ‖x₁‖ ^ 2 + x₂ ^ 2 = 1) :
    0 ≤ c ^ 2 * (1 + x₂) + (‖b‖ ^ 2 + 1) * (1 - x₂) + 2 * c * inner ℝ x₁ b := by
  have hx₂_sq : x₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x₁‖, hunit]
  have h1p : 0 ≤ 1 + x₂ := by nlinarith [sq_nonneg (1 + x₂), hx₂_sq]
  rcases h1p.eq_or_lt with h0 | hpos
  · have hx₂_eq : x₂ = -1 := by linarith
    have hx₁_sq : ‖x₁‖ ^ 2 = 0 := by
      rw [hx₂_eq] at hunit
      linarith
    have hx₁_zero : x₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx₁_sq)
    rw [hx₁_zero, hx₂_eq, inner_zero_left]
    nlinarith [sq_nonneg ‖b‖]
  · have hcs : 0 ≤ inner ℝ x₁ b + ‖x₁‖ * ‖b‖ := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm x₁ b)]
    have hprod_nonneg :
        0 ≤ (1 + x₂) *
          (c ^ 2 * (1 + x₂) + (‖b‖ ^ 2 + 1) * (1 - x₂) + 2 * c * inner ℝ x₁ b) := by
      have hid :
          (1 + x₂) * (c ^ 2 * (1 + x₂) + (‖b‖ ^ 2 + 1) * (1 - x₂) + 2 * c * inner ℝ x₁ b) =
            (c * (1 + x₂) - ‖b‖ * ‖x₁‖) ^ 2 + ‖x₁‖ ^ 2 +
              2 * c * (1 + x₂) * (inner ℝ x₁ b + ‖x₁‖ * ‖b‖) := by
        have hnx : 1 - x₂ ^ 2 = ‖x₁‖ ^ 2 := by linarith [hunit]
        calc (1 + x₂) * (c ^ 2 * (1 + x₂) + (‖b‖ ^ 2 + 1) * (1 - x₂) + 2 * c * inner ℝ x₁ b)
            = c ^ 2 * (1 + x₂) ^ 2 + (‖b‖ ^ 2 + 1) * (1 - x₂ ^ 2) +
                2 * c * (1 + x₂) * inner ℝ x₁ b := by ring
          _ = c ^ 2 * (1 + x₂) ^ 2 + (‖b‖ ^ 2 + 1) * ‖x₁‖ ^ 2 +
                2 * c * (1 + x₂) * inner ℝ x₁ b := by rw [hnx]
          _ = (c * (1 + x₂) - ‖b‖ * ‖x₁‖) ^ 2 + ‖x₁‖ ^ 2 +
                2 * c * (1 + x₂) * (inner ℝ x₁ b + ‖x₁‖ * ‖b‖) := by ring
      rw [hid]
      nlinarith [sq_nonneg (c * (1 + x₂) - ‖b‖ * ‖x₁‖), sq_nonneg ‖x₁‖, mul_pos hc hpos, hcs]
    exact nonneg_of_mul_nonneg_right hprod_nonneg hpos

/-- Convexity of $s \mapsto \cosh d(o, \Phi(\exp_o(s u)))$ on $[0, 1]$ along any similarity-shifted
radial geodesic in `UpperHalfSpace E₀`. -/
private theorem cosh_dist_similarity_riemannianExp_smul_le {E₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {c : ℝ} (hc : 0 < c) (b : E₀)
    (u : TangentSpace 𝓘(ℝ, WithLp 2 (E₀ × ℝ)) (TauCeti.upperHalfSpaceOrigin E₀))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let J := 𝓘(ℝ, WithLp 2 (E₀ × ℝ))
    let _ : MetricSpace (TauCeti.UpperHalfSpace E₀) :=
      TauCeti.MetricSpace.ofRiemannianMetric J (TauCeti.UpperHalfSpace E₀)
    let o := TauCeti.upperHalfSpaceOrigin E₀
    let Φ := TauCeti.UpperHalfSpace.similarity c hc (.refl ℝ E₀) b
    let γ : ℝ → TauCeti.UpperHalfSpace E₀ :=
      fun s ↦ Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o (s • u))
    Real.cosh (dist o (γ t)) ≤
      (1 - t) * Real.cosh (dist o (γ 0)) + t * Real.cosh (dist o (γ 1)) := by
  intro J _ o Φ γ
  set w : WithLp 2 (E₀ × ℝ) := tangentSpaceCastModel J o u
  by_cases hw : w = 0
  · have hu : u = 0 := (tangentSpaceCastModel J o).injective (hw.trans (map_zero _).symm)
    have hγ_const : ∀ s : ℝ, γ s = Φ o := fun s ↦ by
      simp [γ, hu, TauCeti.Manifold.riemannianExp_zero]
    rw [hγ_const t, hγ_const 0, hγ_const 1]
    linarith
  · set r : ℝ := ‖w‖
    have hr : 0 < r := norm_pos_iff.mpr hw
    set x₁ : E₀ := r⁻¹ • w.fst
    set x₂ : ℝ := w.snd / r
    have hx_unit : ‖x₁‖ ^ 2 + x₂ ^ 2 = 1 := by
      have hnorm : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + w.snd ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 w
      dsimp [x₁, x₂]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, inv_pow]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp [hr2]
      linarith [hnorm]
    set A : ℝ := (c ^ 2 + ‖b‖ ^ 2 + 1) / (2 * c)
    set B : ℝ := ((c ^ 2 - ‖b‖ ^ 2 - 1) * x₂ + 2 * c * inner ℝ x₁ b) / (2 * c)
    have hcosh_eq : ∀ s : ℝ,
        Real.cosh (dist o (γ s)) = A * Real.cosh (s * r) + B * Real.sinh (s * r) := by
      intro s
      set q_s := TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o (s • u)
      set w_s : WithLp 2 (E₀ × ℝ) := tangentSpaceCastModel J o (s • u)
      have hw_s : w_s = s • w := map_smul _ s u
      set C_s := Real.cosh (s * r)
      set S_s := Real.sinh (s * r)
      set D_s := C_s - x₂ * S_s
      have hf_s : TauCeti.curvatureCosine (-‖w_s‖ ^ 2) 1 = C_s := by
        by_cases hs : s = 0
        · subst s
          simp [hw_s, C_s]
        · have hs_pos : 0 < ‖w_s‖ := by
            rw [hw_s, norm_smul, Real.norm_eq_abs]
            exact mul_pos (abs_pos.mpr hs) hr
          rw [TauCeti.curvatureCosine_of_neg (neg_lt_zero.mpr (pow_pos hs_pos 2)), neg_neg,
            Real.sqrt_sq hs_pos.le, mul_one, hw_s, norm_smul, Real.norm_eq_abs]
          change Real.cosh (|s| * r) = Real.cosh (s * r)
          have habs : |s| * r = |s * r| := by rw [abs_mul, abs_of_pos hr]
          rw [habs, Real.cosh_abs]
      have hg_s : s * TauCeti.curvatureSine (-‖w_s‖ ^ 2) 1 = S_s / r := by
        by_cases hs : s = 0
        · subst s
          simp [S_s]
        · have hs_pos : 0 < ‖w_s‖ := by
            rw [hw_s, norm_smul, Real.norm_eq_abs]
            exact mul_pos (abs_pos.mpr hs) hr
          rw [TauCeti.curvatureSine_of_neg (neg_lt_zero.mpr (pow_pos hs_pos 2)), neg_neg,
            Real.sqrt_sq hs_pos.le, mul_one, hw_s, norm_smul, Real.norm_eq_abs]
          rcases lt_or_gt_of_ne hs with hs_lt | hs_gt
          · rw [abs_of_neg hs_lt]
            have hneg : -s * r = -(s * r) := by ring
            rw [hneg, Real.sinh_neg]
            dsimp [S_s, r]
            field_simp [hs, hr.ne']
          · rw [abs_of_pos hs_gt]
            dsimp [S_s, r]
            field_simp [hs, hr.ne']
      have hD_eq :
          TauCeti.curvatureCosine (-‖w_s‖ ^ 2) 1 -
            w_s.snd * TauCeti.curvatureSine (-‖w_s‖ ^ 2) 1 = D_s := by
        rw [hf_s]
        have hsnd_s : w_s.snd = s * w.snd := by simp [hw_s]
        rw [hsnd_s, show s * w.snd * TauCeti.curvatureSine (-‖w_s‖ ^ 2) 1 =
          w.snd * (s * TauCeti.curvatureSine (-‖w_s‖ ^ 2) 1) by ring, hg_s]
        dsimp [D_s, x₂]
        ring
      have hcoe_q : (q_s : WithLp 2 (E₀ × ℝ)) =
          WithLp.toLp 2 ((S_s / D_s) • x₁, 1 / D_s) := by
        have hc_exp := TauCeti.coe_riemannianExp_upperHalfSpace (s • u)
        dsimp only at hc_exp
        change (q_s : WithLp 2 (E₀ × ℝ)) = _ at hc_exp
        rw [hc_exp, hD_eq]
        apply (WithLp.ext_iff 2).2
        refine Prod.ext ?_ rfl
        have hfst_s : w_s.fst = s • w.fst := by simp [hw_s]
        change (TauCeti.curvatureSine (-‖w_s‖ ^ 2) 1 / D_s) • w_s.fst = (S_s / D_s) • x₁
        rw [hfst_s, smul_smul]
        dsimp [x₁]
        rw [smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, mul_comm _ s, hg_s]
        field_simp [hr.ne']
      have hq_fst : (q_s : WithLp 2 (E₀ × ℝ)).fst = (S_s / D_s) • x₁ := by
        simpa using congrArg WithLp.fst hcoe_q
      have hq_height : q_s.height = 1 / D_s := by
        rw [← TauCeti.UpperHalfSpace.snd_coe]
        simpa using congrArg WithLp.snd hcoe_q
      have hD_pos : 0 < D_s := one_div_pos.mp (hq_height ▸ q_s.height_pos)
      have hD_ne : D_s ≠ 0 := hD_pos.ne'
      have hγ_fst : (γ s : WithLp 2 (E₀ × ℝ)).fst = ((c * S_s) / D_s) • x₁ + b := by
        dsimp [γ, Φ]
        rw [TauCeti.UpperHalfSpace.coe_similarity_apply]
        change c • (q_s : WithLp 2 (E₀ × ℝ)).fst + b = ((c * S_s) / D_s) • x₁ + b
        rw [hq_fst, smul_smul, mul_div_assoc']
      have hγ_height : (γ s).height = c / D_s := by
        dsimp [γ, Φ]
        rw [TauCeti.UpperHalfSpace.height_similarity_apply, hq_height, mul_one_div]
      rw [cosh_dist_upperHalfSpaceOrigin (γ s), hγ_fst, hγ_height, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      have hnx : ‖x₁‖ ^ 2 = 1 - x₂ ^ 2 := by linarith [hx_unit]
      have hCS : C_s ^ 2 = 1 + S_s ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq (s * r)]
      rw [hnx]
      dsimp [A, B]
      field_simp [hc.ne', hD_ne]
      dsimp [D_s]
      calc (c * S_s * (c * S_s * (1 - x₂ ^ 2) + (C_s - x₂ * S_s) * 2 * inner ℝ x₁ b) +
            (C_s - x₂ * S_s) ^ 2 * ‖b‖ ^ 2 + c ^ 2 + (C_s - x₂ * S_s) ^ 2)
          = (C_s - x₂ * S_s) * ((c ^ 2 + ‖b‖ ^ 2 + 1) * C_s +
              ((c ^ 2 - ‖b‖ ^ 2 - 1) * x₂ + 2 * c * inner ℝ x₁ b) * S_s) +
              c ^ 2 * (1 + S_s ^ 2 - C_s ^ 2) := by ring
        _ = (C_s - x₂ * S_s) * ((c ^ 2 + ‖b‖ ^ 2 + 1) * C_s +
              S_s * (x₂ * (c ^ 2 - ‖b‖ ^ 2 - 1) + c * 2 * inner ℝ x₁ b)) := by
          rw [hCS]
          ring
    have hAB_pos : 0 ≤ (A + B) / 2 := by
      have hnum_pos := similarity_cosh_coeff_nonneg hc b x₁ x₂ hx_unit
      have heq_AB : (A + B) / 2 =
          (c ^ 2 * (1 + x₂) + (‖b‖ ^ 2 + 1) * (1 - x₂) + 2 * c * inner ℝ x₁ b) / (4 * c) := by
        dsimp [A, B]
        field_simp [hc.ne']
        ring
      rw [heq_AB]
      exact div_nonneg hnum_pos (by positivity)
    have hAmB_pos : 0 ≤ (A - B) / 2 := by
      have hunit_neg : ‖-x₁‖ ^ 2 + (-x₂) ^ 2 = 1 := by simpa using hx_unit
      have hnum_neg := similarity_cosh_coeff_nonneg hc b (-x₁) (-x₂) hunit_neg
      have heq_AmB : (A - B) / 2 =
          (c ^ 2 * (1 + -x₂) + (‖b‖ ^ 2 + 1) * (1 - -x₂) + 2 * c * inner ℝ (-x₁) b) /
            (4 * c) := by
        rw [inner_neg_left]
        dsimp [A, B]
        field_simp [hc.ne']
        ring
      rw [heq_AmB]
      exact div_nonneg hnum_neg (by positivity)
    have hexp_form : ∀ z : ℝ,
        A * Real.cosh z + B * Real.sinh z =
          (A + B) / 2 * Real.exp z + (A - B) / 2 * Real.exp (-z) := fun z ↦ by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    have hexp_pos : Real.exp (t * r) ≤ (1 - t) * 1 + t * Real.exp r := by
      have hconv := strictConvexOn_exp.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ r)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simpa [Real.exp_zero] using hconv
    have hexp_neg : Real.exp (-(t * r)) ≤ (1 - t) * 1 + t * Real.exp (-r) := by
      have hconv := strictConvexOn_exp.convexOn.2 (mem_univ (0 : ℝ)) (mem_univ (-r))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simpa [Real.exp_zero] using hconv
    rw [hcosh_eq t, hcosh_eq 0, hcosh_eq 1, zero_mul, one_mul, hexp_form (t * r), hexp_form 0,
      hexp_form r, neg_zero, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left hexp_pos hAB_pos,
      mul_le_mul_of_nonneg_left hexp_neg hAmB_pos]

/-- Every closed hyperbolic ball $\overline{B}(o, r_0)$ centered at $o = (0, 1)$ in
`UpperHalfSpace E₀` is geodesically convex. -/
private theorem isGeodesicallyConvex_closedBall_upperHalfSpaceOrigin {E₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀] (r₀ : ℝ) :
    let J := 𝓘(ℝ, WithLp 2 (E₀ × ℝ))
    let _ : MetricSpace (TauCeti.UpperHalfSpace E₀) :=
      TauCeti.MetricSpace.ofRiemannianMetric J (TauCeti.UpperHalfSpace E₀)
    IsGeodesicallyConvex (closedBall (TauCeti.upperHalfSpaceOrigin E₀) r₀) := by
  intro J _ x hx y hy
  set o := TauCeti.upperHalfSpaceOrigin E₀
  have hpole_x : IsPole J (TauCeti.UpperHalfSpace E₀) x := isPole_upperHalfSpace x
  obtain ⟨v, hv⟩ := hpole_x.surjective_riemannianExp y
  have hseg_v : TauCeti.IsGeodesicSegment
      (TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) x v) x y := by
    rw [← hv]
    exact hpole_x.isGeodesicSegment_maximalGeodesic v
  have huniq : ∀ γ : ℝ → TauCeti.UpperHalfSpace E₀,
      TauCeti.IsGeodesicSegment γ x y →
        EqOn γ (TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) x v) (Icc 0 1) := by
    intro γ hγ
    rw [← hv] at hγ
    exact hpole_x.eqOn_maximalGeodesic_of_isGeodesicSegment hγ
  refine ⟨⟨_, hseg_v⟩,
    fun γ₁ γ₂ hγ₁ hγ₂ t ht ↦ (huniq γ₁ hγ₁ ht).trans (huniq γ₂ hγ₂ ht).symm,
    fun γ hγ t ht ↦ ?_⟩
  rw [huniq γ hγ ht]
  let Φ := upperHalfSpaceSimilarityTo x
  have hΦo : Φ o = x := upperHalfSpaceSimilarityTo_origin x
  let L : TangentSpace J o ≃L[ℝ] TangentSpace J (Φ o) :=
    Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) o
  let v_Φ : TangentSpace J (Φ o) := cast (congrArg (TangentSpace J) hΦo.symm) v
  let u : TangentSpace J o := L.symm v_Φ
  have hmf : mfderiv J J Φ o u = v_Φ := by
    have hcoe := DFunLike.congr_fun
      (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (x := o)) u
    exact hcoe.symm.trans (L.apply_symm_apply v_Φ)
  have hmax_cast : ∀ s : ℝ,
      TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) x v s =
        Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o (s • u)) := by
    intro s
    have hcast : ∀ (p₁ p₂ : TauCeti.UpperHalfSpace E₀) (hp : p₁ = p₂) (w₁ : TangentSpace J p₁),
        TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) p₂
          (cast (congrArg (TangentSpace J) hp) w₁) s =
        TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) p₁ w₁ s := by
      intro _ _ hp _
      subst hp
      rfl
    have heq1 := (hcast x (Φ o) hΦo.symm v).symm
    change TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) x v s =
      TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) (Φ o) v_Φ s at heq1
    rw [heq1, ← hmf, Φ.maximalGeodesic_mfderiv o u s, ← TauCeti.Manifold.riemannianExp_smul]
  have hr₀ : 0 ≤ r₀ := (dist_nonneg (x := x) (y := o)).trans (mem_closedBall.mp hx)
  have hx_le : Real.cosh (dist o (Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o
      ((0 : ℝ) • u)))) ≤ Real.cosh r₀ := by
    rw [← hmax_cast 0, hseg_v.source, dist_comm]
    exact Real.cosh_strictMonoOn.monotoneOn (dist_nonneg) hr₀ (mem_closedBall.mp hx)
  have hy_le : Real.cosh (dist o (Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o
      ((1 : ℝ) • u)))) ≤ Real.cosh r₀ := by
    rw [← hmax_cast 1, hseg_v.target, dist_comm]
    exact Real.cosh_strictMonoOn.monotoneOn (dist_nonneg) hr₀ (mem_closedBall.mp hy)
  have ht_cosh : Real.cosh (dist o
      (TauCeti.Manifold.maximalGeodesic J (TauCeti.UpperHalfSpace E₀) x v t)) ≤ Real.cosh r₀ := by
    rw [hmax_cast t]
    have hconv := cosh_dist_similarity_riemannianExp_smul_le x.height_pos
      (x : WithLp 2 (E₀ × ℝ)).fst u ht
    dsimp only at hconv
    calc Real.cosh (dist o
          (Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o (t • u))))
        ≤ (1 - t) * Real.cosh (dist o
            (Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o ((0 : ℝ) • u)))) +
          t * Real.cosh (dist o
            (Φ (TauCeti.Manifold.riemannianExp J (TauCeti.UpperHalfSpace E₀) o ((1 : ℝ) • u)))) :=
          hconv
      _ ≤ (1 - t) * Real.cosh r₀ + t * Real.cosh r₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hy_le ht.1)
      _ = Real.cosh r₀ := by ring
  rw [mem_closedBall, dist_comm]
  by_contra hgt
  push Not at hgt
  exact (Real.cosh_strictMonoOn hr₀ dist_nonneg hgt).not_ge ht_cosh

/-- At any pole $o \in M$, the topological interior and boundary of the closed unit ball
$\overline{B}(o, 1)$ coincide with $B(o, 1)$ and $S(o, 1)$. -/
private theorem interior_and_frontier_closedBall_of_isPole
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {o : M} (ho : IsPole I M o) :
    interior (closedBall o 1) = ball o 1 ∧ frontier (closedBall o 1) = sphere o 1 := by
  have hdist_homeo : ∀ v : TangentSpace I o, dist (ho.homeomorph v) o = ‖v‖ := fun v ↦ by
    rw [dist_comm, ho.homeomorph_apply, ho.dist_riemannianExp_eq_norm]
  have himg_cb : ho.homeomorph '' closedBall (0 : TangentSpace I o) 1 = closedBall o 1 := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨ho.homeomorph.symm q, ?_, ho.homeomorph.apply_symm_apply q⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_closedBall, hdist_homeo]
      exact mem_closedBall_zero_iff.mp hv
    · rw [mem_closedBall_zero_iff, ← hdist_homeo, ho.homeomorph.apply_symm_apply]
      exact mem_closedBall.mp hq
  have himg_ball : ho.homeomorph '' ball (0 : TangentSpace I o) 1 = ball o 1 := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨ho.homeomorph.symm q, ?_, ho.homeomorph.apply_symm_apply q⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_ball, hdist_homeo]
      exact mem_ball_zero_iff.mp hv
    · rw [mem_ball_zero_iff, ← hdist_homeo, ho.homeomorph.apply_symm_apply]
      exact mem_ball.mp hq
  have himg_sph : ho.homeomorph '' sphere (0 : TangentSpace I o) 1 = sphere o 1 := by
    ext q
    refine ⟨?_, fun hq ↦ ⟨ho.homeomorph.symm q, ?_, ho.homeomorph.apply_symm_apply q⟩⟩
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere, hdist_homeo]
      exact mem_sphere_zero_iff_norm.mp hv
    · rw [mem_sphere_zero_iff_norm, ← hdist_homeo, ho.homeomorph.apply_symm_apply]
      exact mem_sphere.mp hq
  refine ⟨?_, ?_⟩
  · rw [← himg_cb, ← ho.homeomorph.image_interior,
      interior_closedBall (0 : TangentSpace I o) one_ne_zero, himg_ball]
  · rw [← himg_cb, ← ho.homeomorph.image_frontier,
      frontier_closedBall (0 : TangentSpace I o) one_ne_zero, himg_sph]

private lemma finrank_hyperbolicPlaneModel :
    Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace_fin, Module.finrank_self]

/-- Shared setup for the $2$-dimensional hyperbolic closed-disc witnesses on
$\mathbb{H}^2 = \mathrm{UpperHalfSpace}(\mathbb{R}^1)$: constructs a boundary point
$o' \in \partial \overline{B}(o, 1)$ ($o' \notin \mathrm{int}(\overline{B}(o, 1))$) fixed by the
horizontal-reflection boundary involution $f : \partial \overline{B}(o, 1) \to
\partial \overline{B}(o, 1)$ with $f \neq \mathrm{id}$. -/
private theorem hyperbolicPlane_closedDisc_boundary_data :
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      TauCeti.MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
    let o := TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1))
    let V := closedBall o 1
    o ∈ interior V ∧
      ∃ o' : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)),
        IsPole 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) o' ∧
        o' ∈ frontier V ∧
        o' ∉ interior V ∧
        o' ∈ V ∧
        ∃ f : frontier V → frontier V,
          f ≠ id ∧ Continuous f ∧ ∃ p : frontier V, f p = p := by
  intro _ o V
  let P := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
  let J := 𝓘(ℝ, P)
  let H2 := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
  have ho : IsPole J H2 o := isPole_hyperbolicPlaneOrigin
  obtain ⟨hint_V, hfr_V⟩ := interior_and_frontier_closedBall_of_isPole ho
  have ho_int : o ∈ interior V := by
    dsimp [V]
    rw [hint_V]
    exact mem_ball_self zero_lt_one
  let negLI : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toLinearEquiv := LinearEquiv.neg ℝ
      norm_map' := norm_neg }
  let R := TauCeti.UpperHalfSpace.similarity 1 zero_lt_one negLI 0
  have hR_fst : ∀ z : H2, (R z : P).fst = -(z : P).fst := fun z ↦ by
    dsimp [R]
    rw [TauCeti.UpperHalfSpace.coe_similarity_apply]
    change (1 : ℝ) • (-(z : P).fst) + 0 = -(z : P).fst
    simp
  have hR_height : ∀ z : H2, (R z).height = z.height := fun z ↦ by
    dsimp [R]
    rw [TauCeti.UpperHalfSpace.height_similarity_apply, one_mul]
  have hRo : R o = o :=
    TauCeti.UpperHalfSpace.ext_fst_height
      (by rw [hR_fst, fst_coe_upperHalfSpaceOrigin, neg_zero])
      (hR_height o)
  have hR_fr : ∀ x : frontier V, R x.1 ∈ frontier V := by
    intro x
    have hx_sph : dist x.1 o = 1 := mem_sphere.mp (hfr_V.subset x.2)
    have hRx_sph : R x.1 ∈ sphere o 1 := by
      rw [mem_sphere, ← hRo, (IsometryClass.isometry R).dist_eq]
      exact hx_sph
    exact hfr_V.symm.subset hRx_sph
  let f : frontier V → frontier V := fun x ↦ ⟨R x.1, hR_fr x⟩
  have hf_cont : Continuous f :=
    (R.toDiffeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  let w_vert : P := WithLp.toLp 2 (0, (1 : ℝ))
  let v_vert :=
    (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) o).symm w_vert
  have hv_vert_norm : ‖v_vert‖ = 1 := by
    rw [TauCeti.UpperHalfSpace.norm_def, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.height_upperHalfSpaceOrigin, div_one]
    have hsq : ‖w_vert‖ ^ 2 = 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [w_vert]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let o' : H2 := TauCeti.Manifold.riemannianExp J H2 o v_vert
  have ho'_dist : dist o' o = 1 := by
    rw [dist_comm, ho.dist_riemannianExp_eq_norm, hv_vert_norm]
  have ho'_fr : o' ∈ frontier V := hfr_V.symm.subset (mem_sphere.mpr ho'_dist)
  have ho'_not_int : o' ∉ interior V := by
    intro hmem
    have hlt : dist o' o < 1 := mem_ball.mp (hint_V.subset hmem)
    linarith
  have ho'_V : o' ∈ V := mem_closedBall.mpr ho'_dist.le
  have ho'_fst : (o' : P).fst = 0 := by
    have hc := TauCeti.coe_riemannianExp_upperHalfSpace v_vert
    dsimp only at hc
    rw [ContinuousLinearEquiv.apply_symm_apply] at hc
    have hfst := congrArg WithLp.fst hc
    simpa [o', J, H2, P, o, w_vert] using hfst
  have hRo' : R o' = o' :=
    TauCeti.UpperHalfSpace.ext_fst_height
      (by rw [hR_fst, ho'_fst, neg_zero])
      (hR_height o')
  have hf_fix : ∃ p : frontier V, f p = p :=
    ⟨⟨o', ho'_fr⟩, Subtype.ext hRo'⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [e₀]
  let w_horiz : P := WithLp.toLp 2 (e₀, (0 : ℝ))
  let v_horiz :=
    (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) o).symm w_horiz
  have hv_horiz_norm : ‖v_horiz‖ = 1 := by
    rw [TauCeti.UpperHalfSpace.norm_def, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.height_upperHalfSpaceOrigin, div_one]
    have hsq : ‖w_horiz‖ ^ 2 = 1 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [w_horiz, he₀_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let q_h : H2 := TauCeti.Manifold.riemannianExp J H2 o v_horiz
  have hqh_dist : dist q_h o = 1 := by
    rw [dist_comm, ho.dist_riemannianExp_eq_norm, hv_horiz_norm]
  have hqh_fr : q_h ∈ frontier V := hfr_V.symm.subset (mem_sphere.mpr hqh_dist)
  have hf_ne_id : f ≠ id := by
    intro hfid
    have hval := congrArg Subtype.val (congrFun hfid ⟨q_h, hqh_fr⟩)
    dsimp [f] at hval
    have hc_qh := TauCeti.coe_riemannianExp_upperHalfSpace v_horiz
    dsimp only at hc_qh
    rw [ContinuousLinearEquiv.apply_symm_apply] at hc_qh
    have hwh_norm : ‖w_horiz‖ = 1 := by
      have hsq : ‖w_horiz‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [w_horiz, he₀_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    set g_h := TauCeti.curvatureSine (-‖w_horiz‖ ^ 2) 1
    set D_h := TauCeti.curvatureCosine (-‖w_horiz‖ ^ 2) 1 - w_horiz.snd * g_h
    have hg_pos : 0 < g_h := by
      dsimp [g_h]
      rw [hwh_norm]
      exact TauCeti.curvatureSine_pos zero_lt_one (by norm_num)
    have hD_pos : 0 < D_h := by
      have hh : q_h.height = 1 / D_h := by
        rw [← TauCeti.UpperHalfSpace.snd_coe]
        simpa [q_h, J, H2, P, o, D_h, g_h] using congrArg WithLp.snd hc_qh
      exact one_div_pos.mp (hh ▸ q_h.height_pos)
    have hqh_fst : (q_h : P).fst = (g_h / D_h) • e₀ := by
      simpa [q_h, J, H2, P, o, D_h, g_h, w_horiz] using congrArg WithLp.fst hc_qh
    have hRqh_fst : (R q_h : P).fst = -((g_h / D_h) • e₀) := by
      rw [hR_fst, hqh_fst]
    have heq_fst : (R q_h : P).fst = (q_h : P).fst :=
      congrArg (fun z : H2 ↦ (z : P).fst) hval
    rw [hRqh_fst, hqh_fst] at heq_fst
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq_fst
    simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, e₀, Pi.neg_apply,
      Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one] at hcoord
    linarith [div_pos hg_pos hD_pos]
  exact ⟨ho_int, o', isPole_upperHalfSpace o', ho'_fr, ho'_not_int, ho'_V, f, hf_ne_id, hf_cont,
    hf_fix⟩

/-- **Witness C (Negatively curved $2$-dimensional Riemannian manifold $\mathbb{H}^2$, closed
hyperbolic disc $V = \overline{B}(o, 1)$ with interior pole $o \in \mathrm{int}(V)$)**:
on `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` of constant sectional curvature $-1$, the
closed hyperbolic disc $V = \overline{B}(o, 1)$ around the pole $o = (0, 1)$ is bounded, closed,
and geodesically convex with $o \in \mathrm{int}(V)$ (hence $\mathrm{int}(V) \neq \emptyset$), and
admits a non-identity continuous boundary involution $f : \partial V \to \partial V$ with a fixed
point extending via both `thm1_3_of_pole_mem_interior` and `thm1_3` to continuous maps $H : V \to V$
without fixed points in $\mathrm{int}(V)$. -/
theorem thm1_3_hyperbolicPlane_pole_witness :
    let P := WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)
    let J := 𝓘(ℝ, P)
    let H2 := TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let _ : MetricSpace H2 := TauCeti.MetricSpace.ofRiemannianMetric J H2
    let o : H2 := TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1))
    let V : Set H2 := closedBall o 1
    (leviCivitaConnection J H2).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) (-1) ∧
      Module.finrank ℝ P = 2 ∧
      IsPole J H2 o ∧
      Bornology.IsBounded V ∧
      IsClosed V ∧
      IsGeodesicallyConvex V ∧
      o ∈ interior V ∧
      o ∈ V ∧
      (interior V).Nonempty ∧
      ∃ f : frontier V → frontier V,
        f ≠ id ∧
        Continuous f ∧
        (∃ p : frontier V, f p = p) ∧
        (∃ H : V → V,
          Continuous H ∧
            (∀ x : frontier V, (H ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩).1 = (f x).1) ∧
            ∀ z : V, z.1 ∈ interior V → H z ≠ z) := by
  intro P J H2 _ o V
  have hV_conv : IsGeodesicallyConvex V := isGeodesicallyConvex_closedBall_upperHalfSpaceOrigin 1
  obtain ⟨ho_int, -, -, -, -, -, f, hf_ne_id, hf_cont, hf_fix⟩ :=
    hyperbolicPlane_closedDisc_boundary_data
  exact ⟨TauCeti.UpperHalfSpace.hasConstantSectionalCurvature, finrank_hyperbolicPlaneModel,
    isPole_hyperbolicPlaneOrigin, isBounded_closedBall, isClosed_closedBall, hV_conv, ho_int,
    mem_closedBall_self zero_le_one, ⟨o, ho_int⟩, f, hf_ne_id, hf_cont, hf_fix,
    thm1_3 finrank_hyperbolicPlaneModel isPole_hyperbolicPlaneOrigin isBounded_closedBall
      isClosed_closedBall hV_conv (mem_closedBall_self zero_le_one) f hf_cont hf_fix⟩

/-- **Witness D (Negatively curved $2$-dimensional Riemannian manifold $\mathbb{H}^2$, closed
hyperbolic disc $V = \overline{B}(o, 1)$ with boundary pole $o' \in \partial V$,
$o' \notin \mathrm{int}(V)$)**: on `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` of constant
sectional curvature $-1$, the closed hyperbolic disc $V = \overline{B}(o, 1)$ has nonempty interior
and admits a boundary pole $o' \in \partial V$ ($o' \notin \mathrm{int}(V)$) and a non-identity
continuous boundary involution $f : \partial V \to \partial V$ with a fixed point for which
`thm1_3` produces a continuous extension $H : V \to V$ without fixed points in $\mathrm{int}(V)$. -/
theorem thm1_3_hyperbolicPlane_boundary_pole_witness :
    let _ : MetricSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      TauCeti.MetricSpace.ofRiemannianMetric
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
    let V : Set (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      closedBall (TauCeti.upperHalfSpaceOrigin (EuclideanSpace ℝ (Fin 1))) 1
    (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))) (-1) ∧
      Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) = 2 ∧
      Bornology.IsBounded V ∧
      IsClosed V ∧
      IsGeodesicallyConvex V ∧
      (interior V).Nonempty ∧
      ∃ o' : TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1)),
        IsPole 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
          (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) o' ∧
        o' ∈ frontier V ∧
        o' ∉ interior V ∧
        o' ∈ V ∧
        ∃ f : frontier V → frontier V,
          f ≠ id ∧
          Continuous f ∧
          (∃ p : frontier V, f p = p) ∧
          (∃ H : V → V,
            Continuous H ∧
              (∀ x : frontier V, (H ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩).1 = (f x).1) ∧
              ∀ z : V, z.1 ∈ interior V → H z ≠ z) := by
  intro _ V
  have hV_conv : IsGeodesicallyConvex V := isGeodesicallyConvex_closedBall_upperHalfSpaceOrigin 1
  obtain ⟨ho_int, o', ho'_pole, ho'_fr, ho'_not_int, ho'_V, f, hf_ne_id, hf_cont, hf_fix⟩ :=
    hyperbolicPlane_closedDisc_boundary_data
  exact ⟨TauCeti.UpperHalfSpace.hasConstantSectionalCurvature, finrank_hyperbolicPlaneModel,
    isBounded_closedBall, isClosed_closedBall, hV_conv, ⟨_, ho_int⟩, o', ho'_pole, ho'_fr,
    ho'_not_int, ho'_V, f, hf_ne_id, hf_cont, hf_fix,
    thm1_3 finrank_hyperbolicPlaneModel ho'_pole isBounded_closedBall isClosed_closedBall hV_conv
      ho'_V f hf_cont hf_fix⟩

end Witnesses

end Papers.arxiv_1907_02682
end
