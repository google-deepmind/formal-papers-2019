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
public import Papers.arxiv_1907_02682.DiscExtension

import Mathlib.Analysis.Convex.Gauge
import Papers.arxiv_1907_02682.PoleGeometry

/-!
# Fixed-Point-Free Interior Extensions on Star Bodies and Planar Convex Sets

This module formalizes the boundary-to-domain extension theory for star-shaped and convex subsets
of Euclidean spaces from Section 1 and Section 2 of Absos Ali Shaikh and Chandan Kumar Mondal,
*"Extension property of continuous functions in a Riemannain manifold with a pole"*
(`arXiv:1907.02682v3`), under standard Lean axioms:

1. **Star-Body Extensions in General Real Inner Product Spaces**:
   Combining `starBodyAmbientHomeomorph` with `brown_greene_closedBall_interior`, every continuous
   boundary self-map $f : \partial L \to \partial L$ with a fixed point on a star body
   $L \subseteq E$ extends to a continuous self-map $\xi : L \to L$ without interior fixed points
   (`extension_of_isStarBody`), and likewise for any translate star body focused at $o \in E$
   (`extension_of_translate_isStarBody`).
2. **Planar Star-Shaped Domains — Counterexamples and Repaired Statement**:
   - `cor1_1_codomain_frontier_counterexample`: Brouwer no-retraction obstruction to literal
     boundary-codomain extensions $\xi : T \to \partial T$ on $T = \overline{B}(0, 1)$.
   - `cor1_1_starConvex_not_isStarBody_counterexample`: on the compact planar star-shaped set
     `discWithStick` $= \overline{B}(0, 1) \cup [1, 2] \cdot (1, 0)$, the continuous boundary map
     `discWithStickBoundaryMap` fixes $(2, 0)$ yet forces every continuous extension $\xi : T \to T$
     to have an interior fixed point in $B(0, 1)$, proving necessity of `Convex.IsStarBody`.
   - `cor1_1_repaired`: sharp repaired planar extension theorem for star bodies focused at $o$.
3. **Planar Convex Domains — Counterexamples and Repaired Theorems**:
   - `thm1_2_codomain_frontier_counterexample`: obstruction to $\psi : C \to \partial C$.
   - `thm1_2_nonclosed_convex_counterexample`: on the non-closed convex `puncturedDisc`
     $= \overline{B}(0, 1) \setminus \{(-1, 0)\}$, complex squaring `sphereSquare` fixes $(1, 0)$
     yet maps $(0, 1) \in C \cap \partial C$ to $(-1, 0) \notin C$, showing `IsClosed C` is needed.
   - `thm1_2_repaired_compact` and `thm1_2_repaired`: sharp repaired extension theorems for compact
     planar convex sets and for all closed planar convex sets $C \subseteq \mathbb{R}^2$ (both
     bounded and unbounded), witnessed on `planarUnitSquare` and `planarUpperHalfPlane`.

## Main declarations

- `isCompact_of_translate_isStarBody`, `isClosed_of_translate_isStarBody`,
  `extension_of_isStarBody`, `extension_of_translate_isStarBody`.
- `cor1_1_codomain_frontier_counterexample`, `discWithStick`, `isCompact_discWithStick`,
  `starConvex_discWithStick`, `zero_mem_interior_discWithStick`, `interior_discWithStick`,
  `frontier_discWithStick`, `discWithStickBoundaryMap`, `continuous_discWithStickBoundaryMap`,
  `cor1_1_starConvex_not_isStarBody_counterexample`, `cor1_1_repaired`.
- `thm1_2_codomain_frontier_counterexample`, `puncturedDisc`, `convex_puncturedDisc`,
  `frontier_puncturedDisc`, `sphereSquare`, `continuous_sphereSquare`,
  `thm1_2_nonclosed_convex_counterexample`, `thm1_2_repaired_compact`, `thm1_2_repaired`.
- `planarUnitSquare`, `cor1_1_repaired_planarUnitSquare_nonvacuous`,
  `thm1_2_repaired_bounded_nonvacuous`, `planarUpperHalfPlane`,
  `thm1_2_repaired_unbounded_nonvacuous`.

## Source correspondence

- `fixedpoint.tex`, lines 55–57 (, Theorem 1.2) and
  lines 83–95: `thm1_2_codomain_frontier_counterexample`, `thm1_2_nonclosed_convex_counterexample`,
  `thm1_2_repaired_compact`, `thm1_2_repaired`.
- `fixedpoint.tex`, lines 58–60 (, Corollary 1.2.1)
  and lines 97–99: `cor1_1_codomain_frontier_counterexample`,
  `cor1_1_starConvex_not_isStarBody_counterexample`, `cor1_1_repaired`,
  `extension_of_isStarBody`, `extension_of_translate_isStarBody`.

## Formalization Notes

- In `arXiv:1907.02682v3` (`fixedpoint.tex`, lines 55–60), Theorem 1.2 and Corollary 1.1 state
  codomains $\partial C$ and $\partial T$ instead of $C$ and $T$ without interior fixed points
  (`thm1_2_codomain_frontier_counterexample`, `cor1_1_codomain_frontier_counterexample`).
- Theorem 1.2 omits `IsClosed C` (`thm1_2_nonclosed_convex_counterexample`), whereas `IsClosed C`
  suffices for all bounded and unbounded planar convex sets (`thm1_2_repaired`).
- Corollary 1.1 omits radial continuity (`Convex.IsStarBody`); star-convexity with compactness and
  $0 \in \mathrm{int}(T)$ is insufficient (`cor1_1_starConvex_not_isStarBody_counterexample`).
-/

public section

namespace Papers.arxiv_1907_02682

open Filter Function Metric Set Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Fixed-Point-Free Interior Extensions on Star Bodies -/

section StarBodyExtension

private theorem extension_of_ambient_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : e '' A = B)
    (hextA : ∀ (f₀ : frontier A → frontier A), Continuous f₀ → (∃ p₀ : frontier A, f₀ p₀ = p₀) →
      ∃ G : A → A, Continuous G ∧
        (∀ x : frontier A, (G ⟨x.1, hA.frontier_subset x.2⟩).1 = (f₀ x).1) ∧
        ∀ z : A, z.1 ∈ interior A → G z ≠ z)
    (f : frontier B → frontier B) (hf : Continuous f) (hfix : ∃ p : frontier B, f p = p) :
    ∃ ξ : B → B, Continuous ξ ∧
      (∀ y : frontier B, (ξ ⟨y.1, hB.frontier_subset y.2⟩).1 = (f y).1) ∧
      ∀ z : B, z.1 ∈ interior B → ξ z ≠ z := by
  have hfr : e '' frontier A = frontier B := by rw [e.image_frontier, hAB]
  have hint : e '' interior A = interior B := by rw [e.image_interior, hAB]
  have hmem_A : ∀ {y : Y}, y ∈ B → e.symm y ∈ A := by
    rw [← hAB]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hmem_fr : ∀ {y : Y}, y ∈ frontier B → e.symm y ∈ frontier A := by
    rw [← hfr]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have hmem_int : ∀ {y : Y}, y ∈ interior B → e.symm y ∈ interior A := by
    rw [← hint]; rintro _ ⟨x, hx, rfl⟩; simpa using hx
  let toFrontB : frontier A → frontier B := fun x ↦ ⟨e x.1, hfr ▸ mem_image_of_mem e x.2⟩
  let toFrontA : frontier B → frontier A := fun y ↦ ⟨e.symm y.1, hmem_fr y.2⟩
  have htoFrontB : Continuous toFrontB := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have htoFrontA : Continuous toFrontA :=
    (e.continuous_symm.comp continuous_subtype_val).subtype_mk _
  let f₀ : frontier A → frontier A := fun x ↦ toFrontA (f (toFrontB x))
  rcases hfix with ⟨p, hfp⟩
  have hp₀ : f₀ (toFrontA p) = toFrontA p := by
    have hBA : toFrontB (toFrontA p) = p := Subtype.ext (e.apply_symm_apply p.1)
    dsimp [f₀]; rw [hBA, hfp]
  obtain ⟨G, hG_cont, hG_bdry, hG_int⟩ :=
    hextA f₀ (htoFrontA.comp (hf.comp htoFrontB)) ⟨toFrontA p, hp₀⟩
  let toA : B → A := fun y ↦ ⟨e.symm y.1, hmem_A y.2⟩
  let toB : A → B := fun x ↦ ⟨e x.1, hAB ▸ mem_image_of_mem e x.2⟩
  have htoA : Continuous toA := (e.continuous_symm.comp continuous_subtype_val).subtype_mk _
  have htoB : Continuous toB := (e.continuous.comp continuous_subtype_val).subtype_mk _
  let ξ : B → B := fun y ↦ toB (G (toA y))
  refine ⟨ξ, htoB.comp (hG_cont.comp htoA), fun y ↦ ?_, fun z hz hfix_z ↦ ?_⟩
  · have hx_eq : toA ⟨y.1, hB.frontier_subset y.2⟩ =
        ⟨(toFrontA y).1, hA.frontier_subset (toFrontA y).2⟩ := Subtype.ext rfl
    have hBA : toFrontB (toFrontA y) = y := Subtype.ext (e.apply_symm_apply y.1)
    change e (G (toA ⟨y.1, hB.frontier_subset y.2⟩)).1 = (f y).1
    rw [hx_eq, hG_bdry (toFrontA y)]
    change e (e.symm (f (toFrontB (toFrontA y))).1) = (f y).1; rw [hBA, e.apply_symm_apply]
  · refine hG_int (toA z) (hmem_int hz) (Subtype.ext ?_)
    calc (G (toA z)).1 = e.symm (e (G (toA z)).1) := (e.symm_apply_apply _).symm
      _ = e.symm z.1 := congrArg e.symm (congrArg Subtype.val hfix_z)

private def addRightHomeomorph {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (o : E) : E ≃ₜ E where
  toFun x := x + o
  invFun y := y - o
  left_inv x := add_sub_cancel_right x o
  right_inv y := sub_add_cancel y o
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

private lemma addRightHomeomorph_image_sub {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (T : Set E) (o : E) :
    addRightHomeomorph o '' ((· - o) '' T) = T := by
  ext x; simp only [mem_image, addRightHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by rwa [← h, sub_add_cancel],
    fun hx ↦ ⟨x - o, ⟨x, hx, rfl⟩, sub_add_cancel x o⟩⟩

/-- If the translate `(· - o) '' T` of $T \subseteq E$ is a star body, then $T$ is compact. -/
theorem isCompact_of_translate_isStarBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {o : E} (hT : Convex.IsStarBody ((· - o) '' T)) : IsCompact T := by
  rw [← addRightHomeomorph_image_sub T o]
  exact hT.isCompact.image (addRightHomeomorph o).continuous

/-- If the translate `(· - o) '' T` of $T \subseteq E$ is a star body, then $T$ is closed. -/
theorem isClosed_of_translate_isStarBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} {o : E} (hT : Convex.IsStarBody ((· - o) '' T)) : IsClosed T :=
  (isCompact_of_translate_isStarBody hT).isClosed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Fixed-point-free interior extension theorem on star bodies in an arbitrary real inner product
space: for any star body $L \subseteq E$ and any continuous boundary self-map
$f : \partial L \to \partial L$ admitting at least one fixed point, there exists a continuous
self-map $\xi : L \to L$ extending $f$ on $\partial L$ without fixed points in
$\mathrm{int}(L)$. -/
theorem extension_of_isStarBody {L : Set E} (hL : Convex.IsStarBody L)
    (f : frontier L → frontier L) (hf : Continuous f) (hfix : ∃ p : frontier L, f p = p) :
    ∃ ξ : L → L, Continuous ξ ∧
      (∀ x : frontier L, (ξ ⟨x.1, hL.isCompact.isClosed.frontier_subset x.2⟩).1 = (f x).1) ∧
      ∀ z : L, z.1 ∈ interior L → ξ z ≠ z := by
  refine extension_of_ambient_homeomorph (starBodyAmbientHomeomorph hL)
    isClosed_closedBall hL.isCompact.isClosed (starBodyAmbientHomeomorph_image_closedBall hL)
    (fun f₀ hf₀ hfix₀ ↦ ?_) f hf hfix
  have hfr : frontier (closedBall (0 : E) 1) = sphere (0 : E) 1 :=
    frontier_closedBall (0 : E) one_ne_zero
  let toFr : sphere (0 : E) 1 → frontier (closedBall (0 : E) 1) := fun x ↦ ⟨x.1, hfr.symm ▸ x.2⟩
  let toSph : frontier (closedBall (0 : E) 1) → sphere (0 : E) 1 := fun x ↦ ⟨x.1, hfr ▸ x.2⟩
  have htoFr : Continuous toFr := continuous_subtype_val.subtype_mk _
  have htoSph : Continuous toSph := continuous_subtype_val.subtype_mk _
  let fSph : sphere (0 : E) 1 → sphere (0 : E) 1 := fun x ↦ toSph (f₀ (toFr x))
  rcases hfix₀ with ⟨p₀, hfp₀⟩
  have hp_eq : toFr (toSph p₀) = p₀ := Subtype.ext rfl
  have hpSph : fSph (toSph p₀) = toSph p₀ :=
    Subtype.ext (by change (f₀ (toFr (toSph p₀))).1 = p₀.1; rw [hp_eq, hfp₀])
  obtain ⟨G, hG_cont, hG_sph, hG_int⟩ :=
    brown_greene_closedBall_interior fSph (htoSph.comp (hf₀.comp htoFr)) ⟨toSph p₀, hpSph⟩
  exact ⟨G, hG_cont, fun x ↦ hG_sph (toSph x), hG_int⟩

/-- Fixed-point-free interior extension theorem for translated star bodies focused at an arbitrary
point $o \in E$: if $(T - o)$ is a star body in a real inner product space $E$, then every
continuous self-map $f : \partial T \to \partial T$ with a fixed point extends to a continuous
self-map $\xi : T \to T$ without fixed points in $\mathrm{int}(T)$. -/
theorem extension_of_translate_isStarBody {T : Set E} {o : E}
    (hT : Convex.IsStarBody ((· - o) '' T))
    (f : frontier T → frontier T) (hf : Continuous f) (hfix : ∃ p : frontier T, f p = p) :
    ∃ ξ : T → T, Continuous ξ ∧
      (∀ x : frontier T,
        (ξ ⟨x.1, (isClosed_of_translate_isStarBody hT).frontier_subset x.2⟩).1 = (f x).1) ∧
      ∀ z : T, z.1 ∈ interior T → ξ z ≠ z :=
  extension_of_ambient_homeomorph (addRightHomeomorph o) hT.isCompact.isClosed
    (isClosed_of_translate_isStarBody hT) (addRightHomeomorph_image_sub T o)
    (fun f₀ hf₀ hfix₀ ↦ extension_of_isStarBody hT f₀ hf₀ hfix₀) f hf hfix

end StarBodyExtension

/-! ### 2. Star-Shaped Planar Domains: Counterexamples and Repaired Theorem -/

section PlanarStarShaped

@[simp]
private lemma planarUnitVec_ofLp_zero : planarUnitVec.ofLp 0 = 1 := by
  rw [planarUnitVec_def]; rfl

@[simp]
private lemma planarUnitVec_ofLp_one : planarUnitVec.ofLp 1 = 0 := by
  rw [planarUnitVec_def]; rfl

private lemma planar_norm_sq (x : E₂) : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma norm_eq_one_of_coord_sq {v : E₂} (h : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1) : ‖v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp (by rw [← planar_norm_sq, h, one_pow])

private lemma coord_sq_eq_one_of_mem_sphere {v : E₂} (hv : v ∈ sphere (0 : E₂) 1) :
    v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
  rw [planar_norm_sq, mem_sphere_zero_iff_norm.mp hv, one_pow]

/-- Planar counterexample to extending boundary maps of a star-shaped domain into its boundary:
the closed unit disc $T = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ is star-shaped at $0$, and
$\mathrm{id}_{\partial T} : \partial T \to \partial T$ is continuous and fixes $(1, 0)$, yet there
exists no continuous map $\xi : T \to \partial T$ extending $\mathrm{id}_{\partial T}$. -/
theorem cor1_1_codomain_frontier_counterexample :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2))
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Continuous
        (id : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
          frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (∃ p : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), id p = p) ∧
      ¬ ∃ ξ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        Continuous ξ ∧
          ∀ x : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
            ξ ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩ = id x := by
  have hfr : frontier (closedBall (0 : E₂) 1) = sphere (0 : E₂) 1 :=
    frontier_closedBall (0 : E₂) one_ne_zero
  refine ⟨(convex_closedBall _ _).starConvex (mem_closedBall_self zero_le_one),
    continuous_id, ⟨⟨planarUnitVec, hfr.symm ▸ planarUnitVec_mem_sphere⟩, rfl⟩, ?_⟩
  rintro ⟨ξ, hξ_cont, hξ_id⟩
  refine not_exists_continuous_retraction_closedBall_sphere
    ⟨fun z ↦ ⟨(ξ z).1, hfr ▸ (ξ z).2⟩, (continuous_subtype_val.comp hξ_cont).subtype_mk _,
      fun x ↦ Subtype.ext ?_⟩
  have hsub : (⟨x.1, sphere_subset_closedBall x.2⟩ : closedBall (0 : E₂) 1) =
      ⟨x.1, isClosed_closedBall.frontier_subset (hfr.symm ▸ x.2)⟩ := Subtype.ext rfl
  change (ξ ⟨x.1, sphere_subset_closedBall x.2⟩).1 = x.1
  rw [hsub]
  exact congrArg Subtype.val (hξ_id ⟨x.1, hfr.symm ▸ x.2⟩)

/-- The planar closed unit disc with a radial stick attached along $[1, 2] \cdot (1, 0)$:
$\overline{B}(0, 1) \cup \{t (1, 0) \mid t \in [1, 2]\} \subseteq \mathbb{R}^2$. -/
noncomputable def discWithStick : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
    (fun t : ℝ ↦ t • planarUnitVec) '' Icc (1 : ℝ) 2

/-- Definitional unfolding of `discWithStick`. -/
lemma discWithStick_def :
    discWithStick =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        (fun t : ℝ ↦ t • planarUnitVec) '' Icc (1 : ℝ) 2 := by
  rfl

/-- `discWithStick` is compact in $\mathbb{R}^2$. -/
theorem isCompact_discWithStick : IsCompact discWithStick :=
  (isCompact_closedBall (0 : E₂) 1).union
    (isCompact_Icc.image (continuous_id.smul continuous_const))

/-- `discWithStick` is closed in $\mathbb{R}^2$. -/
theorem isClosed_discWithStick : IsClosed discWithStick :=
  isCompact_discWithStick.isClosed

/-- `discWithStick` is star-shaped at the origin $0 \in \mathbb{R}^2$. -/
theorem starConvex_discWithStick :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) discWithStick := by
  rw [starConvex_zero_iff]
  intro x hx a ha0 ha1
  rcases hx with hx_ball | ⟨t, ht, rfl⟩
  · refine Or.inl (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg ha0]
    exact (mul_le_of_le_one_left (norm_nonneg x) ha1).trans (mem_closedBall_zero_iff.mp hx_ball)
  · rw [smul_smul]
    by_cases hat : a * t ≤ 1
    · refine Or.inl ?_
      have hat_nn : 0 ≤ a * t := mul_nonneg ha0 (zero_le_one.trans ht.1)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hat_nn, norm_planarUnitVec,
        mul_one]; exact hat
    · exact Or.inr ⟨a * t, ⟨le_of_not_ge hat, by nlinarith [ht.1, ht.2]⟩, rfl⟩

/-- The topological interior of `discWithStick` is the open unit disc $B(0, 1)$. -/
theorem interior_discWithStick :
    interior discWithStick = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [mem_ball_zero_iff]; by_contra hx_ge
    have hx_norm : 1 ≤ ‖x‖ := le_of_not_gt hx_ge
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
    have he₁_norm : ‖e₁‖ = 1 := norm_eq_one_of_coord_sq (by simp [e₁])
    let s : ℝ := if 0 ≤ x.ofLp 1 then δ / 2 else -(δ / 2)
    have hs_abs : |s| = δ / 2 := by dsimp [s]; split_ifs <;> simp [abs_of_pos (half_pos hδ)]
    let y : E₂ := x + s • e₁
    have hy_mem : y ∈ discWithStick := hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs_abs,
        he₁_norm, mul_one]; exact half_lt_self hδ)
    have hy_coord1_ne : y.ofLp 1 ≠ 0 := by
      have hy1 : y.ofLp 1 = x.ofLp 1 + s := by simp [y, e₁]
      rw [hy1]; dsimp [s]; split_ifs <;> linarith
    have hy_norm_gt : 1 < ‖y‖ ^ 2 := by
      have hx_sq : 1 ≤ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [planar_norm_sq]; nlinarith
      have hxs_nn : 0 ≤ x.ofLp 1 * s := by
        dsimp [s]; split_ifs with h1
        · exact mul_nonneg h1 (half_pos hδ).le
        · nlinarith [lt_of_not_ge h1]
      have hysq : ‖y‖ ^ 2 = x.ofLp 0 ^ 2 + (x.ofLp 1 + s) ^ 2 := by
        rw [← planar_norm_sq]; simp [y, e₁]
      have hs_sq : s ^ 2 = (δ / 2) ^ 2 := by rw [← sq_abs, hs_abs]
      nlinarith [sq_pos_of_pos (half_pos hδ)]
    rcases hy_mem with hy_ball | ⟨t, -, hyt⟩
    · nlinarith [norm_nonneg y, mem_closedBall_zero_iff.mp hy_ball]
    · exact hy_coord1_ne (by rw [← hyt]; simp)
  · rw [← interior_closedBall (0 : E₂) one_ne_zero]; exact interior_mono subset_union_left

/-- The origin $0$ lies in the interior of `discWithStick`. -/
theorem zero_mem_interior_discWithStick :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior discWithStick := by
  rw [interior_discWithStick]; exact mem_ball_self zero_lt_one

/-- The topological frontier of `discWithStick` is the union of the unit circle $S^1$ and the
radial stick $[1, 2] \cdot (1, 0)$. -/
theorem frontier_discWithStick :
    frontier discWithStick =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
        (fun t : ℝ ↦ t • planarUnitVec) '' Icc (1 : ℝ) 2 := by
  rw [frontier, isClosed_discWithStick.closure_eq, interior_discWithStick]
  ext x
  simp only [discWithStick_def, Set.mem_sdiff, mem_union, mem_closedBall_zero_iff,
    mem_ball_zero_iff, mem_sphere_zero_iff_norm, not_lt]
  refine ⟨?_, ?_⟩
  · rintro ⟨hx | hx_stick, hx_ge⟩
    · exact Or.inl (le_antisymm hx hx_ge)
    · exact Or.inr hx_stick
  · rintro (hx_sph | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl hx_sph.le, hx_sph.symm.le⟩
    · refine ⟨Or.inr ⟨t, ht, rfl⟩, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht.1), norm_planarUnitVec, mul_one]
      exact ht.1

private noncomputable def stickBoundaryCoord0 (t : ℝ) : ℝ :=
  if t ≤ 1 then -t else if t ≤ 3 / 2 then Real.cos (Real.pi * (3 - 2 * t)) else 2 * t - 2

private noncomputable def stickBoundaryCoord1 (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 3 / 2 then Real.sin (Real.pi * (3 - 2 * t)) else 0

private lemma continuous_stickBoundaryCoord0 : Continuous stickBoundaryCoord0 := by
  unfold stickBoundaryCoord0
  refine Continuous.if_le continuous_id.neg ?_ continuous_id continuous_const (fun t ht ↦ ?_)
  · refine Continuous.if_le (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id))))
      ((continuous_const.mul continuous_id).sub continuous_const)
      continuous_id continuous_const (fun s hs ↦ by rw [hs]; norm_num)
  · rw [ht]; norm_num [Real.cos_pi]

private lemma continuous_stickBoundaryCoord1 : Continuous stickBoundaryCoord1 := by
  unfold stickBoundaryCoord1
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (fun t ht ↦ ?_)
  · refine Continuous.if_le (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id))))
      continuous_const continuous_id continuous_const (fun s hs ↦ by rw [hs]; norm_num)
  · rw [ht]; norm_num [Real.sin_pi]

private noncomputable def stickBoundaryAmbient (z : E₂) : E₂ :=
  WithLp.toLp 2 ![stickBoundaryCoord0 (z.ofLp 0), stickBoundaryCoord1 (z.ofLp 0) - z.ofLp 1]

private lemma continuous_stickBoundaryAmbient : Continuous stickBoundaryAmbient := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have h0 : Continuous (fun z : E₂ ↦ z.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous (fun z : E₂ ↦ z.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  fin_cases i
  · exact continuous_stickBoundaryCoord0.comp h0
  · exact (continuous_stickBoundaryCoord1.comp h0).sub h1

private lemma stickBoundaryAmbient_of_coord0_le_one {z : E₂} (hz : z.ofLp 0 ≤ 1) :
    stickBoundaryAmbient z = -z := by
  ext i; fin_cases i <;> simp [stickBoundaryAmbient, stickBoundaryCoord0, stickBoundaryCoord1, hz]

private lemma coord0_le_one_of_mem_sphere {z : E₂} (hz : z ∈ sphere (0 : E₂) 1) : z.ofLp 0 ≤ 1 := by
  have hsq := coord_sq_eq_one_of_mem_sphere hz; nlinarith [sq_nonneg (z.ofLp 1)]

private lemma stickBoundaryAmbient_mem_frontier {z : E₂} (hz : z ∈ frontier discWithStick) :
    stickBoundaryAmbient z ∈ frontier discWithStick := by
  rw [frontier_discWithStick] at hz ⊢
  rcases hz with hz_sph | ⟨t, ht, rfl⟩
  · rw [stickBoundaryAmbient_of_coord0_le_one (coord0_le_one_of_mem_sphere hz_sph)]
    exact Or.inl
      (mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, mem_sphere_zero_iff_norm.mp hz_sph]))
  · dsimp only
    have hz0 : (t • planarUnitVec).ofLp 0 = t := by simp
    have hz1 : (t • planarUnitVec).ofLp 1 = 0 := by simp
    by_cases ht1 : t ≤ 1
    · have ht_eq : t = 1 := le_antisymm ht1 ht.1; subst ht_eq
      rw [one_smul, stickBoundaryAmbient_of_coord0_le_one (by simp)]
      exact Or.inl (mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, norm_planarUnitVec]))
    · by_cases ht32 : t ≤ 3 / 2
      · refine Or.inl (mem_sphere_zero_iff_norm.mpr ?_)
        have hval : stickBoundaryAmbient (t • planarUnitVec) =
            WithLp.toLp 2 ![Real.cos (Real.pi * (3 - 2 * t)),
              Real.sin (Real.pi * (3 - 2 * t))] := by
          ext i; fin_cases i <;>
            simp [stickBoundaryAmbient, stickBoundaryCoord0, stickBoundaryCoord1, hz0, hz1,
              ht1, ht32]
        rw [hval]; exact norm_eq_one_of_coord_sq (by simp [Real.cos_sq_add_sin_sq])
      · refine Or.inr ⟨2 * t - 2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        ext i; fin_cases i <;>
          simp [stickBoundaryAmbient, stickBoundaryCoord0, stickBoundaryCoord1, hz0, hz1,
            ht1, ht32]

/-- Boundary self-map on `frontier discWithStick` sending $S^1$ to $-S^1$ antipodally, winding the
inner half $[1, 3/2] \cdot (1, 0)$ of the stick halfway around $S^1$ from $(-1, 0)$ to $(1, 0)$,
and stretching $[3/2, 2] \cdot (1, 0)$ linearly onto $[1, 2] \cdot (1, 0)$ while fixing $(2, 0)$. -/
noncomputable def discWithStickBoundaryMap (x : frontier discWithStick) :
    frontier discWithStick :=
  ⟨stickBoundaryAmbient x.1, stickBoundaryAmbient_mem_frontier x.2⟩

/-- On $S^1$, `discWithStickBoundaryMap` acts as the antipodal map $x \mapsto -x$. -/
lemma coe_discWithStickBoundaryMap_of_mem_sphere (x : frontier discWithStick)
    (hx : x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (discWithStickBoundaryMap x).1 = -x.1 :=
  stickBoundaryAmbient_of_coord0_le_one (coord0_le_one_of_mem_sphere hx)

/-- On the inner half $t \in [1, 3/2]$ of the stick, `discWithStickBoundaryMap` evaluates to
$(\cos(\pi(3 - 2t)), \sin(\pi(3 - 2t)))$. -/
lemma coe_discWithStickBoundaryMap_stick_left {t : ℝ} (ht1 : 1 ≤ t) (ht32 : t ≤ 3 / 2)
    (hx : t • planarUnitVec ∈ frontier discWithStick) :
    (discWithStickBoundaryMap ⟨t • planarUnitVec, hx⟩).1 =
      WithLp.toLp 2 ![Real.cos (Real.pi * (3 - 2 * t)),
        Real.sin (Real.pi * (3 - 2 * t))] := by
  have hz0 : (t • planarUnitVec).ofLp 0 = t := by simp
  have hz1 : (t • planarUnitVec).ofLp 1 = 0 := by simp
  rcases ht1.eq_or_lt with rfl | ht_gt
  · ext i; fin_cases i <;>
      simp [discWithStickBoundaryMap, stickBoundaryAmbient, stickBoundaryCoord0,
        stickBoundaryCoord1] <;> norm_num
  · have hnot1 : ¬ t ≤ 1 := not_le.mpr ht_gt
    ext i; fin_cases i <;>
      simp [discWithStickBoundaryMap, stickBoundaryAmbient, stickBoundaryCoord0,
        stickBoundaryCoord1, hz0, hz1, hnot1, ht32]

/-- On the outer half $t \in [3/2, 2]$ of the stick, `discWithStickBoundaryMap` evaluates to
$(2t - 2) \cdot (1, 0)$. -/
lemma coe_discWithStickBoundaryMap_stick_right {t : ℝ} (ht32 : 3 / 2 ≤ t)
    (hx : t • planarUnitVec ∈ frontier discWithStick) :
    (discWithStickBoundaryMap ⟨t • planarUnitVec, hx⟩).1 =
      (2 * t - 2) • planarUnitVec := by
  have hz0 : (t • planarUnitVec).ofLp 0 = t := by simp
  have hz1 : (t • planarUnitVec).ofLp 1 = 0 := by simp
  have hnot1 : ¬ t ≤ 1 := by linarith
  rcases ht32.eq_or_lt with rfl | ht_gt
  · ext i; fin_cases i <;>
      simp [discWithStickBoundaryMap, stickBoundaryAmbient, stickBoundaryCoord0,
        stickBoundaryCoord1, hz0, hz1, hnot1] <;> norm_num
  · have hnot32 : ¬ t ≤ 3 / 2 := not_le.mpr ht_gt
    ext i; fin_cases i <;>
      simp [discWithStickBoundaryMap, stickBoundaryAmbient, stickBoundaryCoord0,
        stickBoundaryCoord1, hz0, hz1, hnot1, hnot32]

/-- Continuity of `discWithStickBoundaryMap` on `frontier discWithStick`. -/
theorem continuous_discWithStickBoundaryMap : Continuous discWithStickBoundaryMap :=
  (continuous_stickBoundaryAmbient.comp continuous_subtype_val).subtype_mk _

/-- The stick endpoint $(2, 0)$ viewed as a point of `frontier discWithStick`. -/
noncomputable def discWithStickTipPt : frontier discWithStick :=
  ⟨(2 : ℝ) • planarUnitVec, by
    rw [frontier_discWithStick]; exact Or.inr ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩⟩

/-- Definitional unfolding of `discWithStickTipPt`. -/
lemma coe_discWithStickTipPt :
    (discWithStickTipPt : EuclideanSpace ℝ (Fin 2)) = (2 : ℝ) • planarUnitVec := by rfl

/-- `discWithStickBoundaryMap` fixes the stick tip $(2, 0) \in \partial(\mathrm{discWithStick})$. -/
@[simp, grind =]
theorem discWithStickBoundaryMap_tipPt :
    discWithStickBoundaryMap discWithStickTipPt = discWithStickTipPt := by
  apply Subtype.ext; unfold discWithStickTipPt
  rw [coe_discWithStickBoundaryMap_stick_right (t := 2) (by norm_num)]; norm_num

private noncomputable def planarRadialClamp (y : E₂) : closedBall (0 : E₂) 1 :=
  ⟨(max (1 : ℝ) ‖y‖)⁻¹ • y, by
    have hpos : (0 : ℝ) < max 1 ‖y‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos, mul_one]; exact le_max_right 1 ‖y‖⟩

private lemma continuous_planarRadialClamp : Continuous planarRadialClamp :=
  Continuous.subtype_mk
    ((Continuous.inv₀ (continuous_const.max continuous_norm)
      fun y ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖)).ne').smul continuous_id) _

/-- Counterexample showing that compactness, star-convexity at $0$, and $0 \in \mathrm{int}(T)$
do not suffice for fixed-point-free interior extensions without radial continuity
(`Convex.IsStarBody`): `discWithStick` is compact, star-shaped at $0$, and contains $0$ in its
interior, and `discWithStickBoundaryMap` is continuous with a fixed point, yet **every** continuous
self-map $\xi : T \to T$ agreeing with `discWithStickBoundaryMap` on $\partial T$ admits a fixed
point in $\mathrm{int}(T)$ (and consequently `discWithStick` is not a star body). -/
theorem cor1_1_starConvex_not_isStarBody_counterexample :
    IsCompact discWithStick ∧ StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 2)) discWithStick ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior discWithStick ∧
      ¬ Convex.IsStarBody discWithStick ∧ Continuous discWithStickBoundaryMap ∧
      (∃ p : frontier discWithStick, discWithStickBoundaryMap p = p) ∧
      ∀ ξ : discWithStick → discWithStick, Continuous ξ →
        (∀ x : frontier discWithStick,
          (ξ ⟨x.1, isClosed_discWithStick.frontier_subset x.2⟩).1 =
            (discWithStickBoundaryMap x).1) →
        ∃ z : discWithStick, z.1 ∈ interior discWithStick ∧ ξ z = z := by
  have hforced : ∀ ξ : discWithStick → discWithStick, Continuous ξ →
      (∀ x : frontier discWithStick,
        (ξ ⟨x.1, isClosed_discWithStick.frontier_subset x.2⟩).1 =
          (discWithStickBoundaryMap x).1) →
      ∃ z : discWithStick, z.1 ∈ interior discWithStick ∧ ξ z = z := by
    intro ξ hξ hξ_bdry
    let incl : closedBall (0 : E₂) 1 → discWithStick := fun z ↦ ⟨z.1, Or.inl z.2⟩
    have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk _
    let G : closedBall (0 : E₂) 1 → closedBall (0 : E₂) 1 :=
      fun z ↦ planarRadialClamp (ξ (incl z)).1
    obtain ⟨z₀, hz₀⟩ := exists_isFixedPt_closedBall G
      (continuous_planarRadialClamp.comp (continuous_subtype_val.comp (hξ.comp hincl_cont)))
    set w : E₂ := (ξ (incl z₀)).1
    have hclamp_eq : (max (1 : ℝ) ‖w‖)⁻¹ • w = z₀.1 := congrArg Subtype.val hz₀
    by_cases hw_ge : 1 ≤ ‖w‖
    · have hmax : max (1 : ℝ) ‖w‖ = ‖w‖ := max_eq_right hw_ge
      have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hw_ge
      have hz₀_norm : ‖z₀.1‖ = 1 := by
        rw [← hclamp_eq, hmax, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
          inv_mul_cancel₀ hw_pos.ne']
      have hz₀_sph : z₀.1 ∈ sphere (0 : E₂) 1 := mem_sphere_zero_iff_norm.mpr hz₀_norm
      have hz₀_fr : z₀.1 ∈ frontier discWithStick :=
        frontier_discWithStick.symm.subset (Or.inl hz₀_sph)
      have hw_eq : w = -z₀.1 := by
        have hbd := hξ_bdry ⟨z₀.1, hz₀_fr⟩
        rw [coe_discWithStickBoundaryMap_of_mem_sphere ⟨z₀.1, hz₀_fr⟩ hz₀_sph] at hbd
        have hincl : (⟨z₀.1, isClosed_discWithStick.frontier_subset hz₀_fr⟩ : discWithStick) =
            incl z₀ := Subtype.ext rfl
        exact (congrArg (fun u ↦ (ξ u).1) hincl).symm.trans hbd
      have hw_norm1 : ‖w‖ = 1 := by rw [hw_eq, norm_neg, hz₀_norm]
      have hz₀_neg : -z₀.1 = z₀.1 := by
        calc -z₀.1 = w := hw_eq.symm
          _ = (max (1 : ℝ) ‖w‖)⁻¹ • w := by rw [hmax, hw_norm1, inv_one, one_smul]
          _ = z₀.1 := hclamp_eq
      have htwo : (2 : ℝ) • z₀.1 = 0 := by
        rw [two_smul]; calc z₀.1 + z₀.1 = -z₀.1 + z₀.1 := by rw [hz₀_neg]
          _ = 0 := neg_add_cancel z₀.1
      have hz₀_zero : z₀.1 = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
      rw [hz₀_zero, norm_zero] at hz₀_norm; exact False.elim (zero_ne_one hz₀_norm)
    · have hw_lt : ‖w‖ < 1 := lt_of_not_ge hw_ge
      have hw_eq : w = z₀.1 := by simpa [max_eq_left hw_lt.le] using hclamp_eq
      have hz₀_int : (incl z₀).1 ∈ interior discWithStick := by
        rw [interior_discWithStick, mem_ball_zero_iff]; simpa [incl, ← hw_eq] using hw_lt
      exact ⟨incl z₀, hz₀_int, Subtype.ext hw_eq⟩
  have hnot_star : ¬ Convex.IsStarBody discWithStick := fun hstar ↦ by
    obtain ⟨ξ, hξ_cont, hξ_bdry, hξ_nofix⟩ :=
      extension_of_isStarBody hstar discWithStickBoundaryMap continuous_discWithStickBoundaryMap
        ⟨discWithStickTipPt, discWithStickBoundaryMap_tipPt⟩
    obtain ⟨z, hz_int, hz_fix⟩ := hforced ξ hξ_cont hξ_bdry; exact hξ_nofix z hz_int hz_fix
  exact ⟨isCompact_discWithStick, starConvex_discWithStick, zero_mem_interior_discWithStick,
    hnot_star, continuous_discWithStickBoundaryMap,
    ⟨discWithStickTipPt, discWithStickBoundaryMap_tipPt⟩, hforced⟩

/-- Repaired planar star-body extension theorem: if $T \subseteq \mathbb{R}^2$ is a planar star
body focused at $o \in \mathbb{R}^2$ (so that $T - o$ satisfies `Convex.IsStarBody`), then every
continuous self-map $f : \partial T \to \partial T$ admitting at least one fixed point extends to a
continuous self-map $\xi : T \to T$ without fixed points in $\mathrm{int}(T)$. -/
theorem cor1_1_repaired {T : Set (EuclideanSpace ℝ (Fin 2))}
    {o : EuclideanSpace ℝ (Fin 2)} (hT : Convex.IsStarBody ((· - o) '' T))
    (f : frontier T → frontier T) (hf : Continuous f) (hfix : ∃ p : frontier T, f p = p) :
    ∃ ξ : T → T, Continuous ξ ∧
      (∀ x : frontier T,
        (ξ ⟨x.1, (isClosed_of_translate_isStarBody hT).frontier_subset x.2⟩).1 = (f x).1) ∧
      ∀ z : T, z.1 ∈ interior T → ξ z ≠ z :=
  extension_of_translate_isStarBody hT f hf hfix

end PlanarStarShaped

/-! ### 3. Planar Convex Domains: Counterexamples -/

section PlanarConvexCounterexamples

/-- Planar convex counterexample to extending boundary self-maps into the boundary: the closed unit
disc $C = \overline{B}(0, 1) \subseteq \mathbb{R}^2$ is convex, closed, and compact, and
$\mathrm{id}_{\partial C} : \partial C \to \partial C$ is continuous with a fixed point, yet admits
no continuous extension $\psi : C \to \partial C$. -/
theorem thm1_2_codomain_frontier_counterexample :
    Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Continuous
        (id : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
          frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (∃ p : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1), id p = p) ∧
      ¬ ∃ ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        Continuous ψ ∧
          ∀ x : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
            ψ ⟨x.1, isClosed_closedBall.frontier_subset x.2⟩ = id x :=
  ⟨convex_closedBall _ _, isClosed_closedBall, isCompact_closedBall _ _,
    cor1_1_codomain_frontier_counterexample.2.1,
    cor1_1_codomain_frontier_counterexample.2.2.1,
    cor1_1_codomain_frontier_counterexample.2.2.2⟩

/-- The closed unit disc punctured at the extreme boundary point $(-1, 0)$:
$\overline{B}(0, 1) \setminus \{(-1, 0)\} \subseteq \mathbb{R}^2$. -/
noncomputable def puncturedDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {-planarUnitVec}

/-- Definitional unfolding of `puncturedDisc`. -/
lemma puncturedDisc_def :
    puncturedDisc = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {-planarUnitVec} := by rfl

/-- `puncturedDisc` is convex in $\mathbb{R}^2$, since $(-1, 0)$ is an extreme point of the closed
unit disc. -/
theorem convex_puncturedDisc : Convex ℝ puncturedDisc := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_closedBall _ _ hx.1 hy.1 ha hb hab, ?_⟩
  rw [mem_singleton_iff]; intro hsum
  have hx_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := by
    rw [planar_norm_sq]; nlinarith [norm_nonneg x, mem_closedBall_zero_iff.mp hx.1]
  have hy_sq : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 ≤ 1 := by
    rw [planar_norm_sq]; nlinarith [norm_nonneg y, mem_closedBall_zero_iff.mp hy.1]
  have hx0_ge : -1 ≤ x.ofLp 0 := by nlinarith [sq_nonneg (x.ofLp 1)]
  have hy0_ge : -1 ≤ y.ofLp 0 := by nlinarith [sq_nonneg (y.ofLp 1)]
  have hcoord0 : a * x.ofLp 0 + b * y.ofLp 0 = -1 := by
    simpa using congrArg (fun v : E₂ ↦ v.ofLp 0) hsum
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp only [zero_smul, zero_add, one_smul] at hsum
    exact hy.2 (mem_singleton_iff.mpr hsum)
  · have hx0_eq : x.ofLp 0 = -1 := by
      by_contra hne
      have hgt : -1 < x.ofLp 0 := lt_of_le_of_ne hx0_ge (Ne.symm hne)
      have : -1 < a * x.ofLp 0 + b * y.ofLp 0 := calc
        -1 = -(a + b) := by rw [hab]
        _ = a * (-1) + b * (-1) := by ring
        _ < a * x.ofLp 0 + b * y.ofLp 0 :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hgt ha_pos)
            (mul_le_mul_of_nonneg_left hy0_ge hb)
      linarith
    have hx1_eq : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 1)]
    exact hx.2 (mem_singleton_iff.mpr (by ext i; fin_cases i <;> simp [hx0_eq, hx1_eq]))

/-- The interior of `puncturedDisc` is the open unit disc $B(0, 1)$. -/
theorem interior_puncturedDisc :
    interior puncturedDisc = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm ?_ ?_
  · rw [← interior_closedBall (0 : E₂) one_ne_zero]; exact interior_mono Set.sdiff_subset
  · refine interior_maximal (fun z hz ↦ ⟨ball_subset_closedBall hz, ?_⟩) isOpen_ball
    rw [mem_singleton_iff]; intro heq
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [heq, norm_neg, norm_planarUnitVec] at hlt; exact lt_irrefl 1 hlt

/-- The closure of `puncturedDisc` is the closed unit disc $\overline{B}(0, 1)$. -/
theorem closure_puncturedDisc :
    closure puncturedDisc = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  refine Subset.antisymm (closure_minimal Set.sdiff_subset isClosed_closedBall) (fun z hz ↦ ?_)
  by_cases hne : z = -planarUnitVec
  · subst hne
    let seq : ℕ → E₂ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • (-planarUnitVec)
    have hmem : ∀ n : ℕ, seq n ∈ puncturedDisc := fun n ↦ by
      have hc_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have hlt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      have hball : seq n ∈ ball (0 : E₂) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_neg,
          norm_planarUnitVec, mul_one]; exact hc_lt
      rw [← interior_puncturedDisc] at hball; exact interior_subset hball
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hsmul : Tendsto seq atTop (𝓝 (((1 : ℝ) - 0) • (-planarUnitVec))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul tendsto_const_nhds
    rw [sub_zero, one_smul] at hsmul; exact mem_closure_of_tendsto hsmul (Eventually.of_forall hmem)
  · exact subset_closure ⟨hz, hne⟩

/-- The topological frontier of `puncturedDisc` is the full unit circle $S^1$. -/
theorem frontier_puncturedDisc :
    frontier puncturedDisc = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [frontier, closure_puncturedDisc, interior_puncturedDisc,
    ← interior_closedBall (0 : E₂) one_ne_zero, ← isClosed_closedBall.frontier_eq,
    frontier_closedBall (0 : E₂) one_ne_zero]

/-- `puncturedDisc` is not closed in $\mathbb{R}^2$. -/
theorem not_isClosed_puncturedDisc : ¬ IsClosed puncturedDisc := by
  intro hclosed
  have hmem : -planarUnitVec ∈ closure puncturedDisc := by
    rw [closure_puncturedDisc, mem_closedBall_zero_iff, norm_neg, norm_planarUnitVec]
  rw [hclosed.closure_eq] at hmem; exact hmem.2 (mem_singleton _)

/-- Complex squaring $(u, v) \mapsto (u^2 - v^2, 2uv)$ on `frontier puncturedDisc = S^1`. -/
noncomputable def sphereSquare (x : frontier puncturedDisc) : frontier puncturedDisc :=
  ⟨WithLp.toLp 2 ![x.1.ofLp 0 ^ 2 - x.1.ofLp 1 ^ 2, 2 * x.1.ofLp 0 * x.1.ofLp 1], by
    have hx_sq := coord_sq_eq_one_of_mem_sphere (frontier_puncturedDisc.subset x.2)
    have hmem_sph : WithLp.toLp 2 ![x.1.ofLp 0 ^ 2 - x.1.ofLp 1 ^ 2,
        2 * x.1.ofLp 0 * x.1.ofLp 1] ∈ sphere (0 : E₂) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_coord_sq (by
        change (x.1.ofLp 0 ^ 2 - x.1.ofLp 1 ^ 2) ^ 2 + (2 * x.1.ofLp 0 * x.1.ofLp 1) ^ 2 = 1
        calc (x.1.ofLp 0 ^ 2 - x.1.ofLp 1 ^ 2) ^ 2 + (2 * x.1.ofLp 0 * x.1.ofLp 1) ^ 2
            = (x.1.ofLp 0 ^ 2 + x.1.ofLp 1 ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hx_sq, one_pow]))
    exact frontier_puncturedDisc.symm.subset hmem_sph⟩

/-- Ambient vector formula for `sphereSquare`. -/
@[simp, grind =]
lemma coe_sphereSquare (x : frontier puncturedDisc) :
    (sphereSquare x).1 =
      WithLp.toLp 2 ![x.1.ofLp 0 ^ 2 - x.1.ofLp 1 ^ 2, 2 * x.1.ofLp 0 * x.1.ofLp 1] := by rfl

/-- `sphereSquare` is continuous on `frontier puncturedDisc`. -/
theorem continuous_sphereSquare : Continuous sphereSquare := by
  refine Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
  have h0 : Continuous (fun x : frontier puncturedDisc ↦ x.1.ofLp 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  have h1 : Continuous (fun x : frontier puncturedDisc ↦ x.1.ofLp 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  fin_cases i
  · exact (h0.pow 2).sub (h1.pow 2)
  · exact (continuous_const.mul h0).mul h1

/-- Counterexample demonstrating that `IsClosed C` is essential for planar convex boundary-to-domain
extensions: `puncturedDisc` is convex (and bounded, with nonempty interior), and `sphereSquare` is
continuous on $\partial C$ and fixes $(1, 0) \in C \cap \partial C$, yet **no** map
$\psi : C \to C$ (continuous or not) can agree with `sphereSquare` on $C \cap \partial C$. -/
theorem thm1_2_nonclosed_convex_counterexample :
    Convex ℝ puncturedDisc ∧ ¬ IsClosed puncturedDisc ∧ Continuous sphereSquare ∧
      (∃ p : frontier puncturedDisc, p.1 ∈ puncturedDisc ∧ sphereSquare p = p) ∧
      ¬ ∃ ψ : puncturedDisc → puncturedDisc,
        ∀ (x : puncturedDisc) (hx : x.1 ∈ frontier puncturedDisc),
          (ψ x).1 = (sphereSquare ⟨x.1, hx⟩).1 := by
  have hp_mem : planarUnitVec ∈ puncturedDisc := by
    refine ⟨mem_closedBall_zero_iff.mpr norm_planarUnitVec.le, ?_⟩
    rw [mem_singleton_iff]; intro h
    have h0 := congrArg (fun v : E₂ ↦ v.ofLp 0) h
    simp only [PiLp.neg_apply, planarUnitVec_ofLp_zero] at h0; linarith
  have hp_fr : planarUnitVec ∈ frontier puncturedDisc :=
    frontier_puncturedDisc.symm.subset planarUnitVec_mem_sphere
  have hp_fix : sphereSquare ⟨planarUnitVec, hp_fr⟩ = ⟨planarUnitVec, hp_fr⟩ := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [sphereSquare]
  refine ⟨convex_puncturedDisc, not_isClosed_puncturedDisc, continuous_sphereSquare,
    ⟨⟨planarUnitVec, hp_fr⟩, hp_mem, hp_fix⟩, ?_⟩
  rintro ⟨ψ, hψ⟩
  let qVec : E₂ := WithLp.toLp 2 ![0, 1]
  have hq_sph : qVec ∈ sphere (0 : E₂) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_coord_sq (by simp [qVec]))
  have hq_mem : qVec ∈ puncturedDisc := by
    refine ⟨sphere_subset_closedBall hq_sph, ?_⟩
    rw [mem_singleton_iff]; intro h
    have h0 := congrArg (fun v : E₂ ↦ v.ofLp 0) h
    have hq0 : qVec.ofLp 0 = 0 := rfl
    rw [hq0, PiLp.neg_apply, planarUnitVec_ofLp_zero] at h0; linarith
  have hq_fr : qVec ∈ frontier puncturedDisc := frontier_puncturedDisc.symm.subset hq_sph
  have hsq_q : (sphereSquare ⟨qVec, hq_fr⟩).1 = -planarUnitVec := by
    ext i; fin_cases i <;> simp [sphereSquare, qVec]
  have hval := hψ ⟨qVec, hq_mem⟩ hq_fr; rw [hsq_q] at hval
  exact (ψ ⟨qVec, hq_mem⟩).2.2 (mem_singleton_iff.mpr hval)

end PlanarConvexCounterexamples

/-! ### 4. Repaired Extension Theorems for Compact and General Closed Planar Convex Sets -/

section PlanarConvexExtension

private lemma convex_translate_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (o : E) : Convex ℝ ((· - o) '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hC hx hy ha hb hab, ?_⟩
  calc (a • x + b • y) - o = a • x + b • y - (a + b) • o := by rw [hab, one_smul]
    _ = a • (x - o) + b • (y - o) := by module

private lemma zero_mem_interior_translate_sub {E : Type*} [AddGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {C : Set E} {o : E} (ho : o ∈ interior C) :
    (0 : E) ∈ interior ((· - o) '' C) := by
  have himg : (addRightHomeomorph o).symm '' interior C = interior ((· - o) '' C) := by
    have hsub : (addRightHomeomorph o).symm '' C = (· - o) '' C := rfl
    rw [(addRightHomeomorph o).symm.image_interior, hsub]
  rw [← himg]; exact ⟨o, ho, sub_self o⟩

private theorem extension_of_interior_eq_empty {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC_closed : IsClosed C) (hempty : interior C = ∅)
    (f : frontier C → frontier C) (hf : Continuous f) :
    ∃ ψ : C → C,
      Continuous ψ ∧
        (∀ x : frontier C, (ψ ⟨x.1, hC_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : C, z.1 ∈ interior C → ψ z ≠ z := by
  have hfr_eq : frontier C = C := by rw [frontier, hC_closed.closure_eq, hempty, Set.sdiff_empty]
  let toFr : C → frontier C := fun z ↦ ⟨z.1, hfr_eq.symm ▸ z.2⟩
  have htoFr : Continuous toFr := continuous_subtype_val.subtype_mk _
  let ψ : C → C := fun z ↦ ⟨(f (toFr z)).1, hC_closed.frontier_subset (f (toFr z)).2⟩
  refine ⟨ψ, (continuous_subtype_val.comp (hf.comp htoFr)).subtype_mk _,
    fun _ ↦ rfl, fun z hz ↦ ?_⟩
  rw [hempty] at hz; exact False.elim hz

/-- Repaired planar convex extension theorem (compact case): for every compact convex subset
$C \subseteq \mathbb{R}^2$, every continuous boundary self-map $f : \partial C \to \partial C$
admitting at least one fixed point extends to a continuous self-map $\psi : C \to C$ without fixed
points in $\mathrm{int}(C)$. -/
theorem thm1_2_repaired_compact {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_compact : IsCompact C) (hC_conv : Convex ℝ C)
    (f : frontier C → frontier C) (hf : Continuous f)
    (hfix : ∃ p : frontier C, f p = p) :
    ∃ ψ : C → C,
      Continuous ψ ∧
        (∀ x : frontier C,
          (ψ ⟨x.1, hC_compact.isClosed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : C, z.1 ∈ interior C → ψ z ≠ z := by
  by_cases hint : (interior C).Nonempty
  · obtain ⟨o, ho⟩ := hint
    have hL_star : Convex.IsStarBody ((· - o) '' C) :=
      isStarBody_of_isCompact_convex (hC_compact.image (continuous_id.sub continuous_const))
        (convex_translate_sub hC_conv o) (zero_mem_interior_translate_sub ho)
    exact extension_of_translate_isStarBody hL_star f hf hfix
  · exact extension_of_interior_eq_empty hC_compact.isClosed (not_nonempty_iff_eq_empty.mp hint)
      f hf

private lemma planar_inner (x y : E₂) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma exists_unit_gauge_eq_zero {L : Set E₂} (hL_closed : IsClosed L) (hL_conv : Convex ℝ L)
    (h0_int : (0 : E₂) ∈ interior L) (hL_unbdd : ¬ Bornology.IsBounded L) :
    ∃ u ∈ sphere (0 : E₂) 1, gauge L u = 0 := by
  by_contra hno
  push Not at hno
  have hs₀ : L ∈ 𝓝 (0 : E₂) := mem_interior_iff_mem_nhds.mp h0_int
  have hpos : ∀ u ∈ sphere (0 : E₂) 1, 0 < gauge L u :=
    fun u hu ↦ lt_of_le_of_ne (gauge_nonneg u) (hno u hu).symm
  obtain ⟨u₀, hu₀_sph, hu₀_min⟩ :=
    (isCompact_sphere (0 : E₂) 1).exists_isMinOn ⟨planarUnitVec, planarUnitVec_mem_sphere⟩
      (continuous_gauge hL_conv hs₀).continuousOn
  have hc_pos : 0 < gauge L u₀ := hpos u₀ hu₀_sph
  refine hL_unbdd ((isBounded_closedBall (x := (0 : E₂))
    (r := 1 / gauge L u₀)).subset fun x hx ↦ ?_)
  rw [mem_closedBall_zero_iff]
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]; exact div_nonneg zero_le_one hc_pos.le
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖x‖⁻¹ • x ∈ sphere (0 : E₂) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']
    have hmin_x : gauge L u₀ ≤ gauge L (‖x‖⁻¹ • x) := hu₀_min hunit
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hx_pos.le), smul_eq_mul] at hmin_x
    have hgx_le : gauge L x ≤ 1 := by
      rw [gauge_le_one_iff_mem_closure hL_conv hs₀, hL_closed.closure_eq]; exact hx
    have hmul : ‖x‖ * gauge L u₀ ≤ 1 := calc
      ‖x‖ * gauge L u₀ ≤ ‖x‖ * (‖x‖⁻¹ * gauge L x) := mul_le_mul_of_nonneg_left hmin_x hx_pos.le
      _ = gauge L x := mul_inv_cancel_left₀ hx_pos.ne' _
      _ ≤ 1 := hgx_le
    exact (le_div_iff₀ hc_pos).mpr hmul

private noncomputable def parabolaRay (v₀ z : E₂) (t : ℝ) : E₂ := (1 + t) • z + (t ^ 2) • v₀

private lemma continuous_parabolaRay (v₀ : E₂) :
    Continuous (fun p : E₂ × ℝ ↦ parabolaRay v₀ p.1 p.2) :=
  ((continuous_const.add continuous_snd).smul continuous_fst).add
    ((continuous_snd.pow 2).smul continuous_const)

private theorem extension_of_asymmetric_recession {L : Set E₂} (hL_closed : IsClosed L)
    (hL_conv : Convex ℝ L) (h0_int : (0 : E₂) ∈ interior L) {u : E₂}
    (hu_zero : gauge L u = 0) (hnu_pos : 0 < gauge L (-u))
    (f : frontier L → frontier L) (hf : Continuous f) :
    ∃ ψ : L → L,
      Continuous ψ ∧
        (∀ x : frontier L, (ψ ⟨x.1, hL_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : L, z.1 ∈ interior L → ψ z ≠ z := by
  have hs₀ : L ∈ 𝓝 (0 : E₂) := mem_interior_iff_mem_nhds.mp h0_int
  have habs : Absorbent ℝ L := absorbent_nhds_zero hs₀
  have hgauge_cont : Continuous (gauge L) := continuous_gauge hL_conv hs₀
  let v₀ : E₂ := (2 / gauge L (-u)) • (-u)
  have hc_pos : 0 < 2 / gauge L (-u) := div_pos zero_lt_two hnu_pos
  have hv₀_gauge : gauge L v₀ = 2 := by
    dsimp [v₀]; rw [gauge_smul_of_nonneg hc_pos.le, smul_eq_mul, div_mul_cancel₀ 2 hnu_pos.ne']
  have hnv₀_gauge : gauge L (-v₀) = 0 := by
    have hneg : -v₀ = (2 / gauge L (-u)) • u := by simp [v₀]
    rw [hneg, gauge_smul_of_nonneg hc_pos.le, smul_eq_mul, hu_zero, mul_zero]
  have hΦ_ratio : ∀ (z : E₂) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ < t₂ →
      gauge L (parabolaRay v₀ z t₁) ≤ ((1 + t₁) / (1 + t₂)) * gauge L (parabolaRay v₀ z t₂) := by
    intro z t₁ t₂ ht₁ ht₁₂
    have ht₂_pos : 0 < 1 + t₂ := by linarith
    set lam : ℝ := (1 + t₁) / (1 + t₂); set μ : ℝ := lam * t₂ ^ 2 - t₁ ^ 2
    have hμ_nonneg : 0 ≤ μ := by
      have hmul : 0 ≤ μ * (1 + t₂) := by
        have hid : μ * (1 + t₂) = (t₂ - t₁) * (t₁ + t₂ + t₁ * t₂) := by
          dsimp [μ, lam]
          calc ((1 + t₁) / (1 + t₂) * t₂ ^ 2 - t₁ ^ 2) * (1 + t₂)
              = ((1 + t₁) / (1 + t₂) * (1 + t₂)) * t₂ ^ 2 - t₁ ^ 2 * (1 + t₂) := by ring
            _ = (1 + t₁) * t₂ ^ 2 - t₁ ^ 2 * (1 + t₂) := by rw [div_mul_cancel₀ _ ht₂_pos.ne']
            _ = (t₂ - t₁) * (t₁ + t₂ + t₁ * t₂) := by ring
        rw [hid]; exact mul_nonneg (by linarith) (by nlinarith)
      exact nonneg_of_mul_nonneg_left hmul ht₂_pos
    have hdecomp : parabolaRay v₀ z t₁ = lam • parabolaRay v₀ z t₂ + μ • (-v₀) := by
      have hlam_mul : lam * (1 + t₂) = 1 + t₁ := div_mul_cancel₀ _ ht₂_pos.ne'
      unfold parabolaRay; dsimp [μ]
      calc (1 + t₁) • z + t₁ ^ 2 • v₀
          = (lam * (1 + t₂)) • z + (lam * t₂ ^ 2 - (lam * t₂ ^ 2 - t₁ ^ 2)) • v₀ := by
              rw [hlam_mul, sub_sub_cancel]
        _ = lam • ((1 + t₂) • z + t₂ ^ 2 • v₀) + (lam * t₂ ^ 2 - t₁ ^ 2) • (-v₀) := by module
    calc gauge L (parabolaRay v₀ z t₁)
        = gauge L (lam • parabolaRay v₀ z t₂ + μ • (-v₀)) := by rw [← hdecomp]
      _ ≤ gauge L (lam • parabolaRay v₀ z t₂) + gauge L (μ • (-v₀)) := gauge_add_le hL_conv habs _ _
      _ = lam * gauge L (parabolaRay v₀ z t₂) + μ * gauge L (-v₀) := by
          rw [gauge_smul_of_nonneg (div_pos (by linarith) ht₂_pos).le,
            gauge_smul_of_nonneg hμ_nonneg, smul_eq_mul, smul_eq_mul]
      _ = lam * gauge L (parabolaRay v₀ z t₂) := by rw [hnv₀_gauge, mul_zero, add_zero]
  have hΦ_mono : ∀ (z : E₂) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      gauge L (parabolaRay v₀ z t₁) ≤ gauge L (parabolaRay v₀ z t₂) := fun z t₁ t₂ ht₁ ht₁₂ ↦
    ht₁₂.eq_or_lt.elim (fun h ↦ by rw [h]) fun hlt ↦ (hΦ_ratio z ht₁ hlt).trans
      (mul_le_of_le_one_left (gauge_nonneg _) ((div_le_one (by linarith)).mpr (by linarith)))
  have hΦ_strict : ∀ (z : E₂) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ < t₂ → 0 < gauge L (parabolaRay v₀ z t₂) →
      gauge L (parabolaRay v₀ z t₁) < gauge L (parabolaRay v₀ z t₂) := fun z t₁ t₂ ht₁ ht₁₂ hp ↦
    (hΦ_ratio z ht₁ ht₁₂).trans_lt
      (mul_lt_of_lt_one_left hp ((div_lt_one (by linarith)).mpr (by linarith)))
  have hexists_root : ∀ z : L, ∃ t : ℝ, 0 ≤ t ∧ gauge L (parabolaRay v₀ z.1 t) = 1 := fun z ↦ by
    have hgn : 0 ≤ gauge L (-z.1) := gauge_nonneg (-z.1)
    set T : ℝ := 1 + gauge L (-z.1)
    have hT_nonneg : 0 ≤ T := by dsimp [T]; linarith
    have hΦ0 : gauge L (parabolaRay v₀ z.1 0) ≤ 1 := by
      have h0 : parabolaRay v₀ z.1 0 = z.1 := by simp [parabolaRay]
      rw [h0, gauge_le_one_iff_mem_closure hL_conv hs₀, hL_closed.closure_eq]; exact z.2
    have hΦT : 1 ≤ gauge L (parabolaRay v₀ z.1 T) := by
      have hid : T ^ 2 • v₀ = parabolaRay v₀ z.1 T + (1 + T) • (-z.1) := by
        unfold parabolaRay; module
      have hgr : 2 * T ^ 2 ≤ gauge L (parabolaRay v₀ z.1 T) + (1 + T) * gauge L (-z.1) := calc
        2 * T ^ 2 = gauge L (T ^ 2 • v₀) := by
          rw [gauge_smul_of_nonneg (sq_nonneg T), smul_eq_mul, hv₀_gauge]; ring
        _ = gauge L (parabolaRay v₀ z.1 T + (1 + T) • (-z.1)) := by rw [hid]
        _ ≤ gauge L (parabolaRay v₀ z.1 T) + gauge L ((1 + T) • (-z.1)) :=
          gauge_add_le hL_conv habs _ _
        _ = gauge L (parabolaRay v₀ z.1 T) + (1 + T) * gauge L (-z.1) := by
          rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul]
      dsimp [T] at hgr; nlinarith
    have hcont_t : ContinuousOn (fun t : ℝ ↦ gauge L (parabolaRay v₀ z.1 t)) (Icc 0 T) :=
      (hgauge_cont.comp ((continuous_parabolaRay v₀).comp
        (continuous_const.prodMk continuous_id))).continuousOn
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc hT_nonneg hcont_t ⟨hΦ0, hΦT⟩
    exact ⟨t, ht_Icc.1, ht_eq⟩
  let τ : L → ℝ := fun z ↦ (hexists_root z).choose
  have hτ_nonneg : ∀ z : L, 0 ≤ τ z := fun z ↦ (hexists_root z).choose_spec.1
  have hτ_eq : ∀ z : L, gauge L (parabolaRay v₀ z.1 (τ z)) = 1 :=
    fun z ↦ (hexists_root z).choose_spec.2
  have hτ_unique : ∀ (z : L) {t : ℝ}, 0 ≤ t → gauge L (parabolaRay v₀ z.1 t) = 1 → t = τ z := by
    intro z t ht hΦt
    rcases lt_trichotomy t (τ z) with hlt | heq | hgt
    · linarith [hΦ_strict z.1 ht hlt (by linarith [hτ_eq z]), hτ_eq z]
    · exact heq
    · linarith [hΦ_strict z.1 (hτ_nonneg z) hgt (by linarith), hτ_eq z, hΦt]
  have hslice_cont : ∀ s : ℝ, Continuous (fun z : L ↦ gauge L (parabolaRay v₀ z.1 s)) := fun s ↦
    hgauge_cont.comp ((continuous_parabolaRay v₀).comp
      (continuous_subtype_val.prodMk continuous_const))
  have hτ_cont : Continuous τ := by
    rw [continuous_iff_continuousAt]; intro z₀; rw [ContinuousAt, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases ha0 : a < 0
      · exact Eventually.of_forall fun z ↦ ha0.trans_le (hτ_nonneg z)
      · have hlt1 : gauge L (parabolaRay v₀ z₀.1 a) < 1 := by
          rw [← hτ_eq z₀]; exact hΦ_strict z₀.1 (le_of_not_gt ha0) ha (by linarith [hτ_eq z₀])
        filter_upwards [(hslice_cont a).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt1)]
          with z hz
        by_contra hle
        have h1_le : 1 ≤ gauge L (parabolaRay v₀ z.1 a) := by
          rw [← hτ_eq z]; exact hΦ_mono z.1 (hτ_nonneg z) (le_of_not_gt hle)
        exact not_lt_of_ge h1_le hz
    · have hb_pos : 0 < b := lt_of_le_of_lt (hτ_nonneg z₀) hb
      have hgt1 : 1 < gauge L (parabolaRay v₀ z₀.1 b) := by
        by_contra hle
        rcases eq_or_lt_of_le (gauge_nonneg (parabolaRay v₀ z₀.1 b)) with h0 | hpos_b
        · linarith [hΦ_mono z₀.1 (hτ_nonneg z₀) hb.le, hτ_eq z₀, h0]
        · linarith [hΦ_strict z₀.1 (hτ_nonneg z₀) hb hpos_b, hτ_eq z₀]
      filter_upwards [(hslice_cont b).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt1)]
        with z hz
      by_contra hge
      have hΦb_le : gauge L (parabolaRay v₀ z.1 b) ≤ 1 := by
        rw [← hτ_eq z]; exact hΦ_mono z.1 hb_pos.le (le_of_not_gt hge)
      exact not_lt_of_ge hΦb_le hz
  let r : L → frontier L := fun z ↦
    ⟨parabolaRay v₀ z.1 (τ z), (gauge_eq_one_iff_mem_frontier hL_conv hs₀).mp (hτ_eq z)⟩
  have hr_cont : Continuous r :=
    ((continuous_parabolaRay v₀).comp (continuous_subtype_val.prodMk hτ_cont)).subtype_mk _
  let ψ : L → L := fun z ↦ ⟨(f (r z)).1, hL_closed.frontier_subset (f (r z)).2⟩
  refine ⟨ψ, (continuous_subtype_val.comp (hf.comp hr_cont)).subtype_mk _,
    fun x ↦ ?_, fun z hz hfix_z ↦ ?_⟩
  · set xL : L := ⟨x.1, hL_closed.frontier_subset x.2⟩
    have hΦx0 : gauge L (parabolaRay v₀ xL.1 0) = 1 := by
      have h0 : parabolaRay v₀ xL.1 0 = x.1 := by simp [parabolaRay, xL]
      rw [h0]; exact (gauge_eq_one_iff_mem_frontier hL_conv hs₀).mpr x.2
    have hrx : r xL = x := Subtype.ext (by
      change parabolaRay v₀ xL.1 (τ xL) = x.1
      rw [(hτ_unique xL le_rfl hΦx0).symm]; simp [parabolaRay, xL])
    change (f (r xL)).1 = (f x).1; rw [hrx]
  · have hmem_fr : (ψ z).1 ∈ frontier L := (f (r z)).2
    rw [congrArg Subtype.val hfix_z] at hmem_fr
    exact hmem_fr.2 hz

private lemma forall_eq_or_forall_eq_of_two_values {y : ℝ → ℝ} (hy : Continuous y) {a b : ℝ}
    (hab : a < b) (hval : ∀ x : ℝ, y x = a ∨ y x = b) :
    (∀ x : ℝ, y x = a) ∨ (∀ x : ℝ, y x = b) := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  have hy₁ : y x₁ = b := (hval x₁).resolve_left hx₁
  have hy₂ : y x₂ = a := (hval x₂).resolve_right hx₂
  have hmid : (a + b) / 2 ∈ Icc (y x₂) (y x₁) := by rw [hy₂, hy₁]; exact ⟨by linarith, by linarith⟩
  obtain ⟨x₀, -, hx₀⟩ :=
    isPreconnected_univ.intermediate_value (mem_univ x₂) (mem_univ x₁) hy.continuousOn hmid
  rcases hval x₀ with h₀a | h₀b <;> linarith

private theorem extension_of_symmetric_recession {L : Set E₂} (hL_closed : IsClosed L)
    (hL_conv : Convex ℝ L) (h0_int : (0 : E₂) ∈ interior L) (hL_ne_univ : L ≠ univ)
    {uStar : E₂} (huStar_sph : uStar ∈ sphere (0 : E₂) 1) (huStar_zero : gauge L uStar = 0)
    (hsym : ∀ u ∈ sphere (0 : E₂) 1, gauge L u = 0 → gauge L (-u) = 0)
    (f : frontier L → frontier L) (hf : Continuous f) (hfix : ∃ p : frontier L, f p = p) :
    ∃ ψ : L → L,
      Continuous ψ ∧
        (∀ x : frontier L, (ψ ⟨x.1, hL_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : L, z.1 ∈ interior L → ψ z ≠ z := by
  have hs₀ : L ∈ 𝓝 (0 : E₂) := mem_interior_iff_mem_nhds.mp h0_int
  have habs : Absorbent ℝ L := absorbent_nhds_zero hs₀
  have hnuStar_zero : gauge L (-uStar) = 0 := hsym uStar huStar_sph huStar_zero
  have huStar_sq := coord_sq_eq_one_of_mem_sphere huStar_sph
  let uPerp : E₂ := WithLp.toLp 2 ![-uStar.ofLp 1, uStar.ofLp 0]
  have huPerp_sq : uPerp.ofLp 0 ^ 2 + uPerp.ofLp 1 ^ 2 = 1 := by
    change (-uStar.ofLp 1) ^ 2 + uStar.ofLp 0 ^ 2 = 1; linarith [huStar_sq]
  have huPerp_sph : uPerp ∈ sphere (0 : E₂) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_eq_one_of_coord_sq huPerp_sq)
  have hnuPerp_sph : -uPerp ∈ sphere (0 : E₂) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp huPerp_sph
  have hinner_pp : inner ℝ uPerp uPerp = 1 := by rw [planar_inner]; linarith [huPerp_sq]
  have hinner_sp : inner ℝ uStar uPerp = 0 := by
    rw [planar_inner]; change uStar.ofLp 0 * (-uStar.ofLp 1) + uStar.ofLp 1 * uStar.ofLp 0 = 0; ring
  have hortho_decomp : ∀ z : E₂, inner ℝ z uStar • uStar + inner ℝ z uPerp • uPerp = z := by
    intro z; ext i; fin_cases i
    · rw [planar_inner, planar_inner]
      change (z.ofLp 0 * uStar.ofLp 0 + z.ofLp 1 * uStar.ofLp 1) * uStar.ofLp 0 +
        (z.ofLp 0 * (-uStar.ofLp 1) + z.ofLp 1 * uStar.ofLp 0) * (-uStar.ofLp 1) = z.ofLp 0
      calc _ = z.ofLp 0 * (uStar.ofLp 0 ^ 2 + uStar.ofLp 1 ^ 2) := by ring
        _ = z.ofLp 0 := by rw [huStar_sq, mul_one]
    · rw [planar_inner, planar_inner]
      change (z.ofLp 0 * uStar.ofLp 0 + z.ofLp 1 * uStar.ofLp 1) * uStar.ofLp 1 +
        (z.ofLp 0 * (-uStar.ofLp 1) + z.ofLp 1 * uStar.ofLp 0) * uStar.ofLp 0 = z.ofLp 1
      calc _ = z.ofLp 1 * (uStar.ofLp 0 ^ 2 + uStar.ofLp 1 ^ 2) := by ring
        _ = z.ofLp 1 := by rw [huStar_sq, mul_one]
  have hgauge_smul_uStar : ∀ x : ℝ, gauge L (x • uStar) = 0 := fun x ↦ by
    by_cases hx : 0 ≤ x
    · rw [gauge_smul_of_nonneg hx, smul_eq_mul, huStar_zero, mul_zero]
    · have hneg : x • uStar = (-x) • (-uStar) := by simp
      rw [hneg, gauge_smul_of_nonneg (by linarith), smul_eq_mul, hnuStar_zero, mul_zero]
  have hgauge_decomp : ∀ z : E₂, gauge L z = gauge L (inner ℝ z uPerp • uPerp) := fun z ↦ by
    set w := inner ℝ z uPerp • uPerp; set c := inner ℝ z uStar
    have hz_eq : z = c • uStar + w := (hortho_decomp z).symm
    refine le_antisymm ?_ ?_
    · rw [hz_eq]
      calc
        gauge L (c • uStar + w) ≤ gauge L (c • uStar) + gauge L w := gauge_add_le hL_conv habs _ _
        _ = gauge L w := by rw [hgauge_smul_uStar c, zero_add]
    · have hw_eq : w = (-c) • uStar + z := by rw [hz_eq]; module
      calc gauge L w = gauge L ((-c) • uStar + z) := by rw [← hw_eq]
        _ ≤ gauge L ((-c) • uStar) + gauge L z := gauge_add_le hL_conv habs _ _
        _ = gauge L z := by rw [hgauge_smul_uStar (-c), zero_add]
  have hboth_false : gauge L uPerp = 0 ∧ gauge L (-uPerp) = 0 → False := by
    rintro ⟨hp0, hnp0⟩
    refine hL_ne_univ (eq_univ_of_forall fun z ↦ ?_)
    rw [← hL_closed.closure_eq, ← gauge_le_one_iff_mem_closure hL_conv hs₀, hgauge_decomp z]
    set y := inner ℝ z uPerp
    by_cases hy : 0 ≤ y
    · rw [gauge_smul_of_nonneg hy, smul_eq_mul, hp0, mul_zero]; exact zero_le_one
    · have hneg : y • uPerp = (-y) • (-uPerp) := by simp
      rw [hneg, gauge_smul_of_nonneg (by linarith), smul_eq_mul, hnp0, mul_zero]; exact zero_le_one
  have hgp_pos : 0 < gauge L uPerp := lt_of_le_of_ne (gauge_nonneg _)
    (fun hp0 ↦ hboth_false ⟨hp0.symm, hsym uPerp huPerp_sph hp0.symm⟩)
  have hgnp_pos : 0 < gauge L (-uPerp) := lt_of_le_of_ne (gauge_nonneg _)
    (fun hnp0 ↦ hboth_false ⟨by simpa using hsym (-uPerp) hnuPerp_sph hnp0.symm, hnp0.symm⟩)
  set a : ℝ := -(1 / gauge L (-uPerp))
  set b : ℝ := 1 / gauge L uPerp
  have ha_neg : a < 0 := neg_lt_zero.mpr (div_pos zero_lt_one hgnp_pos)
  have hb_pos : 0 < b := div_pos zero_lt_one hgp_pos
  have hab : a < b := ha_neg.trans hb_pos
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hmem_L_iff : ∀ z : E₂, z ∈ L ↔ a ≤ inner ℝ z uPerp ∧ inner ℝ z uPerp ≤ b := fun z ↦ by
    rw [← hL_closed.closure_eq, ← gauge_le_one_iff_mem_closure hL_conv hs₀, hgauge_decomp z]
    by_cases hy : 0 ≤ inner ℝ z uPerp
    · rw [gauge_smul_of_nonneg hy, smul_eq_mul, ← le_div_iff₀ hgp_pos]
      exact ⟨fun hyb ↦ ⟨ha_neg.le.trans hy, hyb⟩, (·.2)⟩
    · have hneg : inner ℝ z uPerp • uPerp = (-inner ℝ z uPerp) • (-uPerp) := by simp
      rw [hneg, gauge_smul_of_nonneg (by linarith), smul_eq_mul, ← le_div_iff₀ hgnp_pos]
      exact ⟨fun h ↦ ⟨by linarith, (lt_of_not_ge hy).le.trans hb_pos.le⟩, fun h ↦ by linarith [h.1]⟩
  have hmem_int_iff : ∀ z : E₂,
      z ∈ interior L ↔ a < inner ℝ z uPerp ∧ inner ℝ z uPerp < b := fun z ↦ by
    rw [← gauge_lt_one_iff_mem_interior hL_conv hs₀, hgauge_decomp z]
    by_cases hy : 0 ≤ inner ℝ z uPerp
    · rw [gauge_smul_of_nonneg hy, smul_eq_mul, ← lt_div_iff₀ hgp_pos]
      exact ⟨fun hyb ↦ ⟨ha_neg.trans_le hy, hyb⟩, (·.2)⟩
    · have hneg : inner ℝ z uPerp • uPerp = (-inner ℝ z uPerp) • (-uPerp) := by simp
      rw [hneg, gauge_smul_of_nonneg (by linarith), smul_eq_mul, ← lt_div_iff₀ hgnp_pos]
      exact ⟨fun h ↦ ⟨by linarith, (lt_of_not_ge hy).trans hb_pos⟩, fun h ↦ by linarith [h.1]⟩
  have hmem_fr_iff : ∀ z : E₂, z ∈ frontier L ↔ inner ℝ z uPerp = a ∨ inner ℝ z uPerp = b :=
    fun z ↦ by
      rw [frontier, hL_closed.closure_eq, Set.mem_sdiff, hmem_L_iff z, hmem_int_iff z]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hle1, hle2⟩, hnot⟩
        rcases hle1.eq_or_lt with heq1 | hlt1
        · exact Or.inl heq1.symm
        · exact Or.inr ((hle2.eq_or_lt).resolve_right fun hlt2 ↦ hnot ⟨hlt1, hlt2⟩)
      · rintro (heq | heq) <;> rw [heq]
        · exact ⟨⟨le_rfl, hab.le⟩, fun h ↦ lt_irrefl a h.1⟩
        · exact ⟨⟨hab.le, le_rfl⟩, fun h ↦ lt_irrefl b h.2⟩
  have hinner_lin_p : ∀ c x : ℝ, inner ℝ (x • uStar + c • uPerp) uPerp = c := fun c x ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hinner_sp, hinner_pp]; ring
  let ptA : ℝ → frontier L := fun x ↦
    ⟨x • uStar + a • uPerp, (hmem_fr_iff _).mpr (Or.inl (hinner_lin_p a x))⟩
  let ptB : ℝ → frontier L := fun x ↦
    ⟨x • uStar + b • uPerp, (hmem_fr_iff _).mpr (Or.inr (hinner_lin_p b x))⟩
  have hptA_eq : ∀ w : frontier L, inner ℝ w.1 uPerp = a → ptA (inner ℝ w.1 uStar) = w :=
    fun w hwa ↦ Subtype.ext (by
      change inner ℝ w.1 uStar • uStar + a • uPerp = w.1; rw [← hwa, hortho_decomp w.1])
  have hptB_eq : ∀ w : frontier L, inner ℝ w.1 uPerp = b → ptB (inner ℝ w.1 uStar) = w :=
    fun w hwb ↦ Subtype.ext (by
      change inner ℝ w.1 uStar • uStar + b • uPerp = w.1; rw [← hwb, hortho_decomp w.1])
  let gA : ℝ → frontier L := fun x ↦ f (ptA x)
  let gB : ℝ → frontier L := fun x ↦ f (ptB x)
  have hgA_cont : Continuous gA :=
    hf.comp (((continuous_id.smul continuous_const).add continuous_const).subtype_mk _)
  have hgB_cont : Continuous gB :=
    hf.comp (((continuous_id.smul continuous_const).add continuous_const).subtype_mk _)
  let yA : ℝ → ℝ := fun x ↦ inner ℝ (gA x).1 uPerp
  let yB : ℝ → ℝ := fun x ↦ inner ℝ (gB x).1 uPerp
  have hyA_dich : (∀ x, yA x = a) ∨ (∀ x, yA x = b) :=
    forall_eq_or_forall_eq_of_two_values
      ((continuous_subtype_val.comp hgA_cont).inner continuous_const) hab
      fun x ↦ (hmem_fr_iff _).mp (gA x).2
  have hyB_dich : (∀ x, yB x = a) ∨ (∀ x, yB x = b) :=
    forall_eq_or_forall_eq_of_two_values
      ((continuous_subtype_val.comp hgB_cont).inner continuous_const) hab
      fun x ↦ (hmem_fr_iff _).mp (gB x).2
  let xCoord : L → ℝ := fun z ↦ inner ℝ z.1 uStar
  let lam : L → ℝ := fun z ↦ (inner ℝ z.1 uPerp - a) / (b - a)
  have hxCoord_cont : Continuous xCoord := continuous_subtype_val.inner continuous_const
  have hlam_cont : Continuous lam :=
    ((continuous_subtype_val.inner continuous_const).sub continuous_const).div_const (b - a)
  have hlam_bounds : ∀ z : L, 0 ≤ lam z ∧ lam z ≤ 1 := fun z ↦ by
    obtain ⟨hz1, hz2⟩ := (hmem_L_iff z.1).mp z.2
    exact ⟨div_nonneg (sub_nonneg.mpr hz1) hba_pos.le,
      (div_le_one hba_pos).mpr (sub_le_sub_right hz2 a)⟩
  have hsame_line : ∀ (c : ℝ), (∀ z : L, z.1 ∈ interior L → inner ℝ z.1 uPerp ≠ c) →
      (∀ x, yA x = c) → (∀ x, yB x = c) →
      ∃ ψ : L → L, Continuous ψ ∧
        (∀ x : frontier L, (ψ ⟨x.1, hL_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : L, z.1 ∈ interior L → ψ z ≠ z := by
    intro c hc_ne hAc hBc
    let ψ : L → L := fun z ↦
      ⟨(1 - lam z) • (gA (xCoord z)).1 + lam z • (gB (xCoord z)).1,
        hL_conv (hL_closed.frontier_subset (gA (xCoord z)).2)
          (hL_closed.frontier_subset (gB (xCoord z)).2)
          (sub_nonneg.mpr (hlam_bounds z).2) (hlam_bounds z).1 (sub_add_cancel 1 _)⟩
    have hψ_cont : Continuous ψ :=
      ((((continuous_const.sub hlam_cont).smul
        (continuous_subtype_val.comp (hgA_cont.comp hxCoord_cont))).add
        (hlam_cont.smul (continuous_subtype_val.comp (hgB_cont.comp hxCoord_cont))))).subtype_mk _
    refine ⟨ψ, hψ_cont, fun w ↦ ?_, fun z hz hfix_z ↦ ?_⟩
    · set wL : L := ⟨w.1, hL_closed.frontier_subset w.2⟩
      rcases (hmem_fr_iff w.1).mp w.2 with hwa | hwb
      · have hlam0 : lam wL = 0 := by simp [lam, wL, hwa]
        change ((1 - lam wL) • (gA (xCoord wL)).1 + lam wL • (gB (xCoord wL)).1) = (f w).1
        rw [hlam0, sub_zero, one_smul, zero_smul, add_zero]; dsimp [gA, xCoord, wL]
        rw [hptA_eq w hwa]
      · have hlam1 : lam wL = 1 := by dsimp [lam, wL]; rw [hwb, div_self hba_pos.ne']
        change ((1 - lam wL) • (gA (xCoord wL)).1 + lam wL • (gB (xCoord wL)).1) = (f w).1
        rw [hlam1, sub_self, zero_smul, zero_add, one_smul]; dsimp [gB, xCoord, wL]
        rw [hptB_eq w hwb]
    · have hval : inner ℝ (ψ z).1 uPerp = c := by
        change inner ℝ ((1 - lam z) • (gA (xCoord z)).1 + lam z • (gB (xCoord z)).1) uPerp = c
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        change (1 - lam z) * yA (xCoord z) + lam z * yB (xCoord z) = c
        rw [hAc (xCoord z), hBc (xCoord z)]; ring
      exact hc_ne z hz (by rw [← congrArg Subtype.val hfix_z, hval])
  rcases hyA_dich with hAa | hAb
  · rcases hyB_dich with hBa | hBb
    · exact hsame_line a (fun z hz ↦ (((hmem_int_iff z.1).mp hz).1).ne') hAa hBa
    · let ψVal : L → E₂ := fun z ↦
        ((1 - lam z) * inner ℝ (gA (xCoord z)).1 uStar +
            lam z * inner ℝ (gB (xCoord z)).1 uStar) • uStar +
          ((1 - lam z ^ 2) * a + lam z ^ 2 * b) • uPerp
      have hψVal_perp : ∀ z : L, inner ℝ (ψVal z) uPerp = (1 - lam z ^ 2) * a + lam z ^ 2 * b :=
        fun _ ↦ hinner_lin_p _ _
      have hψVal_mem : ∀ z : L, ψVal z ∈ L := fun z ↦ by
        rw [hmem_L_iff, hψVal_perp z]
        have hsq0 : 0 ≤ lam z ^ 2 := sq_nonneg (lam z)
        have hsq1 : lam z ^ 2 ≤ 1 := pow_le_one₀ (hlam_bounds z).1 (hlam_bounds z).2
        exact ⟨by nlinarith, by nlinarith⟩
      let ψ : L → L := fun z ↦ ⟨ψVal z, hψVal_mem z⟩
      have hψ_cont : Continuous ψ := by
        have hgsA : Continuous (fun z : L ↦ inner ℝ (gA (xCoord z)).1 uStar) := by fun_prop
        have hgsB : Continuous (fun z : L ↦ inner ℝ (gB (xCoord z)).1 uStar) := by fun_prop
        have hc1 : Continuous (fun z : L ↦
            (1 - lam z) * inner ℝ (gA (xCoord z)).1 uStar +
              lam z * inner ℝ (gB (xCoord z)).1 uStar) :=
          ((continuous_const.sub hlam_cont).mul hgsA).add (hlam_cont.mul hgsB)
        have hc2 : Continuous (fun z : L ↦ (1 - lam z ^ 2) * a + lam z ^ 2 * b) :=
          ((continuous_const.sub (hlam_cont.pow 2)).mul continuous_const).add
            ((hlam_cont.pow 2).mul continuous_const)
        exact ((hc1.smul continuous_const).add (hc2.smul continuous_const)).subtype_mk _
      refine ⟨ψ, hψ_cont, fun w ↦ ?_, fun z hz hfix_z ↦ ?_⟩
      · set wL : L := ⟨w.1, hL_closed.frontier_subset w.2⟩
        rcases (hmem_fr_iff w.1).mp w.2 with hwa | hwb
        · have hlam0 : lam wL = 0 := by simp [lam, wL, hwa]
          have hfw_perp : inner ℝ (f w).1 uPerp = a := by
            have h := hAa (xCoord wL); dsimp [yA, gA, xCoord, wL] at h; rwa [hptA_eq w hwa] at h
          change ψVal wL = (f w).1; dsimp [ψVal]; rw [hlam0]
          simp only [sub_zero, one_mul, zero_mul, add_zero, sq, mul_zero]
          dsimp [gA, xCoord, wL]; rw [hptA_eq w hwa, ← hfw_perp, hortho_decomp (f w).1]
        · have hlam1 : lam wL = 1 := by dsimp [lam, wL]; rw [hwb, div_self hba_pos.ne']
          have hfw_perp : inner ℝ (f w).1 uPerp = b := by
            have h := hBb (xCoord wL); dsimp [yB, gB, xCoord, wL] at h; rwa [hptB_eq w hwb] at h
          change ψVal wL = (f w).1; dsimp [ψVal]; rw [hlam1]
          simp only [sub_self, zero_mul, one_mul, zero_add, one_pow]
          dsimp [gB, xCoord, wL]; rw [hptB_eq w hwb, ← hfw_perp, hortho_decomp (f w).1]
      · obtain ⟨hz1, hz2⟩ := (hmem_int_iff z.1).mp hz
        have hlam_pos : 0 < lam z := div_pos (sub_pos.mpr hz1) hba_pos
        have hlam_lt1 : lam z < 1 := (div_lt_one hba_pos).mpr (sub_lt_sub_right hz2 a)
        have hy_eq : inner ℝ z.1 uPerp = a + lam z * (b - a) := by
          dsimp [lam]; rw [div_mul_cancel₀ _ hba_pos.ne']; ring
        have hψ_lt : inner ℝ (ψ z).1 uPerp < inner ℝ z.1 uPerp := by
          change inner ℝ (ψVal z) uPerp < inner ℝ z.1 uPerp; rw [hψVal_perp z, hy_eq]; nlinarith
        rw [congrArg Subtype.val hfix_z] at hψ_lt
        exact lt_irrefl _ hψ_lt
  · rcases hyB_dich with hBa | hBb
    · exfalso
      rcases hfix with ⟨p, hfp⟩
      rcases (hmem_fr_iff p.1).mp p.2 with hpa | hpb
      · have h1 : yA (inner ℝ p.1 uStar) = a := by dsimp [yA, gA]; rw [hptA_eq p hpa, hfp, hpa]
        linarith [hAb (inner ℝ p.1 uStar)]
      · have h1 : yB (inner ℝ p.1 uStar) = b := by dsimp [yB, gB]; rw [hptB_eq p hpb, hfp, hpb]
        linarith [hBa (inner ℝ p.1 uStar)]
    · exact hsame_line b (fun z hz ↦ (((hmem_int_iff z.1).mp hz).2).ne) hAb hBb

/-- Repaired planar convex extension theorem (full closed convex generality, covering both bounded
and unbounded subsets): for **every** closed convex subset $C \subseteq \mathbb{R}^2$, any
continuous boundary self-map $f : \partial C \to \partial C$ admitting at least one fixed point
extends to a continuous self-map $\psi : C \to C$ without fixed points in $\mathrm{int}(C)$. -/
theorem thm1_2_repaired {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (f : frontier C → frontier C) (hf : Continuous f)
    (hfix : ∃ p : frontier C, f p = p) :
    ∃ ψ : C → C,
      Continuous ψ ∧
        (∀ x : frontier C,
          (ψ ⟨x.1, hC_closed.frontier_subset x.2⟩).1 = (f x).1) ∧
        ∀ z : C, z.1 ∈ interior C → ψ z ≠ z := by
  by_cases hint : (interior C).Nonempty
  · by_cases huniv : C = univ
    · subst huniv; rcases hfix with ⟨p, -⟩; exact False.elim (frontier_univ.subset p.2)
    · by_cases hbdd : Bornology.IsBounded C
      · exact thm1_2_repaired_compact (Metric.isCompact_of_isClosed_isBounded hC_closed hbdd)
          hC_conv f hf hfix
      · obtain ⟨o, ho⟩ := hint
        set L : Set E₂ := (· - o) '' C
        have hL_closed : IsClosed L := by
          have heq : L = (addRightHomeomorph o) ⁻¹' C := by
            ext x; simp only [L, mem_image, mem_preimage, addRightHomeomorph,
              Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
            exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← h, sub_add_cancel],
              fun hx ↦ ⟨x + o, hx, add_sub_cancel_right x o⟩⟩
          rw [heq]; exact hC_closed.preimage (addRightHomeomorph o).continuous
        have hL_conv : Convex ℝ L := convex_translate_sub hC_conv o
        have h0_int : (0 : E₂) ∈ interior L := zero_mem_interior_translate_sub ho
        have hL_unbdd : ¬ Bornology.IsBounded L := fun hL_bdd ↦ hbdd (by
          rw [← addRightHomeomorph_image_sub C o]
          obtain ⟨R, hR⟩ := hL_bdd.subset_closedBall (0 : E₂)
          refine (isBounded_closedBall (x := (0 : E₂)) (r := R + ‖o‖)).subset ?_
          rintro _ ⟨x, hx, rfl⟩; rw [mem_closedBall_zero_iff]
          change ‖x + o‖ ≤ R + ‖o‖
          linarith [mem_closedBall_zero_iff.mp (hR hx), norm_add_le x o])
        have hL_ne_univ : L ≠ univ := fun hL_univ ↦ huniv (by
          dsimp [L] at hL_univ
          rw [← addRightHomeomorph_image_sub C o, hL_univ, image_univ,
            (addRightHomeomorph o).surjective.range_eq])
        refine extension_of_ambient_homeomorph (addRightHomeomorph o) hL_closed hC_closed
          (addRightHomeomorph_image_sub C o) (fun f₀ hf₀ hfix₀ ↦ ?_) f hf hfix
        obtain ⟨uStar, huStar_sph, huStar_zero⟩ :=
          exists_unit_gauge_eq_zero hL_closed hL_conv h0_int hL_unbdd
        by_cases hasym : ∃ u ∈ sphere (0 : E₂) 1, gauge L u = 0 ∧ 0 < gauge L (-u)
        · obtain ⟨u, -, hu_zero, hnu_pos⟩ := hasym
          exact extension_of_asymmetric_recession hL_closed hL_conv h0_int hu_zero hnu_pos f₀ hf₀
        · have hsym : ∀ u ∈ sphere (0 : E₂) 1, gauge L u = 0 → gauge L (-u) = 0 :=
            fun u hu hu0 ↦ by
              by_contra hne0
              exact hasym ⟨u, hu, hu0, lt_of_le_of_ne (gauge_nonneg _) (Ne.symm hne0)⟩
          exact extension_of_symmetric_recession hL_closed hL_conv h0_int hL_ne_univ
            huStar_sph huStar_zero hsym f₀ hf₀ hfix₀
  · exact extension_of_interior_eq_empty hC_closed (not_nonempty_iff_eq_empty.mp hint) f hf

end PlanarConvexExtension

/-! ### 5. Concrete Bounded and Unbounded Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The closed planar unit square $[-1, 1] \times [-1, 1] \subseteq \mathbb{R}^2$. -/
def planarUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ z.ofLp 1 ∈ Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `planarUnitSquare`. -/
lemma planarUnitSquare_def :
    planarUnitSquare =
      {z : EuclideanSpace ℝ (Fin 2) | z.ofLp 0 ∈ Icc (-1 : ℝ) 1 ∧ z.ofLp 1 ∈ Icc (-1 : ℝ) 1} := by
  rfl

/-- `planarUnitSquare` is closed in $\mathbb{R}^2$. -/
theorem isClosed_planarUnitSquare : IsClosed planarUnitSquare :=
  (isClosed_Icc.preimage ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).inter
    (isClosed_Icc.preimage ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))

/-- `planarUnitSquare` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_planarUnitSquare : Bornology.IsBounded planarUnitSquare := by
  refine (isBounded_closedBall (x := (0 : E₂)) (r := 2)).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 ≤ 2 ^ 2 := by rw [← planar_norm_sq]; nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- `planarUnitSquare` is compact in $\mathbb{R}^2$. -/
theorem isCompact_planarUnitSquare : IsCompact planarUnitSquare :=
  Metric.isCompact_of_isClosed_isBounded isClosed_planarUnitSquare isBounded_planarUnitSquare

/-- `planarUnitSquare` is convex in $\mathbb{R}^2$. -/
theorem convex_planarUnitSquare : Convex ℝ planarUnitSquare := fun _ hx _ hy _ _ ha hb hab ↦
  ⟨convex_Icc (-1 : ℝ) 1 hx.1 hy.1 ha hb hab, convex_Icc (-1 : ℝ) 1 hx.2 hy.2 ha hb hab⟩

/-- The origin $0$ lies in the interior of `planarUnitSquare`. -/
theorem zero_mem_interior_planarUnitSquare :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior planarUnitSquare := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds 0 zero_lt_one)
    fun z hz ↦ ?_)
  have hlt : ‖z‖ ^ 2 < 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  rw [← planar_norm_sq] at hlt
  exact ⟨⟨by nlinarith [sq_nonneg (z.ofLp 1)], by nlinarith [sq_nonneg (z.ofLp 1)]⟩,
    ⟨by nlinarith [sq_nonneg (z.ofLp 0)], by nlinarith [sq_nonneg (z.ofLp 0)]⟩⟩

/-- `(1, 0)` lies on `frontier planarUnitSquare`. -/
lemma planarUnitVec_mem_frontier_planarUnitSquare :
    planarUnitVec ∈ frontier planarUnitSquare := by
  rw [frontier, isClosed_planarUnitSquare.closure_eq]
  refine ⟨by simp [planarUnitSquare], fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hmem : (1 + δ / 2) • planarUnitVec ∈ ball planarUnitVec δ := by
    rw [mem_ball, dist_eq_norm]
    have hdiff : (1 + δ / 2) • planarUnitVec - planarUnitVec = (δ / 2) • planarUnitVec := by module
    rw [hdiff, norm_smul, Real.norm_of_nonneg (half_pos hδ).le, norm_planarUnitVec, mul_one]
    exact half_lt_self hδ
  have hsq := (hball hmem).1.2
  simp only [PiLp.smul_apply, smul_eq_mul, planarUnitVec_ofLp_zero, mul_one] at hsq; linarith

/-- Non-vacuity witness for `cor1_1_repaired` on the non-circular polygonal star body
`planarUnitSquare` centered at $0$. -/
theorem cor1_1_repaired_planarUnitSquare_nonvacuous :
    ∃ hSq : Convex.IsStarBody ((· - (0 : EuclideanSpace ℝ (Fin 2))) '' planarUnitSquare),
      (∃ p : frontier planarUnitSquare,
        (id : frontier planarUnitSquare → frontier planarUnitSquare) p = p) ∧
      ∃ ξ : planarUnitSquare → planarUnitSquare, Continuous ξ ∧
        (∀ x : frontier planarUnitSquare,
          (ξ ⟨x.1, (isClosed_of_translate_isStarBody hSq).frontier_subset x.2⟩).1 = x.1) ∧
        ∀ z : planarUnitSquare, z.1 ∈ interior planarUnitSquare → ξ z ≠ z :=
  have himg : ((· - (0 : E₂)) '' planarUnitSquare) = planarUnitSquare := by ext x; simp
  have hSq : Convex.IsStarBody ((· - (0 : E₂)) '' planarUnitSquare) := himg.symm ▸
    isStarBody_of_isCompact_convex isCompact_planarUnitSquare convex_planarUnitSquare
      zero_mem_interior_planarUnitSquare
  let hfix : ∃ p : frontier planarUnitSquare,
      (id : frontier planarUnitSquare → frontier planarUnitSquare) p = p :=
    ⟨⟨planarUnitVec, planarUnitVec_mem_frontier_planarUnitSquare⟩, rfl⟩
  ⟨hSq, hfix, cor1_1_repaired hSq id continuous_id hfix⟩

/-- Bounded polygonal non-vacuity witness for `thm1_2_repaired` on `planarUnitSquare`. -/
theorem thm1_2_repaired_bounded_nonvacuous :
    IsClosed planarUnitSquare ∧ Convex ℝ planarUnitSquare ∧
      Bornology.IsBounded planarUnitSquare ∧ (interior planarUnitSquare).Nonempty ∧
      (∃ p : frontier planarUnitSquare,
        (id : frontier planarUnitSquare → frontier planarUnitSquare) p = p) ∧
      ∃ ψ : planarUnitSquare → planarUnitSquare, Continuous ψ ∧
        (∀ x : frontier planarUnitSquare,
          (ψ ⟨x.1, isClosed_planarUnitSquare.frontier_subset x.2⟩).1 = x.1) ∧
        ∀ z : planarUnitSquare, z.1 ∈ interior planarUnitSquare → ψ z ≠ z :=
  let hfix : ∃ p : frontier planarUnitSquare,
      (id : frontier planarUnitSquare → frontier planarUnitSquare) p = p :=
    ⟨⟨planarUnitVec, planarUnitVec_mem_frontier_planarUnitSquare⟩, rfl⟩
  ⟨isClosed_planarUnitSquare, convex_planarUnitSquare, isBounded_planarUnitSquare,
    ⟨0, zero_mem_interior_planarUnitSquare⟩, hfix,
    thm1_2_repaired isClosed_planarUnitSquare convex_planarUnitSquare id continuous_id hfix⟩

/-- The closed upper half-plane $\{z \in \mathbb{R}^2 \mid 0 \le z_1\}$. -/
def planarUpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z.ofLp 1}

/-- Definitional unfolding of `planarUpperHalfPlane`. -/
lemma planarUpperHalfPlane_def :
    planarUpperHalfPlane = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z.ofLp 1} := by rfl

/-- `planarUpperHalfPlane` is closed in $\mathbb{R}^2$. -/
theorem isClosed_planarUpperHalfPlane : IsClosed planarUpperHalfPlane :=
  isClosed_Ici.preimage ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))

/-- `planarUpperHalfPlane` is convex in $\mathbb{R}^2$. -/
theorem convex_planarUpperHalfPlane : Convex ℝ planarUpperHalfPlane :=
  fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- `planarUpperHalfPlane` is unbounded in $\mathbb{R}^2$. -/
theorem not_isBounded_planarUpperHalfPlane : ¬ Bornology.IsBounded planarUpperHalfPlane := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E₂)
  let t : ℝ := max 1 (R + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left 1 (R + 1))
  let v : E₂ := WithLp.toLp 2 ![0, t]
  have hv_le : ‖v‖ ≤ R := mem_closedBall_zero_iff.mp (hR (show 0 ≤ t from ht_pos.le))
  have hv_norm : ‖v‖ = t := (sq_eq_sq₀ (norm_nonneg v) ht_pos.le).mp
    (by rw [← planar_norm_sq]; change (0 : ℝ) ^ 2 + t ^ 2 = t ^ 2; ring)
  linarith [le_max_right 1 (R + 1)]

/-- `planarUpperHalfPlane` has nonempty interior in $\mathbb{R}^2$. -/
theorem interior_planarUpperHalfPlane_nonempty : (interior planarUpperHalfPlane).Nonempty := by
  let q : E₂ := WithLp.toLp 2 ![0, 1]
  refine ⟨q, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds q zero_lt_one)
    fun z hz ↦ ?_)⟩
  have hn : ‖z - q‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
  have hlt : ‖z - q‖ ^ 2 < 1 := by nlinarith [norm_nonneg (z - q)]
  rw [← planar_norm_sq] at hlt
  have hq0 : (z - q).ofLp 0 = z.ofLp 0 - 0 := rfl
  have hq1 : (z - q).ofLp 1 = z.ofLp 1 - 1 := rfl
  rw [hq0, hq1] at hlt; change 0 ≤ z.ofLp 1; nlinarith [sq_nonneg (z.ofLp 0)]

/-- The origin $0$ lies on `frontier planarUpperHalfPlane`. -/
lemma zero_mem_frontier_planarUpperHalfPlane :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier planarUpperHalfPlane := by
  rw [frontier, isClosed_planarUpperHalfPlane.closure_eq]
  refine ⟨by simp [planarUpperHalfPlane], fun hint ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let w : E₂ := WithLp.toLp 2 ![0, -(δ / 2)]
  have hw_ball : w ∈ ball (0 : E₂) δ := by
    rw [mem_ball_zero_iff]
    have hsq : ‖w‖ ^ 2 = (δ / 2) ^ 2 := by
      rw [← planar_norm_sq]; change (0 : ℝ) ^ 2 + (-(δ / 2)) ^ 2 = (δ / 2) ^ 2; ring
    rw [(sq_eq_sq₀ (norm_nonneg w) (half_pos hδ).le).mp hsq]; exact half_lt_self hδ
  have hw_ge : 0 ≤ -(δ / 2) := hball hw_ball; linarith

/-- Unbounded half-plane non-vacuity witness for `thm1_2_repaired` on `planarUpperHalfPlane`. -/
theorem thm1_2_repaired_unbounded_nonvacuous :
    IsClosed planarUpperHalfPlane ∧ Convex ℝ planarUpperHalfPlane ∧
      ¬ Bornology.IsBounded planarUpperHalfPlane ∧ (interior planarUpperHalfPlane).Nonempty ∧
      (∃ p : frontier planarUpperHalfPlane,
        (id : frontier planarUpperHalfPlane → frontier planarUpperHalfPlane) p = p) ∧
      ∃ ψ : planarUpperHalfPlane → planarUpperHalfPlane, Continuous ψ ∧
        (∀ x : frontier planarUpperHalfPlane,
          (ψ ⟨x.1, isClosed_planarUpperHalfPlane.frontier_subset x.2⟩).1 = x.1) ∧
        ∀ z : planarUpperHalfPlane, z.1 ∈ interior planarUpperHalfPlane → ψ z ≠ z :=
  let hfix : ∃ p : frontier planarUpperHalfPlane,
      (id : frontier planarUpperHalfPlane → frontier planarUpperHalfPlane) p = p :=
    ⟨⟨0, zero_mem_frontier_planarUpperHalfPlane⟩, rfl⟩
  ⟨isClosed_planarUpperHalfPlane, convex_planarUpperHalfPlane, not_isBounded_planarUpperHalfPlane,
    interior_planarUpperHalfPlane_nonempty, hfix,
    thm1_2_repaired isClosed_planarUpperHalfPlane convex_planarUpperHalfPlane id continuous_id hfix⟩

end NonVacuityWitnesses

end Papers.arxiv_1907_02682
