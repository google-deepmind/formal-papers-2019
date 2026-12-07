module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262 (v4),
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12262.FacetCoordinates

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Difference-Body Interior Identities and Local Halfspace Characterization of Faces

Formalization of Lemmas 5.1–5.4 of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex
domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms:
- Difference-set interior identities (`interior_sub_interior_eq_of_convex`,
  `interior_sub_interior_eq`, `intrinsicInterior_sub_subset_interior_sub`).
- Polytope face intersection with affine hulls (`inter_affineSpan_eq_of_isFace`,
  `eq_of_isFacet_subset_isFacet`).
- Local halfspace characterizations of polytopes near compact subsets of the relative interior of
  a facet or subfacet (`exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet`,
  `exists_open_nhds_inter_halfspace_subset_of_isFacet`,
  `exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet`,
  `exists_open_nhds_inter_halfspaces_subset_of_isSubfacet`).

## Main declarations

- `Papers.arxiv_1904_12262.interior_sub_interior_eq`
- `Papers.arxiv_1904_12262.intrinsicInterior_sub_subset_interior_sub`
- `Papers.arxiv_1904_12262.inter_affineSpan_eq_of_isFace`
- `Papers.arxiv_1904_12262.eq_of_isFacet_subset_isFacet`
- `Papers.arxiv_1904_12262.exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet`
- `Papers.arxiv_1904_12262.exists_open_nhds_inter_halfspace_subset_of_isFacet`
- `Papers.arxiv_1904_12262.exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet`
- `Papers.arxiv_1904_12262.exists_open_nhds_inter_halfspaces_subset_of_isSubfacet`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 5.1–5.2 (lines
1704–1815, Lemmas 5.1–5.4).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Difference-set interior identities (Lemmas 5.1 and 5.2) -/

section DifferenceInteriors

/-- For any convex set `A` with nonempty interior, `interior A - interior A = interior A - A` and
`interior A - A = interior (A - A)`. -/
theorem interior_sub_interior_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Convex ℝ A) (hint : (interior A).Nonempty) :
    interior A - interior A = interior A - A ∧ interior A - A = interior (A - A) := by
  have hsub₁ : interior A - interior A ⊆ interior A - A :=
    Set.sub_subset_sub Subset.rfl interior_subset
  have hsub₂ : interior A - A ⊆ interior (A - A) :=
    interior_maximal (Set.sub_subset_sub interior_subset Subset.rfl) isOpen_interior.sub_right
  have hsub₃ : interior (A - A) ⊆ interior A - interior A := by
    intro h hh
    have hcont : Continuous fun ε : ℝ ↦ h + ε • h := by fun_prop
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, h + ε • h ∈ interior (A - A) :=
      nhdsWithin_le_nhds (hcont.tendsto' 0 h (by simp) (isOpen_interior.mem_nhds hh))
    obtain ⟨ε, hε_mem, hε_pos⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    change 0 < ε at hε_pos
    obtain ⟨y, hyA, x, hxA, hyx⟩ := Set.mem_sub.mp (interior_subset hε_mem)
    obtain ⟨a, ha_int⟩ := hint
    have h1ε_pos : 0 < 1 + ε := by linarith
    let lam : ℝ := (1 + ε)⁻¹
    have hlam_pos : 0 < lam := inv_pos.mpr h1ε_pos
    have h1mlam_pos : 0 < 1 - lam := by
      rw [sub_pos]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    let x' : E := lam • x + (1 - lam) • a
    let y' : E := lam • y + (1 - lam) • a
    have hx'_int : x' ∈ interior A :=
      hA.combo_self_interior_mem_interior hxA ha_int hlam_pos.le h1mlam_pos (add_sub_cancel lam 1)
    have hy'_int : y' ∈ interior A :=
      hA.combo_self_interior_mem_interior hyA ha_int hlam_pos.le h1mlam_pos (add_sub_cancel lam 1)
    refine Set.mem_sub.mpr ⟨y', hy'_int, x', hx'_int, ?_⟩
    calc y' - x'
        = lam • (y - x) := by dsimp [x', y']; rw [add_sub_add_right_eq_sub, ← smul_sub]
      _ = (1 + ε)⁻¹ • ((1 + ε) • h) := by
          rw [hyx, show h + ε • h = (1 + ε) • h by rw [add_smul, one_smul]]
      _ = h := inv_smul_smul₀ h1ε_pos.ne' h
  exact ⟨Subset.antisymm hsub₁ (hsub₂.trans hsub₃),
    Subset.antisymm hsub₂ (hsub₃.trans hsub₁)⟩

/-- For a convex polytope `A` with nonempty interior, `interior A - interior A = interior A - A`
and `interior A - A = interior (A - A)`. -/
theorem interior_sub_interior_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty) :
    interior A - interior A = interior A - A ∧ interior A - A = interior (A - A) :=
  interior_sub_interior_eq_of_convex hA.convex hint

/-- For a convex polytope `A` with nonempty interior and a facet `F` of `A`,
`intrinsicInterior ℝ (F - F) ⊆ interior (A - A)`. -/
theorem intrinsicInterior_sub_subset_interior_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A F : Set E} (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty)
    (hF : Convex.IsFacet A F) :
    intrinsicInterior ℝ (F - F) ⊆ interior (A - A) := by
  obtain ⟨h1, h2⟩ := interior_sub_interior_eq hA hint
  rw [← h2, ← h1]
  intro h hh
  obtain ⟨p₀, hp₀⟩ := hF.nonempty
  have h0_aff : (0 : E) ∈ affineSpan ℝ (F - F) :=
    subset_affineSpan ℝ (F - F) ⟨p₀, hp₀, p₀, hp₀, sub_self p₀⟩
  have hh_aff : h ∈ affineSpan ℝ (F - F) :=
    subset_affineSpan ℝ (F - F) (intrinsicInterior_subset hh)
  have hdir : h ∈ (affineSpan ℝ (F - F)).direction := by
    simpa using AffineSubspace.vsub_mem_direction hh_aff h0_aff
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, h + ε • h ∈ F - F :=
    nhdsWithin_le_nhds (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hh hdir)
  obtain ⟨ε, hε_mem, hε_pos⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  change 0 < ε at hε_pos
  obtain ⟨y, hyF, x, hxF, hyx⟩ := Set.mem_sub.mp hε_mem
  obtain ⟨a, ha_int⟩ := hint
  have h1ε_pos : 0 < 1 + ε := by linarith
  let lam : ℝ := (1 + ε)⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr h1ε_pos
  have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  let x' : E := lam • x + (1 - lam) • a
  let y' : E := lam • y + (1 - lam) • a
  have hx'_int : x' ∈ interior A :=
    hA.convex.combo_self_interior_mem_interior (hF.isFace.subset hxF) ha_int hlam_pos.le
      h1mlam_pos (add_sub_cancel lam 1)
  have hy'_int : y' ∈ interior A :=
    hA.convex.combo_self_interior_mem_interior (hF.isFace.subset hyF) ha_int hlam_pos.le
      h1mlam_pos (add_sub_cancel lam 1)
  refine Set.mem_sub.mpr ⟨y', hy'_int, x', hx'_int, ?_⟩
  calc y' - x'
      = lam • (y - x) := by dsimp [x', y']; rw [add_sub_add_right_eq_sub, ← smul_sub]
    _ = (1 + ε)⁻¹ • ((1 + ε) • h) := by
        rw [hyx, show h + ε • h = (1 + ε) • h by rw [add_smul, one_smul]]
    _ = h := inv_smul_smul₀ h1ε_pos.ne' h

end DifferenceInteriors

/-! ### 2. Local halfspace characterizations near relative interiors (Lemmas 5.3 and 5.4) -/

section LocalHalfspaces

/-- Any nonempty face `G` of a polytope `A` equals `A ∩ affineSpan ℝ G`. -/
theorem inter_affineSpan_eq_of_isFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A G : Set E} (hA : Convex.IsPolytope A) (hG : Convex.IsFace A G)
    (hGne : G.Nonempty) : A ∩ (affineSpan ℝ G : Set E) = G := by
  refine Subset.antisymm ?_ (Set.subset_inter hG.subset (subset_affineSpan ℝ G))
  rintro z ⟨hzA, hzAff⟩
  have hGconv : Convex ℝ G := (hA.of_isFace hG).convex
  obtain ⟨p, hp⟩ := (intrinsicInterior_nonempty hGconv).mpr hGne
  have hpAff : p ∈ affineSpan ℝ G := subset_affineSpan ℝ G (intrinsicInterior_subset hp)
  have hdir : p - z ∈ (affineSpan ℝ G).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hpAff hzAff
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, p + η • (p - z) ∈ G :=
    nhdsWithin_le_nhds (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp hdir)
  obtain ⟨η, hqG, hη⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  change 0 < η at hη
  have h1η : 0 < 1 + η := by linarith
  let t : ℝ := η / (1 + η)
  have ht_pos : 0 < t := div_pos hη h1η
  have ht_lt : t < 1 := (div_lt_one h1η).mpr (by linarith)
  have h1mt : 1 - t = (1 + η)⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hinner : p + (η • p - η • z) + η • z = (1 + η) • p := by
    rw [add_assoc, sub_add_cancel, add_smul, one_smul]
  have hcomb : (1 - t) • (p + η • (p - z)) + t • z = p := by
    rw [h1mt, show t = (1 + η)⁻¹ * η by dsimp [t]; ring, mul_smul, ← smul_add, smul_sub, hinner,
      inv_smul_smul₀ h1η.ne']
  exact hG.mem_right_of_open_combo (hG.subset hqG) hzA ⟨ht_pos, ht_lt⟩
    (hcomb.symm ▸ intrinsicInterior_subset hp)

/-- Two facets `F, F'` of a polytope `A` satisfying `F ⊆ F'` coincide. -/
theorem eq_of_isFacet_subset_isFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A F F' : Set E} (hA : Convex.IsPolytope A) (hF : Convex.IsFacet A F)
    (hF' : Convex.IsFacet A F') (hsub : F ⊆ F') : F = F' := by
  have hdir_eq : (affineSpan ℝ F).direction = (affineSpan ℝ F').direction := by
    apply Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_mono ℝ hsub))
    rw [direction_affineSpan, direction_affineSpan]
    have h1 := hF.finrank_vectorSpan
    have h2 := hF'.finrank_vectorSpan
    omega
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  have haff_eq : (affineSpan ℝ F : Set E) = (affineSpan ℝ F' : Set E) := by
    refine Subset.antisymm ?_ ?_ <;> intro z hz
    · have hv : z -ᵥ x₀ ∈ (affineSpan ℝ F').direction :=
        hdir_eq ▸ AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ F hx₀)
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ F' (hsub hx₀))
    · have hv : z -ᵥ x₀ ∈ (affineSpan ℝ F).direction :=
        hdir_eq.symm ▸ AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ F' (hsub hx₀))
      simpa using AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ F hx₀)
  calc F = A ∩ (affineSpan ℝ F : Set E) :=
        (inter_affineSpan_eq_of_isFace hA hF.isFace hF.nonempty).symm
    _ = A ∩ (affineSpan ℝ F' : Set E) := by rw [haff_eq]
    _ = F' := inter_affineSpan_eq_of_isFace hA hF'.isFace hF'.nonempty

/-- For a convex polytope `A` with nonempty interior, a facet `F` of `A`, and a compact subset
`E ⊆ intrinsicInterior ℝ F`, there exists an open neighborhood `V` of `E` such that
`V ∩ facetSupportHalfspace A F ⊆ A`. -/
theorem exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet {d : ℕ}
    {A F E : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex.IsPolytope A)
    (hint : (interior A).Nonempty) (hF : Convex.IsFacet A F) (hE_cpt : IsCompact E)
    (hE_sub : E ⊆ intrinsicInterior ℝ F) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen V ∧ E ⊆ V ∧ V ∩ facetSupportHalfspace A F ⊆ A := by
  classical
  obtain ⟨u, c, hspec, hA_eq⟩ := hA.eq_iInter_facet_halfspace hint
  have : Finite {F' : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet A F'} :=
    hA.finite_facets.to_subtype
  let V₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ (F' : {F' // Convex.IsFacet A F'}) (_ : F'.1 ≠ F), {z | ⟪z, u F'⟫ < c F'}
  have hV₀_open : IsOpen V₀ := isOpen_iInter_of_finite fun F' ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hEV₀ : E ⊆ V₀ := by
    intro x hxE
    have hx_rel : x ∈ intrinsicInterior ℝ F := hE_sub hxE
    have hxA : x ∈ A := hF.isFace.subset (intrinsicInterior_subset hx_rel)
    refine Set.mem_iInter.mpr fun F' ↦ Set.mem_iInter.mpr fun hne ↦ ?_
    have hle : ⟪x, u F'⟫ ≤ c F' := by
      have hx_inter : x ∈ ⋂ G : {G // Convex.IsFacet A G}, {z | ⟪z, u G⟫ ≤ c G} := hA_eq ▸ hxA
      exact Set.mem_iInter.mp hx_inter F'
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    obtain ⟨y₀, hy₀⟩ := F'.2.nonempty
    have hxF' : x ∈ F'.1 := by
      rw [(hspec F').2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hxA, fun w hwA ↦ heq.symm ▸ (hspec F').2.2.2 y₀ hy₀ ▸
        ((hspec F').2.1 hy₀).2 w hwA⟩
    have hmin : F = Convex.minimalFace A x :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hA hF.isFace hxA).mpr hx_rel
    have hFF' : F ⊆ F'.1 := hmin ▸ Convex.minimalFace_subset F'.2.isFace hxF'
    exact (eq_of_isFacet_subset_isFacet hA hF F'.2 hFF').symm
  obtain ⟨r, hr, hth⟩ := hE_cpt.exists_thickening_subset_open hV₀_open hEV₀
  refine ⟨Metric.thickening r E, Metric.isOpen_thickening, Metric.self_subset_thickening hr E, ?_⟩
  rintro z ⟨hzV, hzH⟩
  rw [hA_eq, Set.mem_iInter]
  intro F'
  by_cases hEq : F'.1 = F
  · obtain ⟨y₀, hy₀⟩ := F'.2.nonempty
    rw [← (hspec F').2.2.2 y₀ hy₀]
    exact (mem_facetSupportHalfspace_iff.mp hzH) (u F') (hEq ▸ (hspec F').2.1) y₀ (hEq ▸ hy₀)
  · exact le_of_lt (Set.mem_ofPred_eq.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hth hzV) F') hEq))

/-- Explicit outward-normal halfspace form of
`exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet`. -/
theorem exists_open_nhds_inter_halfspace_subset_of_isFacet {d : ℕ}
    {A F E : Set (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty) (hF : Convex.IsFacet A F)
    (hξ_norm : ‖ξ‖ = 1) (hξ_mem : ξ ∈ Convex.normalCone A F) (hc : ∀ y ∈ F, ⟪y, ξ⟫ = c)
    (hE_cpt : IsCompact E) (hE_sub : E ⊆ intrinsicInterior ℝ F) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen V ∧ E ⊆ V ∧ V ∩ {z | ⟪z, ξ⟫ ≤ c} ⊆ A := by
  rw [← (facetSupportHalfspace_eq_halfspace hA hint hF hξ_norm hξ_mem hc).1]
  exact exists_open_nhds_inter_facetSupportHalfspace_subset_of_isFacet hA hint hF hE_cpt hE_sub

/-- For a convex polytope `A` with nonempty interior, a subfacet `G` of `A` equal to the
intersection of two distinct facets `F₁, F₂` of `A`, and a compact subset
`E ⊆ intrinsicInterior ℝ G`, there exists an open neighborhood `V` of `E` such that
`V ∩ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂ ⊆ A`. -/
theorem exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet {d : ℕ}
    {A G F₁ F₂ E : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex.IsPolytope A)
    (hint : (interior A).Nonempty) (hG : Convex.IsSubfacet A G)
    (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂) (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂)
    (hE_cpt : IsCompact E) (hE_sub : E ⊆ intrinsicInterior ℝ G) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ E ⊆ V ∧
      V ∩ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂ ⊆ A := by
  classical
  obtain ⟨F₁', F₂', _, _, _, _, _, _, huniq⟩ := hG.diamond_property hA hint
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hGF₂ : G ⊆ F₂ := hG_eq ▸ Set.inter_subset_right
  have hall_two : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F → G ⊆ F → F = F₁ ∨ F = F₂ := by
    intro F hF hGF
    rcases huniq F₁ hF₁ hGF₁ with rfl | rfl <;> rcases huniq F₂ hF₂ hGF₂ with h2 | h2
    · exact (hne h2.symm).elim
    · rcases huniq F hF hGF with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h2.symm
    · rcases huniq F hF hGF with rfl | rfl
      · exact Or.inr h2.symm
      · exact Or.inl rfl
    · exact (hne h2.symm).elim
  obtain ⟨u, c, hspec, hA_eq⟩ := hA.eq_iInter_facet_halfspace hint
  have : Finite {F' : Set (EuclideanSpace ℝ (Fin d)) // Convex.IsFacet A F'} :=
    hA.finite_facets.to_subtype
  let V₀ : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ (F' : {F' // Convex.IsFacet A F'}) (_ : F'.1 ≠ F₁ ∧ F'.1 ≠ F₂), {z | ⟪z, u F'⟫ < c F'}
  have hV₀_open : IsOpen V₀ := isOpen_iInter_of_finite fun F' ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hEV₀ : E ⊆ V₀ := by
    intro x hxE
    have hx_rel : x ∈ intrinsicInterior ℝ G := hE_sub hxE
    have hxA : x ∈ A := hG.isFace.subset (intrinsicInterior_subset hx_rel)
    refine Set.mem_iInter.mpr fun F' ↦ Set.mem_iInter.mpr fun ⟨hne₁, hne₂⟩ ↦ ?_
    have hle : ⟪x, u F'⟫ ≤ c F' := by
      have hx_inter : x ∈ ⋂ H : {H // Convex.IsFacet A H}, {z | ⟪z, u H⟫ ≤ c H} := hA_eq ▸ hxA
      exact Set.mem_iInter.mp hx_inter F'
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨y₀, hy₀⟩ := F'.2.nonempty
    have hxF' : x ∈ F'.1 := by
      rw [(hspec F').2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hxA, fun w hwA ↦ heq.symm ▸ (hspec F').2.2.2 y₀ hy₀ ▸
        ((hspec F').2.1 hy₀).2 w hwA⟩
    have hmin : G = Convex.minimalFace A x :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hA hG.isFace hxA).mpr hx_rel
    have hGF' : G ⊆ F'.1 := hmin ▸ Convex.minimalFace_subset F'.2.isFace hxF'
    exact (hall_two F'.1 F'.2 hGF').elim hne₁ hne₂
  obtain ⟨r, hr, hth⟩ := hE_cpt.exists_thickening_subset_open hV₀_open hEV₀
  refine ⟨Metric.thickening r E, Metric.isOpen_thickening, Metric.self_subset_thickening hr E, ?_⟩
  rintro z ⟨⟨hzV, hzH₁⟩, hzH₂⟩
  rw [hA_eq, Set.mem_iInter]
  intro F'
  by_cases h1 : F'.1 = F₁
  · obtain ⟨y₀, hy₀⟩ := F'.2.nonempty
    rw [← (hspec F').2.2.2 y₀ hy₀]
    exact (mem_facetSupportHalfspace_iff.mp hzH₁) (u F') (h1 ▸ (hspec F').2.1) y₀ (h1 ▸ hy₀)
  · by_cases h2 : F'.1 = F₂
    · obtain ⟨y₀, hy₀⟩ := F'.2.nonempty
      rw [← (hspec F').2.2.2 y₀ hy₀]
      exact (mem_facetSupportHalfspace_iff.mp hzH₂) (u F') (h2 ▸ (hspec F').2.1) y₀ (h2 ▸ hy₀)
    · exact le_of_lt
        (Set.mem_ofPred_eq.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hth hzV) F') ⟨h1, h2⟩))

/-- Explicit outward-normal halfspace form of
`exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet`. -/
theorem exists_open_nhds_inter_halfspaces_subset_of_isSubfacet {d : ℕ}
    {A G F₁ F₂ E : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : ℝ} (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂)
    (hξ₁_norm : ‖ξ₁‖ = 1) (hξ₁_mem : ξ₁ ∈ Convex.normalCone A F₁) (hc₁ : ∀ y ∈ F₁, ⟪y, ξ₁⟫ = c₁)
    (hξ₂_norm : ‖ξ₂‖ = 1) (hξ₂_mem : ξ₂ ∈ Convex.normalCone A F₂) (hc₂ : ∀ y ∈ F₂, ⟪y, ξ₂⟫ = c₂)
    (hE_cpt : IsCompact E) (hE_sub : E ⊆ intrinsicInterior ℝ G) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ E ⊆ V ∧
      V ∩ {z | ⟪z, ξ₁⟫ ≤ c₁} ∩ {z | ⟪z, ξ₂⟫ ≤ c₂} ⊆ A := by
  rw [← (facetSupportHalfspace_eq_halfspace hA hint hF₁ hξ₁_norm hξ₁_mem hc₁).1,
    ← (facetSupportHalfspace_eq_halfspace hA hint hF₂ hξ₂_norm hξ₂_mem hc₂).1]
  exact exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet hA hint hG hF₁ hF₂ hne
    hG_eq hE_cpt hE_sub

end LocalHalfspaces

end Papers.arxiv_1904_12262
