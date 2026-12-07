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

public import Mathlib.MeasureTheory.Group.Convolution
public import Papers.arxiv_1904_12262.FacetAsymptotics

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facet Covering and Subfacet Wedge Estimates

Formalization of Sections 5.5–5.7 (Lemmas 5.7, 5.8, and 5.9) of Nir Lev and Máté Matolcsi,
*The Fuglede conjecture for convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under
standard Lean axioms:
- Neighborhood separation of translates meeting a compact subset of a facet's relative interior
  with opposite exterior normal (`exists_nhds_disjoint_vadd_of_opposite_normal`).
- Facet covering lower bound: if $\mathbf{1}_A * \mu \ge 1$ a.e. on $A$ and $= 0$ a.e. on $B$
  for polytopes $A, B$ with disjoint interiors sharing a facet $F$, then
  $\mathbf{1}_F * \mu' \ge 1$ a.e. on $F$ with respect to $(d-1)$-dimensional Hausdorff measure,
  where $\mu' = \mu\lfloor_{\mathrm{relint}(F - F)}$
  (`one_le_indicatorConv_facet_of_disjoint_interior`,
  `measure_le_conv_facet_of_disjoint_interior`).
- Subfacet dihedral wedge asymptotic: if $\mathbf{1}_G * \mu \ge 1$ a.e. on a subfacet $G$ with
  $\mathrm{supp}(\mu) \subseteq G - G$, then the fraction of $Q_\delta$ where
  $\mathbf{1}_A * \mu < 1 - \eta$ tends to $0$ as $\delta \to 0^+$
  (`tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero`,
  `tendsto_subfacet_wedge_halfspaces_indicatorConv_lt_div_volumeReal_zero`).

## Main declarations

- `Papers.arxiv_1904_12262.exists_nhds_disjoint_vadd_of_opposite_normal`
- `Papers.arxiv_1904_12262.one_le_indicatorConv_facet_of_disjoint_interior`
- `Papers.arxiv_1904_12262.measure_le_conv_facet_of_disjoint_interior`
- `Papers.arxiv_1904_12262.tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero`
- `Papers.arxiv_1904_12262.tendsto_subfacet_wedge_halfspaces_indicatorConv_lt_div_volumeReal_zero`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Sections 5.5–5.7 (lines
2023–2311, Lemmas 5.7–5.9).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Auxiliary coordinate, Riesz, and measure-theoretic lemmas -/

section Helpers

private lemma unit_riesz_of_strongDual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : StrongDual ℝ E} (hf : f ≠ 0) :
    ∃ ξ : E, ‖ξ‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ ∀ z : E, ⟪z, ξ⟫ = r * f z := by
  let v : E := (InnerProductSpace.toDual ℝ E).symm f
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf <| by
    simpa [v, hv0] using ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ‖v‖⁻¹, inv_pos.mpr hv_pos, fun z ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  · rw [real_inner_smul_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]

private lemma iInter_thickening_nat_inv_eq {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsClosed K) : (⋂ n : ℕ, Metric.thickening (1 / ((n : ℝ) + 1)) K) = K := by
  refine Subset.antisymm (fun x hx ↦ ?_) (Set.subset_iInter fun n ↦
    Metric.self_subset_thickening (by positivity) K)
  by_cases hKne : K.Nonempty
  · rw [← hK.closure_eq, Metric.mem_closure_iff_infDist_zero hKne]
    refine le_antisymm ?_ Metric.infDist_nonneg
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) fun n ↦ ?_
    obtain ⟨y, hyK, hdist⟩ := Metric.mem_thickening_iff.mp (Set.mem_iInter.mp hx n)
    exact (Metric.infDist_le_dist_of_mem hyK).trans hdist.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne] at hx ⊢
    simpa using Set.mem_iInter.mp hx 0

private lemma map_comap_eq_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) {μ : Measure β} (hsupp : μ (Set.range f)ᶜ = 0) :
    (μ.comap f).map f = μ := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    Measure.comap_apply f hf.injective (fun _ h ↦ hf.measurableSet_image.mpr h) μ
      (hf.measurable hs),
    Set.image_preimage_eq_inter_range]
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : s ⊆ (s ∩ Set.range f) ∪ (Set.range f)ᶜ := fun x hx ↦ by
    by_cases hx' : x ∈ Set.range f <;> simp [hx, hx']
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hsupp, add_zero]))

private lemma vectorSpan_eq_top_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hint : (interior A).Nonempty) : vectorSpan ℝ A = ⊤ := by
  refine top_unique ?_
  have h1 : vectorSpan ℝ (interior A) = ⊤ := by
    rw [← direction_affineSpan, isOpen_interior.affineSpan_eq_top hint,
      AffineSubspace.direction_top]
  exact h1.symm ▸ vectorSpan_mono ℝ interior_subset

private lemma exists_unit_normal_separating_of_disjoint_interior {d : ℕ}
    {A B F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hB : Convex.IsPolytope B) (hB_int : (interior B).Nonempty)
    (hdisj : Disjoint (interior A) (interior B))
    (hFA : Convex.IsFacet A F) (hFB : Convex.IsFacet B F) :
    ∃ (ξ : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖ξ‖ = 1 ∧ ξ ∈ Convex.normalCone A F ∧ -ξ ∈ Convex.normalCone B F ∧
        (∀ y ∈ F, ⟪y, ξ⟫ = c) := by
  obtain ⟨f, u, hf_ne, hfA, hfB_int⟩ :=
    geometric_hahn_banach_of_nonempty_interior hA.convex hB.convex.interior hdisj hA_int hB_int
  have hfB : ∀ b ∈ B, u ≤ f b := fun b hb ↦ by
    have hcl := hB.convex.closure_interior_eq_closure_of_nonempty_interior hB_int
    have hsub : interior B ⊆ {z : EuclideanSpace ℝ (Fin d) | u ≤ f z} := fun z hz ↦ hfB_int z hz
    exact closure_minimal hsub (isClosed_le continuous_const f.continuous)
      (hcl.symm ▸ subset_closure hb)
  obtain ⟨ξ, hξ_norm, r, hr_pos, hξ_eq⟩ := unit_riesz_of_strongDual hf_ne
  refine ⟨ξ, r * u, hξ_norm, ?_, ?_, fun y hy ↦ ?_⟩
  · refine Convex.mem_normalCone_iff_forall hFA.isFace.subset |>.mpr fun y hy a ha ↦ ?_
    have hyB : y ∈ B := hFB.isFace.subset hy
    have h1 : ⟪a, ξ⟫ ≤ r * u := by
      rw [hξ_eq a]; exact mul_le_mul_of_nonneg_left (hfA a ha) hr_pos.le
    have h2 : r * u ≤ ⟪y, ξ⟫ := by
      rw [hξ_eq y]; exact mul_le_mul_of_nonneg_left (hfB y hyB) hr_pos.le
    linarith
  · refine Convex.mem_normalCone_iff_forall hFB.isFace.subset |>.mpr fun y hy b hb ↦ ?_
    have hyA : y ∈ A := hFA.isFace.subset hy
    have h1 : ⟪y, ξ⟫ ≤ r * u := by
      rw [hξ_eq y]; exact mul_le_mul_of_nonneg_left (hfA y hyA) hr_pos.le
    have h2 : r * u ≤ ⟪b, ξ⟫ := by
      rw [hξ_eq b]; exact mul_le_mul_of_nonneg_left (hfB b hb) hr_pos.le
    rw [inner_neg_right, inner_neg_right]
    linarith
  · have hyA : y ∈ A := hFA.isFace.subset hy
    have hyB : y ∈ B := hFB.isFace.subset hy
    have h1 : ⟪y, ξ⟫ ≤ r * u := by
      rw [hξ_eq y]; exact mul_le_mul_of_nonneg_left (hfA y hyA) hr_pos.le
    have h2 : r * u ≤ ⟪y, ξ⟫ := by
      rw [hξ_eq y]; exact mul_le_mul_of_nonneg_left (hfB y hyB) hr_pos.le
    linarith

private lemma range_vadd_subtypeₗᵢ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {x₀ : E} (hx₀ : x₀ ∈ S) :
    Set.range ((AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp
      (vectorSpan ℝ S).subtypeₗᵢ.toAffineIsometry) = (affineSpan ℝ S : Set E) := by
  let ι := (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp
    (vectorSpan ℝ S).subtypeₗᵢ.toAffineIsometry
  have hι (y : vectorSpan ℝ S) : ι y = x₀ + (y : E) := by
    change (y : E) + x₀ = x₀ + (y : E); abel
  ext z; simp only [Set.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨⟨z - x₀, ?_⟩, ?_⟩⟩
  · rw [← hy, hι]
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
        (subset_affineSpan ℝ S hx₀)
  · have hmem : z -ᵥ x₀ ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ S hx₀)
    simpa [vsub_eq_sub, direction_affineSpan] using hmem
  · rw [hι]; exact add_sub_cancel x₀ z

private lemma range_subtypeₗᵢ_diff_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Set E} {x₀ : E} (hx₀ : x₀ ∈ F) :
    Set.range (vectorSpan ℝ F).subtypeₗᵢ.toAffineIsometry = (affineSpan ℝ (F - F) : Set E) := by
  ext z; simp only [Set.mem_range, LinearIsometry.coe_toAffineIsometry, Submodule.coe_subtypeₗᵢ]
  have h0_aff : (0 : E) ∈ affineSpan ℝ (F - F) :=
    subset_affineSpan ℝ (F - F) ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
  · subst hw
    have hsub_le : vectorSpan ℝ F ≤ (affineSpan ℝ (F - F)).direction := by
      rw [direction_affineSpan]
      intro v hv
      rw [vectorSpan_def] at hv ⊢
      refine Submodule.span_mono ?_ hv
      rintro _ ⟨a, haF, b, hbF, rfl⟩
      exact ⟨a - b, ⟨a, haF, b, hbF, rfl⟩, 0, ⟨x₀, hx₀, x₀, hx₀, sub_self x₀⟩,
        by simp [vsub_eq_sub]⟩
    simpa using AffineSubspace.vadd_mem_of_mem_direction (hsub_le w.2) h0_aff
  · have hdir_le : (affineSpan ℝ (F - F)).direction ≤ vectorSpan ℝ F := by
      rw [direction_affineSpan]
      exact Submodule.span_le.mpr <| by
        rintro _ ⟨a, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, b, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, rfl⟩
        exact (vectorSpan ℝ F).sub_mem (vsub_mem_vectorSpan ℝ ha₁ ha₂)
          (vsub_mem_vectorSpan ℝ hb₁ hb₂)
    have hz_dir : z -ᵥ (0 : E) ∈ (affineSpan ℝ (F - F)).direction :=
      AffineSubspace.vsub_mem_direction hz h0_aff
    exact ⟨⟨z, hdir_le (by simpa using hz_dir)⟩, rfl⟩

private lemma preimage_slab_prism_eq {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ ξ : EuclideanSpace ℝ (Fin d)} (hx₀F : x₀ ∈ F) (hF_conv : Convex ℝ F)
    (eV : ℝ ≃ₗᵢ[ℝ] (vectorSpan ℝ F)ᗮ) (heV_coe : ∀ s : ℝ, (eV s : _) = -(s • ξ))
    {δ : ℝ} (hδ : 0 < δ) :
    let W := vectorSpan ℝ F
    let Ψ := measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
    let ι : W →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
    Ψ ⁻¹' convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F)) = (ι ⁻¹' F) ×ˢ Set.Icc 0 δ := by
  intro W Ψ ι
  let Euc := EuclideanSpace ℝ (Fin d)
  have hΨ_apply (y : W) (s : ℝ) : Ψ (y, s) = x₀ + (y : Euc) - s • ξ := by
    rw [measurableEquivOrthogonalSplit_apply, heV_coe]
    change x₀ + ((y : Euc) + -(s • ξ)) = x₀ + (y : Euc) - s • ξ
    abel
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_eq_Ψ0 (y : W) : Ψ (y, 0) = ι y := by rw [hΨ_apply, hι_apply, zero_smul, sub_zero]
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := range_vadd_subtypeₗᵢ hx₀F
  let Ω : Set W := ι ⁻¹' F
  have hΩ_conv : Convex ℝ Ω := hF_conv.affine_preimage ι.toAffineMap
  ext ⟨y, s⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  constructor
  · intro hmem
    have hconv_prod : Convex ℝ (Ψ '' (Ω ×ˢ Set.Icc 0 δ)) := by
      let L : W × ℝ →ₗ[ℝ] Euc :=
        (W.subtype.comp (LinearMap.fst ℝ W ℝ)) -
          (LinearMap.toSpanSingleton ℝ Euc ξ).comp (LinearMap.snd ℝ W ℝ)
      have himg : Ψ '' (Ω ×ˢ Set.Icc 0 δ) = x₀ +ᵥ (L '' (Ω ×ˢ Set.Icc 0 δ)) := by
        ext z; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
        constructor
        · rintro ⟨⟨y', s'⟩, hmem', rfl⟩
          exact ⟨L (y', s'), ⟨(y', s'), hmem', rfl⟩, by rw [hΨ_apply]; dsimp [L]; abel⟩
        · rintro ⟨w, ⟨⟨y', s'⟩, hmem', rfl⟩, rfl⟩
          exact ⟨(y', s'), hmem', by rw [hΨ_apply]; dsimp [L]; abel⟩
      rw [himg]
      exact ((hΩ_conv.prod (convex_Icc (0 : ℝ) δ)).linear_image L).vadd x₀
    have hsub : F ∪ ((-δ • ξ) +ᵥ F) ⊆ Ψ '' (Ω ×ˢ Set.Icc 0 δ) := by
      rintro z (hzF | ⟨w, hwF, rfl⟩)
      · obtain ⟨y', rfl⟩ : ∃ y' : W, ι y' = z := by
          rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hzF
        exact ⟨(y', 0), ⟨hzF, le_rfl, hδ.le⟩, hι_eq_Ψ0 y'⟩
      · obtain ⟨y', rfl⟩ : ∃ y' : W, ι y' = w := by
          rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hwF
        refine ⟨(y', δ), ⟨hwF, hδ.le, le_rfl⟩, ?_⟩
        rw [hΨ_apply, hι_apply]
        change x₀ + (y' : Euc) - δ • ξ = (-δ • ξ) + (x₀ + (y' : Euc))
        rw [neg_smul]; abel
    obtain ⟨⟨y', s'⟩, hmem', heq⟩ := convexHull_min hsub hconv_prod hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Ψ.injective heq)
    exact hmem'
  · rintro ⟨hyΩ, hs0, hsδ⟩
    have hyF : ι y ∈ F := hyΩ
    let t : ℝ := s / δ
    have ht0 : 0 ≤ t := div_nonneg hs0 hδ.le
    have ht1 : t ≤ 1 := (div_le_one hδ).mpr hsδ
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : Ψ (y, s) = (1 - t) • ι y + t • ((-δ • ξ) +ᵥ ι y) := by
      rw [hΨ_apply, hι_apply]
      change x₀ + (y : Euc) - s • ξ =
        (1 - t) • (x₀ + (y : Euc)) + t • ((-δ • ξ) + (x₀ + (y : Euc)))
      dsimp [t]
      rw [smul_add, smul_add, neg_smul, smul_neg, smul_smul, div_mul_cancel₀ s hδ.ne']
      module
    rw [hcomb]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Or.inl hyF))
      (subset_convexHull ℝ _ (Or.inr (Set.mem_vadd_set.mpr ⟨ι y, hyF, rfl⟩)))
      h1mt ht0 (sub_add_cancel 1 t)

end Helpers

/-! ### 2. Neighborhood separation for opposite normal facets (Lemma 5.7) -/

section Lemma57

/-- **Lemma 5.7**: Suppose `A, B ⊆ ℝ^d` are convex polytopes with nonempty
interiors, `L` is a facet of `B` with exterior unit normal `ξ`, `E ⊆ intrinsicInterior ℝ L` is
compact, `F` is a facet of `A` with exterior unit normal `-ξ`, and `U` is an open neighborhood of
`E - F`. Then there exists an open neighborhood `V` of `E` such that every translate `t +ᵥ A`
whose interior is disjoint from `interior B` and which meets `V` must satisfy `t ∈ U`. -/
theorem exists_nhds_disjoint_vadd_of_opposite_normal {d : ℕ}
    {A B L F E U : Set (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hB : Convex.IsPolytope B) (hB_int : (interior B).Nonempty)
    (hL : Convex.IsFacet B L) (hξ_norm : ‖ξ‖ = 1) (hξ_B : ξ ∈ Convex.normalCone B L)
    (hE_cpt : IsCompact E) (hE_sub : E ⊆ intrinsicInterior ℝ L)
    (hF : Convex.IsFacet A F) (hξ_A : -ξ ∈ Convex.normalCone A F)
    (hU_open : IsOpen U) (hU_sub : E - F ⊆ U) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ E ⊆ V ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        Disjoint (interior (t +ᵥ A)) (interior B) → ((t +ᵥ A) ∩ V).Nonempty → t ∈ U := by
  let Euc := EuclideanSpace ℝ (Fin d)
  by_cases hE_ne : E.Nonempty
  · by_contra hcontra; push Not at hcontra
    have hex : ∀ n : ℕ, ∃ t a e : Euc,
        Disjoint (interior (t +ᵥ A)) (interior B) ∧ a ∈ A ∧ e ∈ E ∧
          t ∉ U ∧ dist (t + a) e < (n + 1 : ℝ)⁻¹ := fun n ↦ by
      have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      obtain ⟨t, hdisj, ⟨z, ⟨a, haA, rfl⟩, hzV⟩, htU⟩ :=
        hcontra (Metric.thickening (n + 1 : ℝ)⁻¹ E) Metric.isOpen_thickening
          (Metric.self_subset_thickening hpos E)
      obtain ⟨e, heE, hdist⟩ := Metric.mem_thickening_iff.mp hzV
      exact ⟨t, a, e, hdisj, haA, heE, htU, hdist⟩
    choose ts as es hdisj_seq has_seq hes_seq hnotU_seq hdist_seq using hex
    obtain ⟨e₀, he₀E, φ, hφ_mono, he_sub⟩ := hE_cpt.tendsto_subseq hes_seq
    obtain ⟨a₀, ha₀A, ψ, hψ_mono, ha_sub⟩ :=
      hA.isCompact.tendsto_subseq (fun n ↦ has_seq (φ n))
    let ρ : ℕ → ℕ := φ ∘ ψ
    have hρ_mono : StrictMono ρ := hφ_mono.comp hψ_mono
    have he_ρ : Tendsto (fun n ↦ es (ρ n)) atTop (𝓝 e₀) := he_sub.comp hψ_mono.tendsto_atTop
    have ha_ρ : Tendsto (fun n ↦ as (ρ n)) atTop (𝓝 a₀) := ha_sub
    have hdiff_tend : Tendsto (fun n ↦ ts (ρ n) + as (ρ n) - es (ρ n)) atTop (𝓝 0) := by
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      rw [dist_zero_right, ← dist_eq_norm]
      have hle_n : ((n : ℝ) + 1) ≤ ((ρ n : ℝ) + 1) := by
        exact_mod_cast Nat.add_le_add_right (hρ_mono.id_le n) 1
      have hinv_le : ((ρ n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) hle_n
      exact (hdist_seq (ρ n)).le.trans hinv_le
    let t₀ : Euc := e₀ - a₀
    have ht_ρ : Tendsto (fun n ↦ ts (ρ n)) atTop (𝓝 t₀) := by
      have hsum : Tendsto (fun n ↦ (ts (ρ n) + as (ρ n) - es (ρ n)) + es (ρ n) - as (ρ n))
          atTop (𝓝 (0 + e₀ - a₀)) := (hdiff_tend.add he_ρ).sub ha_ρ
      simpa [t₀, add_sub_cancel, zero_add] using hsum
    have ht₀_notU : t₀ ∉ U :=
      hU_open.isClosed_compl.mem_of_tendsto ht_ρ
        (Filter.Eventually.of_forall fun n ↦ hnotU_seq (ρ n))
    have hdisj_t₀ : Disjoint (interior (t₀ +ᵥ A)) (interior B) := by
      rw [Set.disjoint_left]
      intro y hyA hyB
      rw [interior_vadd] at hyA
      have hymem : y - t₀ ∈ interior A := by
        obtain ⟨z, hz, rfl⟩ := hyA
        simpa [vadd_eq_add] using hz
      have hy_tend : Tendsto (fun n ↦ y - ts (ρ n)) atTop (𝓝 (y - t₀)) :=
        tendsto_const_nhds.sub ht_ρ
      obtain ⟨n, hn⟩ := (hy_tend.eventually (isOpen_interior.mem_nhds hymem)).exists
      have hy_in : y ∈ interior (ts (ρ n) +ᵥ A) := by
        rw [interior_vadd]
        exact ⟨y - ts (ρ n), hn, by simp [vadd_eq_add]⟩
      exact (Set.disjoint_left.mp (hdisj_seq (ρ n))) hy_in hyB
    have ht₀A_int : (interior (t₀ +ᵥ A)).Nonempty := by
      obtain ⟨p, hp⟩ := hA_int
      exact ⟨t₀ +ᵥ p, by rw [interior_vadd]; exact Set.vadd_mem_vadd_set hp⟩
    obtain ⟨f, u, hf_ne, hfB, hfA_int⟩ := geometric_hahn_banach_of_nonempty_interior
      hB.convex (hA.convex.vadd t₀).interior hdisj_t₀.symm hB_int ht₀A_int
    have hfA : ∀ z ∈ t₀ +ᵥ A, u ≤ f z := fun z hz ↦ by
      have hcl := (hA.convex.vadd t₀).closure_interior_eq_closure_of_nonempty_interior ht₀A_int
      have hsub : interior (t₀ +ᵥ A) ⊆ {w : Euc | u ≤ f w} := fun w hw ↦ hfA_int w hw
      exact closure_minimal hsub (isClosed_le continuous_const f.continuous)
        (hcl.symm ▸ subset_closure hz)
    obtain ⟨η, hη_norm, r, hr_pos, hη_eq⟩ := unit_riesz_of_strongDual hf_ne
    have he₀L : e₀ ∈ L := intrinsicInterior_subset (hE_sub he₀E)
    have he₀B : e₀ ∈ B := hL.isFace.subset he₀L
    have he₀_tA : e₀ ∈ t₀ +ᵥ A := ⟨a₀, ha₀A, by simp [t₀, vadd_eq_add]⟩
    have he₀_eq : ⟪e₀, η⟫ = r * u := le_antisymm
      (by rw [hη_eq e₀]; exact mul_le_mul_of_nonneg_left (hfB e₀ he₀B) hr_pos.le)
      (by rw [hη_eq e₀]; exact mul_le_mul_of_nonneg_left (hfA e₀ he₀_tA) hr_pos.le)
    have he₀_supp : e₀ ∈ Convex.supportFaceSet B η :=
      Convex.mem_supportFaceSet_iff.mpr ⟨he₀B, fun b hb ↦ by
        rw [he₀_eq, hη_eq b]; exact mul_le_mul_of_nonneg_left (hfB b hb) hr_pos.le⟩
    have hL_min : L = Convex.minimalFace B e₀ :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hB hL.isFace he₀B).mpr (hE_sub he₀E)
    have hη_B : η ∈ Convex.normalCone B L :=
      Convex.mem_normalCone_iff.mpr <|
        hL_min ▸ Convex.minimalFace_subset (Convex.isFace_supportFaceSet B η) he₀_supp
    have hη_eq_ξ : η = ξ :=
      (hB.existsUnique_unit_normal_of_isFacet hB_int hL).unique ⟨hη_norm, hη_B⟩ ⟨hξ_norm, hξ_B⟩
    have ha₀_supp : a₀ ∈ Convex.supportFaceSet A (-ξ) := by
      refine Convex.mem_supportFaceSet_iff.mpr ⟨ha₀A, fun z hzA ↦ ?_⟩
      have hle : r * u ≤ ⟪t₀ + z, ξ⟫ := by
        rw [← hη_eq_ξ, hη_eq (t₀ + z)]
        exact mul_le_mul_of_nonneg_left (hfA (t₀ + z) ⟨z, hzA, rfl⟩) hr_pos.le
      rw [← he₀_eq, hη_eq_ξ] at hle
      have he₀_add : e₀ = t₀ + a₀ := by simp [t₀]
      rw [he₀_add, inner_add_left, inner_add_left] at hle
      rw [inner_neg_right, inner_neg_right]
      linarith
    have hF_supp : F = Convex.supportFaceSet A (-ξ) :=
      (hA.normalCone_eq_ray_and_supportFaceSet_of_isFacet hA_int hF (by simpa using hξ_norm) hξ_A).1
    have ha₀F : a₀ ∈ F := hF_supp.symm ▸ ha₀_supp
    exact ht₀_notU (hU_sub ⟨e₀, he₀E, a₀, ha₀F, rfl⟩)
  · refine ⟨∅, isOpen_empty, Set.not_nonempty_iff_eq_empty.mp hE_ne ▸ Subset.rfl,
      fun t _ hne ↦ by simp at hne⟩

end Lemma57

/-! ### 3. Facet covering lower bound (Lemma 5.8) -/

section Lemma58

private lemma markov_indicatorConv_symmDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {S P Q : Set E}
    (hP : MeasurableSet P) (hPbdd : Bornology.IsBounded P)
    (hQ : MeasurableSet Q) (hQbdd : Bornology.IsBounded Q)
    (hS_fin : volume S ≠ ⊤) {ν : Measure E} [IsFiniteMeasure ν] {η : ℝ}
    (hae : ∀ᵐ z ∂(volume.restrict S), η ≤ indicatorConv (symmDiff P Q) ν z) :
    η * volume.real S ≤ volume.real (symmDiff P Q) * ν.real Set.univ := by
  have hsymm_meas : MeasurableSet (symmDiff P Q) := hP.symmDiff hQ
  have hsymm_bdd : Bornology.IsBounded (symmDiff P Q) :=
    (hPbdd.union hQbdd).subset Set.symmDiff_subset_union
  have hint_symm : Integrable (indicatorConv (symmDiff P Q) ν) volume :=
    integrable_indicatorConv hsymm_meas hsymm_bdd ν
  have h1 : η * volume.real S = ∫ _z in S, η ∂volume := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _z in S, η ∂volume ≤ ∫ z in S, indicatorConv (symmDiff P Q) ν z ∂volume :=
    setIntegral_mono_ae_restrict (integrableOn_const hS_fin) hint_symm.integrableOn hae
  have h3 : ∫ z in S, indicatorConv (symmDiff P Q) ν z ∂volume ≤
      ∫ z, indicatorConv (symmDiff P Q) ν z ∂volume :=
    setIntegral_le_integral hint_symm
      (Filter.Eventually.of_forall fun z ↦ indicatorConv_nonneg _ _ z)
  have h4 : ∫ z, indicatorConv (symmDiff P Q) ν z ∂volume =
      volume.real (symmDiff P Q) * ν.real Set.univ :=
    integral_indicatorConv hsymm_meas hsymm_bdd ν
  linarith

private lemma volumeReal_lt_theta_le_mul_of_compact_interior {d : ℕ}
    {A B F : Set (EuclideanSpace ℝ (Fin d))} {x₀ ξ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hB : Convex.IsPolytope B) (hB_int : (interior B).Nonempty)
    (hFA : Convex.IsFacet A F) (hFB : Convex.IsFacet B F) (hx₀F : x₀ ∈ F)
    (hξ_norm : ‖ξ‖ = 1) (hξ_A : ξ ∈ Convex.normalCone A F) (hξ_B : -ξ ∈ Convex.normalCone B F)
    (hc : ∀ y ∈ F, ⟪y, ξ⟫ = c)
    (eV : ℝ ≃ₗᵢ[ℝ] (vectorSpan ℝ F)ᗮ)
    (heV_coe : ∀ s : ℝ, (eV s : EuclideanSpace ℝ (Fin d)) = -(s • ξ))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hge : ∀ᵐ x ∂(volume.restrict A), 1 ≤ indicatorConv A μ x)
    (hzero : ∀ᵐ x ∂(volume.restrict B), indicatorConv A μ x = 0)
    (hY'_meas : MeasurableSet (intrinsicInterior ℝ (F - F)))
    (hY'_sub : intrinsicInterior ℝ (F - F) ⊆ (vectorSpan ℝ F : Set (EuclideanSpace ℝ (Fin d))))
    {K : Set (vectorSpan ℝ F)} (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ interior (((AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp
      (vectorSpan ℝ F).subtypeₗᵢ.toAffineIsometry) ⁻¹' F))
    (hK_pos : 0 < volume K) {θ η : ℝ} (hη0 : 0 < η) (hη1 : η < (1 - θ) / 2) :
    let W := vectorSpan ℝ F
    let ι : W →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
    let μ' := μ.restrict (intrinsicInterior ℝ (F - F))
    let ν₀ := μ'.comap ι.linearIsometry
    volume.real {y ∈ K | indicatorConv (ι ⁻¹' F) ν₀ y < θ} ≤ η * volume.real K := by
  intro W ι μ' ν₀
  let Euc := EuclideanSpace ℝ (Fin d)
  let Ψ : W × ℝ ≃ᵐ Euc := measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
  let Ψ₀ : W × ℝ ≃ᵐ Euc := measurableEquivOrthogonalSplit 0 W (LinearIsometryEquiv.refl ℝ W) eV
  let Ψ₀_homeo : W × ℝ ≃ₜ Euc :=
    (WithLp.homeomorphProd 2 W ℝ).symm.trans
      (orthogonalSplitEquiv 0 W (LinearIsometryEquiv.refl ℝ W) eV).toHomeomorph
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
  have hΨ_apply (y : W) (s : ℝ) : Ψ (y, s) = x₀ + (y : Euc) - s • ξ := by
    rw [measurableEquivOrthogonalSplit_apply, heV_coe]
    change x₀ + ((y : Euc) + -(s • ξ)) = x₀ + (y : Euc) - s • ξ
    abel
  have hΨ₀_apply (y : W) (s : ℝ) : Ψ₀ (y, s) = (y : Euc) - s • ξ := by
    rw [measurableEquivOrthogonalSplit_apply, heV_coe]
    change 0 + ((y : Euc) + -(s • ξ)) = (y : Euc) - s • ξ
    abel
  have hΨ₀_coe (p : W × ℝ) : Ψ₀_homeo p = Ψ₀ p := by
    dsimp only [Ψ₀, Ψ₀_homeo]; rw [measurableEquivOrthogonalSplit_def]; rfl
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_lin (y : W) : (ι.linearIsometry y : Euc) = (y : Euc) := rfl
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := range_vadd_subtypeₗᵢ hx₀F
  let Ω : Set W := ι ⁻¹' F
  have hF_poly : Convex.IsPolytope F := hA.of_isFace hFA.isFace
  have hΩ_cpt : IsCompact Ω :=
    (isClosedEmbedding_affineIsometry ι).isCompact_preimage hF_poly.isCompact
  have hΩ_meas : MeasurableSet Ω := hΩ_cpt.isClosed.measurableSet
  let Y' : Set Euc := intrinsicInterior ℝ (F - F)
  have hY'_fin : μ' Set.univ < ⊤ := by
    dsimp only [μ']; rw [Measure.restrict_apply_univ]
    exact (measure_mono intrinsicInterior_subset).trans_lt
      (hF_poly.isCompact.isBounded.sub hF_poly.isCompact.isBounded).measure_lt_top
  have hμ'_fin : IsFiniteMeasure μ' := ⟨hY'_fin⟩
  have hlin_emb : MeasurableEmbedding ι.linearIsometry :=
    measurableEmbedding_affineIsometry ι.linearIsometry.toAffineIsometry
  have hrange_lin : Set.range ι.linearIsometry = (W : Set Euc) := by
    ext z; simp [hι_lin]
  have hμ'_supp : μ' (Set.range ι.linearIsometry)ᶜ = 0 := by
    rw [hrange_lin]
    dsimp only [μ']
    rw [Measure.restrict_apply
      (Submodule.isClosed_of_finiteDimensional W).isOpen_compl.measurableSet]
    have hemp : (W : Set Euc)ᶜ ∩ Y' = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦
      hx1 (hY'_sub hx2)
    rw [hemp, measure_empty]
  have hν₀_map : ν₀.map ι.linearIsometry = μ' := map_comap_eq_self hlin_emb hμ'_supp
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    ⟨by
      dsimp only [ν₀]
      rw [Measure.comap_apply _ hlin_emb.injective
        (fun _ h ↦ hlin_emb.measurableSet_image.mpr h) μ' MeasurableSet.univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt hY'_fin⟩
  have hFF_range : Set.range W.subtypeₗᵢ.toAffineIsometry = (affineSpan ℝ (F - F) : Set Euc) :=
    range_subtypeₗᵢ_diff_self hx₀F
  have hY'_eq : Y' = Ψ₀ '' (interior (Ω - Ω) ×ˢ ({0} : Set ℝ)) := by
    have hFF_img : W.subtypeₗᵢ.toAffineIsometry '' (Ω - Ω) = F - F := by
      ext z; constructor
      · rintro ⟨w, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩
        refine ⟨ι y₁, hy₁, ι y₂, hy₂, ?_⟩
        rw [hι_apply, hι_apply]
        change x₀ + (y₁ : Euc) - (x₀ + (y₂ : Euc)) = ((y₁ - y₂ : W) : Euc)
        rw [Submodule.coe_sub]
        abel
      · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
        obtain ⟨y₁, rfl⟩ : ∃ y₁ : W, ι y₁ = f₁ := by
          rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hf₁
        obtain ⟨y₂, rfl⟩ : ∃ y₂ : W, ι y₂ = f₂ := by
          rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hf₂
        refine ⟨y₁ - y₂, ⟨y₁, hf₁, y₂, hf₂, rfl⟩, ?_⟩
        rw [hι_apply, hι_apply]
        change ((y₁ - y₂ : W) : Euc) = x₀ + (y₁ : Euc) - (x₀ + (y₂ : Euc))
        rw [Submodule.coe_sub]
        abel
    have hpre : W.subtypeₗᵢ.toAffineIsometry ⁻¹' (F - F) = Ω - Ω := by
      rw [← hFF_img, Set.preimage_image_eq _ W.subtypeₗᵢ.toAffineIsometry.injective]
    have hint_img :=
      (preimage_intrinsicInterior_eq_interior W.subtypeₗᵢ.toAffineIsometry hFF_range).2
    rw [hpre] at hint_img
    dsimp only [Y']
    rw [← hint_img]
    ext z; simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w, 0), ⟨hw, rfl⟩, by rw [hΨ₀_apply, zero_smul, sub_zero]; rfl⟩
    · rintro ⟨⟨w, s⟩, ⟨hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by rw [hΨ₀_apply, zero_smul, sub_zero]; rfl⟩
  let W_int : Set W := interior (Ω - Ω)
  let U_fun : ℕ → Set Euc :=
    fun n ↦ Ψ₀_homeo '' (W_int ×ˢ Set.Ioo (-((n : ℝ) + 1)⁻¹) ((n : ℝ) + 1)⁻¹)
  have hU_open (n : ℕ) : IsOpen (U_fun n) :=
    Ψ₀_homeo.isOpenMap _ (isOpen_interior.prod isOpen_Ioo)
  have hY'_sub_U (n : ℕ) : Y' ⊆ U_fun n := by
    intro z hz
    rw [hY'_eq] at hz
    obtain ⟨⟨w, s⟩, ⟨hw, rfl⟩, rfl⟩ := hz
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    exact ⟨(w, 0), ⟨hw, neg_lt_zero.mpr hpos, hpos⟩, by rw [hΨ₀_coe]⟩
  have hU_anti : Antitone fun n ↦ U_fun n \ Y' := by
    intro m n hmn
    refine Set.sdiff_subset_sdiff_left
      (Set.image_mono (Set.prod_mono Subset.rfl fun s ⟨hs1, hs2⟩ ↦ ?_))
    have hle : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact ⟨by linarith, by linarith⟩
  have hU_inter_empty : (⋂ n : ℕ, U_fun n \ Y') = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
    obtain ⟨hzU0, hznY⟩ := Set.mem_iInter.mp hz 0
    obtain ⟨⟨w, s⟩, ⟨hw, hs_mem⟩, hz_eq⟩ := hzU0
    rw [hΨ₀_coe] at hz_eq
    have hs0 : s ≠ 0 := fun hs0 ↦ hznY <| by
      rw [hY'_eq]; exact ⟨(w, 0), ⟨hw, rfl⟩, by simpa [hs0] using hz_eq⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hs0)
    obtain ⟨⟨w', s'⟩, ⟨hw', hs1, hs2⟩, hz_eq'⟩ := (Set.mem_iInter.mp hz n).1
    rw [hΨ₀_coe] at hz_eq'
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Ψ₀.injective (hz_eq'.trans hz_eq.symm))
    have habs : |s'| < ((n : ℝ) + 1)⁻¹ := abs_lt.mpr ⟨hs1, hs2⟩
    rw [one_div] at hn
    linarith
  have hU0_bdd : Bornology.IsBounded (U_fun 0) := by
    obtain ⟨R, hR⟩ := (hΩ_cpt.isBounded.sub hΩ_cpt.isBounded).subset_closedBall (0 : W)
    refine Metric.isBounded_iff_subset_closedBall (0 : Euc) |>.mpr ⟨R + 1, fun z hz ↦ ?_⟩
    obtain ⟨⟨w, s⟩, ⟨hw, hs1, hs2⟩, rfl⟩ := hz
    rw [hΨ₀_coe, hΨ₀_apply, Metric.mem_closedBall, dist_zero_right]
    have hwR : ‖(w : Euc)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (interior_subset hw)
    have hs1' : |s| ≤ 1 := by
      simp only [Nat.cast_zero, zero_add, inv_one] at hs1 hs2
      exact (abs_lt.mpr ⟨hs1, hs2⟩).le
    calc ‖(w : Euc) - s • ξ‖
        ≤ ‖(w : Euc)‖ + ‖s • ξ‖ := norm_sub_le _ _
      _ = ‖(w : Euc)‖ + |s| * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + 1 * 1 := by rw [hξ_norm]; linarith
      _ = R + 1 := by ring
  have hU_tend : Tendsto (fun n ↦ μ (U_fun n \ Y')) atTop (𝓝 0) := by
    have h0 : μ ∅ = 0 := measure_empty
    rw [← h0, ← hU_inter_empty]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ ((hU_open n).measurableSet.diff hY'_meas).nullMeasurableSet) hU_anti
      ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hU0_bdd.measure_lt_top).ne⟩
  obtain ⟨n₀, hn₀⟩ := (hU_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη0))).exists
  let ε : ℝ := ((n₀ : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
  let U_open : Set Euc := U_fun n₀
  have hU_open_isOpen : IsOpen U_open := hU_open n₀
  let Y'' : Set Euc := U_open \ Y'
  let Y''' : Set Euc := U_openᶜ
  have hY''_meas : MeasurableSet Y'' := hU_open_isOpen.measurableSet.diff hY'_meas
  have hμ''_fin : IsFiniteMeasure (μ.restrict Y'') :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hn₀.trans ENNReal.ofReal_lt_top⟩
  let μ'' : Measure Euc := μ.restrict Y''
  let μ''' : Measure Euc := μ.restrict Y'''
  have hμ_decomp : μ = μ' + μ'' + μ''' := by
    have hdisj : Disjoint Y' Y'' := disjoint_sdiff_self_right
    have hunion : Y' ∪ Y'' = U_open := Set.union_sdiff_cancel (hY'_sub_U n₀)
    have h1 : μ' + μ'' = μ.restrict U_open := by
      rw [← hunion, Measure.restrict_union hdisj hY''_meas]
    rw [h1]
    exact (Measure.restrict_add_restrict_compl hU_open_isOpen.measurableSet).symm
  have hμ''_lt : μ''.real Set.univ < η := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    have hlt : (μ Y'').toReal < (ENNReal.ofReal η).toReal :=
      (ENNReal.toReal_lt_toReal (hn₀.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr hn₀
    rwa [ENNReal.toReal_ofReal hη0.le] at hlt
  let E : Set Euc := ι '' K
  have hE_cpt : IsCompact E := hK_cpt.image ι.continuous
  have hE_sub : E ⊆ intrinsicInterior ℝ F := by
    rw [← (preimage_intrinsicInterior_eq_interior ι hι_range).2]
    exact Set.image_mono hK_sub
  have hEU_sub : E - F ⊆ U_open := by
    rintro t ⟨e, ⟨y₁, hy₁K, rfl⟩, f, hfF, rfl⟩
    obtain ⟨y₂, rfl⟩ : ∃ y₂ : W, ι y₂ = f := by
      rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hfF
    have hdiff_mem : y₁ - y₂ ∈ W_int := by
      have hsub : interior Ω - Ω ⊆ W_int :=
        interior_maximal (Set.sub_subset_sub interior_subset Subset.rfl) isOpen_interior.sub_right
      exact hsub ⟨y₁, hK_sub hy₁K, y₂, hfF, rfl⟩
    have heq : ι y₁ - ι y₂ = Ψ₀_homeo (y₁ - y₂, 0) := by
      rw [hΨ₀_coe, hΨ₀_apply, hι_apply, hι_apply, zero_smul, sub_zero, Submodule.coe_sub]
      abel
    dsimp only
    rw [heq]
    exact ⟨(y₁ - y₂, 0), ⟨hdiff_mem, neg_lt_zero.mpr hε_pos, hε_pos⟩, rfl⟩
  obtain ⟨V, hV_open, hEV, hV_prop⟩ :=
    exists_nhds_disjoint_vadd_of_opposite_normal hA hA_int hB hB_int hFB
      (by simpa using hξ_norm) hξ_B hE_cpt hE_sub hFA (by simpa using hξ_A)
      hU_open_isOpen hEU_sub
  have hμ'''_bad_zero : μ''' ((Measure.support μ)ᶜ ∪ U_open) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans ?_)
    have h1 : μ''' (Measure.support μ)ᶜ = 0 :=
      measure_mono_null Set.Subset.rfl
        (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans
          (Measure.measure_compl_support (μ := μ)).le))
    have h2 : μ''' U_open = 0 := by
      dsimp only [μ''', Y''']
      rw [Measure.restrict_apply hU_open_isOpen.measurableSet, Set.inter_compl_self, measure_empty]
    simp [h1, h2]
  have hconv_μ'''_zero : ∀ z ∈ V, indicatorConv A μ''' z = 0 := fun z hzV ↦ by
    rw [indicatorConv_apply]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr hμ'''_bad_zero] with t ht
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at ht
    refine Set.indicator_of_notMem (fun hzt ↦ ht.2 ?_) _
    have hvol0 : volume ((t +ᵥ A) ∩ B) = 0 :=
      volume_vadd_inter_eq_zero_of_mem_support hA.isCompact.isClosed.measurableSet
        hA.isCompact.isBounded hB.isCompact.isClosed.measurableSet hzero (not_not.mp ht.1)
    have hdisj_t : Disjoint (interior (t +ᵥ A)) (interior B) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hpos_int : 0 < volume (interior (t +ᵥ A) ∩ interior B) :=
        (isOpen_interior.inter isOpen_interior).measure_pos volume
          (Set.nonempty_iff_ne_empty.mpr hne)
      have hle_0 : volume (interior (t +ᵥ A) ∩ interior B) ≤ 0 :=
        (measure_mono (Set.inter_subset_inter interior_subset interior_subset)).trans_eq hvol0
      exact hpos_int.not_ge hle_0
    exact hV_prop t hdisj_t ⟨z, ⟨z - t, hzt, add_sub_cancel t z⟩, hzV⟩
  have hge_AV : ∀ᵐ z ∂(volume.restrict (A ∩ V)), 1 - η ≤ indicatorConv A μ' z := by
    have hge' : ∀ᵐ z ∂(volume.restrict (A ∩ V)), 1 ≤ indicatorConv A μ z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hge
    have hmem_V : ∀ᵐ z ∂(volume.restrict (A ∩ V)), z ∈ V := by
      rw [ae_restrict_iff' (hA.isCompact.isClosed.measurableSet.inter hV_open.measurableSet)]
      exact Filter.Eventually.of_forall fun z hz ↦ hz.2
    filter_upwards [hge', hmem_V] with z hz1 hzV
    have hadd : indicatorConv A μ z =
        indicatorConv A μ' z + indicatorConv A μ'' z + indicatorConv A μ''' z := by
      have hAm := hA.isCompact.isClosed.measurableSet
      have hAb := hA.isCompact.isBounded
      nth_rw 1 [hμ_decomp]
      rw [indicatorConv_add_measure hAm hAb _ _ z, indicatorConv_add_measure hAm hAb _ _ z]
    have hle_eta : indicatorConv A μ'' z < η :=
      (indicatorConv_le_measureReal_univ A μ'' z).trans_lt hμ''_lt
    rw [hadd, hconv_μ'''_zero z hzV, add_zero] at hz1
    linarith
  obtain ⟨VA, hVA_open, hEVA, hVA_sub⟩ :=
    exists_open_nhds_inter_halfspace_subset_of_isFacet hA hA_int hFA hξ_norm hξ_A hc hE_cpt hE_sub
  obtain ⟨δ₁, hδ₁_pos, hth_sub⟩ :=
    hE_cpt.exists_thickening_subset_open (hV_open.inter hVA_open) (Set.subset_inter hEV hEVA)
  have hK_fin : volume K < ⊤ := hK_cpt.isBounded.measure_lt_top
  have hK_real_pos : 0 < volume.real K := ENNReal.toReal_pos hK_pos.ne' hK_fin.ne
  let ε₀ : ℝ := η ^ 2 * volume.real K / (μ'.real Set.univ + 1)
  have hε₀_pos : 0 < ε₀ := by positivity
  have htend := tendsto_volume_symmDiff_slab_prism_div_zero hA hA_int hFA hξ_norm hξ_A hc
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε₀ hε₀_pos
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁_pos hδ₂_pos)
  have hδ₁ : δ < δ₁ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_left _ _)
  have hδ₂ : δ < δ₂ := (half_lt_self (lt_min hδ₁_pos hδ₂_pos)).trans_le (min_le_right _ _)
  let Pδ : Set Euc := A ∩ {z | c - δ ≤ ⟪z, ξ⟫ ∧ ⟪z, ξ⟫ ≤ c}
  let Qδ : Set Euc := convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F))
  have hPδ_Qδ_bd : volume.real (symmDiff Pδ Qδ) * μ'.real Set.univ < δ * η ^ 2 * volume.real K := by
    have hdist : dist δ 0 < δ₂ := by
      simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ₂
    have hlt := hδ₂_bd hδ_pos hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg measureReal_nonneg hδ_pos.le)] at hlt
    have hmul : volume.real (symmDiff Pδ Qδ) < δ * ε₀ := by
      have hmul0 := (div_lt_iff₀ hδ_pos).mp hlt
      rw [mul_comm] at hmul0
      exact hmul0
    have hle1 : volume.real (symmDiff Pδ Qδ) * μ'.real Set.univ ≤
        volume.real (symmDiff Pδ Qδ) * (μ'.real Set.univ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) measureReal_nonneg
    have hlt2 : volume.real (symmDiff Pδ Qδ) * (μ'.real Set.univ + 1) <
        (δ * ε₀) * (μ'.real Set.univ + 1) :=
      mul_lt_mul_of_pos_right hmul (by positivity)
    have heq : (δ * ε₀) * (μ'.real Set.univ + 1) = δ * η ^ 2 * volume.real K := by
      dsimp [ε₀]
      have hne : μ'.real Set.univ + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hξ_orth : ξ ∈ Wᗮ := Convex.normalCone_subset_orthogonal_vectorSpan A F hξ_A
  have hinner_Ψ (y : W) (s : ℝ) : ⟪Ψ (y, s), ξ⟫ = c - s := by
    have hy0 : ⟪(y : Euc), ξ⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hξ_orth (y : Euc) y.2
    rw [hΨ_apply, inner_sub_left, inner_add_left, hc x₀ hx₀F, hy0, add_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hξ_norm, one_pow, mul_one]
  let Dδ : Set Euc := Ψ '' (K ×ˢ Set.Icc 0 δ)
  have hDδ_sub : Dδ ⊆ A ∩ V := by
    rintro z ⟨⟨y, s⟩, ⟨hyK, hs0, hsδ⟩, rfl⟩
    have hdist : dist (Ψ (y, s)) (ι y) < δ₁ := by
      rw [hΨ_apply, hι_apply, dist_eq_norm, show x₀ + ↑y - s • ξ - (x₀ + ↑y) = -(s • ξ) by abel,
        norm_neg, norm_smul, hξ_norm, mul_one, Real.norm_of_nonneg hs0]
      exact hsδ.trans_lt hδ₁
    have hmem_VV : Ψ (y, s) ∈ V ∩ VA :=
      hth_sub (Metric.mem_thickening_iff.mpr ⟨ι y, ⟨y, hyK, rfl⟩, hdist⟩)
    have hmemH : ⟪Ψ (y, s), ξ⟫ ≤ c := by rw [hinner_Ψ]; linarith
    exact ⟨hVA_sub ⟨hmem_VV.2, hmemH⟩, hmem_VV.1⟩
  have hAP_eq : ∀ y ∈ K, ∀ s ∈ Set.Icc 0 δ,
      indicatorConv A μ' (Ψ (y, s)) = indicatorConv Pδ μ' (Ψ (y, s)) := by
    intro y _ s ⟨hs0, hsδ⟩
    rw [indicatorConv_apply, indicatorConv_apply]
    refine integral_congr_ae ?_
    have hY'_ae : ∀ᵐ t ∂μ', t ∈ Y' := ae_restrict_mem hY'_meas
    filter_upwards [hY'_ae] with t htY'
    have htW : t ∈ W := hY'_sub htY'
    have ht_orth : ⟪t, ξ⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hξ_orth t htW
    have hinner_diff : ⟪Ψ (y, s) - t, ξ⟫ = c - s := by
      rw [inner_sub_left, hinner_Ψ, ht_orth, sub_zero]
    have hmem_iff : Ψ (y, s) - t ∈ A ↔ Ψ (y, s) - t ∈ Pδ := by
      simp only [Pδ, Set.mem_inter_iff, Set.mem_ofPred_eq, hinner_diff]
      exact ⟨fun hA' ↦ ⟨hA', by linarith, by linarith⟩, fun hP' ↦ hP'.1⟩
    by_cases h : Ψ (y, s) - t ∈ A <;> simp [h, hmem_iff.mp, mt hmem_iff.mpr]
  have hQ_pre : Ψ ⁻¹' Qδ = Ω ×ˢ Set.Icc 0 δ :=
    preimage_slab_prism_eq hx₀F hF_poly.convex eV heV_coe hδ_pos
  have hQ_eq_Ω : ∀ y : W, ∀ s ∈ Set.Icc 0 δ,
      indicatorConv Qδ μ' (Ψ (y, s)) = indicatorConv Ω ν₀ y := by
    intro y s hsI
    have hQδ_cpt : IsCompact Qδ :=
      (hF_poly.isCompact.union (hF_poly.isCompact.vadd _)).convexHull
    have hQδ_meas : MeasurableSet Qδ := hQδ_cpt.isClosed.measurableSet
    have hm : Measurable fun t : Euc ↦ Qδ.indicator (fun _ ↦ (1 : ℝ)) (Ψ (y, s) - t) :=
      (measurable_const.indicator hQδ_meas).comp (continuous_const.sub continuous_id).measurable
    rw [indicatorConv_apply, indicatorConv_apply, ← hν₀_map,
      integral_map hlin_emb.measurable.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hsub_Ψ : Ψ (y, s) - ι.linearIsometry u = Ψ (y - u, s) := by
      rw [hΨ_apply, hΨ_apply, hι_lin]
      change x₀ + (y : Euc) - s • ξ - (u : Euc) = x₀ + ((y : Euc) - (u : Euc)) - s • ξ
      abel
    have hmem_iff : Ψ (y, s) - ι.linearIsometry u ∈ Qδ ↔ y - u ∈ Ω := by
      rw [hsub_Ψ, ← Set.mem_preimage (f := Ψ), hQ_pre, Set.mem_prod]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsI⟩⟩
    by_cases h : y - u ∈ Ω <;> simp [h, hmem_iff.mpr, mt hmem_iff.mp]
  let BW : Set W := {y ∈ K | indicatorConv Ω ν₀ y < θ}
  have hBW_sub : BW ⊆ K := fun _ hy ↦ by dsimp only [BW] at hy; exact hy.1
  have hBW_meas : MeasurableSet BW :=
    hK_cpt.isClosed.measurableSet.inter
      ((stronglyMeasurable_indicatorConv hΩ_meas ν₀).measurable measurableSet_Iio)
  let S_bad : Set Euc := Ψ '' (BW ×ˢ Set.Icc 0 δ)
  have hS_bad_meas : MeasurableSet S_bad :=
    Ψ.measurableEmbedding.measurableSet_image.mpr (hBW_meas.prod measurableSet_Icc)
  have hS_bad_sub : S_bad ⊆ A ∩ V :=
    (Set.image_mono (Set.prod_mono hBW_sub Subset.rfl)).trans hDδ_sub
  have hS_bad_vol : volume S_bad = volume BW * ENNReal.ofReal δ := by
    have hpre : Ψ ⁻¹' S_bad = BW ×ˢ Set.Icc 0 δ := Set.preimage_image_eq _ Ψ.injective
    rw [← hΨ_mp.measure_preimage_emb Ψ.measurableEmbedding S_bad, hpre, Measure.prod_prod,
      Real.volume_Icc, sub_zero]
  have hS_bad_real : volume.real S_bad = volume.real BW * δ := by
    rw [Measure.real_def, hS_bad_vol, ENNReal.toReal_mul, ← Measure.real_def,
      ENNReal.toReal_ofReal hδ_pos.le]
  have hPδ_meas : MeasurableSet Pδ := by
    refine hA.isCompact.isClosed.measurableSet.inter ?_
    have h1 : IsClosed {z : Euc | c - δ ≤ ⟪z, ξ⟫} :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have h2 : IsClosed {z : Euc | ⟪z, ξ⟫ ≤ c} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    exact (h1.inter h2).measurableSet
  have hPδ_bdd : Bornology.IsBounded Pδ := hA.isCompact.isBounded.subset Set.inter_subset_left
  have hQδ_cpt : IsCompact Qδ := (hF_poly.isCompact.union (hF_poly.isCompact.vadd _)).convexHull
  have hQδ_meas : MeasurableSet Qδ := hQδ_cpt.isClosed.measurableSet
  have hQδ_bdd : Bornology.IsBounded Qδ := hQδ_cpt.isBounded
  have hae_symm : ∀ᵐ z ∂(volume.restrict S_bad), η ≤ indicatorConv (symmDiff Pδ Qδ) μ' z := by
    have hge_S : ∀ᵐ z ∂(volume.restrict S_bad), 1 - η ≤ indicatorConv A μ' z :=
      ae_restrict_of_ae_restrict_of_subset hS_bad_sub hge_AV
    have hmem_S : ∀ᵐ z ∂(volume.restrict S_bad), z ∈ S_bad := ae_restrict_mem hS_bad_meas
    filter_upwards [hge_S, hmem_S] with z hz_ge hzS
    obtain ⟨⟨y, s⟩, ⟨⟨hyK, hyθ⟩, hsI⟩, rfl⟩ := hzS
    change 1 - η ≤ indicatorConv A μ' (Ψ (y, s)) at hz_ge
    have h1 : indicatorConv A μ' (Ψ (y, s)) = indicatorConv Pδ μ' (Ψ (y, s)) := hAP_eq y hyK s hsI
    have h2 : indicatorConv Qδ μ' (Ψ (y, s)) = indicatorConv Ω ν₀ y := hQ_eq_Ω y s hsI
    have hstab := indicatorConv_sub_le_symmDiff hPδ_meas hPδ_bdd hQδ_meas hQδ_bdd μ' (Ψ (y, s))
    have hlt_Q : indicatorConv Qδ μ' (Ψ (y, s)) < 1 - 2 * η := by
      rw [h2]; exact hyθ.trans (by linarith)
    have hle_diff : η ≤ indicatorConv Pδ μ' (Ψ (y, s)) - indicatorConv Qδ μ' (Ψ (y, s)) := by
      linarith
    exact hle_diff.trans ((le_abs_self _).trans hstab)
  have hBW_fin : volume BW ≠ ⊤ := ((measure_mono hBW_sub).trans_lt hK_fin).ne
  have hS_fin : volume S_bad ≠ ⊤ := by
    rw [hS_bad_vol]; exact (ENNReal.mul_lt_top hBW_fin.lt_top ENNReal.ofReal_lt_top).ne
  have hmarkov :=
    markov_indicatorConv_symmDiff hPδ_meas hPδ_bdd hQδ_meas hQδ_bdd hS_fin hae_symm
  have hlt_prod : η * (volume.real BW * δ) < δ * η ^ 2 * volume.real K := by
    rw [← hS_bad_real]; exact hmarkov.trans_lt hPδ_Qδ_bd
  have hdiv : volume.real BW < η * volume.real K := by
    have hpos_dη : 0 < δ * η := mul_pos hδ_pos hη0
    have hlt' : (δ * η) * volume.real BW < (δ * η) * (η * volume.real K) := by linarith
    exact lt_of_mul_lt_mul_left hlt' hpos_dη.le
  exact hdiv.le

/-- **Lemma 5.8**: Let `A, B ⊆ ℝ^d` be convex polytopes with nonempty,
disjoint interiors that share a common facet `F`, and let `μ` be a locally finite measure with
`1 ≤ indicatorConv A μ` a.e. on `A` and `indicatorConv A μ = 0` a.e. on `B`. Letting `μ'` denote
the restriction of `μ` to `intrinsicInterior ℝ (F - F)`, we have `1 ≤ indicatorConv F μ'` almost
everywhere on `F` with respect to `(d - 1)`-dimensional Hausdorff measure. -/
theorem one_le_indicatorConv_facet_of_disjoint_interior {d : ℕ}
    {A B F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hB : Convex.IsPolytope B) (hB_int : (interior B).Nonempty)
    (hdisj : Disjoint (interior A) (interior B))
    (hFA : Convex.IsFacet A F) (hFB : Convex.IsFacet B F)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hge : ∀ᵐ x ∂(volume.restrict A), 1 ≤ indicatorConv A μ x)
    (hzero : ∀ᵐ x ∂(volume.restrict B), indicatorConv A μ x = 0) :
    ∀ᵐ x ∂(μH[(d - 1 : ℝ)].restrict F),
      1 ≤ indicatorConv F (μ.restrict (intrinsicInterior ℝ (F - F))) x := by
  let Euc := EuclideanSpace ℝ (Fin d)
  obtain ⟨ξ, c, hξ_norm, hξ_A, hξ_B, hc⟩ :=
    exists_unit_normal_separating_of_disjoint_interior hA hA_int hB hB_int hdisj hFA hFB
  obtain ⟨x₀, hx₀F⟩ := hFA.nonempty
  let W : Submodule ℝ Euc := vectorSpan ℝ F
  have htop : vectorSpan ℝ A = ⊤ := vectorSpan_eq_top_of_nonempty_interior hA_int
  have hW_dim : Module.finrank ℝ W + 1 = d := by
    have hf := hFA.finrank_vectorSpan
    rwa [htop, finrank_top, finrank_euclideanSpace_fin] at hf
  have hd1 : 1 ≤ d := by omega
  have hcast_dim : ((Module.finrank ℝ W : ℕ) : ℝ) = (d - 1 : ℝ) := by
    rw [show Module.finrank ℝ W = d - 1 by omega, Nat.cast_sub hd1, Nat.cast_one]
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have horth := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at horth
    omega
  have hξ_orth : ξ ∈ Wᗮ := Convex.normalCone_subset_orthogonal_vectorSpan A F hξ_A
  let uξ : Wᗮ := ⟨-ξ, Wᗮ.neg_mem hξ_orth⟩
  have huξ_norm : ‖uξ‖ = 1 := by change ‖-ξ‖ = 1; rw [norm_neg, hξ_norm]
  have huξ_ne : uξ ≠ 0 := by intro h0; rw [h0, norm_zero] at huξ_norm; norm_num at huξ_norm
  have hspan_top : (ℝ ∙ uξ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton huξ_ne, hWperp_dim])
  let eV : ℝ ≃ₗᵢ[ℝ] Wᗮ :=
    (LinearIsometryEquiv.toSpanUnitSingleton uξ huξ_norm).trans
      (LinearIsometryEquiv.ofTop Wᗮ (ℝ ∙ uξ) hspan_top)
  have heV_coe (s : ℝ) : (eV s : Euc) = -(s • ξ) := by
    change (s • uξ : Euc) = -(s • ξ)
    simp [uξ, smul_neg]
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_lin (y : W) : (ι.linearIsometry y : Euc) = (y : Euc) := rfl
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := range_vadd_subtypeₗᵢ hx₀F
  let Ω : Set W := ι ⁻¹' F
  have hF_poly : Convex.IsPolytope F := hA.of_isFace hFA.isFace
  have hΩ_conv : Convex ℝ Ω := hF_poly.convex.affine_preimage ι.toAffineMap
  have hΩ_cpt : IsCompact Ω :=
    (isClosedEmbedding_affineIsometry ι).isCompact_preimage hF_poly.isCompact
  have hΩ_meas : MeasurableSet Ω := hΩ_cpt.isClosed.measurableSet
  let Y' : Set Euc := intrinsicInterior ℝ (F - F)
  have hY'_sub : Y' ⊆ (W : Set Euc) := by
    intro z hz
    obtain ⟨a, haF, b, hbF, rfl⟩ := intrinsicInterior_subset hz
    exact vsub_mem_vectorSpan ℝ haF hbF
  have hY'_meas : MeasurableSet Y' := by
    let ι₀ : W →ᵃⁱ[ℝ] Euc := W.subtypeₗᵢ.toAffineIsometry
    have hι₀_range : Set.range ι₀ = (affineSpan ℝ (F - F) : Set Euc) :=
      range_subtypeₗᵢ_diff_self hx₀F
    dsimp only [Y']
    rw [← (preimage_intrinsicInterior_eq_interior ι₀ hι₀_range).2]
    exact (measurableEmbedding_affineIsometry ι₀).measurableSet_image.mpr
      isOpen_interior.measurableSet
  let μ' : Measure Euc := μ.restrict Y'
  let ν₀ : Measure W := μ'.comap ι.linearIsometry
  have hlin_emb : MeasurableEmbedding ι.linearIsometry :=
    measurableEmbedding_affineIsometry ι.linearIsometry.toAffineIsometry
  have hrange_lin : Set.range ι.linearIsometry = (W : Set Euc) := by
    ext z; simp [hι_lin]
  have hμ'_supp : μ' (Set.range ι.linearIsometry)ᶜ = 0 := by
    rw [hrange_lin]
    dsimp only [μ']
    rw [Measure.restrict_apply
      (Submodule.isClosed_of_finiteDimensional W).isOpen_compl.measurableSet]
    have hemp : (W : Set Euc)ᶜ ∩ Y' = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ ↦
      hx1 (hY'_sub hx2)
    rw [hemp, measure_empty]
  have hν₀_map : ν₀.map ι.linearIsometry = μ' := map_comap_eq_self hlin_emb hμ'_supp
  have hF_range : F ⊆ Set.range ι := hι_range.symm ▸ subset_affineSpan ℝ F
  have hF_img : ι '' Ω = F := Set.image_preimage_eq_of_subset hF_range
  rw [← hcast_dim, ae_hausdorffMeasure_restrict_iff ι hF_range]
  have hconv_eq (y : W) : indicatorConv F μ' (ι y) = indicatorConv Ω ν₀ y := by
    nth_rw 1 [← hF_img, ← hν₀_map]
    exact indicatorConv_image_affineIsometry ι hΩ_meas ν₀ y
  change ∀ᵐ y ∂(volume.restrict Ω), 1 ≤ indicatorConv F μ' (ι y)
  simp_rw [hconv_eq]
  have hcompact_ae (K : Set W) (hK_cpt : IsCompact K) (hK_sub : K ⊆ interior Ω) :
      ∀ᵐ y ∂(volume.restrict K), 1 ≤ indicatorConv Ω ν₀ y := by
    by_cases hK_pos : 0 < volume K
    · have hK_fin : volume K < ⊤ := hK_cpt.isBounded.measure_lt_top
      have htheta : ∀ θ < (1 : ℝ), volume {y ∈ K | indicatorConv Ω ν₀ y < θ} = 0 := by
        intro θ hθ
        let Sθ : Set W := {y ∈ K | indicatorConv Ω ν₀ y < θ}
        have hSθ_sub : Sθ ⊆ K := fun _ hy ↦ by dsimp only [Sθ] at hy; exact hy.1
        have hSθ_fin : volume Sθ < ⊤ := (measure_mono hSθ_sub).trans_lt hK_fin
        have hle_zero : volume.real Sθ ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have h1θ : 0 < (1 - θ) / 2 := by linarith
          let η : ℝ := min ((1 - θ) / 4) (volume.real Sθ / (2 * volume.real K))
          have hK_real_pos : 0 < volume.real K := ENNReal.toReal_pos hK_pos.ne' hK_fin.ne
          have hη0 : 0 < η := lt_min (by linarith) (div_pos hpos (by positivity))
          have hη1 : η < (1 - θ) / 2 := (min_le_left _ _).trans_lt (by linarith)
          have hbd := volumeReal_lt_theta_le_mul_of_compact_interior hA hA_int hB hB_int hFA hFB
            hx₀F hξ_norm hξ_A hξ_B hc eV heV_coe hge hzero hY'_meas hY'_sub hK_cpt hK_sub
            hK_pos hη0 hη1
          have hη2 : η ≤ volume.real Sθ / (2 * volume.real K) := min_le_right _ _
          have hmul : η * volume.real K ≤ volume.real Sθ / 2 := by
            have := mul_le_mul_of_nonneg_right hη2 hK_real_pos.le
            rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hK_real_pos.ne'] at this
          linarith
        have h0 : volume.real Sθ = 0 := le_antisymm hle_zero measureReal_nonneg
        rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff, or_iff_left hSθ_fin.ne] at h0
      rw [ae_restrict_iff' hK_cpt.isClosed.measurableSet, ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_)
        (measure_iUnion_null fun k : ℕ ↦ htheta (1 - 1 / ((k : ℝ) + 2)) (by
          have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
          linarith))
      rw [Set.mem_ofPred_eq, not_imp] at hy
      obtain ⟨hyK, hy_lt⟩ := hy
      push Not at hy_lt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hy_lt)
      refine Set.mem_iUnion.mpr ⟨k, hyK, ?_⟩
      have hlt' : (1 : ℝ) / ((k : ℝ) + 2) < 1 - indicatorConv Ω ν₀ y := by
        have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hle.trans_lt hk
      linarith
    · have h0 : volume K = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hK_pos)
      rw [Measure.restrict_eq_zero.mpr h0]
      simp
  let Kseq : ℕ → Set W := fun n ↦ Ω \ Metric.thickening (1 / ((n : ℝ) + 1)) (frontier Ω)
  have hK_cpt (n : ℕ) : IsCompact (Kseq n) := hΩ_cpt.diff Metric.isOpen_thickening
  have hK_sub (n : ℕ) : Kseq n ⊆ interior Ω := by
    intro y ⟨hyΩ, hynF⟩
    have hy_not_fr : y ∉ frontier Ω :=
      fun hfr ↦ hynF (Metric.self_subset_thickening (by positivity) (frontier Ω) hfr)
    by_contra hy_not_int
    refine hy_not_fr ⟨?_, hy_not_int⟩
    rw [hΩ_cpt.isClosed.closure_eq]
    exact hyΩ
  have hint_union : interior Ω ⊆ ⋃ n : ℕ, Kseq n := by
    intro y hy_int
    have hy_not_fr : y ∉ frontier Ω := fun hfr ↦ hfr.2 hy_int
    rw [← iInter_thickening_nat_inv_eq isClosed_frontier] at hy_not_fr
    simp only [Set.mem_iInter, not_forall] at hy_not_fr
    obtain ⟨n, hn⟩ := hy_not_fr
    exact Set.mem_iUnion.mpr ⟨n, interior_subset hy_int, hn⟩
  have hfr_zero : volume (Ω \ interior Ω) = 0 := by
    have heq : Ω \ interior Ω = frontier Ω := by
      ext y; simp [frontier_eq_closure_inter_closure, hΩ_cpt.isClosed.closure_eq, Set.sdiff_eq]
    rw [heq]
    exact hΩ_conv.addHaar_frontier volume
  rw [ae_restrict_iff' hΩ_meas, ae_iff]
  have hcov : {y | ¬(y ∈ Ω → 1 ≤ indicatorConv Ω ν₀ y)} ⊆
      (Ω \ interior Ω) ∪ ⋃ n : ℕ, {y ∈ Kseq n | ¬(1 ≤ indicatorConv Ω ν₀ y)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_imp] at hy
    by_cases hy_int : y ∈ interior Ω
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hint_union hy_int)
      exact Or.inr (Set.mem_iUnion.mpr ⟨n, hn, hy.2⟩)
    · exact Or.inl ⟨hy.1, hy_int⟩
  refine measure_mono_null hcov (measure_union_null hfr_zero (measure_iUnion_null fun n ↦ ?_))
  have hae_n := hcompact_ae (Kseq n) (hK_cpt n) (hK_sub n)
  rw [ae_restrict_iff' (hK_cpt n).isClosed.measurableSet, ae_iff] at hae_n
  simpa only [not_imp] using hae_n

/-- Equivalent Borel-measure formulation of **Lemma 5.8**: if
`σ_F := μH[(d - 1 : ℝ)].restrict F` and `μ' := μ.restrict (intrinsicInterior ℝ (F - F))`, then
`σ_F E ≤ (σ_F ∗ μ') E` for every measurable (Borel) set `E`. -/
theorem measure_le_conv_facet_of_disjoint_interior {d : ℕ}
    {A B F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hB : Convex.IsPolytope B) (hB_int : (interior B).Nonempty)
    (hdisj : Disjoint (interior A) (interior B))
    (hFA : Convex.IsFacet A F) (hFB : Convex.IsFacet B F)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsLocallyFiniteMeasure μ]
    (hge : ∀ᵐ x ∂(volume.restrict A), 1 ≤ indicatorConv A μ x)
    (hzero : ∀ᵐ x ∂(volume.restrict B), indicatorConv A μ x = 0)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (μH[(d - 1 : ℝ)].restrict F) E ≤
      ((μH[(d - 1 : ℝ)].restrict F) ∗ (μ.restrict (intrinsicInterior ℝ (F - F)))) E := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let σF : Measure Euc := μH[(d - 1 : ℝ)].restrict F
  let μ' : Measure Euc := μ.restrict (intrinsicInterior ℝ (F - F))
  have hF_poly : Convex.IsPolytope F := hA.of_isFace hFA.isFace
  have hF_meas : MeasurableSet F := hF_poly.isCompact.isClosed.measurableSet
  have htop : vectorSpan ℝ A = ⊤ := vectorSpan_eq_top_of_nonempty_interior hA_int
  have hW_dim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := by
    have hf := hFA.finrank_vectorSpan
    rwa [htop, finrank_top, finrank_euclideanSpace_fin] at hf
  have hd1 : 1 ≤ d := by omega
  have hcast_dim : ((Module.finrank ℝ (vectorSpan ℝ F) : ℕ) : ℝ) = (d - 1 : ℝ) := by
    rw [show Module.finrank ℝ (vectorSpan ℝ F) = d - 1 by omega, Nat.cast_sub hd1, Nat.cast_one]
  obtain ⟨ι, hι_range⟩ := exists_affineIsometry_affineSubspace (affineSpan ℝ F)
    (hFA.nonempty.mono (subset_affineSpan ℝ F))
    (show Module.finrank ℝ (affineSpan ℝ F).direction = Module.finrank ℝ (vectorSpan ℝ F) by
      rw [direction_affineSpan])
  have hF_sub : F ⊆ Set.range ι := hι_range.symm ▸ subset_affineSpan ℝ F
  obtain ⟨c, _, hc_eq⟩ := hausdorffMeasure_restrict_eq_smul_map_volume ι hF_sub
  have hσF_fin : IsFiniteMeasure σF := by
    refine ⟨?_⟩
    dsimp only [σF]
    rw [← hcast_dim]
    change (μH[(Module.finrank ℝ (vectorSpan ℝ F) : ℝ)].restrict F) Set.univ < ⊤
    have hfin_eq :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (vectorSpan ℝ F)))) =
          Module.finrank ℝ (vectorSpan ℝ F) :=
      finrank_euclideanSpace_fin
    rw [← hfin_eq, hc_eq]
    have hΩ_cpt : IsCompact (ι ⁻¹' F) :=
      (isClosedEmbedding_affineIsometry ι).isCompact_preimage hF_poly.isCompact
    rw [smul_apply, Measure.map_apply (measurableEmbedding_affineIsometry ι).measurable
      MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΩ_cpt.isBounded.measure_lt_top
  have hμ'_fin : IsFiniteMeasure μ' :=
    ⟨by
      dsimp only [μ']
      rw [Measure.restrict_apply_univ]
      exact (measure_mono intrinsicInterior_subset).trans_lt
        (hF_poly.isCompact.isBounded.sub hF_poly.isCompact.isBounded).measure_lt_top⟩
  have hae := one_le_indicatorConv_facet_of_disjoint_interior
    hA hA_int hB hB_int hdisj hFA hFB hge hzero
  have hae_E : ∀ᵐ y ∂(σF.restrict E), 1 ≤ indicatorConv F μ' y :=
    ae_restrict_of_ae hae
  have h1 : σF E ≤ ∫⁻ y in E, ENNReal.ofReal (indicatorConv F μ' y) ∂σF := by
    calc σF E = ∫⁻ _y in E, 1 ∂σF := (setLIntegral_one E).symm
      _ ≤ ∫⁻ y in E, ENNReal.ofReal (indicatorConv F μ' y) ∂σF := by
          refine lintegral_mono_ae (hae_E.mono fun y hy ↦ ?_)
          simpa using ENNReal.ofReal_le_ofReal hy
  have hpt (y : Euc) : ENNReal.ofReal (indicatorConv F μ' y) =
      ∫⁻ t, F.indicator (1 : Euc → ℝ≥0∞) (y - t) ∂μ' := by
    rw [indicatorConv_apply,
      ofReal_integral_eq_lintegral_ofReal
        (integrable_indicator_sub hF_meas hF_poly.isCompact.isBounded μ' y)
        (Filter.Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact lintegral_congr fun t ↦ by by_cases h : y - t ∈ F <;> simp [h]
  have hm : Measurable (Function.uncurry fun y t : Euc ↦
      E.indicator (1 : Euc → ℝ≥0∞) y * F.indicator (1 : Euc → ℝ≥0∞) (y - t)) :=
    ((measurable_one.indicator hE).comp measurable_fst).mul
      ((measurable_one.indicator hF_meas).comp (measurable_fst.sub measurable_snd))
  have h2 : ∫⁻ y in E, ENNReal.ofReal (indicatorConv F μ' y) ∂σF =
      ∫⁻ t, ∫⁻ y, E.indicator (1 : Euc → ℝ≥0∞) y * F.indicator (1 : Euc → ℝ≥0∞) (y - t)
        ∂σF ∂μ' := by
    simp_rw [hpt]
    rw [← lintegral_indicator hE]
    have hmul :
        (fun y ↦ E.indicator (fun z ↦ ∫⁻ t, F.indicator (1 : Euc → ℝ≥0∞) (z - t) ∂μ') y) =
        fun y ↦ ∫⁻ t, E.indicator (1 : Euc → ℝ≥0∞) y *
          F.indicator (1 : Euc → ℝ≥0∞) (y - t) ∂μ' := by
      ext y
      by_cases hyE : y ∈ E
      · simp [hyE]
      · simp [hyE]
    rw [hmul, lintegral_lintegral_swap hm.aemeasurable]
  have h3 (t : Euc) :
      ∫⁻ y, E.indicator (1 : Euc → ℝ≥0∞) y * F.indicator (1 : Euc → ℝ≥0∞) (y - t) ∂σF ≤
        ∫⁻ x, E.indicator (1 : Euc → ℝ≥0∞) (t + x) ∂σF := by
    have hind_l : (fun y ↦ E.indicator (1 : Euc → ℝ≥0∞) y *
        F.indicator (1 : Euc → ℝ≥0∞) (y - t)) =
        (E ∩ (t +ᵥ F)).indicator (1 : Euc → ℝ≥0∞) := by
      ext y
      have hmem : y - t ∈ F ↔ y ∈ t +ᵥ F := by
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
      by_cases hyE : y ∈ E <;> by_cases hyF : y - t ∈ F <;> simp [hyE, hyF, hmem.mp, mt hmem.mpr]
    have hind_r : (fun x ↦ E.indicator (1 : Euc → ℝ≥0∞) (t + x)) =
        ((-t) +ᵥ E).indicator (1 : Euc → ℝ≥0∞) := by
      ext x
      have hmem : t + x ∈ E ↔ x ∈ (-t) +ᵥ E := by
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      by_cases htx : t + x ∈ E <;> simp [htx, hmem.mp, mt hmem.mpr]
    rw [hind_l, hind_r,
      lintegral_indicator_one (hE.inter (hF_meas.const_vadd t)),
      lintegral_indicator_one (hE.const_vadd (-t))]
    change μH[(d - 1 : ℝ)].restrict F (E ∩ (t +ᵥ F)) ≤
      μH[(d - 1 : ℝ)].restrict F ((-t) +ᵥ E)
    rw [Measure.restrict_apply (hE.inter (hF_meas.const_vadd t)),
      Measure.restrict_apply (hE.const_vadd (-t))]
    have hiso : Isometry (fun z : Euc ↦ (-t) +ᵥ z) :=
      Isometry.of_dist_eq fun x y ↦ by simp [vadd_eq_add]
    have himg : (fun z : Euc ↦ (-t) +ᵥ z) '' (E ∩ (t +ᵥ F)) = ((-t) +ᵥ E) ∩ F := by
      ext z; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, neg_neg]
      constructor
      · rintro ⟨w, ⟨hwE, hwF⟩, rfl⟩
        exact ⟨by simpa [add_assoc] using hwE, by simpa [add_assoc] using hwF⟩
      · rintro ⟨hzE, hzF⟩
        exact ⟨t + z, ⟨by simpa using hzE, by simpa [add_assoc] using hzF⟩, by abel⟩
    have hdim_nn : (0 : ℝ) ≤ d - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith
    calc μH[(d - 1 : ℝ)] (E ∩ (t +ᵥ F) ∩ F)
        ≤ μH[(d - 1 : ℝ)] (E ∩ (t +ᵥ F)) := measure_mono Set.inter_subset_left
      _ = μH[(d - 1 : ℝ)] ((fun z : Euc ↦ (-t) +ᵥ z) '' (E ∩ (t +ᵥ F))) :=
            (hiso.hausdorffMeasure_image (Or.inl hdim_nn) (E ∩ (t +ᵥ F))).symm
      _ = μH[(d - 1 : ℝ)] (((-t) +ᵥ E) ∩ F) := by rw [himg]
  have h4 : ∫⁻ t, ∫⁻ x, E.indicator (1 : Euc → ℝ≥0∞) (t + x) ∂σF ∂μ' = (σF ∗ μ') E := by
    rw [← Measure.lintegral_conv (measurable_one.indicator hE), Measure.conv_comm,
      lintegral_indicator_one hE]
  exact h1.trans (h2.le.trans ((lintegral_mono h3).trans h4.le))

end Lemma58

/-! ### 4. Subfacet dihedral wedge asymptotic (Lemma 5.9) -/

section Lemma59

/-- **Lemma 5.9**: Let `A ⊆ ℝ^d` be a convex polytope with nonempty interior,
let `G = F₁ ∩ F₂` be a subfacet where two distinct facets `F₁, F₂` meet, and let `μ` be a finite
measure supported in `G - G` satisfying `1 ≤ indicatorConv G μ` a.e. on `G` with respect to
`(d - 2)`-dimensional Hausdorff measure. Then for any `η > 0`, as `δ → 0⁺`, the proportion of
points `x` in the dihedral wedge `Q_δ = (G + S_δ) ∩ H₁⁻ ∩ H₂⁻` with `indicatorConv A μ x < 1 - η`
tends to `0`. -/
theorem tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ G - G)
    (hge : ∀ᵐ x ∂(μH[(d - 2 : ℝ)].restrict G), 1 ≤ indicatorConv G μ x)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun δ : ℝ ↦
      volume.real {x ∈ (G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂ |
        indicatorConv A μ x < 1 - η} /
      volume.real ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂))
      (𝓝[>] 0) (𝓝 0) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀G⟩ := hG.nonempty
  let W : Submodule ℝ Euc := vectorSpan ℝ G
  have htop : vectorSpan ℝ A = ⊤ := vectorSpan_eq_top_of_nonempty_interior hint
  have hW_dim : Module.finrank ℝ W + 2 = d := by
    have hg := hG.affineDim_add_two
    rw [Convex.affineDim_def, Convex.affineDim_def, htop, finrank_top,
      finrank_euclideanSpace_fin] at hg
    exact hg
  have hd2 : 2 ≤ d := by omega
  have hcast_dim : ((Module.finrank ℝ W : ℕ) : ℝ) = (d - 2 : ℝ) := by
    rw [show Module.finrank ℝ W = d - 2 by omega, Nat.cast_sub hd2, Nat.cast_ofNat]
  let Ψ : W × Wᗮ ≃ᵐ Euc :=
    measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_apply (y : W) (w : Wᗮ) : Ψ (y, w) = x₀ + ((y : Euc) + (w : Euc)) :=
    measurableEquivOrthogonalSplit_apply x₀ W _ _ (y, w)
  let Ψ_homeo : W × Wᗮ ≃ₜ Euc :=
    (WithLp.homeomorphProd 2 W Wᗮ).symm.trans
      (orthogonalSplitEquiv x₀ W (LinearIsometryEquiv.refl ℝ W)
        (LinearIsometryEquiv.refl ℝ Wᗮ)).toHomeomorph
  have hΨ_coe (p : W × Wᗮ) : Ψ_homeo p = Ψ p := by
    dsimp only [Ψ, Ψ_homeo]; rw [measurableEquivOrthogonalSplit_def]; rfl
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_lin (y : W) : (ι.linearIsometry y : Euc) = (y : Euc) := rfl
  have hι_range : Set.range ι = (affineSpan ℝ G : Set Euc) := range_vadd_subtypeₗᵢ hx₀G
  let ΩG : Set W := ι ⁻¹' G
  have hG_poly : Convex.IsPolytope G := hG.isPolytope hA
  have hΩG_cpt : IsCompact ΩG :=
    (isClosedEmbedding_affineIsometry ι).isCompact_preimage hG_poly.isCompact
  have hΩG_meas : MeasurableSet ΩG := hΩG_cpt.isClosed.measurableSet
  have hG_range : G ⊆ Set.range ι := hι_range.symm ▸ subset_affineSpan ℝ G
  have hG_img : ι '' ΩG = G := Set.image_preimage_eq_of_subset hG_range
  let ν₀ : Measure W := μ.comap ι.linearIsometry
  have hlin_emb : MeasurableEmbedding ι.linearIsometry :=
    measurableEmbedding_affineIsometry ι.linearIsometry.toAffineIsometry
  have hrange_lin : Set.range ι.linearIsometry = (W : Set Euc) := by
    ext z; simp [hι_lin]
  have hGG_sub_W : G - G ⊆ (W : Set Euc) := by
    rintro _ ⟨g₁, hg₁, g₂, hg₂, rfl⟩
    exact vsub_mem_vectorSpan ℝ hg₁ hg₂
  have hμ_supp_W : μ (Set.range ι.linearIsometry)ᶜ = 0 := by
    rw [hrange_lin]
    exact measure_mono_null (Set.compl_subset_compl.mpr (hsupp.trans hGG_sub_W))
      (Measure.measure_compl_support (μ := μ))
  have hν₀_map : ν₀.map ι.linearIsometry = μ := map_comap_eq_self hlin_emb hμ_supp_W
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    ⟨by
      dsimp only [ν₀]
      rw [Measure.comap_apply _ hlin_emb.injective
        (fun _ h ↦ hlin_emb.measurableSet_image.mpr h) μ MeasurableSet.univ]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ Set.univ)⟩
  have hge_W : ∀ᵐ y ∂(volume.restrict ΩG), 1 ≤ indicatorConv ΩG ν₀ y := by
    rw [← hcast_dim, ae_hausdorffMeasure_restrict_iff ι hG_range] at hge
    refine hge.mono fun y hy ↦ ?_
    have hconv_eq : indicatorConv G μ (ι y) = indicatorConv ΩG ν₀ y := by
      nth_rw 1 [← hG_img, ← hν₀_map]
      exact indicatorConv_image_affineIsometry ι hΩG_meas ν₀ y
    rwa [← hconv_eq]
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hGF₂ : G ⊆ F₂ := hG_eq ▸ Set.inter_subset_right
  have horth_nc {F : Set Euc} (hGF : G ⊆ F) {u : Euc} (hu : u ∈ Convex.normalCone A F) (y : W) :
      ⟪(y : Euc), u⟫ = 0 :=
    (Submodule.orthogonal_le (vectorSpan_mono ℝ hGF)
      (Convex.normalCone_subset_orthogonal_vectorSpan A F hu)) y y.2
  let C_cone : Set Wᗮ :=
    {w : Wᗮ | x₀ + (w : Euc) ∈ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂}
  have hC_closed : IsClosed C_cone := by
    have hcont : Continuous fun w : Wᗮ ↦ x₀ + (w : Euc) :=
      continuous_const.add continuous_subtype_val
    exact ((isClosed_facetSupportHalfspace A F₁).inter
      (isClosed_facetSupportHalfspace A F₂)).preimage hcont
  have hhalf_iff (y : W) (w : Wᗮ) :
      Ψ (y, w) ∈ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂ ↔ w ∈ C_cone := by
    have hF_iff {F : Set Euc} (hGF : G ⊆ F) :
        Ψ (y, w) ∈ facetSupportHalfspace A F ↔ x₀ + (w : Euc) ∈ facetSupportHalfspace A F := by
      simp only [mem_facetSupportHalfspace_iff, hΨ_apply]
      refine forall₂_congr fun u hu ↦ forall₂_congr fun p _ ↦ ?_
      rw [show x₀ + ((y : Euc) + (w : Euc)) = (x₀ + (w : Euc)) + (y : Euc) by abel,
        inner_add_left, horth_nc hGF hu y, add_zero]
    exact and_congr (hF_iff hGF₁) (hF_iff hGF₂)
  have hQ_pre (δ : ℝ) :
      Ψ ⁻¹' ((G + (((Wᗮ : Set Euc)) ∩ Metric.closedBall 0 δ)) ∩
        facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂) =
      ΩG ×ˢ (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ) := by
    ext ⟨y, w⟩
    have hgs : Ψ (y, w) ∈ G + ((Wᗮ : Set Euc) ∩ Metric.closedBall 0 δ) ↔
        y ∈ ΩG ∧ w ∈ Metric.closedBall (0 : Wᗮ) δ := by
      constructor
      · rintro ⟨g, hgG, q, ⟨hq_orth, hq_ball⟩, hgq⟩
        obtain ⟨y', rfl⟩ : ∃ y' : W, ι y' = g := by
          rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ G hgG
        have heq : Ψ (y', ⟨q, hq_orth⟩) = Ψ (y, w) := by
          rw [hΨ_apply, ← hgq, hι_apply]; dsimp only; rw [add_assoc]
        obtain ⟨rfl, hwq⟩ := Prod.mk.inj (Ψ.injective heq)
        exact ⟨hgG, by rw [← hwq]; simpa [Metric.mem_closedBall, dist_zero_right] using hq_ball⟩
      · rintro ⟨hyΩ, hw_ball⟩
        refine ⟨ι y, hyΩ, (w : Euc), ⟨w.2, ?_⟩, ?_⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
        · dsimp only; rw [hι_apply, hΨ_apply, add_assoc]
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod]
    have hmem_iff := hhalf_iff y w
    simp only [Set.mem_inter_iff] at hmem_iff
    rw [hgs]
    tauto
  obtain ⟨C, hC_pos, hC_spec⟩ :=
    exists_pos_volumeReal_subfacet_wedge_eq_mul_sq hA hint hG hF₁ hF₂ hG_eq
  let Qδ (δ : ℝ) : Set Euc :=
    (G + (((Wᗮ : Set Euc)) ∩ Metric.closedBall 0 δ)) ∩
      facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂
  let Pδ (δ : ℝ) : Set Euc :=
    {z ∈ A | Metric.infDist z (affineSpan ℝ G : Set Euc) ≤ δ}
  have hbd_for_pos {δ : ℝ} (hδ : 0 < δ) :
      volume.real {x ∈ Qδ δ | indicatorConv A μ x < 1 - η} / volume.real (Qδ δ) ≤
        (μ.real Set.univ / (η * C)) * (volume.real (symmDiff (Pδ δ) (Qδ δ)) / δ ^ 2) := by
    have hScone_cpt : IsCompact (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ) :=
      (isCompact_closedBall (0 : Wᗮ) δ).inter_left hC_closed
    have hQδ_cpt : IsCompact (Qδ δ) := by
      have himg : Ψ_homeo '' (ΩG ×ˢ (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ)) = Qδ δ := by
        ext z
        simp only [Set.mem_image, hΨ_coe]
        constructor
        · rintro ⟨p, hp, rfl⟩
          dsimp only [Qδ]
          rw [← Set.mem_preimage (f := Ψ), hQ_pre δ]
          exact hp
        · intro hz
          refine ⟨Ψ.symm z, ?_, by simp⟩
          rw [← hQ_pre δ, Set.mem_preimage, MeasurableEquiv.apply_symm_apply]
          exact hz
      rw [← himg]
      exact (hΩG_cpt.prod hScone_cpt).image Ψ_homeo.continuous
    have hQδ_meas : MeasurableSet (Qδ δ) := hQδ_cpt.isClosed.measurableSet
    have hQδ_bdd : Bornology.IsBounded (Qδ δ) := hQδ_cpt.isBounded
    have hPδ_closed : IsClosed (Pδ δ) :=
      hA.isCompact.isClosed.inter
        (isClosed_le (Metric.continuous_infDist_pt (affineSpan ℝ G : Set Euc)) continuous_const)
    have hPδ_meas : MeasurableSet (Pδ δ) := hPδ_closed.measurableSet
    have hPδ_bdd : Bornology.IsBounded (Pδ δ) := hA.isCompact.isBounded.subset fun _ h ↦ h.1
    have hAP_eq : ∀ z ∈ Qδ δ, indicatorConv A μ z = indicatorConv (Pδ δ) μ z := by
      intro z hzQ
      have hz_gs : z ∈ (affineSpan ℝ G : Set Euc) +
          (((Wᗮ : Set Euc)) ∩ Metric.closedBall 0 δ) := by
        obtain ⟨⟨hgs, _⟩, _⟩ := hzQ
        obtain ⟨g, hgG, q, hq, hgq⟩ := hgs
        exact ⟨g, subset_affineSpan ℝ G hgG, q, hq, hgq⟩
      have hinf_z : Metric.infDist z (affineSpan ℝ G : Set Euc) ≤ δ :=
        (mem_affineSpan_add_orthogonal_closedBall_iff_infDist_le hG.nonempty hδ.le z).mp hz_gs
      let y_z : W := W.orthogonalProjectionOnto (z - x₀)
      let w_z : Wᗮ := Wᗮ.orthogonalProjectionOnto (z - x₀)
      have hz_split : z = x₀ + ((y_z : Euc) + (w_z : Euc)) := by
        have hsp := W.starProjection_add_starProjection_orthogonal (z - x₀)
        change (y_z : Euc) + (w_z : Euc) = z - x₀ at hsp
        rw [hsp]; abel
      have hw_norm : ‖w_z‖ ≤ δ := by
        rwa [hz_split, infDist_vadd_orthogonal_affineSpan hx₀G y_z w_z] at hinf_z
      rw [indicatorConv_apply, indicatorConv_apply]
      refine integral_congr_ae ?_
      have hGG_ae : ∀ᵐ t ∂μ, t ∈ G - G := by
        rw [ae_iff]
        exact measure_mono_null (Set.compl_subset_compl.mpr hsupp)
          (Measure.measure_compl_support (μ := μ))
      filter_upwards [hGG_ae] with t htGG
      have htW : t ∈ W := hGG_sub_W htGG
      have hzmt_split : z - t = x₀ + (((y_z - ⟨t, htW⟩ : W) : Euc) + (w_z : Euc)) := by
        rw [hz_split]
        change x₀ + ((y_z : Euc) + (w_z : Euc)) - t = x₀ + (((y_z : Euc) - t) + (w_z : Euc))
        abel
      have hinf_zt : Metric.infDist (z - t) (affineSpan ℝ G : Set Euc) ≤ δ := by
        rw [hzmt_split, infDist_vadd_orthogonal_affineSpan hx₀G (y_z - ⟨t, htW⟩) w_z]
        exact hw_norm
      have hmem_iff : z - t ∈ A ↔ z - t ∈ Pδ δ :=
        ⟨fun hA' ↦ ⟨hA', hinf_zt⟩, fun hP' ↦ hP'.1⟩
      by_cases h : z - t ∈ A <;> simp [h, hmem_iff.mp, mt hmem_iff.mpr]
    have hQ_ae : ∀ᵐ z ∂(volume.restrict (Qδ δ)), 1 ≤ indicatorConv (Qδ δ) μ z := by
      have hPsi_res :
          MeasurePreserving Ψ ((volume.prod volume).restrict (Ψ ⁻¹' Qδ δ))
            (volume.restrict (Qδ δ)) :=
        hΨ_mp.restrict_preimage_emb Ψ.measurableEmbedding (Qδ δ)
      rw [← hPsi_res.map_eq, Ψ.measurableEmbedding.ae_map_iff, hQ_pre δ, ← Measure.prod_restrict]
      have hfst : ∀ᵐ p ∂((volume.restrict ΩG).prod
          (volume.restrict (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ))),
          1 ≤ indicatorConv ΩG ν₀ p.1 :=
        Measure.quasiMeasurePreserving_fst.ae hge_W
      have hsnd : ∀ᵐ p ∂((volume.restrict ΩG).prod
          (volume.restrict (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ))),
          p.2 ∈ C_cone ∩ Metric.closedBall (0 : Wᗮ) δ := by
        rw [Measure.prod_restrict]
        exact (ae_restrict_mem (hΩG_meas.prod hScone_cpt.isClosed.measurableSet)).mono
          fun _ hp ↦ hp.2
      filter_upwards [hfst, hsnd] with p hp_ge hp_cone
      rcases p with ⟨y, w⟩
      have hconv_eq : indicatorConv (Qδ δ) μ (Ψ (y, w)) = indicatorConv ΩG ν₀ y := by
        have hm : Measurable fun t : Euc ↦
            (Qδ δ).indicator (fun _ ↦ (1 : ℝ)) (Ψ (y, w) - t) :=
          (measurable_const.indicator hQδ_meas).comp
            (continuous_const.sub continuous_id).measurable
        rw [indicatorConv_apply, indicatorConv_apply, ← hν₀_map,
          integral_map hlin_emb.measurable.aemeasurable hm.aestronglyMeasurable]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        have hsub_Ψ : Ψ (y, w) - ι.linearIsometry u = Ψ (y - u, w) := by
          rw [hΨ_apply, hΨ_apply, hι_lin]
          change x₀ + ((y : Euc) + (w : Euc)) - (u : Euc) =
            x₀ + (((y : Euc) - (u : Euc)) + (w : Euc))
          abel
        have hmem_iff : Ψ (y, w) - ι.linearIsometry u ∈ Qδ δ ↔ y - u ∈ ΩG := by
          rw [hsub_Ψ, ← Set.mem_preimage (f := Ψ), hQ_pre δ, Set.mem_prod]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp_cone⟩⟩
        by_cases h : y - u ∈ ΩG <;> simp [h, hmem_iff.mpr, mt hmem_iff.mp]
      rwa [hconv_eq]
    let Bδ : Set Euc := {x ∈ Qδ δ | indicatorConv A μ x < 1 - η}
    have hBδ_sub : Bδ ⊆ Qδ δ := fun _ h ↦ by dsimp only [Bδ] at h; exact h.1
    have hBδ_meas : MeasurableSet Bδ :=
      hQδ_meas.inter ((stronglyMeasurable_indicatorConv
        hA.isCompact.isClosed.measurableSet μ).measurable measurableSet_Iio)
    have hBδ_fin : volume Bδ ≠ ⊤ :=
      ((measure_mono hBδ_sub).trans_lt (hC_spec δ hδ).2.2).ne
    have hae_symm : ∀ᵐ z ∂(volume.restrict Bδ), η ≤ indicatorConv (symmDiff (Pδ δ) (Qδ δ)) μ z := by
      have hQ_B : ∀ᵐ z ∂(volume.restrict Bδ), 1 ≤ indicatorConv (Qδ δ) μ z :=
        ae_restrict_of_ae_restrict_of_subset hBδ_sub hQ_ae
      have hmem_B : ∀ᵐ z ∂(volume.restrict Bδ), z ∈ Bδ := ae_restrict_mem hBδ_meas
      filter_upwards [hQ_B, hmem_B] with z hzQ ⟨hzQδ, hz_lt⟩
      rw [hAP_eq z hzQδ] at hz_lt
      have hstab := indicatorConv_sub_le_symmDiff hPδ_meas hPδ_bdd hQδ_meas hQδ_bdd μ z
      have hle_diff : η ≤ indicatorConv (Qδ δ) μ z - indicatorConv (Pδ δ) μ z := by linarith
      have habs : indicatorConv (Qδ δ) μ z - indicatorConv (Pδ δ) μ z ≤
          |indicatorConv (Pδ δ) μ z - indicatorConv (Qδ δ) μ z| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      exact hle_diff.trans (habs.trans hstab)
    have hmarkov :=
      markov_indicatorConv_symmDiff hPδ_meas hPδ_bdd hQδ_meas hQδ_bdd hBδ_fin hae_symm
    have hQδ_real : volume.real (Qδ δ) = C * δ ^ 2 := (hC_spec δ hδ).1
    have hQδ_real_pos : 0 < volume.real (Qδ δ) := by rw [hQδ_real]; positivity
    have hdiv1 : volume.real Bδ ≤ volume.real (symmDiff (Pδ δ) (Qδ δ)) * μ.real Set.univ / η :=
      (le_div_iff₀ hη).mpr (by linarith)
    have hdiv2 : volume.real Bδ / volume.real (Qδ δ) ≤
        (volume.real (symmDiff (Pδ δ) (Qδ δ)) * μ.real Set.univ / η) / (C * δ ^ 2) := by
      rw [← hQδ_real]
      exact div_le_div_of_nonneg_right hdiv1 hQδ_real_pos.le
    refine hdiv2.trans_eq ?_
    ring
  have htend_symm :=
    tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero hA hint hG hF₁ hF₂ hne hG_eq
  have htend_up : Tendsto
      (fun δ : ℝ ↦ (μ.real Set.univ / (η * C)) * (volume.real (symmDiff (Pδ δ) (Qδ δ)) / δ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using htend_symm.const_mul (μ.real Set.univ / (η * C))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_up ?_ ?_
  · exact Filter.Eventually.of_forall fun δ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hbd_for_pos hδ

/-- Explicit outward-normal halfspace form of
`tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero`. -/
theorem tendsto_subfacet_wedge_halfspaces_indicatorConv_lt_div_volumeReal_zero {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : ℝ} (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂)
    (hξ₁_norm : ‖ξ₁‖ = 1) (hξ₁_mem : ξ₁ ∈ Convex.normalCone A F₁) (hc₁ : ∀ y ∈ F₁, ⟪y, ξ₁⟫ = c₁)
    (hξ₂_norm : ‖ξ₂‖ = 1) (hξ₂_mem : ξ₂ ∈ Convex.normalCone A F₂) (hc₂ : ∀ y ∈ F₂, ⟪y, ξ₂⟫ = c₂)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : Measure.support μ ⊆ G - G)
    (hge : ∀ᵐ x ∂(μH[(d - 2 : ℝ)].restrict G), 1 ≤ indicatorConv G μ x)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun δ : ℝ ↦
      volume.real {x ∈ (G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩ {z | ⟪z, ξ₁⟫ ≤ c₁} ∩ {z | ⟪z, ξ₂⟫ ≤ c₂} |
        indicatorConv A μ x < 1 - η} /
      volume.real ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩ {z | ⟪z, ξ₁⟫ ≤ c₁} ∩ {z | ⟪z, ξ₂⟫ ≤ c₂}))
      (𝓝[>] 0) (𝓝 0) := by
  rw [← (facetSupportHalfspace_eq_halfspace hA hint hF₁ hξ₁_norm hξ₁_mem hc₁).1,
    ← (facetSupportHalfspace_eq_halfspace hA hint hF₂ hξ₂_norm hξ₂_mem hc₂).1]
  exact tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero
    hA hint hG hF₁ hF₂ hne hG_eq hsupp hge hη

end Lemma59

end Papers.arxiv_1904_12262
