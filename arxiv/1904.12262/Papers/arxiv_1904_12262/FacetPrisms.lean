module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262,
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_12262.FacetCovering

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Facet Translation Vectors, Shifted Measures, and Facet Prism Weak Coverings

Formalization of Sections 6.1–6.3 (Equation (6.1), Lemmas 6.2 and 6.3, and the
geometric configuration of Figure 6.1) of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for
convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms:

1. **Facet translation vectors and shifted relative-interior carriers (Equation (6.1))**:
   `facetTransVec` ($\tau_i = 2 c(F_i)$), `facetRelintShift`
   ($T_i = \mathrm{relint}(F_i - F_i) + \tau_i = 2\,\mathrm{relint}(F_i)$), pairwise disjointness of
   $T_i$ across distinct facets, `facetRestrMeasure` ($\mu'_i = \mu \cdot \mathbf{1}_{T_i}$), and
   `facetShiftedMeasure` ($\nu'_i = \mu'_i \ast \delta_{-\tau_i}$).
2. **Lemma 6.2**: $\mathbf{1}_{F_i} \ast \nu'_i \ge 1$ almost everywhere on
   $F_i$ with respect to $\mathcal{H}^{d-1}$.
3. **Facet prisms and Lemma 6.3 (Figure 6.1)**:
   `innerFacetPrism` ($C_i = \mathrm{conv}(F_i \cup (F_i - \tau_i)) \subseteq A$) and
   `outerFacetPrism` ($D_i = C_i + \tau_i = \mathrm{conv}(F_i \cup (F_i + \tau_i))$), proving
   $\mathbf{1}_{C_i} \ast \mu'_i \ge 1$ almost everywhere on $D_i$.

## Main declarations

- `Papers.arxiv_1904_12262.facetTransVec`, `Papers.arxiv_1904_12262.facetRelintShift`,
  `Papers.arxiv_1904_12262.facetRelintShift_eq_two_smul_intrinsicInterior`,
  `Papers.arxiv_1904_12262.disjoint_facetRelintShift_of_ne`
- `Papers.arxiv_1904_12262.facetRestrMeasure`, `Papers.arxiv_1904_12262.facetShiftedMeasure`,
  `Papers.arxiv_1904_12262.one_le_indicatorConv_facet_facetShiftedMeasure` (Lemma 6.2)
- `Papers.arxiv_1904_12262.innerFacetPrism`, `Papers.arxiv_1904_12262.outerFacetPrism`,
  `Papers.arxiv_1904_12262.exists_prism_param`,
  `Papers.arxiv_1904_12262.one_le_indicatorConv_innerFacetPrism` (Lemma 6.3)

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`): Section 6.1–6.3 (lines
2347–2645, Equation (6.1), Lemmas 6.2–6.3, Figure 6.1).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Facet translation vectors and shifted relative-interior carriers (Sections 6.1–6.2) -/

section FacetCarriers

/-- Pushforward of `μ.comap f` along a measurable embedding `f` recovers `μ` when `μ` is supported
on `Set.range f`. -/
theorem measure_map_comap_eq_self {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

/-- Any set with nonempty interior in a real normed space spans the whole space. -/
theorem vectorSpan_eq_top_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set E} (hint : (interior A).Nonempty) : vectorSpan ℝ A = ⊤ := by
  refine top_unique ?_
  have h1 : vectorSpan ℝ (interior A) = ⊤ := by
    rw [← direction_affineSpan, isOpen_interior.affineSpan_eq_top hint,
      AffineSubspace.direction_top]
  exact h1.symm ▸ vectorSpan_mono ℝ interior_subset

/-- Translating `vectorSpan ℝ S` by `x₀ ∈ S` via an affine isometry gives `affineSpan ℝ S`. -/
theorem range_vadd_subtypeₗᵢ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

/-- For `x₀ ∈ F`, `vectorSpan ℝ F` embedded at `0` has range `affineSpan ℝ (F - F)`. -/
theorem range_subtypeₗᵢ_diff_self {E : Type*} [NormedAddCommGroup E]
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

/-- The canonical translation vector $\tau_F = 2 c(F)$ carrying $-F$ onto $F = -F + \tau_F$ when
`F` is centrally symmetric (`main.tex:2371–2375`). -/
@[expose] def facetTransVec {E : Type*} [AddCommGroup E] (F : Set E) : E :=
  2 • Convex.symmetryCenter F

theorem facetTransVec_def {E : Type*} [AddCommGroup E] (F : Set E) :
    facetTransVec F = 2 • Convex.symmetryCenter F := rfl

/-- For a centrally symmetric set `F`, `F = facetTransVec F +ᵥ (-F)`. -/
theorem eq_facetTransVec_vadd_neg {E : Type*} [AddCommGroup E] {F : Set E}
    (hF : PaperLib.Convex.IsCentrallySymmetric F) : F = facetTransVec F +ᵥ (-F) :=
  Convex.eq_two_smul_symmetryCenter_vadd_neg hF

/-- For a centrally symmetric set `F`, `(-facetTransVec F) +ᵥ F = -F`. -/
theorem neg_facetTransVec_vadd_eq_neg {E : Type*} [AddCommGroup E] {F : Set E}
    (hF : PaperLib.Convex.IsCentrallySymmetric F) : (-facetTransVec F) +ᵥ F = -F := by
  have h := eq_facetTransVec_vadd_neg hF
  calc (-facetTransVec F) +ᵥ F
      = (-facetTransVec F) +ᵥ (facetTransVec F +ᵥ (-F)) := by rw [← h]
    _ = -F := by rw [vadd_vadd, neg_add_cancel, zero_vadd]

/-- Reflecting `x ∈ F` via `facetTransVec F - x` stays in `F`. -/
theorem facetTransVec_sub_mem {E : Type*} [AddCommGroup E] {F : Set E}
    (hF : PaperLib.Convex.IsCentrallySymmetric F) {x : E} (hx : x ∈ F) :
    facetTransVec F - x ∈ F :=
  Convex.two_smul_symmetryCenter_sub_mem hF hx

/-- The shifted relative-interior difference set $T_F := \mathrm{relint}(F - F) + \tau_F$
(Equation (6.1), `main.tex:2388`). -/
@[expose] def facetRelintShift {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Set E) : Set E :=
  facetTransVec F +ᵥ intrinsicInterior ℝ (F - F)

theorem facetRelintShift_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Set E) : facetRelintShift F = facetTransVec F +ᵥ intrinsicInterior ℝ (F - F) := rfl

/-- For a convex centrally symmetric set `F` in a finite-dimensional real normed space,
`facetTransVec F +ᵥ (F - F) = (2 : ℝ) • F`. -/
theorem facetTransVec_vadd_sub_eq_two_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Set E} (hFc : Convex ℝ F) (hFsym : PaperLib.Convex.IsCentrallySymmetric F) :
    facetTransVec F +ᵥ (F - F) = (2 : ℝ) • F := by
  ext z
  simp only [Set.mem_vadd_set, Set.mem_sub, Set.mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hy' : facetTransVec F - y ∈ F := facetTransVec_sub_mem hFsym hy
    refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (facetTransVec F - y),
      hFc hx hy' (by norm_num) (by norm_num) (by norm_num), ?_⟩
    rw [smul_add, smul_smul, smul_smul]
    norm_num
    abel
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - (facetTransVec F - x), ⟨x, hx, facetTransVec F - x,
      facetTransVec_sub_mem hFsym hx, rfl⟩, ?_⟩
    rw [two_smul]
    abel

/-- Identity $T_F = 2\,\mathrm{relint}(F)$ (`main.tex:2399–2400`). -/
theorem facetRelintShift_eq_two_smul_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E} (hFc : Convex ℝ F)
    (hFsym : PaperLib.Convex.IsCentrallySymmetric F) :
    facetRelintShift F = (2 : ℝ) • intrinsicInterior ℝ F := by
  let e_tr : E ≃ᵃ[ℝ] E := AffineEquiv.vaddConst ℝ (facetTransVec F)
  have htr_img (S : Set E) : e_tr '' S = facetTransVec F +ᵥ S := by
    ext x
    simp only [e_tr, Set.mem_image, AffineEquiv.vaddConst_apply, vadd_eq_add, Set.mem_vadd_set]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, by rw [← hxy, add_comm]⟩,
      fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, by rw [← hxy, add_comm]⟩⟩
  let e_two : E ≃ᵃ[ℝ] E :=
    (Units.mk0 (2 : ℝ) two_ne_zero • LinearEquiv.refl ℝ E).toAffineEquiv
  have htwo_img (S : Set E) : e_two '' S = (2 : ℝ) • S := by
    ext x
    simp only [e_two, Set.mem_image, LinearEquiv.coe_toAffineEquiv, LinearEquiv.smul_apply,
      LinearEquiv.refl_apply, Set.mem_smul_set]
    exact Iff.rfl
  rw [facetRelintShift_def, ← htr_img, ← e_tr.intrinsicInterior_image, htr_img,
    facetTransVec_vadd_sub_eq_two_smul hFc hFsym, ← htwo_img, e_two.intrinsicInterior_image,
    htwo_img]

/-- Distinct centrally symmetric facets of a convex polytope `A` have disjoint sets $T_{F_1}$ and
$T_{F_2}$ (`main.tex:2400–2403`). -/
theorem disjoint_facetRelintShift_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A F₁ F₂ : Set E} (hA : Convex.IsPolytope A)
    (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hF₁_sym : PaperLib.Convex.IsCentrallySymmetric F₁)
    (hF₂_sym : PaperLib.Convex.IsCentrallySymmetric F₂)
    (hne : F₁ ≠ F₂) : Disjoint (facetRelintShift F₁) (facetRelintShift F₂) := by
  rw [facetRelintShift_eq_two_smul_intrinsicInterior (hA.of_isFace hF₁.isFace).convex hF₁_sym,
    facetRelintShift_eq_two_smul_intrinsicInterior (hA.of_isFace hF₂.isFace).convex hF₂_sym,
    Set.disjoint_left]
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hx_eq : x₁ = x₂ := smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0) heq.symm
  subst hx_eq
  have hxA : x₁ ∈ A := hF₁.isFace.subset (intrinsicInterior_subset hx₁)
  have hmin₁ : F₁ = Convex.minimalFace A x₁ :=
    (Convex.eq_minimalFace_iff_mem_intrinsicInterior hA hF₁.isFace hxA).mpr hx₁
  have hmin₂ : F₂ = Convex.minimalFace A x₁ :=
    (Convex.eq_minimalFace_iff_mem_intrinsicInterior hA hF₂.isFace hxA).mpr hx₂
  exact hne (hmin₁.trans hmin₂.symm)

/-- The restricted measure $\mu'_F := \mu \cdot \mathbf{1}_{T_F}$ (Equation (6.1),
`main.tex:2389`). -/
@[expose] def facetRestrMeasure {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.restrict (facetRelintShift F)

theorem facetRestrMeasure_def {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    facetRestrMeasure F μ = μ.restrict (facetRelintShift F) := rfl

/-- The shifted measure $\nu'_F := \mu'_F \ast \delta_{-\tau_F}$ (Equation (6.1),
`main.tex:2390`). -/
@[expose] def facetShiftedMeasure {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (facetRestrMeasure F μ).map (fun x ↦ x - facetTransVec F)

theorem facetShiftedMeasure_def {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    facetShiftedMeasure F μ = (facetRestrMeasure F μ).map (fun x ↦ x - facetTransVec F) := rfl

/-- Equivalence with the measure convolution $\mu'_F \ast \delta_{-\tau_F}$
(Equation (6.1)). -/
theorem facetShiftedMeasure_eq_conv_dirac {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d)))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] :
    facetShiftedMeasure F μ = facetRestrMeasure F μ ∗ Measure.dirac (-facetTransVec F) := by
  have : SFinite (facetRestrMeasure F μ) := by unfold facetRestrMeasure; infer_instance
  rw [facetShiftedMeasure_def, Measure.conv_dirac]
  simp_rw [← sub_eq_add_neg]

/-- The relative interior of `K - K` is Borel measurable for any nonempty `K ⊆ ℝ^d`. -/
theorem measurableSet_intrinsicInterior_sub {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) : MeasurableSet (intrinsicInterior ℝ (K - K)) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let W : Submodule ℝ Euc := vectorSpan ℝ K
  obtain ⟨x₀, hx₀⟩ := hK_ne
  let ι₀ : W →ᵃⁱ[ℝ] Euc := W.subtypeₗᵢ.toAffineIsometry
  have hrange : Set.range ι₀ = (affineSpan ℝ (K - K) : Set Euc) := range_subtypeₗᵢ_diff_self hx₀
  rw [← (preimage_intrinsicInterior_eq_interior ι₀ hrange).2]
  exact (measurableEmbedding_affineIsometry ι₀).measurableSet_image.mpr
    isOpen_interior.measurableSet

/-- `facetShiftedMeasure F μ` equals the restriction of `μ.map (· - facetTransVec F)` to
`intrinsicInterior ℝ (F - F)` (`main.tex:2424–2426`). -/
theorem facetShiftedMeasure_eq_map_restrict {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_ne : F.Nonempty) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    facetShiftedMeasure F μ =
      (μ.map (fun x ↦ x - facetTransVec F)).restrict (intrinsicInterior ℝ (F - F)) := by
  let τ := facetTransVec F
  let Y := intrinsicInterior ℝ (F - F)
  have hY_meas : MeasurableSet Y := measurableSet_intrinsicInterior_sub hF_ne
  have hm_sub : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x - τ) := measurable_sub_const τ
  have hT_meas : MeasurableSet (facetRelintShift F) := hY_meas.const_vadd τ
  ext s hs
  rw [facetShiftedMeasure_def, facetRestrMeasure_def, Measure.map_apply hm_sub hs,
    Measure.restrict_apply (hs.preimage hm_sub), Measure.restrict_apply hs,
    Measure.map_apply hm_sub (hs.inter hY_meas)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, facetRelintShift_def,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rfl

private lemma isLocallyFiniteMeasure_map_sub {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure μ] (τ : EuclideanSpace ℝ (Fin d)) :
    IsLocallyFiniteMeasure (μ.map (fun t ↦ t - τ)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_lt⟩ := μ.finiteAt_nhds (x + τ)
  obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  let W : Set (EuclideanSpace ℝ (Fin d)) := (fun t ↦ t + τ) ⁻¹' V
  have hW_open : IsOpen W := hV_open.preimage (continuous_id.add continuous_const)
  refine ⟨W, hW_open.mem_nhds hxV, ?_⟩
  rw [Measure.map_apply (measurable_sub_const τ) hW_open.measurableSet]
  refine (measure_mono (fun t ht ↦ hVU ?_)).trans_lt hU_lt
  simpa [W, sub_add_cancel] using ht

private lemma volume_hyperplane_eq_zero {d : ℕ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ_ne : ξ ≠ 0) (c : ℝ) :
    volume {z : EuclideanSpace ℝ (Fin d) | ⟪z, ξ⟫ = c} = 0 := by
  have hclm_ne : (innerSL ℝ ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have hval : (innerSL ℝ ξ) ξ = 0 := by rw [h0]; rfl
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hval
    exact hξ_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hval))
  have heq : {z : EuclideanSpace ℝ (Fin d) | ⟪z, ξ⟫ = c} =
      frontier ((innerSL ℝ ξ).supportingHalfspace c) := by
    rw [ContinuousLinearMap.frontier_supportingHalfspace hclm_ne]
    ext z
    simp [real_inner_comm]
  rw [heq]
  exact ((innerSL ℝ ξ).convex_supportingHalfspace c).addHaar_frontier volume

private lemma isFacet_neg_of_isFacet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} (hF : Convex.IsFacet P F) : Convex.IsFacet (-P) (-F) := by
  simpa [Set.image_neg_eq_neg] using
    (Convex.isFacet_image_linearIsometryEquiv (LinearIsometryEquiv.neg (R := ℝ) (E := E)) P F).mpr
      hF

/-- For an origin-symmetric polytope `A` (`-A = A`) with nonempty interior and a centrally symmetric
facet `F`, the outward unit normal `ξ` of `A` at `F` satisfies `0 < c` (where `⟪y, ξ⟫ = c` on `F`)
and `⟪facetTransVec F, ξ⟫ = 2 * c`. -/
theorem unit_normal_facetTransVec_spec {d : ℕ} {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hF : Convex.IsFacet A F) (hF_sym : PaperLib.Convex.IsCentrallySymmetric F) :
    ∃ (ξ : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖ξ‖ = 1 ∧ ξ ∈ Convex.normalCone A F ∧ 0 < c ∧
      (∀ y ∈ F, ⟪y, ξ⟫ = c) ∧ ⟪facetTransVec F, ξ⟫ = 2 * c := by
  obtain ⟨ξ, ⟨hξ_norm, hξ_mem⟩, -⟩ := hA.existsUnique_unit_normal_of_isFacet hA_int hF
  obtain ⟨y₀, hy₀⟩ := hF.nonempty
  let c : ℝ := ⟪y₀, ξ⟫
  have hc_eq (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ F) : ⟪y, ξ⟫ = c :=
    le_antisymm ((hξ_mem hy₀).2 y (hF.isFace.subset hy))
      ((hξ_mem hy).2 y₀ (hF.isFace.subset hy₀))
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior A := by
    have hAsym : PaperLib.Convex.IsCentrallySymmetric A :=
      PaperLib.Convex.isCentrallySymmetric_iff.mpr ⟨0, by simpa [Set.image_neg_eq_neg] using hneg⟩
    have hc0 : Convex.symmetryCenter A = 0 :=
      Convex.symmetryCenter_eq_zero_of_neg_eq (hA_int.mono interior_subset)
        hA.isCompact.isBounded hneg
    simpa [hc0] using Convex.symmetryCenter_mem_interior_of_convex hA.convex hA_int hAsym
  have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
  have hclm_ne : (innerSL ℝ ξ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    intro h0
    have hval : (innerSL ℝ ξ) ξ = 0 := by rw [h0]; rfl
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hξ_norm] at hval
    norm_num at hval
  have hA_sub : A ⊆ (innerSL ℝ ξ).supportingHalfspace c := fun x hxA ↦ by
    rw [ContinuousLinearMap.mem_supportingHalfspace_iff, innerSL_apply_apply, real_inner_comm]
    exact hc_eq y₀ hy₀ ▸ (hξ_mem hy₀).2 x hxA
  have h0_lt : ⟪(0 : EuclideanSpace ℝ (Fin d)), ξ⟫ < c := by
    have hmem := interior_mono hA_sub h0_int
    rw [ContinuousLinearMap.interior_supportingHalfspace hclm_ne] at hmem
    simpa [real_inner_comm] using hmem
  have hc_pos : 0 < c := by simpa using h0_lt
  have hy₀' : facetTransVec F - y₀ ∈ F := facetTransVec_sub_mem hF_sym hy₀
  have hτ_inner : ⟪facetTransVec F, ξ⟫ = 2 * c := by
    have hsum : facetTransVec F = y₀ + (facetTransVec F - y₀) := by abel
    rw [hsum, inner_add_left, hc_eq y₀ hy₀, hc_eq _ hy₀', two_mul]
  exact ⟨ξ, c, hξ_norm, hξ_mem, hc_pos, hc_eq, hτ_inner⟩

end FacetCarriers

/-! ### 2. Facet weak covering (Lemma 6.2) -/

section Lemma62

/-- **Lemma 6.2**: Let `A ⊆ ℝ^d` be an origin-symmetric convex polytope
(`-A = A`) with nonempty interior, let `F` be a centrally symmetric facet of `A`, and let `μ` be a
weak tiling measure of `Aᶜ` by translates of `A`. Then
`1 ≤ indicatorConv F (facetShiftedMeasure F μ)`
almost everywhere on `F` with respect to `(d - 1)`-dimensional Hausdorff measure. -/
theorem one_le_indicatorConv_facet_facetShiftedMeasure {d : ℕ}
    {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hF : Convex.IsFacet A F) (hF_sym : PaperLib.Convex.IsCentrallySymmetric F)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsWeakTilingMeasure A Aᶜ μ) :
    ∀ᵐ x ∂(μH[(d - 1 : ℝ)].restrict F),
      1 ≤ indicatorConv F (facetShiftedMeasure F μ) x := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let _ := hμ.isLocallyFiniteMeasure
  let τ : Euc := facetTransVec F
  let A' : Set Euc := τ +ᵥ A
  obtain ⟨ξ, c, hξ_norm, hξ_mem, _, hc_eq, hτ_inner⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF hF_sym
  have hA'_poly : Convex.IsPolytope A' := by
    have himg : (AffineIsometryEquiv.vaddConst ℝ τ).toAffineIsometry '' A = A' := by
      ext z
      simp only [A', Set.mem_image, AffineIsometryEquiv.coe_toAffineIsometry,
        AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
    rw [← himg]
    exact (isPolytope_image_affineIsometry_iff _ A).mpr hA
  have hA'_int : (interior A').Nonempty := by
    obtain ⟨p, hp⟩ := hA_int
    refine ⟨τ + p, ?_⟩
    rw [show A' = (Homeomorph.addLeft τ) '' A by
      ext z; simp only [A', Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add],
      ← (Homeomorph.addLeft τ).image_interior]
    exact ⟨p, hp, rfl⟩
  have hF_A' : Convex.IsFacet A' F := by
    have h1 : Convex.IsFacet (-A) (-F) := isFacet_neg_of_isFacet hF
    rw [hneg] at h1
    have h2 : Convex.IsFacet (τ +ᵥ A) (τ +ᵥ (-F)) :=
      (Convex.isFacet_vadd τ A (-F)).mpr h1
    rwa [← eq_facetTransVec_vadd_neg hF_sym] at h2
  have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
  have hclm_ne : (innerSL ℝ ξ : StrongDual ℝ Euc) ≠ 0 := by
    intro h0
    have hval : (innerSL ℝ ξ) ξ = 0 := by rw [h0]; rfl
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hξ_norm] at hval
    norm_num at hval
  have hA_le : ∀ x ∈ A, ⟪x, ξ⟫ ≤ c := by
    obtain ⟨y₀, hy₀⟩ := hF.nonempty
    exact fun x hxA ↦ hc_eq y₀ hy₀ ▸ (hξ_mem hy₀).2 x hxA
  have hA'_ge : ∀ z ∈ A', c ≤ ⟪z, ξ⟫ := by
    rintro _ ⟨a, haA, rfl⟩
    have hna : -a ∈ A := hneg ▸ Set.neg_mem_neg.mpr haA
    have h1 : ⟪-a, ξ⟫ ≤ c := hA_le (-a) hna
    rw [inner_neg_left] at h1
    change c ≤ ⟪τ + a, ξ⟫
    rw [inner_add_left, hτ_inner]
    linarith
  have hintA_lt : interior A ⊆ {z : Euc | ⟪z, ξ⟫ < c} := by
    have hsub : A ⊆ (innerSL ℝ ξ).supportingHalfspace c := fun x hxA ↦ by
      simpa [real_inner_comm] using hA_le x hxA
    intro z hz
    have hmem := interior_mono hsub hz
    rw [ContinuousLinearMap.interior_supportingHalfspace hclm_ne] at hmem
    simpa [real_inner_comm] using hmem
  have hdisj : Disjoint (interior A') (interior A) := by
    rw [Set.disjoint_left]
    intro z hzA' hzA
    have hge : c ≤ ⟪z, ξ⟫ := hA'_ge z (interior_subset hzA')
    have hlt : ⟪z, ξ⟫ < c := hintA_lt hzA
    linarith
  let ρ : Measure Euc := μ.map (fun t ↦ t - τ)
  have : IsLocallyFiniteMeasure ρ := isLocallyFiniteMeasure_map_sub μ τ
  have hA_meas : MeasurableSet A := hA.isCompact.isClosed.measurableSet
  have hconv_ρ (x : Euc) : indicatorConv A' ρ x = indicatorConv A μ x :=
    indicatorConv_vadd_map_sub hA_meas τ μ x
  have hA'_inter_null : volume (A' ∩ A) = 0 := by
    refine measure_mono_null (t := {z : Euc | ⟪z, ξ⟫ = c})
      (fun z ⟨hzA', hzA⟩ ↦ le_antisymm (hA_le z hzA) (hA'_ge z hzA'))
      (volume_hyperplane_eq_zero hξ_ne c)
  have hge_A' : ∀ᵐ x ∂(volume.restrict A'), 1 ≤ indicatorConv A' ρ x := by
    have hnotA : ∀ᵐ x ∂(volume.restrict A'), x ∈ Aᶜ := by
      rw [ae_restrict_iff' hA'_poly.isCompact.isClosed.measurableSet, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hA'_inter_null
      simp only [Set.mem_ofPred_eq, not_imp, Set.mem_compl_iff, not_not] at hx
      exact hx
    filter_upwards [ae_restrict_of_ae hμ.ae_eq, hnotA] with x hx_eq hx_compl
    have hx_c : x ∈ Aᶜ := hx_compl
    rw [hconv_ρ x, hx_eq, Set.indicator_of_mem hx_c]
  have hzero_A : ∀ᵐ x ∂(volume.restrict A), indicatorConv A' ρ x = 0 := by
    filter_upwards [ae_restrict_of_ae hμ.ae_eq, ae_restrict_mem hA_meas] with x hx_eq hxA
    rw [hconv_ρ x, hx_eq, Set.indicator_of_notMem (not_not.mpr hxA)]
  have h58 := one_le_indicatorConv_facet_of_disjoint_interior
    hA'_poly hA'_int hA hA_int hdisj hF_A' hF hge_A' hzero_A
  rwa [← facetShiftedMeasure_eq_map_restrict hF.nonempty μ] at h58

end Lemma62

/-! ### 3. Facet prisms and Lemma 6.3 (Figure 6.1) -/

section Lemma63

/-- The inner facet prism $C_F := \mathrm{conv}(F \cup (F - \tau_F))$ (`main.tex:2435–2436`). -/
@[expose] def innerFacetPrism {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) : Set E :=
  convexHull ℝ (F ∪ ((-facetTransVec F) +ᵥ F))

theorem innerFacetPrism_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) :
    innerFacetPrism F = convexHull ℝ (F ∪ ((-facetTransVec F) +ᵥ F)) := rfl

/-- The outer facet prism $D_F := \mathrm{conv}(F \cup (F + \tau_F))$ (`main.tex:2437–2438`). -/
@[expose] def outerFacetPrism {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) : Set E :=
  convexHull ℝ (F ∪ (facetTransVec F +ᵥ F))

theorem outerFacetPrism_def {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Set E) :
    outerFacetPrism F = convexHull ℝ (F ∪ (facetTransVec F +ᵥ F)) := rfl

/-- When `-A = A` and `A` is convex, `innerFacetPrism F ⊆ A` (`main.tex:2435–2436`). -/
theorem innerFacetPrism_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {A F : Set E}
    (hAc : Convex ℝ A) (hneg : -A = A) (hFA : F ⊆ A)
    (hF_sym : PaperLib.Convex.IsCentrallySymmetric F) :
    innerFacetPrism F ⊆ A := by
  rw [innerFacetPrism_def, neg_facetTransVec_vadd_eq_neg hF_sym]
  refine convexHull_min (Set.union_subset hFA ?_) hAc
  rw [← hneg]
  exact Set.neg_subset_neg.mpr hFA

/-- Translation identity $D_F = C_F + \tau_F$ (`main.tex:2438`). -/
theorem outerFacetPrism_eq_vadd_innerFacetPrism {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : Set E) :
    outerFacetPrism F = facetTransVec F +ᵥ innerFacetPrism F := by
  let τ := facetTransVec F
  let T : E →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ τ).toAffineMap
  have hT_img (S : Set E) : T '' S = τ +ᵥ S := by
    ext z
    simp only [T, Set.mem_image, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply,
      vadd_eq_add, Set.mem_vadd_set]
    exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
      fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
  rw [innerFacetPrism_def, ← hT_img, T.image_convexHull, Set.image_union, hT_img, hT_img,
    vadd_vadd, add_neg_cancel, zero_vadd, Set.union_comm, ← outerFacetPrism_def]

/-- If `F` is a convex polytope, then `innerFacetPrism F` and `outerFacetPrism F` are convex
polytopes. -/
theorem isPolytope_innerFacetPrism_and_outerFacetPrism {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Set E} (hF : Convex.IsPolytope F) :
    Convex.IsPolytope (innerFacetPrism F) ∧ Convex.IsPolytope (outerFacetPrism F) := by
  classical
  have hshift (v : E) : Convex.IsPolytope (convexHull ℝ (F ∪ (v +ᵥ F))) := by
    obtain ⟨S, rfl⟩ := hF
    let T : E →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ v).toAffineMap
    have hT_img (U : Set E) : v +ᵥ U = T '' U := by
      ext z
      simp only [T, Set.mem_vadd_set, Set.mem_image, AffineEquiv.coe_toAffineMap,
        AffineEquiv.vaddConst_apply, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
    refine ⟨S ∪ S.image T, ?_⟩
    rw [Finset.coe_union, Finset.coe_image, hT_img (convexHull ℝ (S : Set E)),
      T.image_convexHull]
    exact Subset.antisymm
      (convexHull_mono (Set.union_subset_union
        (subset_convexHull ℝ (S : Set E)) (subset_convexHull ℝ (T '' (S : Set E)))))
      (convexHull_min (Set.union_subset
        (convexHull_mono Set.subset_union_left)
        (convexHull_mono Set.subset_union_right))
        (convex_convexHull ℝ _))
  exact ⟨hshift (-facetTransVec F), hshift (facetTransVec F)⟩

private lemma measurePreserving_shear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (v₀ : W) (a : ℝ) :
    MeasurePreserving (fun p : W × ℝ ↦ (p.1 + (p.2 / a) • v₀, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (fun p : W × ℝ ↦ (p.1 + (p.2 / a) • v₀, p.2)) :=
    (measurable_fst.add ((measurable_snd.div_const a).smul_const v₀)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hm hE, Measure.prod_apply_symm hE,
    Measure.prod_apply_symm (hE.preimage hm)]
  refine lintegral_congr fun s ↦ ?_
  have hpre : (fun x : W ↦ (x, s)) ⁻¹' ((fun p : W × ℝ ↦ (p.1 + (p.2 / a) • v₀, p.2)) ⁻¹' E) =
      (fun x : W ↦ x + (s / a) • v₀) ⁻¹' ((fun x : W ↦ (x, s)) ⁻¹' E) := rfl
  rw [hpre, measure_preimage_add_right]

/-- Volume-preserving shear-orthogonal coordinate parameterization of `outerFacetPrism F` (`D_F`):
for a polytope `A` with nonempty interior and a facet `F` of `A` with outward unit normal `ξ`
(`0 < c` and `⟪facetTransVec F, ξ⟫ = 2 * c`), given `x₀ ∈ F` and the affine isometry
`ι : vectorSpan ℝ F →ᵃⁱ[ℝ] Euc` (`ι y = x₀ + y`), there exists a homeomorphism
`Φ_h : vectorSpan ℝ F × ℝ ≃ₜ Euc` (`Φ_h (y, s) = x₀ + y + (s / (2 * c)) • facetTransVec F`) such
that `Φ_h` is `MeasurePreserving`, `Φ_h '' ((ι ⁻¹' F) ×ˢ Icc 0 (2 * c)) = outerFacetPrism F`, and
`Φ_h '' (interior (ι ⁻¹' F) ×ˢ Ioo 0 (2 * c)) = interior (outerFacetPrism F)`. -/
theorem exists_prism_param {d : ℕ} {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hF : Convex.IsFacet A F)
    {ξ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hξ_norm : ‖ξ‖ = 1) (hξ_mem : ξ ∈ Convex.normalCone A F) (hc_pos : 0 < c)
    (hτ_inner : ⟪facetTransVec F, ξ⟫ = 2 * c)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ F) :
    let W := vectorSpan ℝ F
    let ι : W →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
    ∃ Φ_h : W × ℝ ≃ₜ EuclideanSpace ℝ (Fin d),
      MeasurePreserving Φ_h (volume.prod volume) volume ∧
      (∀ (y : W) (s : ℝ), Φ_h (y, s) = x₀ + (y : EuclideanSpace ℝ (Fin d)) +
        (s / (2 * c)) • facetTransVec F) ∧
      Φ_h '' ((ι ⁻¹' F) ×ˢ Set.Icc 0 (2 * c)) = outerFacetPrism F ∧
      Φ_h '' (interior (ι ⁻¹' F) ×ˢ Set.Ioo 0 (2 * c)) = interior (outerFacetPrism F) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  intro W ι
  have htop : vectorSpan ℝ A = ⊤ := vectorSpan_eq_top_of_nonempty_interior hA_int
  have hW_dim : Module.finrank ℝ W + 1 = d := by
    have hf := hF.finrank_vectorSpan
    rwa [htop, finrank_top, finrank_euclideanSpace_fin] at hf
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have horth := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at horth
    omega
  have hξ_orth : ξ ∈ Wᗮ := Convex.normalCone_subset_orthogonal_vectorSpan A F hξ_mem
  let uξ : Wᗮ := ⟨ξ, hξ_orth⟩
  have huξ_norm : ‖uξ‖ = 1 := hξ_norm
  have huξ_ne : uξ ≠ 0 := by intro h0; rw [h0, norm_zero] at huξ_norm; norm_num at huξ_norm
  have hspan_top : (ℝ ∙ uξ) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton huξ_ne, hWperp_dim])
  let eV : ℝ ≃ₗᵢ[ℝ] Wᗮ :=
    (LinearIsometryEquiv.toSpanUnitSingleton uξ huξ_norm).trans
      (LinearIsometryEquiv.ofTop Wᗮ (ℝ ∙ uξ) hspan_top)
  have heV_coe (s : ℝ) : (eV s : Euc) = s • ξ := rfl
  let τ : Euc := facetTransVec F
  let v₀_raw : Euc := τ - (2 * c) • ξ
  have hv₀_orth_perp : v₀_raw ∈ Wᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    let w' : Wᗮ := ⟨w, hw⟩
    have hw_span : w' ∈ ℝ ∙ uξ := hspan_top ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw_span
    have hw_eq : w = r • ξ := congrArg Subtype.val hr.symm
    rw [hw_eq]
    change ⟪r • ξ, τ - (2 * c) • ξ⟫ = 0
    have hξτ : ⟪ξ, τ⟫ = 2 * c := by rw [real_inner_comm]; exact hτ_inner
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      hξτ, real_inner_self_eq_norm_sq, hξ_norm]
    ring
  have hv₀_mem : v₀_raw ∈ W := (Submodule.orthogonal_orthogonal W) ▸ hv₀_orth_perp
  let v₀ : W := ⟨v₀_raw, hv₀_mem⟩
  let S_homeo : W × ℝ ≃ₜ W × ℝ :=
    { toFun := fun p ↦ (p.1 + (p.2 / (2 * c)) • v₀, p.2)
      invFun := fun p ↦ (p.1 - (p.2 / (2 * c)) • v₀, p.2)
      left_inv := fun ⟨y, s⟩ ↦ by simp
      right_inv := fun ⟨y, s⟩ ↦ by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Ψ_homeo : W × ℝ ≃ₜ Euc :=
    (WithLp.homeomorphProd 2 W ℝ).symm.trans
      (orthogonalSplitEquiv x₀ W (LinearIsometryEquiv.refl ℝ W) eV).toHomeomorph
  let Φ_h : W × ℝ ≃ₜ Euc := S_homeo.trans Ψ_homeo
  have hΨ_eq : (Ψ_homeo : W × ℝ → Euc) =
      measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV := by
    ext p; dsimp only [Ψ_homeo]; rw [measurableEquivOrthogonalSplit_def]; rfl
  have hΨ_mp : MeasurePreserving Ψ_homeo (volume.prod volume) volume := by
    rw [hΨ_eq]
    exact measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
  have hS_mp : MeasurePreserving S_homeo (volume.prod volume) (volume.prod volume) :=
    measurePreserving_shear v₀ (2 * c)
  have hΦ_mp : MeasurePreserving Φ_h (volume.prod volume) volume := hΨ_mp.comp hS_mp
  have h2c_pos : 0 < 2 * c := by positivity
  have hΦ_apply (y : W) (s : ℝ) :
      Φ_h (y, s) = x₀ + (y : Euc) + (s / (2 * c)) • τ := by
    change Ψ_homeo (y + (s / (2 * c)) • v₀, s) = _
    rw [hΨ_eq, measurableEquivOrthogonalSplit_apply, heV_coe]
    change x₀ + (((y + (s / (2 * c)) • v₀ : W) : Euc) + s • ξ) =
      x₀ + (y : Euc) + (s / (2 * c)) • τ
    rw [Submodule.coe_add, Submodule.coe_smul]
    change x₀ + (((y : Euc) + (s / (2 * c)) • (τ - (2 * c) • ξ)) + s • ξ) =
      x₀ + (y : Euc) + (s / (2 * c)) • τ
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ h2c_pos.ne']
    abel
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := range_vadd_subtypeₗᵢ hx₀
  have hF_range : F ⊆ Set.range ι := hι_range.symm ▸ subset_affineSpan ℝ F
  let Ω : Set W := ι ⁻¹' F
  have hF_img : ι '' Ω = F := Set.image_preimage_eq_of_subset hF_range
  have hΩ_conv : Convex ℝ Ω := (hA.of_isFace hF.isFace).convex.affine_preimage ι.toAffineMap
  have hΦ_img : Φ_h '' (Ω ×ˢ Set.Icc 0 (2 * c)) = outerFacetPrism F := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨y, s⟩, ⟨hyΩ, hs0, hs2c⟩, rfl⟩
      rw [hΦ_apply, ← hι_apply, outerFacetPrism_def]
      let lam : ℝ := s / (2 * c)
      have hlam0 : 0 ≤ lam := div_nonneg hs0 h2c_pos.le
      have hlam1 : lam ≤ 1 := (div_le_one h2c_pos).mpr hs2c
      have hyF : ι y ∈ F := hyΩ
      have hcomb : ι y + lam • τ = (1 - lam) • ι y + lam • (τ + ι y) := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [hcomb]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (Or.inl hyF))
        (subset_convexHull ℝ _ (Or.inr ⟨ι y, hyF, rfl⟩))
        (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
    · have himg_conv : Convex ℝ (Φ_h '' (Ω ×ˢ Set.Icc 0 (2 * c))) := by
        let L_aff : W × ℝ →ᵃ[ℝ] Euc :=
          { toFun := fun p ↦ x₀ + (p.1 : Euc) + (p.2 / (2 * c)) • τ
            linear :=
              { toFun := fun p ↦ (p.1 : Euc) + (p.2 / (2 * c)) • τ
                map_add' := fun p q ↦ by
                  dsimp; rw [add_div, add_smul]; abel
                map_smul' := fun r p ↦ by
                  dsimp; rw [mul_div_assoc, mul_smul, smul_add] }
            map_vadd' := fun p v ↦ by
              change x₀ + ((v.1 : Euc) + (p.1 : Euc)) + ((v.2 + p.2) / (2 * c)) • τ =
                ((v.1 : Euc) + (v.2 / (2 * c)) • τ) + (x₀ + (p.1 : Euc) + (p.2 / (2 * c)) • τ)
              rw [add_div, add_smul]
              abel }
        have hfun_eq : (Φ_h : W × ℝ → Euc) = L_aff := funext fun ⟨y, s⟩ ↦ hΦ_apply y s
        rw [hfun_eq]
        exact (hΩ_conv.prod (convex_Icc 0 (2 * c))).affine_image L_aff
      rw [outerFacetPrism_def]
      refine convexHull_min (Set.union_subset ?_ ?_) himg_conv
      · intro z hzF
        rw [← hF_img] at hzF
        obtain ⟨y, hyΩ, rfl⟩ := hzF
        refine ⟨(y, 0), ⟨hyΩ, le_rfl, h2c_pos.le⟩, ?_⟩
        rw [hΦ_apply, zero_div, zero_smul, add_zero, hι_apply]
      · rintro _ ⟨z, hzF, rfl⟩
        rw [← hF_img] at hzF
        obtain ⟨y, hyΩ, rfl⟩ := hzF
        refine ⟨(y, 2 * c), ⟨hyΩ, h2c_pos.le, le_rfl⟩, ?_⟩
        rw [hΦ_apply, div_self h2c_pos.ne', one_smul, hι_apply]
        change x₀ + (y : Euc) + τ = τ + (x₀ + (y : Euc))
        abel
  have hΦ_int : Φ_h '' (interior Ω ×ˢ Set.Ioo 0 (2 * c)) = interior (outerFacetPrism F) := by
    rw [← hΦ_img, ← Φ_h.image_interior, interior_prod_eq, interior_Icc]
  exact ⟨Φ_h, hΦ_mp, hΦ_apply, hΦ_img, hΦ_int⟩

/-- Both `innerFacetPrism F` and `outerFacetPrism F` have nonempty interior whenever `-A = A` has
nonempty interior and `F` is a centrally symmetric facet of `A`. -/
theorem nonempty_interior_innerFacetPrism_and_outerFacetPrism {d : ℕ}
    {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hF : Convex.IsFacet A F) (hF_sym : PaperLib.Convex.IsCentrallySymmetric F) :
    (interior (innerFacetPrism F)).Nonempty ∧ (interior (outerFacetPrism F)).Nonempty := by
  obtain ⟨ξ, c, hξ_norm, hξ_mem, hc_pos, _, hτ_inner⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF hF_sym
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  obtain ⟨Φ_h, _, _, _, hΦ_int⟩ :=
    exists_prism_param hA hA_int hF hξ_norm hξ_mem hc_pos hτ_inner hx₀
  let W := vectorSpan ℝ F
  let ι : W →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hrange : Set.range ι = (affineSpan ℝ F : Set (EuclideanSpace ℝ (Fin d))) :=
    range_vadd_subtypeₗᵢ hx₀
  have hΩ_int_ne : (interior (ι ⁻¹' F)).Nonempty := by
    have hrel_ne : (intrinsicInterior ℝ F).Nonempty :=
      hF.nonempty.intrinsicInterior (hA.of_isFace hF.isFace).convex
    rw [← (preimage_intrinsicInterior_eq_interior ι hrange).2] at hrel_ne
    exact hrel_ne.of_image
  have hD_int : (interior (outerFacetPrism F)).Nonempty := by
    have hIoo_ne : (Set.Ioo 0 (2 * c)).Nonempty := ⟨c, ⟨hc_pos, by linarith⟩⟩
    rw [← hΦ_int]
    exact (hΩ_int_ne.prod hIoo_ne).image Φ_h
  have hC_int : (interior (innerFacetPrism F)).Nonempty := by
    obtain ⟨z, hz⟩ := hD_int
    refine ⟨-facetTransVec F + z, ?_⟩
    have heq : innerFacetPrism F =
        (Homeomorph.addLeft (-facetTransVec F)) '' outerFacetPrism F := by
      rw [outerFacetPrism_eq_vadd_innerFacetPrism]
      ext w
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [heq, ← (Homeomorph.addLeft (-facetTransVec F)).image_interior]
    exact ⟨z, hz, rfl⟩
  exact ⟨hC_int, hD_int⟩

/-- **Lemma 6.3 (Figure 6.1)**: Let `A ⊆ ℝ^d` be an
origin-symmetric convex polytope (`-A = A`) with nonempty interior, let `F` be a centrally
symmetric facet of `A`, and let `μ` be a weak tiling measure of `Aᶜ` by translates of `A`. Then
`1 ≤ indicatorConv (innerFacetPrism F) (facetRestrMeasure F μ)` almost everywhere on
`outerFacetPrism F`. -/
theorem one_le_indicatorConv_innerFacetPrism {d : ℕ}
    {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hF : Convex.IsFacet A F) (hF_sym : PaperLib.Convex.IsCentrallySymmetric F)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsWeakTilingMeasure A Aᶜ μ) :
    ∀ᵐ x ∂(volume.restrict (outerFacetPrism F)),
      1 ≤ indicatorConv (innerFacetPrism F) (facetRestrMeasure F μ) x := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let _ := hμ.isLocallyFiniteMeasure
  obtain ⟨ξ, c, hξ_norm, hξ_mem, hc_pos, _, hτ_inner⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF hF_sym
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  obtain ⟨Φ_h, hΦ_mp, hΦ_apply, hΦ_img, _⟩ :=
    exists_prism_param hA hA_int hF hξ_norm hξ_mem hc_pos hτ_inner hx₀
  let W := vectorSpan ℝ F
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_lin (y : W) : (ι.linearIsometry y : Euc) = (y : Euc) := rfl
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := range_vadd_subtypeₗᵢ hx₀
  have hF_range : F ⊆ Set.range ι := hι_range.symm ▸ subset_affineSpan ℝ F
  let Ω : Set W := ι ⁻¹' F
  have hF_poly : Convex.IsPolytope F := hA.of_isFace hF.isFace
  have hΩ_meas : MeasurableSet Ω :=
    ((isClosedEmbedding_affineIsometry ι).isCompact_preimage
      hF_poly.isCompact).isClosed.measurableSet
  have htop : vectorSpan ℝ A = ⊤ := vectorSpan_eq_top_of_nonempty_interior hA_int
  have hW_dim : Module.finrank ℝ W + 1 = d := by
    have hf := hF.finrank_vectorSpan
    rwa [htop, finrank_top, finrank_euclideanSpace_fin] at hf
  have hd1 : 1 ≤ d := by omega
  have hcast_dim : ((Module.finrank ℝ W : ℕ) : ℝ) = (d - 1 : ℝ) := by
    rw [show Module.finrank ℝ W = d - 1 by omega, Nat.cast_sub hd1, Nat.cast_one]
  let ν' : Measure Euc := facetShiftedMeasure F μ
  have hae_F := one_le_indicatorConv_facet_facetShiftedMeasure hA hA_int hneg hF hF_sym hμ
  rw [← hcast_dim, ae_hausdorffMeasure_restrict_iff ι hF_range] at hae_F
  let ν₀ : Measure W := ν'.comap ι.linearIsometry
  have hlin_emb : MeasurableEmbedding ι.linearIsometry :=
    measurableEmbedding_affineIsometry ι.linearIsometry.toAffineIsometry
  have hrange_lin : Set.range ι.linearIsometry = (W : Set Euc) := by
    ext z; simp [hι_lin]
  have hν'_supp : ν' (Set.range ι.linearIsometry)ᶜ = 0 := by
    rw [hrange_lin]
    dsimp only [ν']
    rw [facetShiftedMeasure_eq_map_restrict hF.nonempty μ,
      Measure.restrict_apply (Submodule.isClosed_of_finiteDimensional W).isOpen_compl.measurableSet]
    have hemp : (W : Set Euc)ᶜ ∩ intrinsicInterior ℝ (F - F) = ∅ :=
      Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ hz1 <| by
        obtain ⟨a, haF, b, hbF, rfl⟩ := intrinsicInterior_subset hz2
        exact vsub_mem_vectorSpan ℝ haF hbF
    rw [hemp, measure_empty]
  have hν₀_map : ν₀.map ι.linearIsometry = ν' := measure_map_comap_eq_self hlin_emb hν'_supp
  have hC_poly := (isPolytope_innerFacetPrism_and_outerFacetPrism hF_poly).1
  have hD_poly := (isPolytope_innerFacetPrism_and_outerFacetPrism hF_poly).2
  have hC_meas : MeasurableSet (innerFacetPrism F) := hC_poly.isCompact.isClosed.measurableSet
  have hD_meas : MeasurableSet (outerFacetPrism F) := hD_poly.isCompact.isClosed.measurableSet
  have hF_meas : MeasurableSet F := hF_poly.isCompact.isClosed.measurableSet
  have hD_pre : Φ_h ⁻¹' (outerFacetPrism F) = Ω ×ˢ Set.Icc 0 (2 * c) := by
    rw [← hΦ_img, Set.preimage_image_eq _ Φ_h.injective]
  have hpt_eq (y : W) (s : ℝ) (hs : s ∈ Set.Icc 0 (2 * c)) :
      indicatorConv (innerFacetPrism F) (facetRestrMeasure F μ) (Φ_h (y, s)) =
        indicatorConv F ν' (ι y) := by
    rw [← indicatorConv_vadd_map_sub hC_meas (facetTransVec F) (facetRestrMeasure F μ)
          (Φ_h (y, s)),
      ← outerFacetPrism_eq_vadd_innerFacetPrism, ← facetShiftedMeasure_def]
    change indicatorConv (outerFacetPrism F) ν' (Φ_h (y, s)) = indicatorConv F ν' (ι y)
    have hm1 : Measurable fun z : Euc ↦
        (outerFacetPrism F).indicator (fun _ ↦ (1 : ℝ)) (Φ_h (y, s) - z) :=
      (measurable_const.indicator hD_meas).comp (continuous_const.sub continuous_id).measurable
    have hm2 : Measurable fun z : Euc ↦ F.indicator (fun _ ↦ (1 : ℝ)) (ι y - z) :=
      (measurable_const.indicator hF_meas).comp (continuous_const.sub continuous_id).measurable
    rw [indicatorConv_apply, indicatorConv_apply, ← hν₀_map,
      integral_map hlin_emb.measurable.aemeasurable hm1.aestronglyMeasurable,
      integral_map hlin_emb.measurable.aemeasurable hm2.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hsub_Φ : Φ_h (y, s) - ι.linearIsometry u = Φ_h (y - u, s) := by
      rw [hΦ_apply, hΦ_apply, hι_lin, Submodule.coe_sub]
      abel
    have hsub_ι : ι y - ι.linearIsometry u = ι (y - u) := by
      rw [hι_apply, hι_apply, hι_lin, Submodule.coe_sub]
      abel
    have hmem_D : Φ_h (y, s) - ι.linearIsometry u ∈ outerFacetPrism F ↔ y - u ∈ Ω := by
      rw [hsub_Φ, ← Set.mem_preimage (f := Φ_h), hD_pre, Set.mem_prod]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hs⟩⟩
    have hmem_F : ι y - ι.linearIsometry u ∈ F ↔ y - u ∈ Ω := by
      rw [hsub_ι]; rfl
    by_cases h : y - u ∈ Ω <;> simp [h, hmem_D.mpr, mt hmem_D.mp, hmem_F.mpr, mt hmem_F.mp]
  have : SFinite (volume.restrict (Set.Icc (0 : ℝ) (2 * c))) := by infer_instance
  have hae_prod : ∀ᵐ p ∂((volume.prod volume).restrict (Ω ×ˢ Set.Icc 0 (2 * c))),
      1 ≤ indicatorConv F ν' (ι p.1) := by
    rw [← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_fst.ae hae_F
  have hae_prod' : ∀ᵐ p ∂((volume.prod volume).restrict (Ω ×ˢ Set.Icc 0 (2 * c))),
      1 ≤ indicatorConv (innerFacetPrism F) (facetRestrMeasure F μ) (Φ_h p) := by
    filter_upwards [hae_prod, ae_restrict_mem (hΩ_meas.prod measurableSet_Icc)] with
      ⟨y, s⟩ hy ⟨_, hs⟩
    rwa [hpt_eq y s hs]
  have hmp_restr : MeasurePreserving Φ_h
      ((volume.prod volume).restrict (Ω ×ˢ Set.Icc 0 (2 * c)))
      (volume.restrict (outerFacetPrism F)) := by
    rw [← hD_pre]
    exact hΦ_mp.restrict_preimage_emb Φ_h.measurableEmbedding (outerFacetPrism F)
  rw [← hmp_restr.map_eq, Φ_h.measurableEmbedding.ae_map_iff]
  exact hae_prod'

end Lemma63

end Papers.arxiv_1904_12262
