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

public import PaperLib.Analysis.Fourier.SpectralMeasure.PolytopeSymmetry
public import PaperLib.Geometry.Convex.Parallelohedron.Belts
public import Papers.arxiv_1904_12262.WeakTiling

import PaperLib.Geometry.Convex.Parallelohedron.VenkovMcMullen
import Papers.arxiv_1904_12262.Diffraction
import Papers.arxiv_1904_12262.IntersectionPolytope
import Papers.arxiv_1904_12262.Polytope

/-!
# Belt-Cardinality Theorem and the Fuglede Conjecture for Convex Domains in All Dimensions

Formalization of Section 6.6 (Theorem 6.1) and Section 1 (Theorems 1.1, 1.2, and 1.3, the full
Fuglede equivalence for convex bodies and positive-finite-measure convex sets, and the centered
unit-cube witness) of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is true
in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms together with the
allowlisted Venkov–McMullen classical pillar (with Kolountzakis and Greenfeld–Lev proved under
standard Lean axioms):

1. **Weak-tiling belt-cardinality theorem (Section 6.6, Theorem 6.1)**:
   `belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl` proves under standard Lean axioms alone
   that if a centrally symmetric convex polytope `A ⊆ ℝ^d` with centrally symmetric facets weakly
   tiles `Aᶜ`, then every belt of `A` has cardinality `4` or `6`.
2. **Headline theorems (Section 1, Theorems 1.2, 1.3, 1.1, Footnote 1, and unit cube)**:
   - `isPolytope_of_isConvexBody_of_isSpectralSet` (Theorem 1.2, proved under
     standard Lean axioms alone)
   - `belt_ncard_eq_four_or_six_of_isSpectralSet` (Theorem 1.3, proved under
     standard Lean axioms alone)
   - `isPolytope_and_exists_isFaceToFaceLatticeTiling_of_isSpectralSet` (Theorem 1.1)
   - `isSpectralSet_iff_isTranslationalTile_of_isConvexBody` and
     `isSpectralSet_iff_isParallelohedron_of_isConvexBody` (Fuglede's conjecture for convex bodies)
   - `exists_isConvexBody_ae_eq_of_convex` and `isSpectralSet_iff_isTranslationalTile_of_convex`
     (Footnote 1 extension to arbitrary measurable convex sets)
   - `centeredClosedUnitCube`, `hasLebesgueSpectrum_centeredClosedUnitCube_stdLattice`, and
     `isConvexBody_isSpectralSet_isTile_centeredClosedUnitCube` (`[-1/2, 1/2]^d`, spectrum `ℤ^d`).

## Main declarations

- `Papers.arxiv_1904_12262.belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl` (Theorem 6.1)
- `Papers.arxiv_1904_12262.isPolytope_of_isConvexBody_of_isSpectralSet` (Theorem 1.2)
- `Papers.arxiv_1904_12262.belt_ncard_eq_four_or_six_of_isSpectralSet` (Theorem 1.3)
- `Papers.arxiv_1904_12262.isPolytope_and_exists_isFaceToFaceLatticeTiling_of_isSpectralSet`
  (Theorem 1.1)
- `Papers.arxiv_1904_12262.isSpectralSet_iff_isTranslationalTile_of_isConvexBody`,
  `Papers.arxiv_1904_12262.isSpectralSet_iff_isParallelohedron_of_isConvexBody`
- `Papers.arxiv_1904_12262.exists_isConvexBody_ae_eq_of_convex`,
  `Papers.arxiv_1904_12262.isSpectralSet_iff_isTranslationalTile_of_convex`
- `Papers.arxiv_1904_12262.centeredClosedUnitCube`,
  `Papers.arxiv_1904_12262.hasLebesgueSpectrum_centeredClosedUnitCube_stdLattice`,
  `Papers.arxiv_1904_12262.isConvexBody_isSpectralSet_isTile_centeredClosedUnitCube`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`):
- Section 1.1–1.2 (lines 185–366, Equation (1.1), Footnote 1, Theorems 1.1–1.3).
- Section 6.6 (lines 2328–2337, 3376–3429, Theorem 6.1, Equation (6.3)).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Weak-tiling belt-cardinality theorem (Section 6.6, Theorem 6.1) -/

section Theorem61

private lemma admitsWeakTiling_compl_vadd {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (v : EuclideanSpace ℝ (Fin d))
    (hw : AdmitsWeakTiling A Aᶜ) :
    AdmitsWeakTiling (v +ᵥ A) (v +ᵥ A)ᶜ := by
  obtain ⟨μ, hμ⟩ := admitsWeakTiling_iff.mp hw
  let _ := hμ.isLocallyFiniteMeasure
  refine admitsWeakTiling_iff.mpr ⟨μ, isWeakTilingMeasure_iff.mpr ⟨inferInstance, ?_⟩⟩
  have hae_tr := (measurePreserving_add_right volume (-v)).quasiMeasurePreserving.ae hμ.ae_eq
  filter_upwards [hae_tr] with x hx
  have hconv_eq : indicatorConv (v +ᵥ A) μ x = indicatorConv A μ (x + -v) := by
    rw [indicatorConv_apply, indicatorConv_apply]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hmem : x - t ∈ v +ᵥ A ↔ x + -v - t ∈ A := by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        show -v + (x - t) = x + -v - t by abel]
    by_cases h : x + -v - t ∈ A <;> simp [h, hmem.mpr, mt hmem.mp]
  have hmem_c : x ∈ (v +ᵥ A)ᶜ ↔ x + -v ∈ Aᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    rw [add_comm (-v) x]
  rw [hconv_eq, hx]
  by_cases h : x + -v ∈ Aᶜ <;> simp [h, hmem_c.mpr, mt hmem_c.mp]

private lemma belt_ncard_vadd {d : ℕ} {A G : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty)
    (hFacSym : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : Convex.IsSubfacet A G) (v : EuclideanSpace ℝ (Fin d)) :
    (Convex.belt (v +ᵥ A) (v +ᵥ G)).ncard = (Convex.belt A G).ncard := by
  have hAv : Convex.IsPolytope (v +ᵥ A) := by
    have himg : (AffineIsometryEquiv.vaddConst ℝ v).toAffineIsometry '' A = v +ᵥ A := by
      ext z
      simp only [Set.mem_image, AffineIsometryEquiv.coe_toAffineIsometry,
        AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
    rw [← himg]; exact (isPolytope_image_affineIsometry_iff _ A).mpr hA
  have hAv_int : (interior (v +ᵥ A)).Nonempty := by
    obtain ⟨p, hp⟩ := hA_int
    refine ⟨v + p, ?_⟩
    rw [show v +ᵥ A = (Homeomorph.addLeft v) '' A by
      ext z; simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add],
      ← (Homeomorph.addLeft v).image_interior]
    exact ⟨p, hp, rfl⟩
  have hvspan (S : Set (EuclideanSpace ℝ (Fin d))) : vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
    rw [vectorSpan_def, vectorSpan_def]; congr 1; ext w
    simp only [Set.mem_vsub, Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩ ↦ ⟨a, ha, b, hb, by rw [← hw]; abel⟩,
      fun ⟨a, ha, b, hb, hw⟩ ↦ ⟨v + a, ⟨a, ha, rfl⟩, v + b, ⟨b, hb, rfl⟩, by rw [← hw]; abel⟩⟩
  have hFacSym_v : ∀ F' : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet (v +ᵥ A) F' → PaperLib.Convex.IsCentrallySymmetric F' := fun F' hF' ↦ by
    have hF : Convex.IsFacet A ((-v) +ᵥ F') := by
      have h1 := (Convex.isFacet_vadd (-v) (v +ᵥ A) F').mpr hF'
      simpa [vadd_vadd] using h1
    obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp (hFacSym _ hF)
    refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨v + c, fun x hx ↦ ?_⟩
    have hx' : -v + x ∈ (-v) +ᵥ F' := ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hc (-v + x) hx'
    convert hy using 1
    change -v + y = 2 • c - (-v + x) at hyx
    have hy_eq : y = v + (2 • c - (-v + x)) := by rw [← hyx]; abel
    rw [hy_eq, two_smul, two_smul]; abel
  have hGv : Convex.IsSubfacet (v +ᵥ A) (v +ᵥ G) := by
    obtain ⟨F₁, F₂, hF₁, hF₂, _, hG_eq, _⟩ := hG.diamond_property hA hA_int
    have h1 : Convex.IsFacet (v +ᵥ A) (v +ᵥ F₁) := (Convex.isFacet_vadd v A F₁).mpr hF₁
    have h2 : Convex.IsFacet (v +ᵥ A) (v +ᵥ F₂) := (Convex.isFacet_vadd v A F₂).mpr hF₂
    have hvG : v +ᵥ G = (v +ᵥ F₁) ∩ (v +ᵥ F₂) := by
      rw [hG_eq]; ext z
      simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    refine ⟨hvG ▸ h1.isFace.inter h2.isFace, hG.nonempty.vadd_set, ?_⟩
    rw [Convex.affineDim_def, Convex.affineDim_def, hvspan G, hvspan A]
    exact hG.affineDim_add_two
  rw [Convex.belt_eq_setOf_isFacet_vectorSpan_le hAv hAv_int hFacSym_v hGv,
    Convex.belt_eq_setOf_isFacet_vectorSpan_le hA hA_int hFacSym hG]
  symm
  refine Set.ncard_congr (fun F _ ↦ v +ᵥ F) ?_ ?_ ?_
  · rintro F ⟨hF, hle⟩
    exact ⟨(Convex.isFacet_vadd v A F).mpr hF, by rwa [hvspan G, hvspan F]⟩
  · intro F₁ F₂ _ _ heq
    have h1 := congrArg ((-v) +ᵥ ·) heq
    simpa [vadd_vadd] using h1
  · rintro F' ⟨hF', hle'⟩
    refine ⟨(-v) +ᵥ F', ⟨?_, ?_⟩, by simp [vadd_vadd]⟩
    · have h1 := (Convex.isFacet_vadd (-v) (v +ᵥ A) F').mpr hF'
      simpa [vadd_vadd] using h1
    · rw [hvspan G] at hle'
      have hsp : vectorSpan ℝ ((-v) +ᵥ F') = vectorSpan ℝ F' := by
        have h1 := (hvspan ((-v) +ᵥ F')).symm
        rwa [vadd_vadd, add_neg_cancel, zero_vadd] at h1
      rwa [hsp]

/-- **Theorem 6.1**: Let `A ⊆ ℝ^d` be a centrally symmetric convex polytope
with centrally symmetric facets whose complement `Aᶜ` admits a weak tiling by translates of `A`.
Then every belt of `A` generated by a subfacet `G` consists of either `4` or `6` facets.
Proved under standard Lean axioms alone. -/
theorem belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl {d : ℕ}
    {A G : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hAsym : PaperLib.Convex.IsCentrallySymmetric A)
    (hFacSym : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : Convex.IsSubfacet A G)
    (hw : AdmitsWeakTiling A Aᶜ) :
    (Convex.belt A G).ncard = 4 ∨ (Convex.belt A G).ncard = 6 := by
  let Euc := EuclideanSpace ℝ (Fin d)
  have hA_meas : MeasurableSet A := hA.isCompact.isClosed.measurableSet
  have hvol_pos : 0 < volume A :=
    volume_pos_of_admitsWeakTiling_compl hA_meas hA.isCompact.isBounded hw
  have hA_int : (interior A).Nonempty :=
    MeasureTheory.nonempty_interior_of_convex_of_volume_pos hA.convex hvol_pos
  -- Translate by `-symmetryCenter A` to reduce to `-A₀ = A₀`.
  let cA : Euc := Convex.symmetryCenter A
  let A₀ : Set Euc := (-cA) +ᵥ A
  let G₀ : Set Euc := (-cA) +ᵥ G
  have hA₀_poly : Convex.IsPolytope A₀ := by
    have himg : (AffineIsometryEquiv.vaddConst ℝ (-cA)).toAffineIsometry '' A = A₀ := by
      ext z
      simp only [A₀, Set.mem_image, AffineIsometryEquiv.coe_toAffineIsometry,
        AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
    rw [← himg]; exact (isPolytope_image_affineIsometry_iff _ A).mpr hA
  have hA₀_int : (interior A₀).Nonempty := by
    obtain ⟨p, hp⟩ := hA_int
    refine ⟨-cA + p, ?_⟩
    rw [show A₀ = (Homeomorph.addLeft (-cA)) '' A by
      ext z; simp only [A₀, Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add],
      ← (Homeomorph.addLeft (-cA)).image_interior]
    exact ⟨p, hp, rfl⟩
  have hA₀_neg : -A₀ = A₀ := by
    ext z
    simp only [A₀, Set.mem_neg, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun hz ↦ by
        have h1 := Convex.two_smul_symmetryCenter_sub_mem hAsym hz
        convert h1 using 1; simp only [cA, two_smul]; abel,
      fun hz ↦ by
        have h1 := Convex.two_smul_symmetryCenter_sub_mem hAsym hz
        convert h1 using 1; simp only [cA, two_smul]; abel⟩
  have hA₀_sym : PaperLib.Convex.IsCentrallySymmetric A₀ :=
    PaperLib.Convex.isCentrallySymmetric_iff.mpr ⟨0, by simpa [Set.image_neg_eq_neg] using hA₀_neg⟩
  have hFacSym₀ : ∀ F : Set Euc, Convex.IsFacet A₀ F → PaperLib.Convex.IsCentrallySymmetric F :=
    fun F hF ↦ by
      have hF' : Convex.IsFacet A (cA +ᵥ F) := by
        have h1 := (Convex.isFacet_vadd cA A₀ F).mpr hF
        simpa [A₀, vadd_vadd] using h1
      obtain ⟨c, hc⟩ := PaperLib.Convex.isCentrallySymmetric_iff_forall.mp (hFacSym _ hF')
      refine PaperLib.Convex.isCentrallySymmetric_iff_forall.mpr ⟨-cA + c, fun x hx ↦ ?_⟩
      obtain ⟨y, hy, hyx⟩ := hc (cA + x) ⟨x, hx, rfl⟩
      convert hy using 1
      change cA + y = 2 • c - (cA + x) at hyx
      have hy_eq : y = -cA + (2 • c - (cA + x)) := by rw [← hyx]; abel
      rw [hy_eq, two_smul, two_smul]; abel
  have hG₀ : Convex.IsSubfacet A₀ G₀ := by
    obtain ⟨F₁, F₂, hF₁, hF₂, _, hG_eq, _⟩ := hG.diamond_property hA hA_int
    have h1 : Convex.IsFacet A₀ ((-cA) +ᵥ F₁) := (Convex.isFacet_vadd (-cA) A F₁).mpr hF₁
    have h2 : Convex.IsFacet A₀ ((-cA) +ᵥ F₂) := (Convex.isFacet_vadd (-cA) A F₂).mpr hF₂
    have hvG : G₀ = ((-cA) +ᵥ F₁) ∩ ((-cA) +ᵥ F₂) := by
      dsimp only [G₀]; rw [hG_eq]; ext z; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
    refine ⟨hvG ▸ h1.isFace.inter h2.isFace, hG.nonempty.vadd_set, ?_⟩
    have hvspan (S : Set Euc) : vectorSpan ℝ ((-cA) +ᵥ S) = vectorSpan ℝ S := by
      rw [vectorSpan_def, vectorSpan_def]; congr 1; ext w
      simp only [Set.mem_vsub, Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩ ↦ ⟨a, ha, b, hb, by rw [← hw]; abel⟩,
        fun ⟨a, ha, b, hb, hw⟩ ↦
          ⟨-cA + a, ⟨a, ha, rfl⟩, -cA + b, ⟨b, hb, rfl⟩, by rw [← hw]; abel⟩⟩
    rw [Convex.affineDim_def, Convex.affineDim_def, hvspan G, hvspan A]
    exact hG.affineDim_add_two
  have hbelt_eq : (Convex.belt A₀ G₀).ncard = (Convex.belt A G).ncard :=
    belt_ncard_vadd hA hA_int hFacSym hG (-cA)
  rw [← hbelt_eq]
  have hw₀ : AdmitsWeakTiling A₀ A₀ᶜ := admitsWeakTiling_compl_vadd (-cA) hw
  obtain ⟨m, hm_ge2, hm_eq⟩ :=
    Convex.belt_ncard_even_and_ge_four hA₀_poly hA₀_int hA₀_sym hFacSym₀ hG₀
  by_cases hm_le3 : m ≤ 3
  · have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl
    · left; omega
    · right; omega
  -- Suppose to the contrary `m ≥ 4`, i.e., `8 ≤ (belt A₀ G₀).ncard`.
  exfalso
  have hbelt8 : 8 ≤ (Convex.belt A₀ G₀).ncard := by omega
  have hbelt6 : 6 ≤ (Convex.belt A₀ G₀).ncard := by omega
  obtain ⟨μ, hμ⟩ := admitsWeakTiling_iff.mp hw₀
  let _ := hμ.isLocallyFiniteMeasure
  obtain ⟨F₁, F₂, hF₁, hF₂, hne, hG₀_eq, _⟩ := hG₀.diamond_property hA₀_poly hA₀_int
  have hGF₁ : G₀ ⊆ F₁ := hG₀_eq ▸ Set.inter_subset_left
  have hGF₂ : G₀ ⊆ F₂ := hG₀_eq ▸ Set.inter_subset_right
  let τ₁ : Euc := facetTransVec F₁
  let τ₂ : Euc := facetTransVec F₂
  let M : Set Euc := (τ₁ +ᵥ A₀) ∩ (τ₂ +ᵥ A₀)
  obtain ⟨hM_poly, hM_int, hG₀_M, _, _, M₁, M₂, _, _, _, _, _, _,
      hM₁, hM₂, hM₁₂_ne, hG₀_M_eq, _, _⟩ :=
    subfacet_intersection_polytope_of_eight_le_belt
      hA₀_poly hA₀_int hA₀_neg hFacSym₀ hG₀ hF₁ hF₂ hG₀_eq hbelt8
  let ν''₁ : Measure Euc := subfacetShiftedMeasure F₁ G₀ μ
  let ν''₂ : Measure Euc := subfacetShiftedMeasure F₂ G₀ μ
  have hG₀_cpt : IsCompact G₀ := (hG₀.isPolytope hA₀_poly).isCompact
  obtain ⟨hfin₁, hsupp₁⟩ :=
    isFiniteMeasure_and_support_subfacetShiftedMeasure hG₀.nonempty hG₀_cpt μ
  obtain ⟨hfin₂, hsupp₂⟩ :=
    isFiniteMeasure_and_support_subfacetShiftedMeasure hG₀.nonempty hG₀_cpt μ
  have : IsFiniteMeasure ν''₁ := hfin₁
  have : IsFiniteMeasure ν''₂ := hfin₂
  have hge₁ := one_le_indicatorConv_subfacet_of_six_le_belt
    hA₀_poly hA₀_int hA₀_neg hFacSym₀ hG₀ hF₁ hF₂ hne hG₀_eq hbelt6 hμ
  have hge₂ := one_le_indicatorConv_subfacet_of_six_le_belt
    hA₀_poly hA₀_int hA₀_neg hFacSym₀ hG₀ hF₂ hF₁ hne.symm
    (by rw [Set.inter_comm]; exact hG₀_eq) hbelt6 hμ
  -- Apply Lemma 5.9 on `M` at `η = 1 / 4` for both `ν''₁` and `ν''₂`.
  let Qδ (δ : ℝ) : Set Euc :=
    (G₀ + (((vectorSpan ℝ G₀)ᗮ : Set Euc) ∩ Metric.closedBall 0 δ)) ∩
      facetSupportHalfspace M M₁ ∩ facetSupportHalfspace M M₂
  let B₁ (δ : ℝ) : Set Euc := {x ∈ Qδ δ | indicatorConv M ν''₁ x < 1 - 1 / 4}
  let B₂ (δ : ℝ) : Set Euc := {x ∈ Qδ δ | indicatorConv M ν''₂ x < 1 - 1 / 4}
  have hη : (0 : ℝ) < 1 / 4 := by norm_num
  have htend₁ := tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero
    hM_poly hM_int hG₀_M hM₁ hM₂ hM₁₂_ne hG₀_M_eq hsupp₁ hge₁ hη
  have htend₂ := tendsto_subfacet_wedge_indicatorConv_lt_div_volumeReal_zero
    hM_poly hM_int hG₀_M hM₁ hM₂ hM₁₂_ne hG₀_M_eq hsupp₂ hge₂ hη
  have htend_sum : Tendsto
      (fun δ : ℝ ↦ volume.real (B₁ δ) / volume.real (Qδ δ) +
        volume.real (B₂ δ) / volume.real (Qδ δ))
      (𝓝[>] 0) (𝓝 0) := by
    have hadd := htend₁.add htend₂
    rwa [add_zero] at hadd
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      volume.real (B₁ δ) / volume.real (Qδ δ) +
        volume.real (B₂ δ) / volume.real (Qδ δ) < 1 / 2 :=
    htend_sum.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨δ, hsum_lt, hδ_pos⟩ :=
    (hev_lt.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  change 0 < δ at hδ_pos
  obtain ⟨C, _, hC_spec⟩ :=
    exists_pos_volumeReal_subfacet_wedge_eq_mul_sq hM_poly hM_int hG₀_M hM₁ hM₂ hG₀_M_eq
  obtain ⟨_, hQδ_pos, hQδ_fin⟩ := hC_spec δ hδ_pos
  have hQδ_real_pos : 0 < volume.real (Qδ δ) := ENNReal.toReal_pos hQδ_pos.ne' hQδ_fin.ne
  let D_good : Set Euc := Qδ δ \ (B₁ δ ∪ B₂ δ)
  have hD_pos : 0 < volume D_good := by
    by_contra hD_np
    have hD_zero : volume D_good = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hD_np)
    have hQ_sub : Qδ δ ⊆ D_good ∪ B₁ δ ∪ B₂ δ := fun x hx ↦ by
      by_cases h1 : x ∈ B₁ δ
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : x ∈ B₂ δ
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨hx, fun hu ↦ hu.elim h1 h2⟩)
    have hB₁_fin : volume (B₁ δ) ≠ ⊤ :=
      ((measure_mono (fun _ h ↦ h.1 : B₁ δ ⊆ Qδ δ)).trans_lt hQδ_fin).ne
    have hB₂_fin : volume (B₂ δ) ≠ ⊤ :=
      ((measure_mono (fun _ h ↦ h.1 : B₂ δ ⊆ Qδ δ)).trans_lt hQδ_fin).ne
    have hle_enn : volume (Qδ δ) ≤ volume (B₁ δ) + volume (B₂ δ) := by
      calc volume (Qδ δ)
          ≤ volume (D_good ∪ B₁ δ ∪ B₂ δ) := measure_mono hQ_sub
        _ ≤ volume (D_good ∪ B₁ δ) + volume (B₂ δ) := measure_union_le _ _
        _ ≤ (volume D_good + volume (B₁ δ)) + volume (B₂ δ) :=
            add_le_add_left (measure_union_le _ _) _
        _ = volume (B₁ δ) + volume (B₂ δ) := by rw [hD_zero, zero_add]
    have hle_real : volume.real (Qδ δ) ≤ volume.real (B₁ δ) + volume.real (B₂ δ) := by
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add hB₁_fin hB₂_fin]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB₁_fin, hB₂_fin⟩) hle_enn
    have hdiv_ge1 : 1 ≤ volume.real (B₁ δ) / volume.real (Qδ δ) +
        volume.real (B₂ δ) / volume.real (Qδ δ) := by
      rw [← add_div, le_div_iff₀ hQδ_real_pos, one_mul]
      exact hle_real
    linarith
  -- Pointwise chain `indicatorConv M ν''₁ x + indicatorConv M ν''₂ x ≤ indicatorConv A₀ μ x`.
  have hA₀_meas : MeasurableSet A₀ := hA₀_poly.isCompact.isClosed.measurableSet
  have hM_meas : MeasurableSet M := hM_poly.isCompact.isClosed.measurableSet
  let μ''₁ : Measure Euc := subfacetRestrMeasure F₁ G₀ μ
  let μ''₂ : Measure Euc := subfacetRestrMeasure F₂ G₀ μ
  have : IsLocallyFiniteMeasure μ''₁ := by
    dsimp only [μ''₁]; rw [subfacetRestrMeasure_eq_restrict hA₀_poly hF₁ hG₀ hGF₁ μ]; infer_instance
  have : IsLocallyFiniteMeasure μ''₂ := by
    dsimp only [μ''₂]; rw [subfacetRestrMeasure_eq_restrict hA₀_poly hF₂ hG₀ hGF₂ μ]; infer_instance
  have hS₂_meas : MeasurableSet (subfacetRelintShift F₂ G₀) :=
    (measurableSet_intrinsicInterior_sub hG₀.nonempty).const_vadd τ₂
  have hS_disj : Disjoint (subfacetRelintShift F₁ G₀) (subfacetRelintShift F₂ G₀) :=
    disjoint_subfacetRelintShift_of_ne hA₀_poly hF₁ hF₂ (hFacSym₀ F₁ hF₁) (hFacSym₀ F₂ hF₂)
      hne hG₀ hGF₁ hGF₂
  have hμ''_le : μ''₁ + μ''₂ ≤ μ := by
    dsimp only [μ''₁, μ''₂]
    rw [subfacetRestrMeasure_eq_restrict hA₀_poly hF₁ hG₀ hGF₁ μ,
      subfacetRestrMeasure_eq_restrict hA₀_poly hF₂ hG₀ hGF₂ μ,
      ← Measure.restrict_union hS_disj hS₂_meas]
    exact Measure.restrict_le_self
  have hchain (x : Euc) :
      indicatorConv M ν''₁ x + indicatorConv M ν''₂ x ≤ indicatorConv A₀ μ x := by
    have hm1 : indicatorConv M ν''₁ x ≤ indicatorConv (τ₁ +ᵥ A₀) ν''₁ x := by
      rw [indicatorConv_apply, indicatorConv_apply]
      exact integral_mono
        (integrable_indicator_sub hM_meas hM_poly.isCompact.isBounded ν''₁ x)
        (integrable_indicator_sub (hA₀_meas.const_vadd τ₁)
          (hA₀_poly.isCompact.isBounded.vadd τ₁) ν''₁ x)
        fun u ↦ Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ ↦ zero_le_one) _
    have hm2 : indicatorConv M ν''₂ x ≤ indicatorConv (τ₂ +ᵥ A₀) ν''₂ x := by
      rw [indicatorConv_apply, indicatorConv_apply]
      exact integral_mono
        (integrable_indicator_sub hM_meas hM_poly.isCompact.isBounded ν''₂ x)
        (integrable_indicator_sub (hA₀_meas.const_vadd τ₂)
          (hA₀_poly.isCompact.isBounded.vadd τ₂) ν''₂ x)
        fun u ↦ Set.indicator_le_indicator_of_subset Set.inter_subset_right (fun _ ↦ zero_le_one) _
    have hs1 : indicatorConv (τ₁ +ᵥ A₀) ν''₁ x = indicatorConv A₀ μ''₁ x :=
      indicatorConv_vadd_map_sub hA₀_meas τ₁ μ''₁ x
    have hs2 : indicatorConv (τ₂ +ᵥ A₀) ν''₂ x = indicatorConv A₀ μ''₂ x :=
      indicatorConv_vadd_map_sub hA₀_meas τ₂ μ''₂ x
    have hadd : indicatorConv A₀ μ''₁ x + indicatorConv A₀ μ''₂ x =
        indicatorConv A₀ (μ''₁ + μ''₂) x :=
      (indicatorConv_add_measure hA₀_meas hA₀_poly.isCompact.isBounded μ''₁ μ''₂ x).symm
    have hle_μ : indicatorConv A₀ (μ''₁ + μ''₂) x ≤ indicatorConv A₀ μ x := by
      rw [indicatorConv_apply, indicatorConv_apply]
      exact integral_mono_measure hμ''_le
        (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (integrable_indicator_sub hA₀_meas hA₀_poly.isCompact.isBounded μ x)
    linarith
  have hbad : volume D_good = 0 := by
    refine measure_mono_null (fun x hxD ↦ ?_) (mem_ae_iff.mp hμ.ae_eq)
    intro hx_eq
    have hxQ : x ∈ Qδ δ := hxD.1
    have hnot1 : x ∉ B₁ δ := fun h1 ↦ hxD.2 (Or.inl h1)
    have hnot2 : x ∉ B₂ δ := fun h2 ↦ hxD.2 (Or.inr h2)
    have hge_M1 : 1 - 1 / 4 ≤ indicatorConv M ν''₁ x :=
      not_lt.mp fun hlt ↦ hnot1 ⟨hxQ, hlt⟩
    have hge_M2 : 1 - 1 / 4 ≤ indicatorConv M ν''₂ x :=
      not_lt.mp fun hlt ↦ hnot2 ⟨hxQ, hlt⟩
    have hle1 : indicatorConv A₀ μ x ≤ 1 := by
      rw [hx_eq]
      by_cases hc : x ∈ A₀ᶜ <;> simp [hc]
    linarith [hchain x]
  exact hD_pos.ne' hbad

end Theorem61

/-! ### 2. Headline theorems: Theorems 1.2, 1.3, 1.1, Footnote 1, and Unit Cube (Section 1) -/

section HeadlineTheorems

/-- **Theorem 1.2**: Every convex body `Ω ⊆ ℝ^d` that is a spectral set is a
convex polytope. Proved under standard Lean axioms alone (combining Theorem 1.5 and Theorem 4.1). -/
theorem isPolytope_of_isConvexBody_of_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbody : Convex.IsConvexBody Ω) (hspec : IsSpectralSet Ω) :
    Convex.IsPolytope Ω :=
  isPolytope_of_admitsWeakTiling_compl hbody.convex hbody.isCompact hbody.nonempty_interior
    (admitsWeakTiling_compl_of_isSpectralSet hbody.isCompact.isClosed.measurableSet
      hbody.isCompact.isBounded hspec)

/-- **Theorem 1.3**: Let `Ω ⊆ ℝ^d` be a centrally symmetric convex polytope
whose facets are all centrally symmetric. If `Ω` is a spectral set, then every belt of `Ω`
generated by a subfacet `G` consists of either `4` or `6` facets. Proved under standard Lean axioms
alone (combining Theorem 1.5 and Theorem 6.1). -/
theorem belt_ncard_eq_four_or_six_of_isSpectralSet {d : ℕ}
    {Ω G : Set (EuclideanSpace ℝ (Fin d))}
    (hpoly : Convex.IsPolytope Ω) (hsym : PaperLib.Convex.IsCentrallySymmetric Ω)
    (hFacSym : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet Ω F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : Convex.IsSubfacet Ω G) (hspec : IsSpectralSet Ω) :
    (Convex.belt Ω G).ncard = 4 ∨ (Convex.belt Ω G).ncard = 6 :=
  belt_ncard_eq_four_or_six_of_admitsWeakTiling_compl hpoly hsym hFacSym hG
    (admitsWeakTiling_compl_of_isSpectralSet hpoly.isCompact.isClosed.measurableSet
      hpoly.isCompact.isBounded hspec)

/-- Every convex body `Ω ⊆ ℝ^d` that is a spectral set satisfies all four Venkov–McMullen
parallelohedron conditions (`Convex.IsParallelohedron Ω`). -/
theorem isParallelohedron_of_isConvexBody_of_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbody : Convex.IsConvexBody Ω) (hspec : IsSpectralSet Ω) :
    Convex.IsParallelohedron Ω := by
  have hpoly : Convex.IsPolytope Ω := isPolytope_of_isConvexBody_of_isSpectralSet hbody hspec
  obtain ⟨hsym, hFacSym⟩ :=
    MeasureTheory.isCentrallySymmetric_and_facets_of_isPolytope_isSpectralSet hpoly hspec
  exact ⟨hpoly, hbody.nonempty_interior, hsym, hFacSym,
    fun _ hG ↦ belt_ncard_eq_four_or_six_of_isSpectralSet hpoly hsym hFacSym hG hspec⟩

/-- **Theorem 1.1**: Let `Ω ⊆ ℝ^d` be a convex body. If `Ω` is a spectral set,
then `Ω` is a convex polytope and tiles `ℝ^d` face-to-face by translations along a full-rank
discrete lattice `L ≤ ℝ^d`. -/
theorem isPolytope_and_exists_isFaceToFaceLatticeTiling_of_isSpectralSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbody : Convex.IsConvexBody Ω) (hspec : IsSpectralSet Ω) :
    Convex.IsPolytope Ω ∧
      ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin d)), Convex.IsFaceToFaceLatticeTiling Ω L := by
  have hpar := isParallelohedron_of_isConvexBody_of_isSpectralSet hbody hspec
  exact ⟨hpar.isPolytope, PaperLib.Convex.IsParallelohedron.exists_isFaceToFaceLatticeTiling hpar⟩

/-- **Venkov–McMullen Equivalence of Spectrality and Parallelohedron Conditions
(`main.tex:306–309`)**: A convex body `Ω ⊆ ℝ^d` is a spectral set if and only if it satisfies the
four Venkov–McMullen conditions (`Convex.IsParallelohedron Ω`). -/
theorem isSpectralSet_iff_isParallelohedron_of_isConvexBody {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbody : Convex.IsConvexBody Ω) :
    IsSpectralSet Ω ↔ Convex.IsParallelohedron Ω := by
  refine ⟨isParallelohedron_of_isConvexBody_of_isSpectralSet hbody, fun hpar ↦ ?_⟩
  obtain ⟨L, hL⟩ := PaperLib.Convex.IsParallelohedron.exists_isFaceToFaceLatticeTiling hpar
  have _ : DiscreteTopology L := hL.discreteTopology
  have _ : IsZLattice ℝ L := hL.isZLattice
  exact (hL.isAddFundamentalDomain volume hbody.convex hbody.isCompact).isSpectralSet
    hbody.isCompact.isClosed.measurableSet

/-- **The Fuglede Conjecture for Convex Bodies (`main.tex:265–267`)**: In every dimension `d`, a
convex body `Ω ⊆ ℝ^d` is a spectral set if and only if it tiles `ℝ^d` by translations. -/
theorem isSpectralSet_iff_isTranslationalTile_of_isConvexBody {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hbody : Convex.IsConvexBody Ω) :
    IsSpectralSet Ω ↔ IsTranslationalTile Ω :=
  (isSpectralSet_iff_isParallelohedron_of_isConvexBody hbody).trans
    (PaperLib.Convex.isTranslationalTile_iff_isParallelohedron hbody.convex hbody.isCompact
      hbody.nonempty_interior).symm

/-- **Footnote 1 (`main.tex:237–240`)**: Every convex set `Ω ⊆ ℝ^d` of positive and finite Lebesgue
measure has compact convex closure `closure Ω` with nonempty interior, and `Ω =ᵐ[volume] closure Ω`
(so `Ω` coincides with a convex body up to a set of Lebesgue measure zero). Proved under standard
Lean axioms alone. -/
theorem exists_isConvexBody_ae_eq_of_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    Convex.IsConvexBody (closure Ω) ∧ Ω =ᵐ[volume] closure Ω := by
  let Euc := EuclideanSpace ℝ (Fin d)
  have hint : (interior Ω).Nonempty :=
    MeasureTheory.nonempty_interior_of_convex_of_volume_pos hconv hpos
  have hint_cl : (interior (closure Ω)).Nonempty :=
    hint.mono (interior_mono subset_closure)
  have hb_bdd : Bornology.IsBounded Ω := by
    obtain ⟨p₀, hp₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
    have hr2 : 0 < r / 2 := half_pos hr
    have hv_ball_pos : 0 < volume (Metric.ball p₀ (r / 2)) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr2)
    have hv_ball_fin : volume (Metric.ball p₀ (r / 2)) < ⊤ := measure_ball_lt_top
    have hv_real_pos : 0 < volume.real (Metric.ball p₀ (r / 2)) :=
      ENNReal.toReal_pos hv_ball_pos.ne' hv_ball_fin.ne
    obtain ⟨N, hN⟩ := exists_nat_gt (volume.real Ω / volume.real (Metric.ball p₀ (r / 2)))
    let R : ℝ := 2 * (2 * (N : ℝ) + 1) * r
    have hsub_ball : Ω ⊆ Metric.closedBall p₀ R := by
      intro x_far hx_far
      by_contra hx_gt
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx_gt
      let t_j (j : Fin N) : ℝ := (((j : ℕ) : ℝ) + 1) / (2 * (N : ℝ) + 1)
      let c_j (j : Fin N) : Euc := (1 - t_j j) • p₀ + (t_j j) • x_far
      have ht_bounds (j : Fin N) : 0 < t_j j ∧ t_j j ≤ 1 / 2 := by
        have hj_le : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ N)
        have hden : 0 < 2 * (N : ℝ) + 1 := by positivity
        exact ⟨div_pos (by positivity) hden, (div_le_iff₀ hden).mpr (by linarith)⟩
      have hball_sub (j : Fin N) : Metric.ball (c_j j) (r / 2) ⊆ Ω := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        obtain ⟨ht0, ht12⟩ := ht_bounds j
        have h1mt : 1 / 2 ≤ 1 - t_j j := by linarith
        have h1mt_pos : 0 < 1 - t_j j := by linarith
        let w : Euc := p₀ + (1 - t_j j)⁻¹ • (z - c_j j)
        have hw_Ω : w ∈ Ω := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr h1mt_pos.le)]
          rw [inv_mul_eq_div, div_lt_iff₀ h1mt_pos]
          nlinarith [norm_nonneg (z - c_j j)]
        have hz_eq : z = (1 - t_j j) • w + (t_j j) • x_far := by
          dsimp only [w, c_j]
          rw [smul_add, smul_smul, mul_inv_cancel₀ h1mt_pos.ne', one_smul]
          abel
        rw [hz_eq]
        exact hconv hw_Ω hx_far h1mt_pos.le ht0.le (sub_add_cancel 1 _)
      have hdisj : Pairwise (fun j₁ j₂ : Fin N ↦
          Disjoint (Metric.ball (c_j j₁) (r / 2)) (Metric.ball (c_j j₂) (r / 2))) := by
        intro j₁ j₂ hne
        refine Metric.ball_disjoint_ball ?_
        have hdiff_c : c_j j₁ - c_j j₂ = (t_j j₁ - t_j j₂) • (x_far - p₀) := by
          dsimp only [c_j]; module
        rw [dist_eq_norm, hdiff_c, norm_smul, Real.norm_eq_abs]
        have habs_ge1 : 1 ≤ |((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hle : (j₁ : ℕ) + 1 ≤ (j₂ : ℕ) := hlt
            have hcast : ((j₁ : ℕ) : ℝ) + 1 ≤ ((j₂ : ℕ) : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonpos (by linarith)]; linarith
          · have hle : (j₂ : ℕ) + 1 ≤ (j₁ : ℕ) := hgt
            have hcast : ((j₂ : ℕ) : ℝ) + 1 ≤ ((j₁ : ℕ) : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonneg (by linarith)]; linarith
        have ht_abs : 1 / (2 * (N : ℝ) + 1) ≤ |t_j j₁ - t_j j₂| := by
          have heq : t_j j₁ - t_j j₂ =
              (((j₁ : ℕ) : ℝ) - ((j₂ : ℕ) : ℝ)) / (2 * (N : ℝ) + 1) := by
            dsimp [t_j]; ring
          rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
          exact div_le_div_of_nonneg_right habs_ge1 (by positivity)
        have hprod : 2 * r ≤ |t_j j₁ - t_j j₂| * ‖x_far - p₀‖ := by
          calc 2 * r
              = (1 / (2 * (N : ℝ) + 1)) * R := by
                dsimp [R]; field_simp
            _ ≤ |t_j j₁ - t_j j₂| * ‖x_far - p₀‖ :=
                mul_le_mul ht_abs hx_gt.le (by dsimp [R]; positivity) (abs_nonneg _)
        linarith
      have hvol_iUnion : (N : ℝ≥0∞) * volume (Metric.ball p₀ (r / 2)) ≤ volume Ω := by
        have heq_vol (j : Fin N) :
            volume (Metric.ball (c_j j) (r / 2)) = volume (Metric.ball p₀ (r / 2)) := by
          rw [Measure.addHaar_ball_center volume (c_j j) (r / 2),
            Measure.addHaar_ball_center volume p₀ (r / 2)]
        calc (N : ℝ≥0∞) * volume (Metric.ball p₀ (r / 2))
            = ∑ _j : Fin N, volume (Metric.ball p₀ (r / 2)) := by simp
          _ = ∑ j : Fin N, volume (Metric.ball (c_j j) (r / 2)) :=
              Finset.sum_congr rfl fun j _ ↦ (heq_vol j).symm
          _ = ∑' j : Fin N, volume (Metric.ball (c_j j) (r / 2)) := (tsum_fintype _).symm
          _ = volume (⋃ j : Fin N, Metric.ball (c_j j) (r / 2)) :=
              (measure_iUnion hdisj fun _ ↦ Metric.isOpen_ball.measurableSet).symm
          _ ≤ volume Ω := measure_mono (Set.iUnion_subset hball_sub)
      have hreal_le : (N : ℝ) * volume.real (Metric.ball p₀ (r / 2)) ≤ volume.real Ω := by
        have htr := ENNReal.toReal_mono hfin.ne hvol_iUnion
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def, ← Measure.real_def]
          at htr
      have hgt := (div_lt_iff₀ hv_real_pos).mp hN
      linarith
    exact Metric.isBounded_closedBall.subset hsub_ball
  have hcpt_cl : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Metric.isBounded_closure_iff.mpr hb_bdd)
  have hae : Ω =ᵐ[volume] closure Ω := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ (hx.2 (subset_closure hx.1)).elim) measure_empty, ?_⟩
    refine measure_mono_null (fun x ⟨hx_cl, hx_not⟩ ↦ ?_) (hconv.addHaar_frontier volume)
    exact ⟨hx_cl, fun hx_int ↦ hx_not (interior_subset hx_int)⟩
  exact ⟨⟨hconv.closure, hcpt_cl, hint_cl⟩, hae⟩

/-- **The Fuglede Conjecture for General Measurable Convex Sets (`main.tex:237–240, 265–267`)**:
For every measurable convex set `Ω ⊆ ℝ^d` (with no compactness or nonempty-interior assumption
needed), `Ω` is a spectral set if and only if `Ω` tiles `ℝ^d` by translations. -/
theorem isSpectralSet_iff_isTranslationalTile_of_convex {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hconv : Convex ℝ Ω) :
    IsSpectralSet Ω ↔ IsTranslationalTile Ω := by
  constructor
  · intro hspec
    obtain ⟨hbody, hae⟩ := exists_isConvexBody_ae_eq_of_convex hconv hspec.volume_pos
      hspec.volume_lt_top
    have hspec_cl : IsSpectralSet (closure Ω) :=
      hspec.congr_ae isClosed_closure.measurableSet hae
    have htile_cl : IsTranslationalTile (closure Ω) :=
      (isSpectralSet_iff_isTranslationalTile_of_isConvexBody hbody).mp hspec_cl
    exact htile_cl.congr_ae hmeas hae.symm
  · intro htile
    obtain ⟨hbody, hae⟩ := exists_isConvexBody_ae_eq_of_convex hconv htile.volume_pos
      htile.volume_lt_top
    have htile_cl : IsTranslationalTile (closure Ω) :=
      htile.congr_ae isClosed_closure.measurableSet hae
    have hspec_cl : IsSpectralSet (closure Ω) :=
      (isSpectralSet_iff_isTranslationalTile_of_isConvexBody hbody).mpr htile_cl
    exact hspec_cl.congr_ae hmeas hae.symm

/-! ### 3. Classical unit cube witness `[-1/2, 1/2]^d` (`main.tex:201`) -/

/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d \subseteq \mathbb{R}^d$
(`main.tex:201`). -/
@[expose] def centeredClosedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}

theorem centeredClosedUnitCube_def (d : ℕ) :
    centeredClosedUnitCube d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := rfl

@[simp, grind =]
theorem mem_centeredClosedUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredClosedUnitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl

/-- `centeredClosedUnitCube d` is a convex body in `ℝ^d` (`Convex`, `IsCompact`, and nonempty
interior containing `0`) and coincides almost everywhere with `centeredCube d`. -/
theorem isConvexBody_and_ae_eq_centeredClosedUnitCube (d : ℕ) :
    Convex.IsConvexBody (centeredClosedUnitCube d) ∧
      centeredCube d =ᵐ[volume] centeredClosedUnitCube d := by
  have hconv : Convex ℝ (centeredClosedUnitCube d) :=
    fun x hx y hy a b ha hb hab i ↦ convex_Icc (-(1 / 2 : ℝ)) (1 / 2) (hx i) (hy i) ha hb hab
  have hclosed : IsClosed (centeredClosedUnitCube d) := by
    rw [centeredClosedUnitCube_def]
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hbdd : Bornology.IsBounded (centeredClosedUnitCube d) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := d)).subset
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖x‖ ≤ ∑ i : Fin d, ‖x i‖ := by
      have h1 : ‖x‖ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (x i)‖ := by
        have hsum : x = ∑ i : Fin d, EuclideanSpace.single i (x i) := by
          ext j; simp
        conv_lhs => rw [hsum]
        exact norm_sum_le _ _
      refine h1.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp
    refine hle.trans ?_
    calc ∑ i : Fin d, ‖x i‖
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, abs_le]
          obtain ⟨h1, h2⟩ := hx i
          exact ⟨by linarith, by linarith⟩
      _ = d := by simp
  have hint : (interior (centeredClosedUnitCube d)).Nonempty := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)) fun x hx i ↦ ?_)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    obtain ⟨h1, h2⟩ := abs_lt.mp (hi.trans_lt hx)
    exact ⟨by linarith, by linarith⟩
  have hae : centeredCube d =ᵐ[volume] centeredClosedUnitCube d := by
    rw [ae_eq_set]
    have hsub : centeredCube d ⊆ centeredClosedUnitCube d := fun x hx i ↦
      ⟨(mem_centeredCube_iff.mp hx i).1, (mem_centeredCube_iff.mp hx i).2.le⟩
    refine ⟨measure_mono_null (fun x hx ↦ (hx.2 (hsub hx.1)).elim) measure_empty, ?_⟩
    refine measure_mono_null (fun x ⟨hx_cl, hx_not⟩ ↦ ?_) (hconv.addHaar_frontier volume)
    refine ⟨subset_closure hx_cl, fun hx_int ↦ hx_not ?_⟩
    rw [mem_centeredCube_iff]
    intro i
    refine ⟨(hx_cl i).1, lt_of_le_of_ne (hx_cl i).2 fun heq ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hnorm1 : ‖e_i‖ = 1 := by simp [e_i]
    have hsingle_i : e_i i = 1 := by simp [e_i]
    let z : EuclideanSpace ℝ (Fin d) := x + (r / 2) • e_i
    have hz_in : z ∈ centeredClosedUnitCube d := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        hnorm1, mul_one, Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hzi : z i ≤ 1 / 2 := (hz_in i).2
    change x i + (r / 2) * e_i i ≤ 1 / 2 at hzi
    rw [heq, hsingle_i, mul_one] at hzi
    linarith [half_pos hr]
  exact ⟨⟨hconv, Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hint⟩, hae⟩

/-- The closed centered unit cube $[-\frac{1}{2}, \frac{1}{2}]^d$ has the standard integer lattice
$\mathbb{Z}^d$ (`MeasureTheory.stdLattice d`) as a spectrum (`main.tex:201`). Proved under standard
Lean axioms alone. -/
theorem hasLebesgueSpectrum_centeredClosedUnitCube_stdLattice (d : ℕ) :
    HasLebesgueSpectrum (centeredClosedUnitCube d)
      (MeasureTheory.stdLattice d : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨hbody, hae⟩ := isConvexBody_and_ae_eq_centeredClosedUnitCube d
  have hmeas : MeasurableSet (centeredClosedUnitCube d) := hbody.isCompact.isClosed.measurableSet
  have htile_Ico : IsLatticeTile (MeasureTheory.stdLattice d) (unitCubeIco d) :=
    MeasureTheory.isLatticeTile_unitCubeIco d
  let halfVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ -(1 / 2 : ℝ))
  have hshift : halfVec +ᵥ unitCubeIco d = centeredCube d := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_unitCubeIco_iff,
      mem_centeredCube_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico]
    refine forall_congr' fun i ↦ ?_
    change (0 ≤ -(-(1 / 2 : ℝ)) + x i ∧ -(-(1 / 2 : ℝ)) + x i < 1) ↔
      -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have htile_cent : IsLatticeTile (MeasureTheory.stdLattice d) (centeredCube d) := by
    rw [← hshift]; exact htile_Ico.vadd halfVec
  have htile_cl : IsLatticeTile (MeasureTheory.stdLattice d) (centeredClosedUnitCube d) :=
    htile_cent.congr_ae hmeas hae
  have hspec :=
    (MeasureTheory.hasLebesgueSpectrum_vadd_dual_iff_isAddFundamentalDomain
      (L := MeasureTheory.stdLattice d) hmeas 0).mpr htile_cl.isAddFundamentalDomain
  simpa [MeasureTheory.dual_stdLattice] using hspec

/-- Joint non-vacuity witness (`main.tex:201, 258–267`): in every dimension `d`,
`centeredClosedUnitCube d` ($[-\frac{1}{2}, \frac{1}{2}]^d$) is a convex body, a spectral set, a
translational tile, and a parallelohedron. -/
theorem isConvexBody_isSpectralSet_isTile_centeredClosedUnitCube (d : ℕ) :
    Convex.IsConvexBody (centeredClosedUnitCube d) ∧
      IsSpectralSet (centeredClosedUnitCube d) ∧
      IsTranslationalTile (centeredClosedUnitCube d) ∧
      Convex.IsParallelohedron (centeredClosedUnitCube d) := by
  obtain ⟨hbody, hae⟩ := isConvexBody_and_ae_eq_centeredClosedUnitCube d
  have hmeas : MeasurableSet (centeredClosedUnitCube d) := hbody.isCompact.isClosed.measurableSet
  have hspec : IsSpectralSet (centeredClosedUnitCube d) :=
    (isSpectralSet_centeredCube d).congr_ae hmeas hae
  have htile : IsTranslationalTile (centeredClosedUnitCube d) :=
    (isTranslationalTile_centeredCube d).congr_ae hmeas hae
  exact ⟨hbody, hspec, htile, isParallelohedron_of_isConvexBody_of_isSpectralSet hbody hspec⟩

end HeadlineTheorems

end Papers.arxiv_1904_12262
