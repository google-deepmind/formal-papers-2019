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

public import Papers.arxiv_1904_12262.FacetGeometry

import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Slab-Prism and Subfacet-Wedge Symmetric-Difference Asymptotics

Formalization of Lemmas 5.5 and 5.6 of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for
convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard Lean axioms:
- Symmetric-difference volume asymptotic $m(P_\delta \triangle Q_\delta) / \delta \to 0$ as
  $\delta \to 0^+$ between facet slabs and prisms (`tendsto_volume_symmDiff_slab_prism_div_zero`,
  Figure 5.1).
- Orthogonal infimum distance identities (`infDist_vadd_orthogonal_affineSpan`,
  `mem_affineSpan_add_orthogonal_closedBall_iff_infDist_le`).
- Positive quadratic volume scaling of dihedral subfacet wedges
  (`exists_pos_volumeReal_subfacet_wedge_eq_mul_sq`, `volume_wedge_pos`) and symmetric-difference
  asymptotic $m(P_\delta \triangle Q_\delta) / \delta^2 \to 0$ as $\delta \to 0^+$
  (`tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero`,
  `tendsto_volume_symmDiff_subfacet_wedge_halfspaces_div_sq_zero`).

## Main declarations

- `Papers.arxiv_1904_12262.tendsto_volume_symmDiff_slab_prism_div_zero`
- `Papers.arxiv_1904_12262.infDist_vadd_orthogonal_affineSpan`
- `Papers.arxiv_1904_12262.mem_affineSpan_add_orthogonal_closedBall_iff_infDist_le`
- `Papers.arxiv_1904_12262.exists_pos_volumeReal_subfacet_wedge_eq_mul_sq`
- `Papers.arxiv_1904_12262.volume_wedge_pos`
- `Papers.arxiv_1904_12262.tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero`
- `Papers.arxiv_1904_12262.tendsto_volume_symmDiff_subfacet_wedge_halfspaces_div_sq_zero`

## Source correspondence
Compiled `main.tex` (`arXiv:1904.12262v4`): Section 5.3–5.4 (lines
1821–2018, Lemma 5.5, Figure 5.1, Lemma 5.6).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Slab-prism and subfacet-wedge symmetric-difference asymptotics (Lemmas 5.5 and 5.6) -/

section SlabAndWedgeAsymptotics

/-- For any closed set `K` in a metric space, the intersection of `Metric.thickening (1/(n+1)) K`
over `n : ℕ` equals `K`. -/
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

/-- For any compact convex subset `Ω` of a finite-dimensional real inner product space `W` and any
`ε > 0`, there exist a compact subset `K ⊆ interior Ω` and a bounded open superset `U ⊇ Ω` such
that `volume.real (U \ K) < ε`. -/
private lemma exists_compact_interior_and_open_superset_volumeReal_diff_lt {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {Ω : Set W} (hΩ_conv : Convex ℝ Ω) (hΩ_cpt : IsCompact Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K U : Set W), IsCompact K ∧ K ⊆ interior Ω ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      Ω ⊆ U ∧ volume.real (U \ K) < ε := by
  let Useq : ℕ → Set W := fun n ↦ Metric.thickening (1 / ((n : ℝ) + 1)) Ω
  have hU_open (n : ℕ) : IsOpen (Useq n) := Metric.isOpen_thickening
  have hU_bdd (n : ℕ) : Bornology.IsBounded (Useq n) := hΩ_cpt.isBounded.thickening
  have hU_anti : Antitone Useq := fun m n hmn ↦ Metric.thickening_mono
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) Ω
  have hU_tend : Tendsto (fun n ↦ volume (Useq n)) atTop (𝓝 (volume Ω)) := by
    rw [← iInter_thickening_nat_inv_eq hΩ_cpt.isClosed]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hU_open n).nullMeasurableSet) hU_anti
      ⟨0, (hU_bdd 0).measure_lt_top.ne⟩
  let Fseq : ℕ → Set W := fun n ↦ Metric.thickening (1 / ((n : ℝ) + 1)) (frontier Ω)
  have hF_open (n : ℕ) : IsOpen (Fseq n) := Metric.isOpen_thickening
  have hF_bdd (n : ℕ) : Bornology.IsBounded (Fseq n) :=
    (hΩ_cpt.isBounded.subset (hΩ_cpt.isClosed.frontier_subset)).thickening
  have hF_anti : Antitone Fseq := fun m n hmn ↦ Metric.thickening_mono
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) _
  have hF_zero : volume (frontier Ω) = 0 := hΩ_conv.addHaar_frontier volume
  have hF_tend : Tendsto (fun n ↦ volume (Fseq n)) atTop (𝓝 0) := by
    rw [← hF_zero, ← iInter_thickening_nat_inv_eq isClosed_frontier]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hF_open n).nullMeasurableSet) hF_anti
      ⟨0, (hF_bdd 0).measure_lt_top.ne⟩
  have hU_real : Tendsto (fun n ↦ (volume (Useq n \ Ω)).toReal) atTop (𝓝 0) := by
    have hdiff : ∀ n, volume (Useq n \ Ω) = volume (Useq n) - volume Ω := fun n ↦
      measure_sdiff (Metric.self_subset_thickening (by positivity) Ω)
        hΩ_cpt.isClosed.nullMeasurableSet hΩ_cpt.isBounded.measure_lt_top.ne
    simp_rw [hdiff]
    have hsub : Tendsto (fun n ↦ volume (Useq n) - volume Ω) atTop (𝓝 (volume Ω - volume Ω)) :=
      ENNReal.Tendsto.sub hU_tend tendsto_const_nhds (Or.inr hΩ_cpt.isBounded.measure_lt_top.ne)
    rw [tsub_self] at hsub
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
  have hF_real : Tendsto (fun n ↦ (volume (Fseq n)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF_tend
  have hsum_tend :
      Tendsto (fun n ↦ (volume (Useq n \ Ω)).toReal + (volume (Fseq n)).toReal) atTop (𝓝 0) := by
    simpa using hU_real.add hF_real
  obtain ⟨n, hn⟩ := (hsum_tend.eventually (Iio_mem_nhds hε)).exists
  let K : Set W := Ω \ Fseq n
  have hK_cpt : IsCompact K := hΩ_cpt.diff (hF_open n)
  have hK_sub : K ⊆ interior Ω := by
    intro y ⟨hyΩ, hynF⟩
    have hy_not_fr : y ∉ frontier Ω :=
      fun hfr ↦ hynF (Metric.self_subset_thickening (by positivity) (frontier Ω) hfr)
    by_contra hy_not_int
    refine hy_not_fr ⟨?_, hy_not_int⟩
    rw [hΩ_cpt.isClosed.closure_eq]
    exact hyΩ
  have hdiff_sub : Useq n \ K ⊆ (Useq n \ Ω) ∪ Fseq n := by
    intro y ⟨hyU, hynK⟩
    by_cases hyΩ : y ∈ Ω
    · exact Or.inr (Classical.not_not.mp fun hynF ↦ hynK ⟨hyΩ, hynF⟩)
    · exact Or.inl ⟨hyU, hyΩ⟩
  have hvol_le : volume.real (Useq n \ K) ≤
      (volume (Useq n \ Ω)).toReal + (volume (Fseq n)).toReal := by
    have hfin1 : volume (Useq n \ Ω) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt (hU_bdd n).measure_lt_top).ne
    have hfin2 : volume (Fseq n) ≠ ⊤ := (hF_bdd n).measure_lt_top.ne
    have hfinU : volume ((Useq n \ Ω) ∪ Fseq n) ≠ ⊤ :=
      ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin1, lt_top_iff_ne_top.mpr hfin2⟩)).ne
    calc volume.real (Useq n \ K)
        ≤ ((volume ((Useq n \ Ω) ∪ Fseq n)).toReal) :=
            ENNReal.toReal_mono hfinU (measure_mono hdiff_sub)
      _ ≤ (volume (Useq n \ Ω) + volume (Fseq n)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (measure_union_le _ _)
      _ = (volume (Useq n \ Ω)).toReal + (volume (Fseq n)).toReal :=
            ENNReal.toReal_add hfin1 hfin2
  exact ⟨K, Useq n, hK_cpt, hK_sub, hU_open n, hU_bdd n,
    Metric.self_subset_thickening (by positivity) Ω, hvol_le.trans_lt hn⟩

/-- Symmetric-difference volume asymptotic between the slab section
`P_δ = A ∩ {z | c - δ ≤ ⟪z, ξ⟫ ∧ ⟪z, ξ⟫ ≤ c}` of a polytope `A` at a facet `F` and the prism
`Q_δ = convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F))`: `m(P_δ △ Q_δ) / δ → 0` as `δ → 0⁺`. -/
theorem tendsto_volume_symmDiff_slab_prism_div_zero {d : ℕ}
    {A F : Set (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty) (hF : Convex.IsFacet A F)
    (hξ_norm : ‖ξ‖ = 1) (hξ_mem : ξ ∈ Convex.normalCone A F) (hc : ∀ y ∈ F, ⟪y, ξ⟫ = c) :
    Tendsto (fun δ : ℝ ↦
      volume.real (symmDiff (A ∩ {z | c - δ ≤ ⟪z, ξ⟫ ∧ ⟪z, ξ⟫ ≤ c})
        (convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F)))) / δ) (𝓝[>] 0) (𝓝 0) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀F⟩ := hF.nonempty
  let W : Submodule ℝ Euc := vectorSpan ℝ F
  have hξ_orth : ξ ∈ Wᗮ := Convex.normalCone_subset_orthogonal_vectorSpan A F hξ_mem
  have htop : vectorSpan ℝ A = ⊤ := top_unique <| by
    have h1 : vectorSpan ℝ (interior A) = ⊤ := by
      rw [← direction_affineSpan, isOpen_interior.affineSpan_eq_top hint,
        AffineSubspace.direction_top]
    exact h1.symm ▸ vectorSpan_mono ℝ interior_subset
  have hW_dim : Module.finrank ℝ W + 1 = d := by
    have hf := hF.finrank_vectorSpan
    rwa [htop, finrank_top, finrank_euclideanSpace_fin] at hf
  have hWperp_dim : Module.finrank ℝ Wᗮ = 1 := by
    have horth := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at horth
    omega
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
  let Ψ : W × ℝ ≃ᵐ Euc := measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W) eV
  have hΨ_apply (y : W) (s : ℝ) : Ψ (y, s) = x₀ + (y : Euc) - s • ξ := by
    rw [measurableEquivOrthogonalSplit_apply, heV_coe]
    change x₀ + ((y : Euc) + -(s • ξ)) = x₀ + (y : Euc) - s • ξ
    abel
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_eq_Ψ0 (y : W) : Ψ (y, 0) = ι y := by rw [hΨ_apply, hι_apply, zero_smul, sub_zero]
  have hι_range : Set.range ι = (affineSpan ℝ F : Set Euc) := by
    ext z; simp only [Set.mem_range, hι_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨⟨z - x₀, ?_⟩, add_sub_cancel x₀ z⟩⟩
    · subst hy
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
          (subset_affineSpan ℝ F hx₀F)
    · have hmem : z -ᵥ x₀ ∈ (affineSpan ℝ F).direction :=
        AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ F hx₀F)
      simpa [W, vsub_eq_sub, direction_affineSpan] using hmem
  let Ω : Set W := ι ⁻¹' F
  have hF_poly : Convex.IsPolytope F := hA.of_isFace hF.isFace
  have hΩ_conv : Convex ℝ Ω := hF_poly.convex.affine_preimage ι.toAffineMap
  have hΩ_cpt : IsCompact Ω := (isClosedEmbedding_affineIsometry ι).isCompact_preimage
    hF_poly.isCompact
  have hinner_Ψ (y : W) (s : ℝ) : ⟪Ψ (y, s), ξ⟫ = c - s := by
    have hy0 : ⟪(y : Euc), ξ⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hξ_orth (y : Euc) y.2
    rw [hΨ_apply, inner_sub_left, inner_add_left, hc x₀ hx₀F, hy0, add_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hξ_norm, one_pow, mul_one]
  have hF_char : F = A ∩ {z | ⟪z, ξ⟫ = c} :=
    (facetSupportHalfspace_eq_halfspace hA hint hF hξ_norm hξ_mem hc).2
  have hQ_pre {δ : ℝ} (hδ : 0 < δ) :
      Ψ ⁻¹' convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F)) = Ω ×ˢ Set.Icc 0 δ := by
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
            exact ⟨L (y', s'), ⟨(y', s'), hmem', rfl⟩, by
              rw [hΨ_apply]; dsimp [L]; abel⟩
          · rintro ⟨w, ⟨⟨y', s'⟩, hmem', rfl⟩, rfl⟩
            exact ⟨(y', s'), hmem', by
              rw [hΨ_apply]; dsimp [L]; abel⟩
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
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨K, U, hK_cpt, hK_sub, hU_open, hU_bdd, hΩU, hvol_diff⟩ :=
    exists_compact_interior_and_open_superset_volumeReal_diff_lt hΩ_conv hΩ_cpt hε
  have hK_img_rel : ι '' K ⊆ intrinsicInterior ℝ F := by
    rw [← (preimage_intrinsicInterior_eq_interior ι hι_range).2]
    exact Set.image_mono hK_sub
  obtain ⟨V, hV_open, hKV, hVH_sub⟩ :=
    exists_open_nhds_inter_halfspace_subset_of_isFacet hA hint hF hξ_norm hξ_mem hc
      (hK_cpt.image ι.continuous) hK_img_rel
  obtain ⟨δ₁, hδ₁_pos, hth_sub⟩ :=
    (hK_cpt.image ι.continuous).exists_thickening_subset_open hV_open hKV
  let Ψ_homeo : W × ℝ ≃ₜ Euc :=
    (WithLp.homeomorphProd 2 W ℝ).symm.trans
      (orthogonalSplitEquiv x₀ W (LinearIsometryEquiv.refl ℝ W) eV).toHomeomorph
  have hΨ_coe (p : W × ℝ) : Ψ_homeo p = Ψ p := by
    dsimp only [Ψ, Ψ_homeo]; rw [measurableEquivOrthogonalSplit_def]; rfl
  let C_out : Set Euc := A \ Ψ_homeo '' (U ×ˢ Set.univ)
  have hC_cpt : IsCompact C_out :=
    hA.isCompact.diff (Ψ_homeo.isOpenMap _ (hU_open.prod isOpen_univ))
  have hC_pos : ∀ z ∈ C_out, 0 < c - ⟪z, ξ⟫ := by
    rintro z ⟨hzA, hznU⟩
    have hle : ⟪z, ξ⟫ ≤ c := hc x₀ hx₀F ▸ (hξ_mem hx₀F).2 z hzA
    refine sub_pos.mpr (lt_of_le_of_ne hle fun heq ↦ hznU ?_)
    have hzF : z ∈ F := hF_char.symm ▸ ⟨hzA, heq⟩
    obtain ⟨y, rfl⟩ : ∃ y : W, ι y = z := by
      rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ F hzF
    exact ⟨(y, 0), ⟨hΩU hzF, trivial⟩, by rw [hΨ_coe, hι_eq_Ψ0 y]⟩
  obtain ⟨δ₂, hδ₂_pos, hC_sep⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ z ∈ C_out, δ₂ < c - ⟪z, ξ⟫ := by
    by_cases hCne : C_out.Nonempty
    · obtain ⟨z₀, hz₀C, hz₀min⟩ := hC_cpt.exists_isMinOn hCne
        (by fun_prop : Continuous fun z : Euc ↦ c - ⟪z, ξ⟫).continuousOn
      exact ⟨(c - ⟪z₀, ξ⟫) / 2, half_pos (hC_pos z₀ hz₀C),
        fun z hz ↦ (half_lt_self (hC_pos z₀ hz₀C)).trans_le (hz₀min hz)⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ (hCne ⟨z, hz⟩).elim⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  change 0 < δ at hδ_pos
  have hδ_lt : δ < min δ₁ δ₂ := by
    simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_dist
  have hδ₁ : δ < δ₁ := hδ_lt.trans_le (min_le_left _ _)
  have hδ₂ : δ < δ₂ := hδ_lt.trans_le (min_le_right _ _)
  let Pδ : Set Euc := A ∩ {z | c - δ ≤ ⟪z, ξ⟫ ∧ ⟪z, ξ⟫ ≤ c}
  let Qδ : Set Euc := convexHull ℝ (F ∪ ((-δ • ξ) +ᵥ F))
  have hK_in_P : K ×ˢ Set.Icc 0 δ ⊆ Ψ ⁻¹' Pδ := by
    rintro ⟨y, s⟩ ⟨hyK, hs0, hsδ⟩
    have hdist : dist (Ψ (y, s)) (ι y) < δ₁ := by
      rw [hΨ_apply, hι_apply, dist_eq_norm, show x₀ + ↑y - s • ξ - (x₀ + ↑y) = -(s • ξ) by abel,
        norm_neg, norm_smul, hξ_norm, mul_one, Real.norm_of_nonneg hs0]
      exact hsδ.trans_lt hδ₁
    have hmemV : Ψ (y, s) ∈ V :=
      hth_sub (Metric.mem_thickening_iff.mpr ⟨ι y, ⟨y, hyK, rfl⟩, hdist⟩)
    have hmemH : ⟪Ψ (y, s), ξ⟫ ≤ c := by rw [hinner_Ψ]; linarith
    refine ⟨hVH_sub ⟨hmemV, hmemH⟩, ?_⟩
    rw [Set.mem_ofPred_eq, hinner_Ψ]
    exact ⟨by linarith, by linarith⟩
  have hP_in_U : Ψ ⁻¹' Pδ ⊆ U ×ˢ Set.Icc 0 δ := by
    rintro ⟨y, s⟩ ⟨hzA, hcs, hsc⟩
    rw [hinner_Ψ] at hcs hsc
    refine ⟨?_, by linarith, by linarith⟩
    by_contra hynU
    have hzC : Ψ (y, s) ∈ C_out := ⟨hzA, fun ⟨⟨y', s'⟩, ⟨hy'U, _⟩, heq⟩ ↦ by
      rw [hΨ_coe] at heq
      exact hynU ((Prod.mk.inj (Ψ.injective heq)).1 ▸ hy'U)⟩
    have hgt := hC_sep (Ψ (y, s)) hzC
    rw [hinner_Ψ] at hgt
    linarith
  have hsymm_sub : Ψ ⁻¹' symmDiff Pδ Qδ ⊆ (U \ K) ×ˢ Set.Icc 0 δ := by
    intro p hp
    rw [Set.preimage_symmDiff, hQ_pre hδ_pos] at hp
    rcases hp with ⟨hpP, hpnQ⟩ | ⟨hpQ, hpnP⟩
    · obtain ⟨hyU, hsI⟩ := hP_in_U hpP
      exact ⟨⟨hyU, fun hyK ↦ hpnQ ⟨interior_subset (hK_sub hyK), hsI⟩⟩, hsI⟩
    · exact ⟨⟨hΩU hpQ.1, fun hyK ↦ hpnP (hK_in_P ⟨hyK, hpQ.2⟩)⟩, hpQ.2⟩
  have hvol_eq : volume (symmDiff Pδ Qδ) = (volume.prod volume) (Ψ ⁻¹' symmDiff Pδ Qδ) :=
    (hΨ_mp.measure_preimage_emb Ψ.measurableEmbedding _).symm
  have hprod_vol : (volume.prod volume) ((U \ K) ×ˢ Set.Icc (0 : ℝ) δ) =
      volume (U \ K) * ENNReal.ofReal δ := by
    rw [Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hUK_fin : volume (U \ K) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt hU_bdd.measure_lt_top).ne
  have hprod_fin : volume (U \ K) * ENNReal.ofReal δ ≠ ⊤ :=
    ENNReal.mul_ne_top hUK_fin ENNReal.ofReal_ne_top
  have hreal_le : volume.real (symmDiff Pδ Qδ) / δ ≤ volume.real (U \ K) := by
    have hle_enn : volume (symmDiff Pδ Qδ) ≤ volume (U \ K) * ENNReal.ofReal δ :=
      hvol_eq.trans_le ((measure_mono hsymm_sub).trans_eq hprod_vol)
    have hle_real : volume.real (symmDiff Pδ Qδ) ≤ volume.real (U \ K) * δ := by
      calc volume.real (symmDiff Pδ Qδ)
          ≤ (volume (U \ K) * ENNReal.ofReal δ).toReal := ENNReal.toReal_mono hprod_fin hle_enn
        _ = volume.real (U \ K) * δ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le, Measure.real_def]
    exact (div_le_iff₀ hδ_pos).mpr hle_real
  have hnonneg : 0 ≤ volume.real (symmDiff Pδ Qδ) / δ := div_nonneg measureReal_nonneg hδ_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hreal_le.trans_lt hvol_diff

/-- Under an orthogonal decomposition `x₀ + y + w` (`y ∈ vectorSpan ℝ G`, `w ∈ (vectorSpan ℝ G)ᗮ`)
at `x₀ ∈ G`, the infimum distance to `affineSpan ℝ G` equals `‖w‖`. -/
theorem infDist_vadd_orthogonal_affineSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : Set E} {x₀ : E} (hx₀ : x₀ ∈ G) (y : vectorSpan ℝ G)
    (w : (vectorSpan ℝ G)ᗮ) :
    Metric.infDist (x₀ + ((y : E) + (w : E))) (affineSpan ℝ G : Set E) = ‖w‖ := by
  have hx₀y_aff : x₀ + (y : E) ∈ affineSpan ℝ G := by
    simpa [vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
        (subset_affineSpan ℝ G hx₀)
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem hx₀y_aff).trans_eq ?_
    rw [dist_eq_norm, show x₀ + (↑y + ↑w) - (x₀ + ↑y) = (w : E) by abel]
    rfl
  · refine (Metric.le_infDist ⟨x₀, subset_affineSpan ℝ G hx₀⟩).mpr fun p hp ↦ ?_
    have hp_dir : p - (x₀ + (y : E)) ∈ vectorSpan ℝ G := by
      have hmem := AffineSubspace.vsub_mem_direction hp hx₀y_aff
      simpa [vsub_eq_sub, direction_affineSpan] using hmem
    have horth : ⟪(w : E), (x₀ + (y : E)) - p⟫ = 0 := by
      have hneg : (x₀ + (y : E)) - p = -(p - (x₀ + (y : E))) := by abel
      rw [hneg, inner_neg_right, real_inner_comm, w.2 _ hp_dir, neg_zero]
    have hsq : ‖(w : E)‖ ^ 2 ≤ dist (x₀ + ((y : E) + (w : E))) p ^ 2 := by
      rw [dist_eq_norm, show x₀ + (↑y + ↑w) - p = ↑w + (x₀ + ↑y - p) by abel,
        norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖x₀ + (y : E) - p‖]
    rw [sq, sq] at hsq
    exact nonneg_le_nonneg_of_sq_le_sq dist_nonneg hsq

/-- A point `z` has `Metric.infDist z (affineSpan ℝ G) ≤ δ` (for `0 ≤ δ`) if and only if
`z ∈ (affineSpan ℝ G : Set E) + (((vectorSpan ℝ G)ᗮ : Set E) ∩ Metric.closedBall 0 δ)`. -/
theorem mem_affineSpan_add_orthogonal_closedBall_iff_infDist_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (hGne : G.Nonempty) {δ : ℝ} (_hδ : 0 ≤ δ) (z : E) :
    z ∈ (affineSpan ℝ G : Set E) + (((vectorSpan ℝ G)ᗮ : Set E) ∩ Metric.closedBall 0 δ) ↔
      Metric.infDist z (affineSpan ℝ G : Set E) ≤ δ := by
  obtain ⟨x₀, hx₀⟩ := hGne
  let W : Submodule ℝ E := vectorSpan ℝ G
  let y : W := W.orthogonalProjectionOnto (z - x₀)
  let w : Wᗮ := Wᗮ.orthogonalProjectionOnto (z - x₀)
  have hz_eq : z = x₀ + ((y : E) + (w : E)) := by
    have hsplit := W.starProjection_add_starProjection_orthogonal (z - x₀)
    change (y : E) + (w : E) = z - x₀ at hsplit
    rw [hsplit]; abel
  rw [hz_eq, infDist_vadd_orthogonal_affineSpan hx₀ y w]
  constructor
  · rintro ⟨p, hp, q, ⟨hq_orth, hq_ball⟩, hpq⟩
    have hx₀y : x₀ + (y : E) ∈ affineSpan ℝ G := by
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
          (subset_affineSpan ℝ G hx₀)
    have hp_dir : p - (x₀ + (y : E)) ∈ W := by
      have hmem := AffineSubspace.vsub_mem_direction hp hx₀y
      simpa [W, vsub_eq_sub, direction_affineSpan] using hmem
    have hdiff_eq : (w : E) - q = p - (x₀ + (y : E)) := by
      calc (w : E) - q = (x₀ + ((y : E) + (w : E))) - (p + q) + (p - (x₀ + (y : E))) := by abel
        _ = p - (x₀ + (y : E)) := by rw [← hpq, sub_self, zero_add]
    have hzero : (w : E) - q ∈ W ⊓ Wᗮ := ⟨hdiff_eq ▸ hp_dir, Wᗮ.sub_mem w.2 hq_orth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hzero
    change ‖(w : E)‖ ≤ δ
    rw [hzero]
    simpa [Metric.mem_closedBall, dist_zero_right] using hq_ball
  · intro hw_le
    refine ⟨x₀ + (y : E), ?_, (w : E), ⟨w.2, ?_⟩, add_assoc x₀ (y : E) (w : E)⟩
    · simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
          (subset_affineSpan ℝ G hx₀)
    · simpa [Metric.mem_closedBall, dist_zero_right] using hw_le

/-- Positive quadratic volume scaling of the dihedral subfacet wedge
`Q_δ = (G + (((vectorSpan ℝ G)ᗮ : Set _) ∩ Metric.closedBall 0 δ)) ∩ H₁⁻ ∩ H₂⁻` at a subfacet `G`
of a polytope `A` with nonempty interior: there exists a constant `C > 0` such that
`volume.real (Q_δ δ) = C * δ ^ 2` (and hence `0 < volume (Q_δ δ) < ⊤`) for every `δ > 0`. -/
theorem exists_pos_volumeReal_subfacet_wedge_eq_mul_sq {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex.IsPolytope A)
    (hint : (interior A).Nonempty) (hG : Convex.IsSubfacet A G)
    (_hF₁ : Convex.IsFacet A F₁) (_hF₂ : Convex.IsFacet A F₂) (hG_eq : G = F₁ ∩ F₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
      volume.real ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩
        facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂) = C * δ ^ 2 ∧
      0 < volume ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩
        facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂) ∧
      volume ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
          Metric.closedBall 0 δ)) ∩
        facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂) < ⊤ := by
  let Euc := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀G⟩ := hG.nonempty
  let W : Submodule ℝ Euc := vectorSpan ℝ G
  have hWperp_dim : Module.finrank ℝ Wᗮ = 2 := hG.finrank_orthogonal_vectorSpan hint
  let Ψ : W × Wᗮ ≃ᵐ Euc :=
    measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_apply (y : W) (w : Wᗮ) : Ψ (y, w) = x₀ + ((y : Euc) + (w : Euc)) :=
    measurableEquivOrthogonalSplit_apply x₀ W _ _ (y, w)
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_range : Set.range ι = (affineSpan ℝ G : Set Euc) := by
    ext z; simp only [Set.mem_range, hι_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨⟨z - x₀, ?_⟩, add_sub_cancel x₀ z⟩⟩
    · subst hy
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
          (subset_affineSpan ℝ G hx₀G)
    · have hmem : z -ᵥ x₀ ∈ (affineSpan ℝ G).direction :=
        AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ G hx₀G)
      simpa [W, vsub_eq_sub, direction_affineSpan] using hmem
  let ΩG : Set W := ι ⁻¹' G
  have hG_poly : Convex.IsPolytope G := hG.isPolytope hA
  have hΩG_cpt : IsCompact ΩG :=
    (isClosedEmbedding_affineIsometry ι).isCompact_preimage hG_poly.isCompact
  have hΩG_int : (interior ΩG).Nonempty := by
    rw [← (preimage_intrinsicInterior_eq_interior ι hι_range).1]
    obtain ⟨p, hp⟩ := (intrinsicInterior_nonempty hG_poly.convex).mpr hG.nonempty
    obtain ⟨y, rfl⟩ : ∃ y : W, ι y = p := by
      rw [← Set.mem_range, hι_range]; exact subset_affineSpan ℝ G (intrinsicInterior_subset hp)
    exact ⟨y, hp⟩
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hGF₂ : G ⊆ F₂ := hG_eq ▸ Set.inter_subset_right
  have horth_nc {F : Set Euc} (hGF : G ⊆ F) {u : Euc} (hu : u ∈ Convex.normalCone A F) (y : W) :
      ⟪(y : Euc), u⟫ = 0 :=
    (Submodule.orthogonal_le (vectorSpan_mono ℝ hGF)
      (Convex.normalCone_subset_orthogonal_vectorSpan A F hu)) y y.2
  let C_cone : Set Wᗮ :=
    {w : Wᗮ | x₀ + (w : Euc) ∈ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂}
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
  have hC_smul {δ : ℝ} (hδ : 0 < δ) :
      C_cone ∩ Metric.closedBall (0 : Wᗮ) δ = δ • (C_cone ∩ Metric.closedBall (0 : Wᗮ) 1) := by
    have hcone : ∀ {r : ℝ}, 0 ≤ r → ∀ w ∈ C_cone, r • w ∈ C_cone := by
      intro r hr w ⟨hw₁, hw₂⟩
      have hstep {F : Set Euc} (hx₀F : x₀ ∈ F) (hwF : x₀ + (w : Euc) ∈ facetSupportHalfspace A F) :
          x₀ + ((r • w : Wᗮ) : Euc) ∈ facetSupportHalfspace A F := by
        rw [mem_facetSupportHalfspace_iff]
        intro u hu p hp
        have hle0 : ⟪(w : Euc), u⟫ ≤ 0 := by
          have hw_le := (mem_facetSupportHalfspace_iff.mp hwF) u hu x₀ hx₀F
          rw [inner_add_left] at hw_le
          linarith
        change ⟪x₀ + r • (w : Euc), u⟫ ≤ ⟪p, u⟫
        rw [inner_add_left, real_inner_smul_left]
        have hx₀_le : ⟪x₀, u⟫ ≤ ⟪p, u⟫ := (hu hp).2 x₀ (hG.isFace.subset hx₀G)
        nlinarith
      exact ⟨hstep (hGF₁ hx₀G) hw₁, hstep (hGF₂ hx₀G) hw₂⟩
    ext w
    constructor
    · rintro ⟨hwC, hwB⟩
      refine ⟨δ⁻¹ • w, ⟨hcone (inv_nonneg.mpr hδ.le) w hwC, ?_⟩, smul_inv_smul₀ hδ.ne' w⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hwn : ‖w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hwB
      exact (inv_mul_le_iff₀ hδ).mpr (by linarith)
    · rintro ⟨w', ⟨hw'C, hw'B⟩, rfl⟩
      refine ⟨hcone hδ.le w' hw'C, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ.le]
      have hw'n : ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'B
      nlinarith
  let K₁ : Set Wᗮ := C_cone ∩ Metric.closedBall (0 : Wᗮ) 1
  have hK₁_int : (interior K₁).Nonempty := by
    obtain ⟨a, ha_int⟩ := hint
    obtain ⟨r, hr_pos, hballA⟩ := Metric.isOpen_iff.mp isOpen_interior a ha_int
    let y_a : W := W.orthogonalProjectionOnto (a - x₀)
    let w_a : Wᗮ := Wᗮ.orthogonalProjectionOnto (a - x₀)
    have ha_eq : a = Ψ (y_a, w_a) := by
      rw [hΨ_apply]
      have hsp := W.starProjection_add_starProjection_orthogonal (a - x₀)
      change (y_a : Euc) + (w_a : Euc) = a - x₀ at hsp
      rw [hsp]; abel
    have hball_C : Metric.ball w_a r ⊆ C_cone := by
      intro w hw
      have hdist : dist (Ψ (y_a, w)) a < r := by
        rw [ha_eq, hΨ_apply, hΨ_apply, dist_eq_norm,
          show x₀ + (↑y_a + ↑w) - (x₀ + (↑y_a + ↑w_a)) = (w : Euc) - (w_a : Euc) by abel]
        simpa [dist_eq_norm] using hw
      have hmemA : Ψ (y_a, w) ∈ A := interior_subset (hballA hdist)
      exact (hhalf_iff y_a w).mp ⟨subset_facetSupportHalfspace A F₁ hmemA,
        subset_facetSupportHalfspace A F₂ hmemA⟩
    let t : ℝ := (2 * (‖w_a‖ + r + 1))⁻¹
    have ht_pos : 0 < t := by positivity
    have hsub_int : Metric.ball (t • w_a) (t * r) ⊆ K₁ := by
      intro w hw
      have hinv : t⁻¹ • w ∈ Metric.ball w_a r := by
        rw [Metric.mem_ball, dist_eq_norm, show t⁻¹ • w - w_a = t⁻¹ • (w - t • w_a) by
          rw [smul_sub, inv_smul_smul₀ ht_pos.ne'], norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
        have hw' : ‖w - t • w_a‖ < t * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        exact (inv_mul_lt_iff₀ ht_pos).mpr hw'
      have hwC : w ∈ C_cone := by
        have hcone_t : ∀ w' ∈ C_cone, t • w' ∈ C_cone := by
          intro w' ⟨hw'₁, hw'₂⟩
          have hstep {F : Set Euc} (hx₀F : x₀ ∈ F)
              (hw'F : x₀ + (w' : Euc) ∈ facetSupportHalfspace A F) :
              x₀ + ((t • w' : Wᗮ) : Euc) ∈ facetSupportHalfspace A F := by
            rw [mem_facetSupportHalfspace_iff]
            intro u hu p hp
            have hle0 : ⟪(w' : Euc), u⟫ ≤ 0 := by
              have h := (mem_facetSupportHalfspace_iff.mp hw'F) u hu x₀ hx₀F
              rw [inner_add_left] at h; linarith
            change ⟪x₀ + t • (w' : Euc), u⟫ ≤ ⟪p, u⟫
            rw [inner_add_left, real_inner_smul_left]
            have hx₀_le : ⟪x₀, u⟫ ≤ ⟪p, u⟫ := (hu hp).2 x₀ (hG.isFace.subset hx₀G)
            nlinarith
          exact ⟨hstep (hGF₁ hx₀G) hw'₁, hstep (hGF₂ hx₀G) hw'₂⟩
        simpa [smul_inv_smul₀ ht_pos.ne'] using hcone_t (t⁻¹ • w) (hball_C hinv)
      have hwB : w ∈ Metric.closedBall (0 : Wᗮ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hw' : ‖w - t • w_a‖ < t * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hnorm : ‖w‖ ≤ ‖w - t • w_a‖ + ‖t • w_a‖ := by
          simpa using norm_add_le (w - t • w_a) (t • w_a)
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hnorm
        have hlt : t * (‖w_a‖ + r) < 1 := by
          dsimp [t]
          rw [inv_mul_lt_iff₀ (by positivity)]
          have hwa_nn : 0 ≤ ‖w_a‖ := norm_nonneg w_a
          change ‖w_a‖ + r < 2 * (‖w_a‖ + r + 1) * 1
          linarith
        linarith
      exact ⟨hwC, hwB⟩
    exact ⟨t • w_a, interior_maximal hsub_int Metric.isOpen_ball
      (Metric.mem_ball_self (mul_pos ht_pos hr_pos))⟩
  have hΩG_pos : 0 < volume.real ΩG := ENNReal.toReal_pos
    (isOpen_interior.measure_pos volume hΩG_int |> fun hp ↦
      (hp.trans_le (measure_mono interior_subset)).ne')
    hΩG_cpt.isBounded.measure_lt_top.ne
  have hK₁_bdd : Bornology.IsBounded K₁ :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hK₁_pos : 0 < volume.real K₁ := ENNReal.toReal_pos
    (isOpen_interior.measure_pos volume hK₁_int |> fun hp ↦
      (hp.trans_le (measure_mono interior_subset)).ne')
    hK₁_bdd.measure_lt_top.ne
  refine ⟨volume.real ΩG * volume.real K₁, mul_pos hΩG_pos hK₁_pos, fun δ hδ ↦ ?_⟩
  let Qδ := (G + (((Wᗮ : Set Euc)) ∩ Metric.closedBall 0 δ)) ∩
    facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂
  have hvol_eq : volume Qδ = volume ΩG * volume (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ) := by
    rw [← hΨ_mp.measure_preimage_emb Ψ.measurableEmbedding Qδ, hQ_pre δ, Measure.prod_prod]
  have hCδ_fin : volume (C_cone ∩ Metric.closedBall (0 : Wᗮ) δ) < ⊤ :=
    (Metric.isBounded_closedBall.subset Set.inter_subset_right).measure_lt_top
  have hQδ_fin : volume Qδ < ⊤ := by
    rw [hvol_eq]
    exact ENNReal.mul_lt_top hΩG_cpt.isBounded.measure_lt_top hCδ_fin
  have hreal_eq : volume.real Qδ = (volume.real ΩG * volume.real K₁) * δ ^ 2 := by
    rw [Measure.real_def, hvol_eq, ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
      hC_smul hδ, Convex.volumeReal_smul_nonneg hδ.le, hWperp_dim]
    ring
  have hQδ_pos : 0 < volume Qδ := by
    by_contra h0
    have hvr0 : volume.real Qδ = 0 := by
      rw [Measure.real_def, nonpos_iff_eq_zero.mp (not_lt.mp h0), ENNReal.toReal_zero]
    rw [hreal_eq] at hvr0
    have : 0 < (volume.real ΩG * volume.real K₁) * δ ^ 2 := by positivity
    linarith
  exact ⟨hreal_eq, hQδ_pos, hQδ_fin⟩

/-- For every `δ > 0`, the subfacet dihedral wedge `Q_δ` has strictly positive finite Lebesgue
volume (`0 < volume.real (Q_δ δ)`). -/
theorem volume_wedge_pos {d : ℕ} {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty) (hG : Convex.IsSubfacet A G)
    (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂) (hG_eq : G = F₁ ∩ F₂)
    {δ : ℝ} (hδ : 0 < δ) :
    0 < volume.real ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩
        Metric.closedBall 0 δ)) ∩
      facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂) := by
  obtain ⟨C, hC_pos, hspec⟩ :=
    exists_pos_volumeReal_subfacet_wedge_eq_mul_sq hA hint hG hF₁ hF₂ hG_eq
  rw [(hspec δ hδ).1]
  positivity

/-- Symmetric-difference volume asymptotic between the subfacet tubular section
`P_δ = {z ∈ A | Metric.infDist z (affineSpan ℝ G) ≤ δ}` and the dihedral wedge
`Q_δ = (G + S_δ) ∩ facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂`:
`m(P_δ △ Q_δ) / δ ^ 2 → 0` as `δ → 0⁺`. -/
theorem tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} (hA : Convex.IsPolytope A)
    (hint : (interior A).Nonempty) (hG : Convex.IsSubfacet A G)
    (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂) (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂) :
    Tendsto (fun δ : ℝ ↦
      volume.real (symmDiff
        {z ∈ A | Metric.infDist z (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin d))) ≤ δ}
        ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 δ)) ∩
          facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂)) / δ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  obtain ⟨x₀, hx₀G⟩ := hG.nonempty
  let W : Submodule ℝ Euc := vectorSpan ℝ G
  have hWperp_dim : Module.finrank ℝ Wᗮ = 2 := hG.finrank_orthogonal_vectorSpan hint
  let Ψ : W × Wᗮ ≃ᵐ Euc :=
    measurableEquivOrthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume :=
    measurePreserving_orthogonalSplit x₀ W (LinearIsometryEquiv.refl ℝ W)
      (LinearIsometryEquiv.refl ℝ Wᗮ)
  have hΨ_apply (y : W) (w : Wᗮ) : Ψ (y, w) = x₀ + ((y : Euc) + (w : Euc)) :=
    measurableEquivOrthogonalSplit_apply x₀ W _ _ (y, w)
  let ι : W →ᵃⁱ[ℝ] Euc :=
    (AffineIsometryEquiv.vaddConst ℝ x₀).toAffineIsometry.comp W.subtypeₗᵢ.toAffineIsometry
  have hι_apply (y : W) : ι y = x₀ + (y : Euc) := by
    change (y : Euc) + x₀ = x₀ + (y : Euc); abel
  have hι_eq_Ψ0 (y : W) : Ψ (y, 0) = ι y := by rw [hΨ_apply, hι_apply]; simp
  have hι_range : Set.range ι = (affineSpan ℝ G : Set Euc) := by
    ext z; simp only [Set.mem_range, hι_apply]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hz ↦ ⟨⟨z - x₀, ?_⟩, add_sub_cancel x₀ z⟩⟩
    · subst hy
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (by simp [direction_affineSpan])
          (subset_affineSpan ℝ G hx₀G)
    · have hmem : z -ᵥ x₀ ∈ (affineSpan ℝ G).direction :=
        AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ G hx₀G)
      simpa [W, vsub_eq_sub, direction_affineSpan] using hmem
  let ΩG : Set W := ι ⁻¹' G
  have hG_poly : Convex.IsPolytope G := hG.isPolytope hA
  have hΩG_conv : Convex ℝ ΩG := hG_poly.convex.affine_preimage ι.toAffineMap
  have hΩG_cpt : IsCompact ΩG :=
    (isClosedEmbedding_affineIsometry ι).isCompact_preimage hG_poly.isCompact
  have hG_char : A ∩ (affineSpan ℝ G : Set Euc) = G :=
    inter_affineSpan_eq_of_isFace hA hG.isFace hG.nonempty
  let C_ball : ℝ := volume.real (Metric.closedBall (0 : Wᗮ) 1)
  have hCball_nonneg : 0 ≤ C_ball := measureReal_nonneg
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε / (C_ball + 1) := div_pos hε (by linarith)
  obtain ⟨K, U, hK_cpt, hK_sub, hU_open, hU_bdd, hΩU, hvol_diff⟩ :=
    exists_compact_interior_and_open_superset_volumeReal_diff_lt hΩG_conv hΩG_cpt hε'
  have hK_img_rel : ι '' K ⊆ intrinsicInterior ℝ G := by
    rw [← (preimage_intrinsicInterior_eq_interior ι hι_range).2]
    exact Set.image_mono hK_sub
  obtain ⟨V, hV_open, hKV, hVH_sub⟩ :=
    exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet hA hint hG hF₁ hF₂ hne
      hG_eq (hK_cpt.image ι.continuous) hK_img_rel
  obtain ⟨δ₁, hδ₁_pos, hth_sub⟩ :=
    (hK_cpt.image ι.continuous).exists_thickening_subset_open hV_open hKV
  let Ψ_homeo : W × Wᗮ ≃ₜ Euc :=
    (WithLp.homeomorphProd 2 W Wᗮ).symm.trans
      (orthogonalSplitEquiv x₀ W (LinearIsometryEquiv.refl ℝ W)
        (LinearIsometryEquiv.refl ℝ Wᗮ)).toHomeomorph
  have hΨ_coe (p : W × Wᗮ) : Ψ_homeo p = Ψ p := by
    dsimp only [Ψ, Ψ_homeo]; rw [measurableEquivOrthogonalSplit_def]; rfl
  let C_out : Set Euc := A \ Ψ_homeo '' (U ×ˢ Set.univ)
  have hC_cpt : IsCompact C_out :=
    hA.isCompact.diff (Ψ_homeo.isOpenMap _ (hU_open.prod isOpen_univ))
  have hC_pos : ∀ z ∈ C_out, 0 < Metric.infDist z (affineSpan ℝ G : Set Euc) := by
    rintro z ⟨hzA, hznU⟩
    rw [← (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ G)).notMem_iff_infDist_pos
      ⟨x₀, subset_affineSpan ℝ G hx₀G⟩]
    intro hzAff
    have hzG : z ∈ G := hG_char ▸ ⟨hzA, hzAff⟩
    obtain ⟨y, rfl⟩ : ∃ y : W, ι y = z := by rw [← Set.mem_range, hι_range]; exact hzAff
    exact hznU ⟨(y, 0), ⟨hΩU hzG, trivial⟩, by rw [hΨ_coe, hι_eq_Ψ0 y]⟩
  obtain ⟨δ₂, hδ₂_pos, hC_sep⟩ :
      ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ z ∈ C_out, δ₂ < Metric.infDist z (affineSpan ℝ G : Set Euc) := by
    by_cases hCne : C_out.Nonempty
    · obtain ⟨z₀, hz₀C, hz₀min⟩ := hC_cpt.exists_isMinOn hCne
        (Metric.continuous_infDist_pt (affineSpan ℝ G : Set Euc)).continuousOn
      exact ⟨Metric.infDist z₀ (affineSpan ℝ G : Set Euc) / 2, half_pos (hC_pos z₀ hz₀C),
        fun z hz ↦ (half_lt_self (hC_pos z₀ hz₀C)).trans_le (hz₀min hz)⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ (hCne ⟨z, hz⟩).elim⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun δ hδ_pos hδ_dist ↦ ?_⟩
  change 0 < δ at hδ_pos
  have hδ_lt : δ < min δ₁ δ₂ := by
    simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_dist
  have hδ₁ : δ < δ₁ := hδ_lt.trans_le (min_le_left _ _)
  have hδ₂ : δ < δ₂ := hδ_lt.trans_le (min_le_right _ _)
  let Pδ : Set Euc := {z ∈ A | Metric.infDist z (affineSpan ℝ G : Set Euc) ≤ δ}
  let Qδ : Set Euc := (G + (((Wᗮ : Set Euc)) ∩ Metric.closedBall 0 δ)) ∩
    facetSupportHalfspace A F₁ ∩ facetSupportHalfspace A F₂
  have hsymm_sub : Ψ ⁻¹' symmDiff Pδ Qδ ⊆ (U \ K) ×ˢ Metric.closedBall (0 : Wᗮ) δ := by
    rintro ⟨y, w⟩ hp
    rw [Set.preimage_symmDiff] at hp
    have hinf : Metric.infDist (Ψ (y, w)) (affineSpan ℝ G : Set Euc) = ‖w‖ := by
      rw [hΨ_apply]; exact infDist_vadd_orthogonal_affineSpan hx₀G y w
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
    rcases hp with ⟨⟨hzA, hz_inf⟩, hpnQ⟩ | ⟨⟨⟨hzGS, hzH₁⟩, hzH₂⟩, hpnP⟩
    · have hw_ball : w ∈ Metric.closedBall (0 : Wᗮ) δ := by
        rw [Metric.mem_closedBall, dist_zero_right, ← hinf]; exact hz_inf
      have hyU : y ∈ U := by
        by_contra hynU
        have hzC : Ψ (y, w) ∈ C_out := ⟨hzA, fun ⟨⟨y', w'⟩, ⟨hy'U, _⟩, heq⟩ ↦ by
          rw [hΨ_coe] at heq
          exact hynU ((Prod.mk.inj (Ψ.injective heq)).1 ▸ hy'U)⟩
        exact (hz_inf.trans_lt (hδ₂.trans (hC_sep (Ψ (y, w)) hzC))).false
      refine ⟨⟨hyU, fun hyK ↦ hpnQ ⟨⟨hgs.mpr ⟨interior_subset (hK_sub hyK), hw_ball⟩,
        subset_facetSupportHalfspace A F₁ hzA⟩, subset_facetSupportHalfspace A F₂ hzA⟩⟩, hw_ball⟩
    · obtain ⟨hyΩ, hw_ball⟩ := hgs.mp hzGS
      refine ⟨⟨hΩU hyΩ, fun hyK ↦ hpnP ?_⟩, hw_ball⟩
      have hdist : dist (Ψ (y, w)) (ι y) < δ₁ := by
        rw [hΨ_apply, hι_apply, dist_eq_norm,
          show x₀ + (↑y + ↑w) - (x₀ + ↑y) = (w : Euc) by abel]
        have hwn : ‖w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball
        exact hwn.trans_lt hδ₁
      have hmemV : Ψ (y, w) ∈ V :=
        hth_sub (Metric.mem_thickening_iff.mpr ⟨ι y, ⟨y, hyK, rfl⟩, hdist⟩)
      exact ⟨hVH_sub ⟨⟨hmemV, hzH₁⟩, hzH₂⟩,
        hinf.le.trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_ball)⟩
  have hvol_eq : volume (symmDiff Pδ Qδ) = (volume.prod volume) (Ψ ⁻¹' symmDiff Pδ Qδ) :=
    (hΨ_mp.measure_preimage_emb Ψ.measurableEmbedding _).symm
  have hball_smul : Metric.closedBall (0 : Wᗮ) δ = δ • Metric.closedBall (0 : Wᗮ) 1 := by
    ext w
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    refine ⟨fun hw ↦ ⟨δ⁻¹ • w, ?_, smul_inv_smul₀ hδ_pos.ne' w⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
      exact (inv_mul_le_iff₀ hδ_pos).mpr (by linarith)
    · rintro ⟨w', hw', rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      nlinarith
  have hUK_fin : volume (U \ K) ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt hU_bdd.measure_lt_top).ne
  have hball_fin : volume (Metric.closedBall (0 : Wᗮ) δ) ≠ ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top.ne
  have hreal_le : volume.real (symmDiff Pδ Qδ) / δ ^ 2 ≤ volume.real (U \ K) * C_ball := by
    have hle_enn : volume (symmDiff Pδ Qδ) ≤
        volume (U \ K) * volume (Metric.closedBall (0 : Wᗮ) δ) :=
      hvol_eq.trans_le ((measure_mono hsymm_sub).trans_eq (Measure.prod_prod _ _))
    have hle_real : volume.real (symmDiff Pδ Qδ) ≤ volume.real (U \ K) * (δ ^ 2 * C_ball) := by
      calc volume.real (symmDiff Pδ Qδ)
          ≤ (volume (U \ K) * volume (Metric.closedBall (0 : Wᗮ) δ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hUK_fin hball_fin) hle_enn
        _ = volume.real (U \ K) * volume.real (Metric.closedBall (0 : Wᗮ) δ) := by
            rw [ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def]
        _ = volume.real (U \ K) * (δ ^ 2 * C_ball) := by
            rw [hball_smul, Convex.volumeReal_smul_nonneg hδ_pos.le, hWperp_dim]
    exact (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mpr (by linarith)
  have hnonneg : 0 ≤ volume.real (symmDiff Pδ Qδ) / δ ^ 2 :=
    div_nonneg measureReal_nonneg (sq_nonneg δ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  calc volume.real (symmDiff Pδ Qδ) / δ ^ 2
      ≤ volume.real (U \ K) * C_ball := hreal_le
    _ ≤ volume.real (U \ K) * (C_ball + 1) := by
        nlinarith [measureReal_nonneg (μ := volume) (s := U \ K)]
    _ < (ε / (C_ball + 1)) * (C_ball + 1) :=
        mul_lt_mul_of_pos_right hvol_diff (by linarith)
    _ = ε := div_mul_cancel₀ ε (by linarith)

/-- Explicit outward-normal halfspace form of
`tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero`. -/
theorem tendsto_volume_symmDiff_subfacet_wedge_halfspaces_div_sq_zero {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : ℝ} (hA : Convex.IsPolytope A) (hint : (interior A).Nonempty)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hne : F₁ ≠ F₂) (hG_eq : G = F₁ ∩ F₂)
    (hξ₁_norm : ‖ξ₁‖ = 1) (hξ₁_mem : ξ₁ ∈ Convex.normalCone A F₁) (hc₁ : ∀ y ∈ F₁, ⟪y, ξ₁⟫ = c₁)
    (hξ₂_norm : ‖ξ₂‖ = 1) (hξ₂_mem : ξ₂ ∈ Convex.normalCone A F₂) (hc₂ : ∀ y ∈ F₂, ⟪y, ξ₂⟫ = c₂) :
    Tendsto (fun δ : ℝ ↦
      volume.real (symmDiff
        {z ∈ A | Metric.infDist z (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin d))) ≤ δ}
        ((G + (((vectorSpan ℝ G)ᗮ : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.closedBall 0 δ)) ∩
          {z | ⟪z, ξ₁⟫ ≤ c₁} ∩ {z | ⟪z, ξ₂⟫ ≤ c₂})) / δ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  rw [← (facetSupportHalfspace_eq_halfspace hA hint hF₁ hξ₁_norm hξ₁_mem hc₁).1,
    ← (facetSupportHalfspace_eq_halfspace hA hint hF₂ hξ₂_norm hξ₂_mem hc₂).1]
  exact tendsto_volume_symmDiff_subfacet_wedge_div_sq_zero hA hint hG hF₁ hF₂ hne hG_eq

end SlabAndWedgeAsymptotics

end Papers.arxiv_1904_12262
