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

public import Papers.arxiv_1904_12262.BeltCovering

/-!
# Intersection Polytope at a Belt of Length ≥ 8 (Section 6.5, Lemma 6.5)

Formalization of Section 6.5 (Lemma 6.5, together with the two geometric
configurations of Figures 6.3 and 6.4) of Nir Lev and Máté
Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*
(`arXiv:1904.12262v4`), under standard Lean axioms alone:

- **Intersection polytope at a belt of length $\ge 8$ (Section 6.5, Lemma 6.5,
  Figures 6.3 and 6.4)**:
  `subfacet_intersection_polytope_of_eight_le_belt` proves that if `-A = A` is an origin-symmetric
  convex polytope in `ℝ^d` with nonempty interior whose facets are all centrally symmetric, and
  `G = F₁ ∩ F₂` is a subfacet of `A` with `8 ≤ (Convex.belt A G).ncard`, then for
  `τ₁ = facetTransVec F₁` and `τ₂ = facetTransVec F₂`, the intersection
  `M := (τ₁ +ᵥ A) ∩ (τ₂ +ᵥ A)` is a convex polytope with nonempty interior, `G` is a subfacet of
  `M`, and the two facets of `M` meeting at `G` have supporting halfspaces equal to
  `N₁⁻ = facetSupportHalfspace (τ₁ +ᵥ A) (τ₁ +ᵥ (-F₀))` and
  `N₂⁻ = facetSupportHalfspace (τ₂ +ᵥ A) (τ₂ +ᵥ (-F₃))`.

## Main declarations

- `Papers.arxiv_1904_12262.subfacet_intersection_polytope_of_eight_le_belt` (Lemma 6.5)

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`), Section 6.5
(lines 2328–2337, 2967–3228, Lemma 6.5, Figures 6.3–6.4).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace Topology

section Lemma65

private lemma isFacet_neg_of_isFacet' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P F : Set E} (hF : Convex.IsFacet P F) : Convex.IsFacet (-P) (-F) := by
  simpa [Set.image_neg_eq_neg] using
    (Convex.isFacet_image_linearIsometryEquiv (LinearIsometryEquiv.neg (R := ℝ) (E := E)) P F).mpr
      hF

private lemma ncard_facets_le_of_lt_one_subset_interior {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Q : Set V} (hQ : Convex.IsPolytope Q)
    (h0_int : (0 : V) ∈ interior Q) {n : ℕ} (fn : Fin n → StrongDual ℝ V)
    (hfn_le : ∀ (k : Fin n), ∀ q ∈ Q, fn k q ≤ 1)
    (hopen_sub : {q : V | ∀ k : Fin n, fn k q < 1} ⊆ interior Q) :
    {e : Set V | Convex.IsFacet Q e}.ncard ≤ n := by
  let faceN : Fin n → Set V := fun k ↦ {q ∈ Q | fn k q = 1}
  have hface_isFace (k : Fin n) : Convex.IsFace Q (faceN k) := by
    intro ⟨q₀, hq₀Q, hq₀1⟩
    refine ⟨fn k, ?_⟩
    ext q
    simp only [faceN, Set.mem_ofPred_eq]
    exact and_congr_right fun hqQ ↦
      ⟨fun hq1 y hyQ ↦ hq1 ▸ hfn_le k y hyQ,
        fun hmax ↦ le_antisymm (hfn_le k q hqQ) (hq₀1 ▸ hmax q₀ hq₀Q)⟩
  have h0_not_face (k : Fin n) : (0 : V) ∉ faceN k := by
    intro ⟨_, h0eq⟩
    rw [map_zero] at h0eq
    norm_num at h0eq
  have hfac_sub : {e : Set V | Convex.IsFacet Q e} ⊆ Set.range faceN := by
    intro e he
    have he_conv : Convex ℝ e := (hQ.of_isFace he.isFace).convex
    obtain ⟨p, hp_rel⟩ := he.nonempty.intrinsicInterior he_conv
    have hp_e : p ∈ e := intrinsicInterior_subset hp_rel
    have hpQ : p ∈ Q := he.isFace.subset hp_e
    have hmin_e : e = Convex.minimalFace Q p :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hQ he.isFace hpQ).mpr hp_rel
    have hp_not_int : p ∉ interior Q := fun hp_int ↦ he.ne <| by
      have hmin_Q : Q = Convex.minimalFace Q p :=
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hQ (Convex.isFace_self Q) hpQ).mpr
          (interior_subset_intrinsicInterior hp_int)
      exact hmin_e.trans hmin_Q.symm
    have hnot_all : ¬ ∀ k : Fin n, fn k p < 1 := fun hall ↦ hp_not_int (hopen_sub hall)
    push Not at hnot_all
    obtain ⟨k, hge1⟩ := hnot_all
    have hp_fk : p ∈ faceN k := ⟨hpQ, le_antisymm (hfn_le k p hpQ) hge1⟩
    have he_sub : e ⊆ faceN k := hmin_e ▸ Convex.minimalFace_subset (hface_isFace k) hp_fk
    have hfk_ne_Q : faceN k ≠ Q := fun heq ↦ h0_not_face k (heq ▸ interior_subset h0_int)
    obtain ⟨e', he'_fac, hfk_sub⟩ :=
      Convex.exists_isFacet_superset hQ (hface_isFace k) ⟨p, hp_fk⟩ hfk_ne_Q
    have hee' : e = e' := eq_of_isFacet_subset_isFacet hQ he he'_fac (he_sub.trans hfk_sub)
    exact ⟨k, Subset.antisymm (hee' ▸ hfk_sub) he_sub⟩
  calc {e : Set V | Convex.IsFacet Q e}.ncard
      ≤ (Set.range faceN).ncard := Set.ncard_le_ncard hfac_sub (Set.finite_range faceN)
    _ = (faceN '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
    _ = n := by simp

private lemma symmetryCenter_facet_notMem_subfacet {d : ℕ}
    {A F G : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hF : Convex.IsFacet A F)
    (hF_sym : PaperLib.Convex.IsCentrallySymmetric F) (hG : Convex.IsSubfacet A G) (hGF : G ⊆ F) :
    Convex.symmetryCenter F ∉ G := by
  intro hcG
  have hnot_sub : ¬ (F ⊆ G) := by
    intro hFG
    have hdim := Convex.affineDim_mono hFG
    have h1 := hG.affineDim_add_two
    have h2 : Convex.affineDim F + 1 = Convex.affineDim A := hF.2.2.2
    omega
  obtain ⟨w, hwF, hw_notG⟩ := Set.not_subset.mp hnot_sub
  let w' : EuclideanSpace ℝ (Fin d) := facetTransVec F - w
  have hw'F : w' ∈ F := facetTransVec_sub_mem hF_sym hwF
  have hmid : Convex.symmetryCenter F = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • w' := by
    dsimp only [w']
    rw [facetTransVec_def, ← Nat.cast_smul_eq_nsmul ℝ 2 (Convex.symmetryCenter F)]
    norm_num; module
  have hG_face_F : Convex.IsFace F G := (hG.isFacet_of_isFacet_subset hF hGF).isFace
  have hG_ext : IsExtreme ℝ F G :=
    ((hA.of_isFace hF.isFace).isFace_iff_convex_and_isExtreme.mp hG_face_F).2
  exact hw_notG (hG_ext.2 hwF hw'F hcG ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    hmid.symm⟩)

private lemma neg_c₁_lt_inner_of_five_le_facets {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Q : Set V}
    (hQ : Convex.IsPolytope Q) (hQ_neg : -Q = Q) (h0_intQ : (0 : V) ∈ interior Q)
    {u₁ u₂ g₀ g₂ : V} {c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂)
    (hg₀_Q : g₀ ∈ Q) (hg₂_Q : g₂ ∈ Q)
    (hQ_le_u₁ : ∀ q ∈ Q, ⟪q, u₁⟫ ≤ c₁) (hQ_le_u₂ : ∀ q ∈ Q, ⟪q, u₂⟫ ≤ c₂)
    (bV : Module.Basis (Fin 2) ℝ V)
    (hrepr_eq : ∀ q : V, q = bV.repr q 0 • g₀ + bV.repr q 1 • g₂)
    (hinner_u₂ : ∀ q : V, ⟪q, u₂⟫ = c₂ * (bV.repr q 0 + bV.repr q 1))
    (hinner_u₁ : ∀ q : V, ⟪q, u₁⟫ = c₁ * bV.repr q 0 + ⟪g₂, u₁⟫ * bV.repr q 1)
    (hfac5 : 5 ≤ {e : Set V | Convex.IsFacet Q e}.ncard) :
    -c₁ < ⟪g₂, u₁⟫ := by
  let t : ℝ := ⟪g₂, u₁⟫
  have hge : -c₁ ≤ t := by
    have h1 := hQ_le_u₁ (-g₂) (hQ_neg ▸ Set.neg_mem_neg.mpr hg₂_Q)
    rw [inner_neg_left] at h1; dsimp only [t]; linarith
  refine lt_of_le_of_ne hge fun h_eq ↦ ?_
  have h_eq' : ⟪g₂, u₁⟫ = -c₁ := h_eq.symm
  let d0 : StrongDual ℝ V :=
    (bV.coord 0).toContinuousLinearMap + (bV.coord 1).toContinuousLinearMap
  let d1 : StrongDual ℝ V :=
    (bV.coord 0).toContinuousLinearMap - (bV.coord 1).toContinuousLinearMap
  let fn4 : Fin 4 → StrongDual ℝ V := ![d0, -d0, d1, -d1]
  have hQ_d (q : V) (hqQ : q ∈ Q) :
      |bV.repr q 0 + bV.repr q 1| ≤ 1 ∧ |bV.repr q 0 - bV.repr q 1| ≤ 1 := by
    have hnqQ : -q ∈ Q := hQ_neg ▸ Set.neg_mem_neg.mpr hqQ
    have hj1 := hQ_le_u₂ q hqQ; have hj2 := hQ_le_u₂ (-q) hnqQ
    rw [inner_neg_left] at hj2; rw [hinner_u₂] at hj1 hj2
    have hi1 := hQ_le_u₁ q hqQ; have hi2 := hQ_le_u₁ (-q) hnqQ
    rw [inner_neg_left] at hi2; rw [hinner_u₁, h_eq'] at hi1 hi2
    exact ⟨abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hc₂_pos,
        le_of_mul_le_mul_left (by linarith) hc₂_pos⟩,
      abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith) hc₁_pos,
        le_of_mul_le_mul_left (by linarith) hc₁_pos⟩⟩
  have hfn4_le (k : Fin 4) (q : V) (hqQ : q ∈ Q) : fn4 k q ≤ 1 := by
    obtain ⟨h1, h2⟩ := hQ_d q hqQ
    rw [abs_le] at h1 h2
    fin_cases k <;> simp [fn4, d0, d1] <;> linarith
  have hopen4 : {q : V | ∀ k : Fin 4, fn4 k q < 1} ⊆ interior Q := by
    refine interior_maximal (fun q hq ↦ ?_) ?_
    · have h0 := hq 0; have h1 := hq 1; have h2 := hq 2; have h3 := hq 3
      simp [fn4, d0, d1] at h0 h1 h2 h3
      set a := bV.repr q 0; set b := bV.repr q 1
      have hab1 : |a| + |b| ≤ 1 := by
        rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
        · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith
        · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
        · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
        · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith
      let pts : Fin 5 → V := ![g₀, -g₀, g₂, -g₂, 0]
      let wts : Fin 5 → ℝ := ![max a 0, max (-a) 0, max b 0, max (-b) 0, 1 - (|a| + |b|)]
      have hw01 : max a 0 + max (-a) 0 = |a| ∧ max a 0 - max (-a) 0 = a := by
        rcases le_total 0 a with ha | ha
        · simp [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha]
        · simp [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), abs_of_nonpos ha]
      have hw23 : max b 0 + max (-b) 0 = |b| ∧ max b 0 - max (-b) 0 = b := by
        rcases le_total 0 b with hb | hb
        · simp [max_eq_left hb, max_eq_right (neg_nonpos.mpr hb), abs_of_nonneg hb]
        · simp [max_eq_right hb, max_eq_left (neg_nonneg.mpr hb), abs_of_nonpos hb]
      have hq_comb : ∑ k : Fin 5, wts k • pts k = q := by
        simp only [Fin.sum_univ_five, wts, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_neg, smul_zero, add_zero]
        conv_rhs => rw [hrepr_eq q]
        dsimp only [a, b] at hw01 hw23
        rw [← hw01.2, ← hw23.2, sub_smul, sub_smul]; abel
      rw [← hq_comb]
      refine hQ.convex.sum_mem (fun k _ ↦ ?_) ?_ (fun k _ ↦ ?_)
      · fin_cases k <;> dsimp [wts] <;>
          first | exact le_max_right _ _ | linarith
      · simp only [Fin.sum_univ_five, wts, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith [hw01.1, hw23.1]
      · fin_cases k <;> dsimp [pts]
        · exact hg₀_Q
        · exact hQ_neg ▸ Set.neg_mem_neg.mpr hg₀_Q
        · exact hg₂_Q
        · exact hQ_neg ▸ Set.neg_mem_neg.mpr hg₂_Q
        · exact interior_subset h0_intQ
    · simp_rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (fn4 k).continuous continuous_const
  have hle4 := ncard_facets_le_of_lt_one_subset_interior hQ h0_intQ fn4 hfn4_le hopen4
  omega

private lemma polygon_facets_le_six_of_aux_facet {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hV2 : Module.finrank ℝ V = 2)
    {Q : Set V} (hQ : Convex.IsPolytope Q) (hQ_neg : -Q = Q) (h0_intQ : (0 : V) ∈ interior Q)
    {u₁ u₂ us g₀ g₁ g₂ : V} {c₁ c₂ cs : ℝ}
    (hc₁_pos : 0 < c₁) (hc₂_pos : 0 < c₂) (hcs_pos : 0 < cs)
    (hg₀_Q : g₀ ∈ Q) (hg₁_Q : g₁ ∈ Q) (hg₂_Q : g₂ ∈ Q)
    (hg₁_ne_g₀ : g₁ ≠ g₀) (hg₂_ne_g₀ : g₂ ≠ g₀)
    (hg₀_u₁ : ⟪g₀, u₁⟫ = c₁) (hg₁_u₁ : ⟪g₁, u₁⟫ = c₁)
    (hg₀_u₂ : ⟪g₀, u₂⟫ = c₂) (hg₂_u₂ : ⟪g₂, u₂⟫ = c₂)
    (hg₁_us : ⟪g₁, us⟫ = cs) (hng₂_us : ⟪-g₂, us⟫ = cs)
    (hQ_le_u₁ : ∀ q ∈ Q, ⟪q, u₁⟫ ≤ c₁) (hQ_le_u₂ : ∀ q ∈ Q, ⟪q, u₂⟫ ≤ c₂)
    (hQ_le_us : ∀ q ∈ Q, ⟪q, us⟫ ≤ cs)
    (ht_lt_c₁ : ⟪g₂, u₁⟫ < c₁) (hg₁_lt_u₂ : ⟪g₁, u₂⟫ < c₂)
    (hfac8 : 8 ≤ {e : Set V | Convex.IsFacet Q e}.ncard) :
    False := by
  have hli : LinearIndependent ℝ ![g₀, g₂] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have h_ip := congrArg (⟪·, u₂⟫) hf
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hg₀_u₂, hg₂_u₂,
      inner_zero_left, ← add_mul] at h_ip
    have hf0 : f 0 = -f 1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h_ip).resolve_right hc₂_pos.ne')
    rw [hf0, neg_smul, ← sub_eq_neg_add, ← smul_sub] at hf
    have hf1 : f 1 = 0 := (smul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hg₂_ne_g₀)
    intro k; fin_cases k <;> simp [hf0, hf1]
  let bV : Module.Basis (Fin 2) ℝ V :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hV2])).ge
  have hbV0 : bV 0 = g₀ := by simp [bV]
  have hbV1 : bV 1 = g₂ := by simp [bV]
  have hrepr_eq (q : V) : q = bV.repr q 0 • g₀ + bV.repr q 1 • g₂ := by
    have h := (bV.sum_repr q).symm
    rwa [Fin.sum_univ_two, hbV0, hbV1] at h
  have hinner_u₂ (q : V) : ⟪q, u₂⟫ = c₂ * (bV.repr q 0 + bV.repr q 1) := by
    conv_lhs => rw [hrepr_eq q]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hg₀_u₂, hg₂_u₂]
    ring
  let t : ℝ := ⟪g₂, u₁⟫
  have hinner_u₁ (q : V) : ⟪q, u₁⟫ = c₁ * bV.repr q 0 + t * bV.repr q 1 := by
    conv_lhs => rw [hrepr_eq q]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hg₀_u₁]
    dsimp only [t]; ring
  have hneg_c₁_lt_t : -c₁ < t :=
    neg_c₁_lt_inner_of_five_le_facets hQ hQ_neg h0_intQ hc₁_pos hc₂_pos hg₀_Q hg₂_Q
      hQ_le_u₁ hQ_le_u₂ bV hrepr_eq hinner_u₂ hinner_u₁ (by omega)
  set α₁ : ℝ := bV.repr g₁ 0
  set β₁ : ℝ := bV.repr g₁ 1
  have hrel_u₁ : c₁ * (1 - α₁) = t * β₁ := by
    have h1 := hg₁_u₁; rw [hinner_u₁] at h1; dsimp only [α₁, β₁]; linarith
  have hsum_lt_one : α₁ + β₁ < 1 := by
    have hlt := hg₁_lt_u₂
    rw [hinner_u₂] at hlt
    exact lt_of_mul_lt_mul_left (by simpa [α₁, β₁] using hlt) hc₂_pos.le
  have hβ₁_neg : β₁ < 0 := by
    rcases lt_trichotomy β₁ 0 with hneg_b | h0 | hpos_b
    · exact hneg_b
    · exfalso
      rw [h0, mul_zero] at hrel_u₁
      have hα1 : α₁ = 1 := by
        have h0' := (mul_eq_zero.mp hrel_u₁).resolve_left hc₁_pos.ne'; linarith
      exact hg₁_ne_g₀ (by conv_lhs => rw [hrepr_eq g₁]; simp [α₁, β₁, hα1, h0])
    · exfalso
      have h1 : c₁ * β₁ < c₁ * (1 - α₁) := mul_lt_mul_of_pos_left (by linarith) hc₁_pos
      rw [hrel_u₁] at h1
      have h2 : c₁ < t := lt_of_mul_lt_mul_right h1 hpos_b.le
      dsimp only [t] at h2; linarith
  have hdiff_gt_one : 1 < α₁ - β₁ := by
    have h1 : t * β₁ < (-c₁) * β₁ := mul_lt_mul_of_neg_right hneg_c₁_lt_t hβ₁_neg
    rw [← hrel_u₁] at h1
    have h2 : 1 - α₁ < -β₁ := lt_of_mul_lt_mul_left (by linarith) hc₁_pos.le
    linarith
  have hsum_ge_neg_one : -1 ≤ α₁ + β₁ := by
    have h1 := hQ_le_u₂ (-g₁) (hQ_neg ▸ Set.neg_mem_neg.mpr hg₁_Q)
    rw [inner_neg_left, hinner_u₂] at h1
    exact le_of_mul_le_mul_left (by simpa [α₁, β₁] using (by linarith : c₂ * (-1) ≤
      c₂ * (bV.repr g₁ 0 + bV.repr g₁ 1))) hc₂_pos
  have hα₁_pos : 0 < α₁ := by linarith
  let L₁ : StrongDual ℝ V := c₁⁻¹ • (innerSL ℝ u₁)
  let L₂ : StrongDual ℝ V := c₂⁻¹ • (innerSL ℝ u₂)
  let Ls : StrongDual ℝ V := cs⁻¹ • (innerSL ℝ us)
  have hL₁_apply (q : V) : L₁ q = ⟪q, u₁⟫ / c₁ := by
    simp [L₁, real_inner_comm, div_eq_inv_mul]
  have hL₂_apply (q : V) : L₂ q = ⟪q, u₂⟫ / c₂ := by
    simp [L₂, real_inner_comm, div_eq_inv_mul]
  have hLs_apply (q : V) : Ls q = ⟪q, us⟫ / cs := by
    simp [Ls, real_inner_comm, div_eq_inv_mul]
  let fn6 : Fin 6 → StrongDual ℝ V := ![L₁, -L₁, L₂, -L₂, Ls, -Ls]
  have hfn6_le (k : Fin 6) (q : V) (hqQ : q ∈ Q) : fn6 k q ≤ 1 := by
    have hnqQ : -q ∈ Q := hQ_neg ▸ Set.neg_mem_neg.mpr hqQ
    have h1 : L₁ q ≤ 1 := by rw [hL₁_apply, div_le_one hc₁_pos]; exact hQ_le_u₁ q hqQ
    have h1' : (-L₁) q ≤ 1 := by
      change -(L₁ q) ≤ 1
      rw [← L₁.map_neg, hL₁_apply, div_le_one hc₁_pos]; exact hQ_le_u₁ (-q) hnqQ
    have h2 : L₂ q ≤ 1 := by rw [hL₂_apply, div_le_one hc₂_pos]; exact hQ_le_u₂ q hqQ
    have h2' : (-L₂) q ≤ 1 := by
      change -(L₂ q) ≤ 1
      rw [← L₂.map_neg, hL₂_apply, div_le_one hc₂_pos]; exact hQ_le_u₂ (-q) hnqQ
    have hs : Ls q ≤ 1 := by rw [hLs_apply, div_le_one hcs_pos]; exact hQ_le_us q hqQ
    have hs' : (-Ls) q ≤ 1 := by
      change -(Ls q) ≤ 1
      rw [← Ls.map_neg, hLs_apply, div_le_one hcs_pos]; exact hQ_le_us (-q) hnqQ
    fin_cases k <;> dsimp [fn6] <;> assumption
  have h6_sub_Q : {q : V | |L₁ q| ≤ 1 ∧ |L₂ q| ≤ 1 ∧ |Ls q| ≤ 1} ⊆ Q := by
    have hcone3 {v₁ v₂ : V} (hv₁ : v₁ ∈ Q) (hv₂ : v₂ ∈ Q) {r s : ℝ}
        (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s ≤ 1) : r • v₁ + s • v₂ ∈ Q := by
      have htri {x y z : V} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
          r • x + s • y + (1 - r - s) • z ∈ Q := by
        let pts3 : Fin 3 → V := ![x, y, z]
        let wts3 : Fin 3 → ℝ := ![r, s, 1 - r - s]
        have hsum : ∑ i : Fin 3, wts3 i • pts3 i = r • x + s • y + (1 - r - s) • z := by
          simp [Fin.sum_univ_three, wts3, pts3, add_assoc]
        rw [← hsum]
        refine hQ.convex.sum_mem (fun i _ ↦ ?_)
          (by simp [Fin.sum_univ_three, wts3]) (fun i _ ↦ ?_)
        · fin_cases i <;> dsimp [wts3] <;> linarith
        · fin_cases i <;> dsimp [pts3] <;> assumption
      simpa using htri hv₁ hv₂ (interior_subset h0_intQ)
    have hL₁_g₀ : L₁ g₀ = 1 := by rw [hL₁_apply, hg₀_u₁, div_self hc₁_pos.ne']
    have hL₁_g₁ : L₁ g₁ = 1 := by rw [hL₁_apply, hg₁_u₁, div_self hc₁_pos.ne']
    have hL₂_g₀ : L₂ g₀ = 1 := by rw [hL₂_apply, hg₀_u₂, div_self hc₂_pos.ne']
    have hL₂_g₂ : L₂ g₂ = 1 := by rw [hL₂_apply, hg₂_u₂, div_self hc₂_pos.ne']
    have hLs_g₁ : Ls g₁ = 1 := by rw [hLs_apply, hg₁_us, div_self hcs_pos.ne']
    have hLs_ng₂ : Ls (-g₂) = 1 := by rw [hLs_apply, hng₂_us, div_self hcs_pos.ne']
    have hneg_b_mem (q : V) (hb_le : bV.repr q 1 ≤ 0)
        (h1 : |L₁ q| ≤ 1) (h2 : |L₂ q| ≤ 1) (hs : |Ls q| ≤ 1) : q ∈ Q := by
      set a := bV.repr q 0
      set b := bV.repr q 1
      have hq_ab : q = a • g₀ + b • g₂ := hrepr_eq q
      rcases le_or_gt a 0 with ha_le | ha_pos
      · have hq_neg : q = (-a) • (-g₀) + (-b) • (-g₂) := by
          rw [hq_ab]; module
        have hsum_le : (-a) + (-b) ≤ 1 := by
          have hL₂_q : L₂ q = a + b := by
            rw [hq_ab, map_add, map_smul, map_smul, hL₂_g₀, hL₂_g₂]; simp
          have := (abs_le.mp h2).1
          linarith
        rw [hq_neg]
        exact hcone3 (hQ_neg ▸ Set.neg_mem_neg.mpr hg₀_Q)
          (hQ_neg ▸ Set.neg_mem_neg.mpr hg₂_Q) (by linarith) (by linarith) hsum_le
      · rcases le_total 0 (α₁ * b - β₁ * a) with hsec1 | hsec2
        · let s0 : ℝ := b / β₁
          let r0 : ℝ := a - α₁ * s0
          have hs0_nn : 0 ≤ s0 := div_nonneg_of_nonpos hb_le hβ₁_neg.le
          have hr0_nn : 0 ≤ r0 := by
            have heq : r0 = (α₁ * b - β₁ * a) / (-β₁) := by
              dsimp [r0, s0]; field_simp [hβ₁_neg.ne]; ring
            rw [heq]
            exact div_nonneg hsec1 (by linarith)
          have hq_comb : q = r0 • g₀ + s0 • g₁ := by
            rw [hq_ab]
            conv_rhs => rw [hrepr_eq g₁]
            dsimp only [α₁, β₁, r0, s0]
            rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ b hβ₁_neg.ne]
            module
          have hrs_le : r0 + s0 ≤ 1 := by
            have hL₁_q : L₁ q = r0 + s0 := by
              rw [hq_comb, map_add, map_smul, map_smul, hL₁_g₀, hL₁_g₁]; simp
            linarith [(abs_le.mp h1).2]
          rw [hq_comb]
          exact hcone3 hg₀_Q hg₁_Q hr0_nn hs0_nn hrs_le
        · let s0 : ℝ := a / α₁
          let t0 : ℝ := -b + β₁ * s0
          have hs0_nn : 0 ≤ s0 := div_nonneg ha_pos.le hα₁_pos.le
          have ht0_nn : 0 ≤ t0 := by
            have heq : t0 = (β₁ * a - α₁ * b) / α₁ := by
              dsimp [t0, s0]; field_simp [hα₁_pos.ne']; ring
            rw [heq]
            exact div_nonneg (by linarith) hα₁_pos.le
          have hq_comb : q = s0 • g₁ + t0 • (-g₂) := by
            rw [hq_ab]
            conv_rhs => rw [hrepr_eq g₁]
            dsimp only [α₁, β₁, s0, t0]
            rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ a hα₁_pos.ne']
            module
          have hst_le : s0 + t0 ≤ 1 := by
            have hLs_q : Ls q = s0 + t0 := by
              rw [hq_comb, map_add, map_smul, map_smul, hLs_g₁, hLs_ng₂]; simp
            linarith [(abs_le.mp hs).2]
          rw [hq_comb]
          exact hcone3 hg₁_Q (hQ_neg ▸ Set.neg_mem_neg.mpr hg₂_Q) hs0_nn ht0_nn hst_le
    intro q ⟨h1, h2, hs⟩
    rcases le_total (bV.repr q 1) 0 with hb_le | hb_ge
    · exact hneg_b_mem q hb_le h1 h2 hs
    · have hb_neg : bV.repr (-q) 1 ≤ 0 := by
        change (bV.coord 1) (-q) ≤ 0
        rw [(bV.coord 1).map_neg]
        change -(bV.repr q 1) ≤ 0
        linarith
      have h1_neg : |L₁ (-q)| ≤ 1 := by rw [L₁.map_neg, abs_neg]; exact h1
      have h2_neg : |L₂ (-q)| ≤ 1 := by rw [L₂.map_neg, abs_neg]; exact h2
      have hs_neg : |Ls (-q)| ≤ 1 := by rw [Ls.map_neg, abs_neg]; exact hs
      have hnq : -q ∈ Q := hneg_b_mem (-q) hb_neg h1_neg h2_neg hs_neg
      have hqq : -(-q) ∈ Q := hQ_neg ▸ Set.neg_mem_neg.mpr hnq
      simpa using hqq
  have hopen6 : {q : V | ∀ k : Fin 6, fn6 k q < 1} ⊆ interior Q := by
    refine interior_maximal (fun q hq ↦ h6_sub_Q ?_) ?_
    · have h0 : L₁ q < 1 := hq 0
      have h1 : -(L₁ q) < 1 := hq 1
      have h2 : L₂ q < 1 := hq 2
      have h3 : -(L₂ q) < 1 := hq 3
      have h4 : Ls q < 1 := hq 4
      have h5 : -(Ls q) < 1 := hq 5
      exact ⟨abs_lt.mpr ⟨by linarith, h0⟩ |>.le,
        abs_lt.mpr ⟨by linarith, h2⟩ |>.le,
        abs_lt.mpr ⟨by linarith, h4⟩ |>.le⟩
    · simp_rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (fn6 k).continuous continuous_const
  have hle6 := ncard_facets_le_of_lt_one_subset_interior hQ h0_intQ fn6 hfn6_le hopen6
  omega

private lemma midpoint_facetTransVec_sub_mem_interior_of_eight_le_belt {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hFacSym : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hG_eq : G = F₁ ∩ F₂)
    (hbelt8 : 8 ≤ (Convex.belt A G).ncard) :
    (1 / 2 : ℝ) • (facetTransVec F₁ - facetTransVec F₂) ∈ interior A := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let τ₁ : Euc := facetTransVec F₁
  let τ₂ : Euc := facetTransVec F₂
  let m₁₂ : Euc := (1 / 2 : ℝ) • (τ₁ - τ₂)
  have hF₁_sym : PaperLib.Convex.IsCentrallySymmetric F₁ := hFacSym F₁ hF₁
  have hF₂_sym : PaperLib.Convex.IsCentrallySymmetric F₂ := hFacSym F₂ hF₂
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hGF₂ : G ⊆ F₂ := hG_eq ▸ Set.inter_subset_right
  have hm_combo (x : Euc) (hxG : x ∈ G) :
      τ₁ - x ∈ A ∧ x - τ₂ ∈ A ∧ m₁₂ = (1 / 2 : ℝ) • (τ₁ - x) + (1 / 2 : ℝ) • (x - τ₂) := by
    have hy₁ : τ₁ - x ∈ A := hF₁.isFace.subset (facetTransVec_sub_mem hF₁_sym (hGF₁ hxG))
    have hy₂ : τ₂ - x ∈ A := hF₂.isFace.subset (facetTransVec_sub_mem hF₂_sym (hGF₂ hxG))
    have hny₂ : x - τ₂ ∈ A := by
      rw [show x - τ₂ = -(τ₂ - x) by abel]
      exact hneg ▸ Set.neg_mem_neg.mpr hy₂
    refine ⟨hy₁, hny₂, ?_⟩
    dsimp only [m₁₂]
    module
  obtain ⟨x₀, hx₀G⟩ := hG.nonempty
  have hm_A : m₁₂ ∈ A := by
    obtain ⟨h1, h2, h3⟩ := hm_combo x₀ hx₀G
    rw [h3]
    exact hA.convex h1 h2 (by norm_num) (by norm_num) (by norm_num)
  by_contra hm_not_int
  -- Step 1: `m₁₂` lies in some facet `Fs` of `A`, which must contain `τ₁ - G` and `G - τ₂`.
  obtain ⟨Fs, hFs, hG_Fs⟩ : ∃ Fs : Set Euc, Convex.IsFacet A Fs ∧
      (∀ x ∈ G, τ₁ - x ∈ Fs ∧ x - τ₂ ∈ Fs) := by
    classical
    obtain ⟨u, c, hspec, hA_eq⟩ := hA.eq_iInter_facet_halfspace hA_int
    have : Finite {H : Set Euc // Convex.IsFacet A H} := hA.finite_facets.to_subtype
    have hopen_sub : (⋂ H : {H : Set Euc // Convex.IsFacet A H}, {z : Euc | ⟪z, u H⟫ < c H}) ⊆
        interior A := by
      refine interior_maximal (fun z hz ↦ ?_)
        (isOpen_iInter_of_finite fun H ↦ isOpen_lt (continuous_id.inner continuous_const)
          continuous_const)
      rw [hA_eq, Set.mem_iInter]
      intro H
      have hlt : ⟪z, u H⟫ < c H := Set.mem_iInter.mp hz H
      exact hlt.le
    have hnot_lt : ¬ ∀ H : {H : Set Euc // Convex.IsFacet A H}, ⟪m₁₂, u H⟫ < c H :=
      fun hall ↦ hm_not_int (hopen_sub (Set.mem_iInter.mpr hall))
    push Not at hnot_lt
    obtain ⟨H, hc_le⟩ := hnot_lt
    have hm_le_all (H' : {H : Set Euc // Convex.IsFacet A H}) (z : Euc) (hzA : z ∈ A) :
        ⟪z, u H'⟫ ≤ c H' :=
      Set.mem_iInter.mp (hA_eq ▸ hzA) H'
    have hm_eq_c : ⟪m₁₂, u H⟫ = c H := le_antisymm (hm_le_all H m₁₂ hm_A) hc_le
    refine ⟨H.1, H.2, fun x hxG ↦ ?_⟩
    obtain ⟨h1A, h2A, h3eq⟩ := hm_combo x hxG
    have hle1 : ⟪τ₁ - x, u H⟫ ≤ c H := hm_le_all H _ h1A
    have hle2 : ⟪x - τ₂, u H⟫ ≤ c H := hm_le_all H _ h2A
    have hmid_ip : (1 / 2 : ℝ) * ⟪τ₁ - x, u H⟫ + (1 / 2 : ℝ) * ⟪x - τ₂, u H⟫ = c H := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← h3eq, hm_eq_c]
    have hmem_H (z : Euc) (hzA : z ∈ A) (hzc : ⟪z, u H⟫ = c H) : z ∈ H.1 := by
      rw [(hspec H).2.2.1, Convex.mem_supportFaceSet_iff]
      exact ⟨hzA, fun w hwA ↦ hzc.symm ▸ (hm_le_all H w hwA)⟩
    exact ⟨hmem_H _ h1A (by linarith), hmem_H _ h2A (by linarith)⟩
  have hspan_Fs : vectorSpan ℝ G ≤ vectorSpan ℝ Fs := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, haG, b, hbG, rfl⟩
    have ha' : a - τ₂ ∈ Fs := (hG_Fs a haG).2
    have hb' : b - τ₂ ∈ Fs := (hG_Fs b hbG).2
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ ha' hb'
  -- Step 2: Project to the 2-dimensional orthogonal complement `V = (vectorSpan ℝ G)ᗮ`.
  let π := Convex.subfacetProj G
  let V := (vectorSpan ℝ G)ᗮ
  have hV2 : Module.finrank ℝ V = 2 := hG.finrank_orthogonal_vectorSpan hA_int
  let Q : Set V := π '' A
  obtain ⟨hQ_raw, hQ_int_raw⟩ := Convex.isPolytope_image_subfacetProj G hA hA_int
  have hQ : Convex.IsPolytope Q := hQ_raw
  have hQ_int : (interior Q).Nonempty := hQ_int_raw
  have hQ_neg : -Q = Q := by
    ext q
    simp only [Q, Set.mem_neg, Set.mem_image]
    refine ⟨fun ⟨a, haA, hqa⟩ ↦ ⟨-a, hneg ▸ Set.neg_mem_neg.mpr haA, by rw [map_neg, hqa, neg_neg]⟩,
      fun ⟨a, haA, hqa⟩ ↦ ⟨-a, hneg ▸ Set.neg_mem_neg.mpr haA, by rw [map_neg, hqa]⟩⟩
  have h0_intA : (0 : Euc) ∈ interior A := by
    have hAsym : PaperLib.Convex.IsCentrallySymmetric A :=
      PaperLib.Convex.isCentrallySymmetric_iff.mpr ⟨0, by simpa [Set.image_neg_eq_neg] using hneg⟩
    have hc0 : Convex.symmetryCenter A = 0 :=
      Convex.symmetryCenter_eq_zero_of_neg_eq (hA_int.mono interior_subset)
        hA.isCompact.isBounded hneg
    simpa [hc0] using Convex.symmetryCenter_mem_interior_of_convex hA.convex hA_int hAsym
  have h0_intQ : (0 : V) ∈ interior Q := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_intA
    refine mem_interior.mpr ⟨Metric.ball 0 r, fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩
    refine ⟨(y : Euc), interior_subset (hball ?_), Convex.subfacetProj_coe_orthogonal G y⟩
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hbij := Convex.belt_eq_and_bijOn_facets_proj hA hA_int hFacSym hG
  have hncard_eq : (Convex.belt A G).ncard = {e : Set V | Convex.IsFacet Q e}.ncard :=
    Set.ncard_congr (fun F _ ↦ π '' F) (fun _ h ↦ hbij.2.mapsTo h)
      (fun _ _ h₁ h₂ hEq ↦ hbij.2.injOn h₁ h₂ hEq)
      (fun e he ↦ let ⟨F, hF, hFe⟩ := hbij.2.surjOn he; ⟨F, hF, hFe⟩)
  obtain ⟨ξ₁, c₁, hξ₁_norm, hξ₁_mem, hc₁_pos, hc₁_eq, _⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₁ hF₁_sym
  obtain ⟨ξ₂, c₂, hξ₂_norm, hξ₂_mem, hc₂_pos, hc₂_eq, _⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₂ hF₂_sym
  obtain ⟨ξs, cs, _, hξs_mem, hcs_pos, hcs_eq, _⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hFs (hFacSym Fs hFs)
  have hξ₁_V : ξ₁ ∈ V := Convex.normalCone_subset_orthogonal_vectorSpan A G
    (Convex.normalCone_antitone A hGF₁ hξ₁_mem)
  have hξ₂_V : ξ₂ ∈ V := Convex.normalCone_subset_orthogonal_vectorSpan A G
    (Convex.normalCone_antitone A hGF₂ hξ₂_mem)
  have hξs_V : ξs ∈ V := (Submodule.orthogonal_le hspan_Fs)
    (Convex.normalCone_subset_orthogonal_vectorSpan A Fs hξs_mem)
  let u₁ : V := ⟨ξ₁, hξ₁_V⟩
  let u₂ : V := ⟨ξ₂, hξ₂_V⟩
  let us : V := ⟨ξs, hξs_V⟩
  obtain ⟨g₀_raw, _, hG_img, _, hF_bij, _⟩ := hG.face_bijection_orthogonal_proj hA hA_int
  let g₀ : V := π x₀
  have hg₀_eq_raw : g₀ = g₀_raw := Set.mem_singleton_iff.mp (hG_img ▸ ⟨x₀, hx₀G, rfl⟩)
  subst hg₀_eq_raw
  let e₁ : Set V := π '' F₁
  let e₂ : Set V := π '' F₂
  have he₁_pre : F₁ = A ∩ π ⁻¹' e₁ := (hF_bij F₁ hF₁.isFace hGF₁).1
  have he₂_pre : F₂ = A ∩ π ⁻¹' e₂ := (hF_bij F₂ hF₂.isFace hGF₂).1
  have hG_pre : G = A ∩ π ⁻¹' {g₀} := by
    have h1 := (hF_bij G hG.isFace Subset.rfl).1
    rwa [hG_img] at h1
  have he_inter : e₁ ∩ e₂ = {g₀} := by
    refine Subset.antisymm (fun q ⟨hq1, hq2⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨⟨x₀, hGF₁ hx₀G, rfl⟩, ⟨x₀, hGF₂ hx₀G, rfl⟩⟩)
    obtain ⟨a, haF₁, rfl⟩ := hq1
    have haF₂ : a ∈ F₂ := he₂_pre.symm ▸ ⟨hF₁.isFace.subset haF₁, hq2⟩
    exact hG_img ▸ ⟨a, hG_eq ▸ ⟨haF₁, haF₂⟩, rfl⟩
  let y₁ : Euc := τ₁ - x₀
  let y₂ : Euc := τ₂ - x₀
  have hy₁_F₁ : y₁ ∈ F₁ := facetTransVec_sub_mem hF₁_sym (hGF₁ hx₀G)
  have hy₂_F₂ : y₂ ∈ F₂ := facetTransVec_sub_mem hF₂_sym (hGF₂ hx₀G)
  let g₁ : V := π y₁
  let g₂ : V := π y₂
  have hg₁_ne_g₀ : g₁ ≠ g₀ := by
    intro heq
    have hy₁G : y₁ ∈ G := hG_pre.symm ▸ ⟨hF₁.isFace.subset hy₁_F₁, heq⟩
    have hmid : Convex.symmetryCenter F₁ = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₁ := by
      dsimp only [y₁, τ₁]
      rw [facetTransVec_def, ← Nat.cast_smul_eq_nsmul ℝ 2 (Convex.symmetryCenter F₁)]
      norm_num; module
    exact symmetryCenter_facet_notMem_subfacet hA hF₁ hF₁_sym hG hGF₁
      (hmid ▸ (hG.isPolytope hA).convex hx₀G hy₁G (by norm_num) (by norm_num) (by norm_num))
  have hg₂_ne_g₀ : g₂ ≠ g₀ := by
    intro heq
    have hy₂G : y₂ ∈ G := hG_pre.symm ▸ ⟨hF₂.isFace.subset hy₂_F₂, heq⟩
    have hmid : Convex.symmetryCenter F₂ = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • y₂ := by
      dsimp only [y₂, τ₂]
      rw [facetTransVec_def, ← Nat.cast_smul_eq_nsmul ℝ 2 (Convex.symmetryCenter F₂)]
      norm_num; module
    exact symmetryCenter_facet_notMem_subfacet hA hF₂ hF₂_sym hG hGF₂
      (hmid ▸ (hG.isPolytope hA).convex hx₀G hy₂G (by norm_num) (by norm_num) (by norm_num))
  have hg₀_u₁ : ⟪g₀, u₁⟫ = c₁ := by rw [Convex.inner_subfacetProj_left]; exact hc₁_eq x₀ (hGF₁ hx₀G)
  have hg₁_u₁ : ⟪g₁, u₁⟫ = c₁ := by rw [Convex.inner_subfacetProj_left]; exact hc₁_eq y₁ hy₁_F₁
  have hg₀_u₂ : ⟪g₀, u₂⟫ = c₂ := by rw [Convex.inner_subfacetProj_left]; exact hc₂_eq x₀ (hGF₂ hx₀G)
  have hg₂_u₂ : ⟪g₂, u₂⟫ = c₂ := by rw [Convex.inner_subfacetProj_left]; exact hc₂_eq y₂ hy₂_F₂
  have hg₁_us : ⟪g₁, us⟫ = cs := by
    rw [Convex.inner_subfacetProj_left]; exact hcs_eq y₁ (hG_Fs x₀ hx₀G).1
  have hng₂_us : ⟪-g₂, us⟫ = cs := by
    have himg : -g₂ = π (x₀ - τ₂) := by
      dsimp only [g₂, y₂]
      rw [← map_neg, show -(τ₂ - x₀) = x₀ - τ₂ by abel]
    rw [himg, Convex.inner_subfacetProj_left]
    exact hcs_eq (x₀ - τ₂) (hG_Fs x₀ hx₀G).2
  have hQ_le_u₁ : ∀ q ∈ Q, ⟪q, u₁⟫ ≤ c₁ := by
    rintro _ ⟨a, haA, rfl⟩
    rw [Convex.inner_subfacetProj_left]
    exact hc₁_eq x₀ (hGF₁ hx₀G) ▸ (hξ₁_mem (hGF₁ hx₀G)).2 a haA
  have hQ_le_u₂ : ∀ q ∈ Q, ⟪q, u₂⟫ ≤ c₂ := by
    rintro _ ⟨a, haA, rfl⟩
    rw [Convex.inner_subfacetProj_left]
    exact hc₂_eq x₀ (hGF₂ hx₀G) ▸ (hξ₂_mem (hGF₂ hx₀G)).2 a haA
  have hQ_le_us : ∀ q ∈ Q, ⟪q, us⟫ ≤ cs := by
    rintro _ ⟨a, haA, rfl⟩
    rw [Convex.inner_subfacetProj_left]
    exact hcs_eq y₁ (hG_Fs x₀ hx₀G).1 ▸ (hξs_mem (hG_Fs x₀ hx₀G).1).2 a haA
  have hQ_eq_e₁_iff (q : V) (hqQ : q ∈ Q) : ⟪q, u₁⟫ = c₁ ↔ q ∈ e₁ := by
    refine ⟨fun hq ↦ ?_, ?_⟩
    · obtain ⟨a, haA, rfl⟩ := hqQ
      rw [Convex.inner_subfacetProj_left] at hq
      exact ⟨a, (facetSupportHalfspace_eq_halfspace hA hA_int hF₁ hξ₁_norm hξ₁_mem hc₁_eq).2.symm ▸
        ⟨haA, hq⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [Convex.inner_subfacetProj_left]; exact hc₁_eq a ha
  have hQ_eq_e₂_iff (q : V) (hqQ : q ∈ Q) : ⟪q, u₂⟫ = c₂ ↔ q ∈ e₂ := by
    refine ⟨fun hq ↦ ?_, ?_⟩
    · obtain ⟨a, haA, rfl⟩ := hqQ
      rw [Convex.inner_subfacetProj_left] at hq
      exact ⟨a, (facetSupportHalfspace_eq_halfspace hA hA_int hF₂ hξ₂_norm hξ₂_mem hc₂_eq).2.symm ▸
        ⟨haA, hq⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rw [Convex.inner_subfacetProj_left]; exact hc₂_eq a ha
  have hg₀_Q : g₀ ∈ Q := ⟨x₀, hG.isFace.subset hx₀G, rfl⟩
  have hg₁_Q : g₁ ∈ Q := ⟨y₁, hF₁.isFace.subset hy₁_F₁, rfl⟩
  have hg₂_Q : g₂ ∈ Q := ⟨y₂, hF₂.isFace.subset hy₂_F₂, rfl⟩
  have ht_lt_c₁ : ⟪g₂, u₁⟫ < c₁ := lt_of_le_of_ne (hQ_le_u₁ g₂ hg₂_Q) fun heq ↦ hg₂_ne_g₀ <| by
    have hg₂_e₁ : g₂ ∈ e₁ := (hQ_eq_e₁_iff g₂ hg₂_Q).mp heq
    exact Set.mem_singleton_iff.mp (he_inter ▸ ⟨hg₂_e₁, ⟨y₂, hy₂_F₂, rfl⟩⟩)
  have hg₁_lt_u₂ : ⟪g₁, u₂⟫ < c₂ := lt_of_le_of_ne (hQ_le_u₂ g₁ hg₁_Q) fun heq ↦ hg₁_ne_g₀ <| by
    have hg₁_e₂ : g₁ ∈ e₂ := (hQ_eq_e₂_iff g₁ hg₁_Q).mp heq
    exact Set.mem_singleton_iff.mp (he_inter ▸ ⟨⟨y₁, hy₁_F₁, rfl⟩, hg₁_e₂⟩)
  exact polygon_facets_le_six_of_aux_facet hV2 hQ hQ_neg h0_intQ hc₁_pos hc₂_pos hcs_pos
    hg₀_Q hg₁_Q hg₂_Q hg₁_ne_g₀ hg₂_ne_g₀ hg₀_u₁ hg₁_u₁ hg₀_u₂ hg₂_u₂ hg₁_us hng₂_us
    hQ_le_u₁ hQ_le_u₂ hQ_le_us ht_lt_c₁ hg₁_lt_u₂ (hncard_eq ▸ hbelt8)

private lemma exists_adjacent_belt_facet_and_halfspace {d : ℕ}
    {A G F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hFacSym : ∀ H : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A H → PaperLib.Convex.IsCentrallySymmetric H)
    (hG : Convex.IsSubfacet A G) (hF : Convex.IsFacet A F) (hGF : G ⊆ F) :
    ∃ F_adj : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F_adj ∧ F_adj ≠ F ∧
      facetTransVec F +ᵥ (-G) = F ∩ F_adj ∧
      Convex.IsFacet (facetTransVec F +ᵥ A) F ∧
      Convex.IsFacet (facetTransVec F +ᵥ A) (facetTransVec F +ᵥ (-F_adj)) ∧
      F ≠ facetTransVec F +ᵥ (-F_adj) ∧
      G = F ∩ (facetTransVec F +ᵥ (-F_adj)) ∧
      facetTransVec F +ᵥ (-F_adj) = (facetTransVec F - facetTransVec F_adj) +ᵥ F_adj := by
  let Euc := EuclideanSpace ℝ (Fin d)
  let τ : Euc := facetTransVec F
  have hF_sym : PaperLib.Convex.IsCentrallySymmetric F := hFacSym F hF
  let G' : Set Euc := τ +ᵥ (-G)
  have hG'_belt : Convex.BeltSubfacet A G G' := .step .base hF hF_sym hGF
  have hG'_sf : Convex.IsSubfacet A G' := hG'_belt.isSubfacet hA hG
  have hG'_F : G' ⊆ F := by
    conv_rhs => rw [eq_facetTransVec_vadd_neg hF_sym]
    exact Set.vadd_set_mono (Set.neg_subset_neg.mpr hGF)
  obtain ⟨Fa, Fb, hFa, hFb, hFab_ne, hG'_inter, _, _, huniq⟩ :=
    hG'_sf.diamond_property hA hA_int
  obtain ⟨F_adj, hF_adj, hne_adj, hG'_eq⟩ :
      ∃ F_adj : Set Euc, Convex.IsFacet A F_adj ∧ F_adj ≠ F ∧ G' = F ∩ F_adj := by
    rcases huniq F hF hG'_F with rfl | rfl
    · exact ⟨Fb, hFb, hFab_ne.symm, hG'_inter⟩
    · exact ⟨Fa, hFa, hFab_ne, by rw [Set.inter_comm]; exact hG'_inter⟩
  have hF_vadd : Convex.IsFacet (τ +ᵥ A) F := by
    have h1 : Convex.IsFacet (-A) (-F) := isFacet_neg_of_isFacet' hF
    rw [hneg] at h1
    have h2 : Convex.IsFacet (τ +ᵥ A) (τ +ᵥ (-F)) := (Convex.isFacet_vadd τ A (-F)).mpr h1
    rwa [← eq_facetTransVec_vadd_neg hF_sym] at h2
  have hFadj_vadd : Convex.IsFacet (τ +ᵥ A) (τ +ᵥ (-F_adj)) := by
    have h1 : Convex.IsFacet (-A) (-F_adj) := isFacet_neg_of_isFacet' hF_adj
    rw [hneg] at h1
    exact (Convex.isFacet_vadd τ A (-F_adj)).mpr h1
  have hne_tilde : F ≠ τ +ᵥ (-F_adj) := by
    intro heq
    rw [eq_facetTransVec_vadd_neg hF_sym] at heq
    have hneg_eq : (-F : Set Euc) = -F_adj := by
      have h1 := congrArg ((-τ) +ᵥ ·) heq
      dsimp only [τ] at h1
      simpa [vadd_vadd] using h1
    exact hne_adj (by simpa using congrArg Neg.neg hneg_eq.symm)
  have hG_inter_tilde : G = F ∩ (τ +ᵥ (-F_adj)) := by
    ext x
    simp only [Set.mem_inter_iff]
    have hmem_F_iff (z : Euc) : z ∈ F ↔ τ - z ∈ F :=
      ⟨fun hz ↦ facetTransVec_sub_mem hF_sym hz, fun hz ↦ by
        have h1 := facetTransVec_sub_mem hF_sym hz
        dsimp only [τ] at h1
        simpa [sub_sub_cancel] using h1⟩
    have hmem_tilde_iff (z : Euc) : z ∈ τ +ᵥ (-F_adj) ↔ τ - z ∈ F_adj := by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
      rw [show -(-τ + z) = τ - z by abel]
    have hmem_G_iff (z : Euc) : z ∈ G ↔ τ - z ∈ G' := by
      simp only [G', Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
      rw [show -(-τ + (τ - z)) = z by abel]
    rw [hmem_G_iff, hG'_eq, Set.mem_inter_iff, ← hmem_F_iff, ← hmem_tilde_iff]
  have hshift_eq : τ +ᵥ (-F_adj) = (τ - facetTransVec F_adj) +ᵥ F_adj := by
    have hsym_adj := hFacSym F_adj hF_adj
    rw [← neg_facetTransVec_vadd_eq_neg hsym_adj, vadd_vadd, sub_eq_add_neg]
  exact ⟨F_adj, hF_adj, hne_adj, hG'_eq, hF_vadd, hFadj_vadd, hne_tilde, hG_inter_tilde,
    hshift_eq⟩

/-- **Lemma 6.5 (Figures 6.3 and 6.4)**:
Let `A ⊆ ℝ^d` be an origin-symmetric convex polytope (`-A = A`) with nonempty interior whose facets
are all centrally symmetric, and let `G = F₁ ∩ F₂` be a subfacet of `A` where two facets `F₁, F₂`
meet such that `8 ≤ (Convex.belt A G).ncard`. Let `τ₁ = facetTransVec F₁`, `τ₂ = facetTransVec F₂`,
and `M = (τ₁ +ᵥ A) ∩ (τ₂ +ᵥ A)`. Then:
1. `M` is a convex polytope with nonempty interior;
2. `G` is a subfacet of `M`; and
3. If `F₀ ≠ F₁` and `F₃ ≠ F₂` are the unique facets of `A` satisfying `τ₁ +ᵥ (-G) = F₁ ∩ F₀` and
   `τ₂ +ᵥ (-G) = F₂ ∩ F₃`, then there exist distinct facets `M₁ ≠ M₂` of `M` with `G = M₁ ∩ M₂`
   whose supporting halfspaces equal `N₁⁻ = facetSupportHalfspace (τ₁ +ᵥ A) (τ₁ +ᵥ (-F₀))` and
   `N₂⁻ = facetSupportHalfspace (τ₂ +ᵥ A) (τ₂ +ᵥ (-F₃))`. -/
theorem subfacet_intersection_polytope_of_eight_le_belt {d : ℕ}
    {A G F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hA : Convex.IsPolytope A) (hA_int : (interior A).Nonempty) (hneg : -A = A)
    (hFacSym : ∀ F : Set (EuclideanSpace ℝ (Fin d)),
      Convex.IsFacet A F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : Convex.IsSubfacet A G) (hF₁ : Convex.IsFacet A F₁) (hF₂ : Convex.IsFacet A F₂)
    (hG_eq : G = F₁ ∩ F₂)
    (hbelt8 : 8 ≤ (Convex.belt A G).ncard) :
    let τ₁ := facetTransVec F₁
    let τ₂ := facetTransVec F₂
    let M := (τ₁ +ᵥ A) ∩ (τ₂ +ᵥ A)
    Convex.IsPolytope M ∧ (interior M).Nonempty ∧ Convex.IsSubfacet M G ∧
      ∃ F₀ F₃ M₁ M₂ : Set (EuclideanSpace ℝ (Fin d)),
        Convex.IsFacet A F₀ ∧ F₀ ≠ F₁ ∧ τ₁ +ᵥ (-G) = F₁ ∩ F₀ ∧
        Convex.IsFacet A F₃ ∧ F₃ ≠ F₂ ∧ τ₂ +ᵥ (-G) = F₂ ∩ F₃ ∧
        Convex.IsFacet M M₁ ∧ Convex.IsFacet M M₂ ∧ M₁ ≠ M₂ ∧ G = M₁ ∩ M₂ ∧
        facetSupportHalfspace M M₁ = facetSupportHalfspace (τ₁ +ᵥ A) (τ₁ +ᵥ (-F₀)) ∧
        facetSupportHalfspace M M₂ = facetSupportHalfspace (τ₂ +ᵥ A) (τ₂ +ᵥ (-F₃)) := by
  let Euc := EuclideanSpace ℝ (Fin d)
  intro τ₁ τ₂ M
  have hF₁_sym : PaperLib.Convex.IsCentrallySymmetric F₁ := hFacSym F₁ hF₁
  have hF₂_sym : PaperLib.Convex.IsCentrallySymmetric F₂ := hFacSym F₂ hF₂
  have hGF₁ : G ⊆ F₁ := hG_eq ▸ Set.inter_subset_left
  have hGF₂ : G ⊆ F₂ := hG_eq ▸ Set.inter_subset_right
  -- Step 1: Nonempty interior and polytopality of `M`.
  have hm₁₂_int : (1 / 2 : ℝ) • (τ₁ - τ₂) ∈ interior A :=
    midpoint_facetTransVec_sub_mem_interior_of_eight_le_belt
      hA hA_int hneg hFacSym hG hF₁ hF₂ hG_eq hbelt8
  have hnm₁₂_int : -(1 / 2 : ℝ) • (τ₁ - τ₂) ∈ interior A := by
    have heq : A = (Homeomorph.neg Euc) '' A := by simpa [Set.image_neg_eq_neg] using hneg.symm
    rw [heq, ← (Homeomorph.neg Euc).image_interior]
    exact ⟨_, hm₁₂_int, by simp⟩
  let p_M : Euc := (1 / 2 : ℝ) • (τ₁ + τ₂)
  have hp_int1 : p_M ∈ interior (τ₁ +ᵥ A) := by
    rw [show τ₁ +ᵥ A = (Homeomorph.addLeft τ₁) '' A by
      ext z; simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add],
      ← (Homeomorph.addLeft τ₁).image_interior]
    refine ⟨-(1 / 2 : ℝ) • (τ₁ - τ₂), hnm₁₂_int, ?_⟩
    change τ₁ + -(1 / 2 : ℝ) • (τ₁ - τ₂) = (1 / 2 : ℝ) • (τ₁ + τ₂)
    module
  have hp_int2 : p_M ∈ interior (τ₂ +ᵥ A) := by
    rw [show τ₂ +ᵥ A = (Homeomorph.addLeft τ₂) '' A by
      ext z; simp only [Homeomorph.coe_addLeft, Set.mem_image, Set.mem_vadd_set, vadd_eq_add],
      ← (Homeomorph.addLeft τ₂).image_interior]
    refine ⟨(1 / 2 : ℝ) • (τ₁ - τ₂), hm₁₂_int, ?_⟩
    change τ₂ + (1 / 2 : ℝ) • (τ₁ - τ₂) = (1 / 2 : ℝ) • (τ₁ + τ₂)
    module
  have hp_M_int : p_M ∈ interior M := by
    dsimp only [M]; rw [interior_inter]; exact ⟨hp_int1, hp_int2⟩
  have hM_int : (interior M).Nonempty := ⟨p_M, hp_M_int⟩
  have hvadd_poly (v : Euc) : Convex.IsPolytope (v +ᵥ A) := by
    have himg : (AffineIsometryEquiv.vaddConst ℝ v).toAffineIsometry '' A = v +ᵥ A := by
      ext z
      simp only [Set.mem_image, AffineIsometryEquiv.coe_toAffineIsometry,
        AffineIsometryEquiv.coe_vaddConst, vadd_eq_add, Set.mem_vadd_set]
      exact ⟨fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩,
        fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, by rw [← hzy, add_comm]⟩⟩
    rw [← himg]
    exact (isPolytope_image_affineIsometry_iff _ A).mpr hA
  have hA₁_poly : Convex.IsPolytope (τ₁ +ᵥ A) := hvadd_poly τ₁
  have hA₂_poly : Convex.IsPolytope (τ₂ +ᵥ A) := hvadd_poly τ₂
  have hA₁_int : (interior (τ₁ +ᵥ A)).Nonempty := ⟨p_M, hp_int1⟩
  have hA₂_int : (interior (τ₂ +ᵥ A)).Nonempty := ⟨p_M, hp_int2⟩
  have hM_poly : Convex.IsPolytope M := by
    have hcp₁ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨⟨p_M, interior_subset hp_int1⟩, hA₁_poly⟩
    have hcp₂ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨⟨p_M, interior_subset hp_int2⟩, hA₂_poly⟩
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      ⟨⟨p_M, interior_subset hp_M_int⟩, hA₁_poly.isCompact.inter hA₂_poly.isCompact,
        hcp₁.isConvexPolyhedron.inter hcp₂.isConvexPolyhedron⟩).2
  -- Step 2: `G` is a subfacet of `M` (`G = supportFaceSet M (-ξ₁ - ξ₂)`), `M ∩ F₁ = M ∩ F₂ = G`.
  obtain ⟨ξ₁, c₁, hξ₁_norm, hξ₁_mem, _, hc₁_eq, hτ₁_ip⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₁ hF₁_sym
  obtain ⟨ξ₂, c₂, hξ₂_norm, hξ₂_mem, _, hc₂_eq, hτ₂_ip⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₂ hF₂_sym
  have hA_le_ξ₁ : ∀ a ∈ A, ⟪a, ξ₁⟫ ≤ c₁ := by
    obtain ⟨y, hy⟩ := hF₁.nonempty; exact fun a ha ↦ hc₁_eq y hy ▸ (hξ₁_mem hy).2 a ha
  have hA_le_ξ₂ : ∀ a ∈ A, ⟪a, ξ₂⟫ ≤ c₂ := by
    obtain ⟨y, hy⟩ := hF₂.nonempty; exact fun a ha ↦ hc₂_eq y hy ▸ (hξ₂_mem hy).2 a ha
  have hA₁_ge (z : Euc) (hz : z ∈ τ₁ +ᵥ A) : c₁ ≤ ⟪z, ξ₁⟫ := by
    obtain ⟨a, haA, rfl⟩ := hz
    have h1 := hA_le_ξ₁ (-a) (hneg ▸ Set.neg_mem_neg.mpr haA)
    rw [inner_neg_left] at h1
    change c₁ ≤ ⟪τ₁ + a, ξ₁⟫
    have hτ₁' : ⟪τ₁, ξ₁⟫ = 2 * c₁ := hτ₁_ip
    rw [inner_add_left, hτ₁']; linarith
  have hA₂_ge (z : Euc) (hz : z ∈ τ₂ +ᵥ A) : c₂ ≤ ⟪z, ξ₂⟫ := by
    obtain ⟨a, haA, rfl⟩ := hz
    have h1 := hA_le_ξ₂ (-a) (hneg ▸ Set.neg_mem_neg.mpr haA)
    rw [inner_neg_left] at h1
    change c₂ ≤ ⟪τ₂ + a, ξ₂⟫
    have hτ₂' : ⟪τ₂, ξ₂⟫ = 2 * c₂ := hτ₂_ip
    rw [inner_add_left, hτ₂']; linarith
  have hA₁_eq_F₁_iff (z : Euc) (hz : z ∈ τ₁ +ᵥ A) : ⟪z, ξ₁⟫ = c₁ ↔ z ∈ F₁ := by
    refine ⟨fun hzc ↦ ?_, fun hzF ↦ hc₁_eq z hzF⟩
    obtain ⟨a, haA, rfl⟩ := hz
    have hna_A : -a ∈ A := hneg ▸ Set.neg_mem_neg.mpr haA
    change ⟪τ₁ + a, ξ₁⟫ = c₁ at hzc
    have hτ₁' : ⟪τ₁, ξ₁⟫ = 2 * c₁ := hτ₁_ip
    rw [inner_add_left, hτ₁'] at hzc
    have hna_c : ⟪-a, ξ₁⟫ = c₁ := by rw [inner_neg_left]; linarith
    have hna_F₁ : -a ∈ F₁ :=
      (facetSupportHalfspace_eq_halfspace hA hA_int hF₁ hξ₁_norm hξ₁_mem hc₁_eq).2.symm ▸
        ⟨hna_A, hna_c⟩
    simpa [sub_neg_eq_add] using facetTransVec_sub_mem hF₁_sym hna_F₁
  have hA₂_eq_F₂_iff (z : Euc) (hz : z ∈ τ₂ +ᵥ A) : ⟪z, ξ₂⟫ = c₂ ↔ z ∈ F₂ := by
    refine ⟨fun hzc ↦ ?_, fun hzF ↦ hc₂_eq z hzF⟩
    obtain ⟨a, haA, rfl⟩ := hz
    have hna_A : -a ∈ A := hneg ▸ Set.neg_mem_neg.mpr haA
    change ⟪τ₂ + a, ξ₂⟫ = c₂ at hzc
    have hτ₂' : ⟪τ₂, ξ₂⟫ = 2 * c₂ := hτ₂_ip
    rw [inner_add_left, hτ₂'] at hzc
    have hna_c : ⟪-a, ξ₂⟫ = c₂ := by rw [inner_neg_left]; linarith
    have hna_F₂ : -a ∈ F₂ :=
      (facetSupportHalfspace_eq_halfspace hA hA_int hF₂ hξ₂_norm hξ₂_mem hc₂_eq).2.symm ▸
        ⟨hna_A, hna_c⟩
    simpa [sub_neg_eq_add] using facetTransVec_sub_mem hF₂_sym hna_F₂
  have hG_sub_M : G ⊆ M := fun x hxG ↦
    ⟨(eq_facetTransVec_vadd_neg hF₁_sym ▸ hGF₁ hxG) |> fun ⟨y, hy, hyx⟩ ↦
        ⟨y, hneg ▸ Set.neg_subset_neg.mpr hF₁.isFace.subset hy, hyx⟩,
      (eq_facetTransVec_vadd_neg hF₂_sym ▸ hGF₂ hxG) |> fun ⟨y, hy, hyx⟩ ↦
        ⟨y, hneg ▸ Set.neg_subset_neg.mpr hF₂.isFace.subset hy, hyx⟩⟩
  have hM_inter_F₁ : M ∩ F₁ = G := by
    refine Subset.antisymm (fun z ⟨hzM, hzF₁⟩ ↦ ?_) (Set.subset_inter hG_sub_M hGF₁)
    have hle : ⟪z, ξ₂⟫ ≤ c₂ := hA_le_ξ₂ z (hF₁.isFace.subset hzF₁)
    have hge : c₂ ≤ ⟪z, ξ₂⟫ := hA₂_ge z hzM.2
    exact hG_eq ▸ ⟨hzF₁, (hA₂_eq_F₂_iff z hzM.2).mp (le_antisymm hle hge)⟩
  have hM_inter_F₂ : M ∩ F₂ = G := by
    refine Subset.antisymm (fun z ⟨hzM, hzF₂⟩ ↦ ?_) (Set.subset_inter hG_sub_M hGF₂)
    have hle : ⟪z, ξ₁⟫ ≤ c₁ := hA_le_ξ₁ z (hF₂.isFace.subset hzF₂)
    have hge : c₁ ≤ ⟪z, ξ₁⟫ := hA₁_ge z hzM.1
    exact hG_eq ▸ ⟨(hA₁_eq_F₁_iff z hzM.1).mp (le_antisymm hle hge), hzF₂⟩
  have hG_supp_M : G = Convex.supportFaceSet M (-ξ₁ - ξ₂) := by
    obtain ⟨x₀G, hx₀G⟩ := hG.nonempty
    ext z
    simp only [Convex.mem_supportFaceSet_iff]
    constructor
    · intro hzG
      refine ⟨hG_sub_M hzG, fun w hwM ↦ ?_⟩
      rw [inner_sub_right, inner_neg_right, inner_sub_right, inner_neg_right,
        hc₁_eq z (hGF₁ hzG), hc₂_eq z (hGF₂ hzG)]
      linarith [hA₁_ge w hwM.1, hA₂_ge w hwM.2]
    · rintro ⟨hzM, hmax⟩
      have hge := hmax x₀G (hG_sub_M hx₀G)
      rw [inner_sub_right, inner_neg_right, inner_sub_right, inner_neg_right,
        hc₁_eq x₀G (hGF₁ hx₀G), hc₂_eq x₀G (hGF₂ hx₀G)] at hge
      have h1 := hA₁_ge z hzM.1
      have h2 := hA₂_ge z hzM.2
      exact hG_eq ▸ ⟨(hA₁_eq_F₁_iff z hzM.1).mp (by linarith),
        (hA₂_eq_F₂_iff z hzM.2).mp (by linarith)⟩
  have hG_M : Convex.IsSubfacet M G := by
    refine ⟨hG_supp_M ▸ Convex.isFace_supportFaceSet M (-ξ₁ - ξ₂), hG.nonempty, ?_⟩
    have h1 := hG.affineDim_add_two
    have hdimA : Convex.affineDim A = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hA_int, finrank_top,
        finrank_euclideanSpace_fin]
    have hdimM : Convex.affineDim M = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hM_int, finrank_top,
        finrank_euclideanSpace_fin]
    omega
  -- Step 3: Identify the two facets of `M` meeting at `G` and their support halfspaces `N₁⁻, N₂⁻`.
  obtain ⟨F₀, hF₀, hF₀_ne, hG₁'_eq, hF₁_A₁, hFt₁_A₁, hne_t₁, hG_eq_t₁, _⟩ :=
    exists_adjacent_belt_facet_and_halfspace hA hA_int hneg hFacSym hG hF₁ hGF₁
  obtain ⟨F₃, hF₃, hF₃_ne, hG₂'_eq, hF₂_A₂, hFt₂_A₂, hne_t₂, hG_eq_t₂, _⟩ :=
    exists_adjacent_belt_facet_and_halfspace hA hA_int hneg hFacSym hG hF₂ hGF₂
  let Ft₁ : Set Euc := τ₁ +ᵥ (-F₀)
  let Ft₂ : Set Euc := τ₂ +ᵥ (-F₃)
  have hG_A₁ : Convex.IsSubfacet (τ₁ +ᵥ A) G := by
    refine ⟨hG_eq_t₁ ▸ hF₁_A₁.isFace.inter hFt₁_A₁.isFace, hG.nonempty, ?_⟩
    have h1 := hG.affineDim_add_two
    have hdimA : Convex.affineDim A = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hA_int, finrank_top,
        finrank_euclideanSpace_fin]
    have hdimA₁ : Convex.affineDim (τ₁ +ᵥ A) = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hA₁_int, finrank_top,
        finrank_euclideanSpace_fin]
    omega
  have hG_A₂ : Convex.IsSubfacet (τ₂ +ᵥ A) G := by
    refine ⟨hG_eq_t₂ ▸ hF₂_A₂.isFace.inter hFt₂_A₂.isFace, hG.nonempty, ?_⟩
    have h1 := hG.affineDim_add_two
    have hdimA : Convex.affineDim A = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hA_int, finrank_top,
        finrank_euclideanSpace_fin]
    have hdimA₂ : Convex.affineDim (τ₂ +ᵥ A) = d := by
      rw [Convex.affineDim_def, vectorSpan_eq_top_of_nonempty_interior hA₂_int, finrank_top,
        finrank_euclideanSpace_fin]
    omega
  obtain ⟨ξ₀, c₀, hξ₀_norm, hξ₀_mem, _, hc₀_eq, _⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₀ (hFacSym F₀ hF₀)
  obtain ⟨ξ₃, c₃, hξ₃_norm, hξ₃_mem, _, hc₃_eq, _⟩ :=
    unit_normal_facetTransVec_spec hA hA_int hneg hF₃ (hFacSym F₃ hF₃)
  obtain ⟨x₀, hx₀_rel⟩ := hG.nonempty.intrinsicInterior (hG.isPolytope hA).convex
  have hx₀G : x₀ ∈ G := intrinsicInterior_subset hx₀_rel
  have ht_half {F_t : Set Euc} {τ : Euc} {ξ : Euc} {c : ℝ}
      (hF_t : Convex.IsFacet A F_t) (hξ_n : ‖ξ‖ = 1) (hξ_m : ξ ∈ Convex.normalCone A F_t)
      (hc_t : ∀ y ∈ F_t, ⟪y, ξ⟫ = c) (hA_t : Convex.IsPolytope (τ +ᵥ A))
      (hint_t : (interior (τ +ᵥ A)).Nonempty) (hFt : Convex.IsFacet (τ +ᵥ A) (τ +ᵥ (-F_t)))
      (hx₀_Ft : x₀ ∈ τ +ᵥ (-F_t)) :
      -ξ ∈ Convex.normalCone (τ +ᵥ A) (τ +ᵥ (-F_t)) ∧
      (∀ y ∈ τ +ᵥ (-F_t), ⟪y, -ξ⟫ = ⟪x₀, -ξ⟫) ∧
      facetSupportHalfspace (τ +ᵥ A) (τ +ᵥ (-F_t)) = {z : Euc | ⟪z, -ξ⟫ ≤ ⟪x₀, -ξ⟫} := by
    obtain ⟨y_t, hy_t⟩ := hF_t.nonempty
    have hA_le_t : ∀ a ∈ A, ⟪a, ξ⟫ ≤ c := fun a ha ↦ hc_t y_t hy_t ▸ (hξ_m hy_t).2 a ha
    have hval (y : Euc) (hy : y ∈ τ +ᵥ (-F_t)) : ⟪y, -ξ⟫ = c - ⟪τ, ξ⟫ := by
      obtain ⟨w, hw, rfl⟩ := hy
      have hnw : -w ∈ F_t := Set.mem_neg.mp hw
      change ⟪τ + w, -ξ⟫ = c - ⟪τ, ξ⟫
      have h1 := hc_t (-w) hnw
      rw [inner_neg_left] at h1
      rw [inner_add_left, inner_neg_right, inner_neg_right]
      linarith
    have hle_all (z : Euc) (hz : z ∈ τ +ᵥ A) : ⟪z, -ξ⟫ ≤ c - ⟪τ, ξ⟫ := by
      obtain ⟨a, haA, rfl⟩ := hz
      have hna : -a ∈ A := hneg ▸ Set.neg_mem_neg.mpr haA
      change ⟪τ + a, -ξ⟫ ≤ c - ⟪τ, ξ⟫
      have h1 := hA_le_t (-a) hna
      rw [inner_neg_left] at h1
      rw [inner_add_left, inner_neg_right, inner_neg_right]
      linarith
    have hval_x₀ : ∀ y ∈ τ +ᵥ (-F_t), ⟪y, -ξ⟫ = ⟪x₀, -ξ⟫ := fun y hy ↦
      (hval y hy).trans (hval x₀ hx₀_Ft).symm
    have hnc : -ξ ∈ Convex.normalCone (τ +ᵥ A) (τ +ᵥ (-F_t)) :=
      (Convex.mem_normalCone_iff_forall hFt.isFace.subset).mpr fun y hy z hz ↦
        (hle_all z hz).trans_eq (hval y hy).symm
    exact ⟨hnc, hval_x₀,
      (facetSupportHalfspace_eq_halfspace hA_t hint_t hFt (by rwa [norm_neg]) hnc hval_x₀).1⟩
  obtain ⟨_, _, hN₁_eq⟩ := ht_half hF₀ hξ₀_norm hξ₀_mem hc₀_eq hA₁_poly hA₁_int hFt₁_A₁
    (hG_eq_t₁ ▸ hx₀G).2
  obtain ⟨_, _, hN₂_eq⟩ := ht_half hF₃ hξ₃_norm hξ₃_mem hc₃_eq hA₂_poly hA₂_int hFt₂_A₂
    (hG_eq_t₂ ▸ hx₀G).2
  have hH₁_eq : facetSupportHalfspace (τ₁ +ᵥ A) F₁ = {z : Euc | ⟪z, -ξ₁⟫ ≤ -c₁} := by
    have hnc1 : -ξ₁ ∈ Convex.normalCone (τ₁ +ᵥ A) F₁ :=
      (Convex.mem_normalCone_iff_forall hF₁_A₁.isFace.subset).mpr fun y hy z hz ↦ by
        rw [inner_neg_right, inner_neg_right, neg_le_neg_iff, hc₁_eq y hy]
        exact hA₁_ge z hz
    exact (facetSupportHalfspace_eq_halfspace hA₁_poly hA₁_int hF₁_A₁ (by rwa [norm_neg]) hnc1
      (fun y hy ↦ by rw [inner_neg_right, hc₁_eq y hy])).1
  have hH₂_eq : facetSupportHalfspace (τ₂ +ᵥ A) F₂ = {z : Euc | ⟪z, -ξ₂⟫ ≤ -c₂} := by
    have hnc2 : -ξ₂ ∈ Convex.normalCone (τ₂ +ᵥ A) F₂ :=
      (Convex.mem_normalCone_iff_forall hF₂_A₂.isFace.subset).mpr fun y hy z hz ↦ by
        rw [inner_neg_right, inner_neg_right, neg_le_neg_iff, hc₂_eq y hy]
        exact hA₂_ge z hz
    exact (facetSupportHalfspace_eq_halfspace hA₂_poly hA₂_int hF₂_A₂ (by rwa [norm_neg]) hnc2
      (fun y hy ↦ by rw [inner_neg_right, hc₂_eq y hy])).1
  obtain ⟨V₁, hV₁_open, hx₀_V₁, hV₁_sub⟩ :=
    exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet
      hA₁_poly hA₁_int hG_A₁ hF₁_A₁ hFt₁_A₁ hne_t₁ hG_eq_t₁ isCompact_singleton
      (Set.singleton_subset_iff.mpr hx₀_rel)
  obtain ⟨V₂, hV₂_open, hx₀_V₂, hV₂_sub⟩ :=
    exists_open_nhds_inter_facetSupportHalfspaces_subset_of_isSubfacet
      hA₂_poly hA₂_int hG_A₂ hF₂_A₂ hFt₂_A₂ hne_t₂ hG_eq_t₂ isCompact_singleton
      (Set.singleton_subset_iff.mpr hx₀_rel)
  let V₀ : Set Euc := V₁ ∩ V₂
  have hV₀_open : IsOpen V₀ := hV₁_open.inter hV₂_open
  have hx₀_V₀ : x₀ ∈ V₀ := ⟨hx₀_V₁ rfl, hx₀_V₂ rfl⟩
  let K₁ : Set Euc := Convex.supportFaceSet M (-ξ₀)
  let K₂ : Set Euc := Convex.supportFaceSet M (-ξ₃)
  have hK_ne_M {ξ : Euc} (hξ_n : ‖ξ‖ = 1) : Convex.supportFaceSet M (-ξ) ≠ M := by
    intro heq
    have hp_K : p_M ∈ Convex.supportFaceSet M (-ξ) := heq.symm ▸ interior_subset hp_M_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p_M hp_M_int
    have hpt : p_M + (r / 2) • (-ξ) ∈ M := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, hξ_n, mul_one,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    have hle := (Convex.mem_supportFaceSet_iff.mp hp_K).2 _ hpt
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_neg, hξ_n] at hle
    linarith [half_pos hr]
  obtain ⟨Ma, Mb, hMa, hMb, hMab_ne, hGM_eq, _, _, _⟩ := hG_M.diamond_property hM_poly hM_int
  have hfacet_is_K (Mk : Set Euc) (hMk : Convex.IsFacet M Mk) (hGMk : G ⊆ Mk) :
      Mk = K₁ ∨ Mk = K₂ := by
    let kk : ℕ := Module.finrank ℝ (affineSpan ℝ Mk).direction
    obtain ⟨ιk, hιk_range⟩ := exists_affineIsometry_affineSubspace (affineSpan ℝ Mk)
      (hMk.nonempty.mono (subset_affineSpan ℝ Mk)) (rfl : Module.finrank ℝ _ = kk)
    have hMk_sub : Mk ⊆ Set.range ιk := hιk_range.symm ▸ subset_affineSpan ℝ Mk
    have hMk_poly : Convex.IsPolytope Mk := hM_poly.of_isFace hMk.isFace
    have hΩk_int : (interior (ιk ⁻¹' Mk)).Nonempty := by
      have hrel : (intrinsicInterior ℝ Mk).Nonempty :=
        hMk.nonempty.intrinsicInterior hMk_poly.convex
      rw [← (preimage_intrinsicInterior_eq_interior ιk hιk_range).2] at hrel
      exact hrel.of_image
    obtain ⟨y_in, hy_in⟩ := hΩk_int
    obtain ⟨y_x₀, hy_x₀_eq⟩ := hMk_sub (hGMk hx₀G)
    have hy_x₀_mem : y_x₀ ∈ ιk ⁻¹' Mk := by change ιk y_x₀ ∈ Mk; rw [hy_x₀_eq]; exact hGMk hx₀G
    have hcont : Continuous (fun ε : ℝ ↦ ιk ((1 - ε) • y_x₀ + ε • y_in)) :=
      ιk.continuous.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hev_V₀ : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ιk ((1 - ε) • y_x₀ + ε • y_in) ∈ V₀ :=
      nhdsWithin_le_nhds (hcont.tendsto' 0 x₀ (by simp [hy_x₀_eq]) (hV₀_open.mem_nhds hx₀_V₀))
    have hev_lt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)
    obtain ⟨ε, ⟨hz_V₀, hε1⟩, hε0⟩ :=
      ((hev_V₀.and hev_lt1).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    change 0 < ε at hε0
    let zk : Euc := ιk ((1 - ε) • y_x₀ + ε • y_in)
    have hzk_rel : zk ∈ intrinsicInterior ℝ Mk := by
      rw [← (preimage_intrinsicInterior_eq_interior ιk hιk_range).2]
      refine ⟨(1 - ε) • y_x₀ + ε • y_in, ?_, rfl⟩
      exact (hMk_poly.convex.affine_preimage ιk.toAffineMap).combo_self_interior_mem_interior
        hy_x₀_mem hy_in (sub_nonneg.mpr hε1.le) hε0 (sub_add_cancel 1 ε)
    have hzk_Mk : zk ∈ Mk := intrinsicInterior_subset hzk_rel
    have hzk_M : zk ∈ M := hMk.isFace.subset hzk_Mk
    have hmin_Mk : Mk = Convex.minimalFace M zk :=
      (Convex.eq_minimalFace_iff_mem_intrinsicInterior hM_poly hMk.isFace hzk_M).mpr hzk_rel
    have hzk_not_intM : zk ∉ interior M := fun hint ↦ hMk.ne <| by
      have hmin_M : M = Convex.minimalFace M zk :=
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hM_poly (Convex.isFace_self M) hzk_M).mpr
          (interior_subset_intrinsicInterior hint)
      exact hmin_Mk.trans hmin_M.symm
    have hzk_not_G : zk ∉ G := fun hzG ↦ by
      have hsub : Mk ⊆ G := hmin_Mk ▸ Convex.minimalFace_subset hG_M.isFace hzG
      have hd1 := Convex.affineDim_mono hsub
      have hd2 := hG_M.affineDim_add_two
      have hd3 : Convex.affineDim Mk + 1 = Convex.affineDim M := hMk.2.2.2
      omega
    have hlt_H₁ : ⟪zk, -ξ₁⟫ < -c₁ := by
      have hle : ⟪zk, -ξ₁⟫ ≤ -c₁ := by rw [inner_neg_right, neg_le_neg_iff]; exact hA₁_ge zk hzk_M.1
      refine lt_of_le_of_ne hle fun heq ↦ hzk_not_G ?_
      rw [inner_neg_right, neg_inj] at heq
      exact hM_inter_F₁ ▸ ⟨hzk_M, (hA₁_eq_F₁_iff zk hzk_M.1).mp heq⟩
    have hlt_H₂ : ⟪zk, -ξ₂⟫ < -c₂ := by
      have hle : ⟪zk, -ξ₂⟫ ≤ -c₂ := by rw [inner_neg_right, neg_le_neg_iff]; exact hA₂_ge zk hzk_M.2
      refine lt_of_le_of_ne hle fun heq ↦ hzk_not_G ?_
      rw [inner_neg_right, neg_inj] at heq
      exact hM_inter_F₂ ▸ ⟨hzk_M, (hA₂_eq_F₂_iff zk hzk_M.2).mp heq⟩
    have hopen_half (u : Euc) (r : ℝ) : IsOpen {z : Euc | ⟪z, u⟫ < r} :=
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
    have hopen_int :
        (V₀ ∩ {z : Euc | ⟪z, -ξ₁⟫ < -c₁} ∩ {z : Euc | ⟪z, -ξ₂⟫ < -c₂} ∩
          {z : Euc | ⟪z, -ξ₀⟫ < ⟪x₀, -ξ₀⟫} ∩ {z : Euc | ⟪z, -ξ₃⟫ < ⟪x₀, -ξ₃⟫}) ⊆ interior M := by
      refine interior_maximal (fun z ⟨⟨⟨⟨hz0, hh1⟩, hh2⟩, hn1⟩, hn2⟩ ↦ ?_)
        ((((hV₀_open.inter (hopen_half _ _)).inter (hopen_half _ _)).inter
          (hopen_half _ _)).inter (hopen_half _ _))
      exact ⟨hV₁_sub ⟨⟨hz0.1,
          by rw [hH₁_eq]; exact (Set.mem_ofPred_eq.mp hh1).le⟩,
          by rw [hN₁_eq]; exact (Set.mem_ofPred_eq.mp hn1).le⟩,
        hV₂_sub ⟨⟨hz0.2,
          by rw [hH₂_eq]; exact (Set.mem_ofPred_eq.mp hh2).le⟩,
          by rw [hN₂_eq]; exact (Set.mem_ofPred_eq.mp hn2).le⟩⟩
    have hle_N₁ : ∀ w ∈ M, ⟪w, -ξ₀⟫ ≤ ⟪x₀, -ξ₀⟫ := fun w hw ↦ by
      have hmem := subset_facetSupportHalfspace (τ₁ +ᵥ A) Ft₁ hw.1
      rw [hN₁_eq] at hmem; exact hmem
    have hle_N₂ : ∀ w ∈ M, ⟪w, -ξ₃⟫ ≤ ⟪x₀, -ξ₃⟫ := fun w hw ↦ by
      have hmem := subset_facetSupportHalfspace (τ₂ +ᵥ A) Ft₂ hw.2
      rw [hN₂_eq] at hmem; exact hmem
    have hnot_both : ¬ (⟪zk, -ξ₀⟫ < ⟪x₀, -ξ₀⟫ ∧ ⟪zk, -ξ₃⟫ < ⟪x₀, -ξ₃⟫) :=
      fun ⟨hn1, hn2⟩ ↦ hzk_not_intM (hopen_int ⟨⟨⟨⟨hz_V₀, hlt_H₁⟩, hlt_H₂⟩, hn1⟩, hn2⟩)
    rcases not_and_or.mp hnot_both with hge1 | hge2
    · left
      have heq1 : ⟪zk, -ξ₀⟫ = ⟪x₀, -ξ₀⟫ := le_antisymm (hle_N₁ zk hzk_M) (not_lt.mp hge1)
      have hzk_K₁ : zk ∈ K₁ := Convex.mem_supportFaceSet_iff.mpr
        ⟨hzk_M, fun w hw ↦ heq1.symm ▸ hle_N₁ w hw⟩
      have hmin : Mk = Convex.minimalFace M zk :=
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hM_poly hMk.isFace hzk_M).mpr hzk_rel
      have hMk_K₁ : Mk ⊆ K₁ := hmin ▸ Convex.minimalFace_subset
        (Convex.isFace_supportFaceSet M (-ξ₀)) hzk_K₁
      obtain ⟨M'', hM'', hK₁_M''⟩ := Convex.exists_isFacet_superset hM_poly
        (Convex.isFace_supportFaceSet M (-ξ₀)) ⟨zk, hzk_K₁⟩ (hK_ne_M hξ₀_norm)
      have hMk_eq : Mk = M'' := eq_of_isFacet_subset_isFacet hM_poly hMk hM''
        (hMk_K₁.trans hK₁_M'')
      exact Subset.antisymm hMk_K₁ (hMk_eq ▸ hK₁_M'')
    · right
      have heq2 : ⟪zk, -ξ₃⟫ = ⟪x₀, -ξ₃⟫ := le_antisymm (hle_N₂ zk hzk_M) (not_lt.mp hge2)
      have hzk_K₂ : zk ∈ K₂ := Convex.mem_supportFaceSet_iff.mpr
        ⟨hzk_M, fun w hw ↦ heq2.symm ▸ hle_N₂ w hw⟩
      have hmin : Mk = Convex.minimalFace M zk :=
        (Convex.eq_minimalFace_iff_mem_intrinsicInterior hM_poly hMk.isFace hzk_M).mpr hzk_rel
      have hMk_K₂ : Mk ⊆ K₂ := hmin ▸ Convex.minimalFace_subset
        (Convex.isFace_supportFaceSet M (-ξ₃)) hzk_K₂
      obtain ⟨M'', hM'', hK₂_M''⟩ := Convex.exists_isFacet_superset hM_poly
        (Convex.isFace_supportFaceSet M (-ξ₃)) ⟨zk, hzk_K₂⟩ (hK_ne_M hξ₃_norm)
      have hMk_eq : Mk = M'' := eq_of_isFacet_subset_isFacet hM_poly hMk hM''
        (hMk_K₂.trans hK₂_M'')
      exact Subset.antisymm hMk_K₂ (hMk_eq ▸ hK₂_M'')
  have hK₁_half (hK₁_fac : Convex.IsFacet M K₁) :
      facetSupportHalfspace M K₁ = facetSupportHalfspace (τ₁ +ᵥ A) Ft₁ := by
    have hle_N₁ : ∀ w ∈ M, ⟪w, -ξ₀⟫ ≤ ⟪x₀, -ξ₀⟫ := fun w hw ↦ by
      have hmem := subset_facetSupportHalfspace (τ₁ +ᵥ A) Ft₁ hw.1
      rw [hN₁_eq] at hmem; exact hmem
    have hc_K₁ : ∀ y ∈ K₁, ⟪y, -ξ₀⟫ = ⟪x₀, -ξ₀⟫ := fun y hy ↦
      le_antisymm (hle_N₁ y (Convex.supportFaceSet_subset M (-ξ₀) hy))
        ((Convex.mem_supportFaceSet_iff.mp hy).2 x₀ (hG_sub_M hx₀G))
    have hnc_K₁ : -ξ₀ ∈ Convex.normalCone M K₁ :=
      (Convex.mem_normalCone_iff_forall (Convex.supportFaceSet_subset M (-ξ₀))).mpr
        fun y hy ↦ (Convex.mem_supportFaceSet_iff.mp hy).2
    rw [(facetSupportHalfspace_eq_halfspace hM_poly hM_int hK₁_fac (by rwa [norm_neg])
      hnc_K₁ hc_K₁).1, hN₁_eq]
  have hK₂_half (hK₂_fac : Convex.IsFacet M K₂) :
      facetSupportHalfspace M K₂ = facetSupportHalfspace (τ₂ +ᵥ A) Ft₂ := by
    have hle_N₂ : ∀ w ∈ M, ⟪w, -ξ₃⟫ ≤ ⟪x₀, -ξ₃⟫ := fun w hw ↦ by
      have hmem := subset_facetSupportHalfspace (τ₂ +ᵥ A) Ft₂ hw.2
      rw [hN₂_eq] at hmem; exact hmem
    have hc_K₂ : ∀ y ∈ K₂, ⟪y, -ξ₃⟫ = ⟪x₀, -ξ₃⟫ := fun y hy ↦
      le_antisymm (hle_N₂ y (Convex.supportFaceSet_subset M (-ξ₃) hy))
        ((Convex.mem_supportFaceSet_iff.mp hy).2 x₀ (hG_sub_M hx₀G))
    have hnc_K₂ : -ξ₃ ∈ Convex.normalCone M K₂ :=
      (Convex.mem_normalCone_iff_forall (Convex.supportFaceSet_subset M (-ξ₃))).mpr
        fun y hy ↦ (Convex.mem_supportFaceSet_iff.mp hy).2
    rw [(facetSupportHalfspace_eq_halfspace hM_poly hM_int hK₂_fac (by rwa [norm_neg])
      hnc_K₂ hc_K₂).1, hN₂_eq]
  refine ⟨hM_poly, hM_int, hG_M, F₀, F₃, ?_⟩
  rcases hfacet_is_K Ma hMa (hGM_eq ▸ Set.inter_subset_left) with ha1 | ha2 <;>
    rcases hfacet_is_K Mb hMb (hGM_eq ▸ Set.inter_subset_right) with hb1 | hb2
  · exact (hMab_ne (ha1.trans hb1.symm)).elim
  · refine ⟨Ma, Mb, hF₀, hF₀_ne, hG₁'_eq, hF₃, hF₃_ne, hG₂'_eq, hMa, hMb, hMab_ne, hGM_eq,
      ha1 ▸ hK₁_half (ha1 ▸ hMa), hb2 ▸ hK₂_half (hb2 ▸ hMb)⟩
  · refine ⟨Mb, Ma, hF₀, hF₀_ne, hG₁'_eq, hF₃, hF₃_ne, hG₂'_eq, hMb, hMa, hMab_ne.symm,
      by rw [Set.inter_comm]; exact hGM_eq,
      hb1 ▸ hK₁_half (hb1 ▸ hMb), ha2 ▸ hK₂_half (ha2 ▸ hMa)⟩
  · exact (hMab_ne (ha2.trans hb2.symm)).elim

end Lemma65

end Papers.arxiv_1904_12262
