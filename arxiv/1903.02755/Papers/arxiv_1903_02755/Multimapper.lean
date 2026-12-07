module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Ankita Sarkar, Nupur Kumari,
   Akash Rupela, Piyush Gupta, Balaji Krishnamurthy, "Multimapper: Data Density Sensitive
   Topological Visualization", arXiv:1903.02755 (v2), https://arxiv.org/abs/1903.02755v2, DOI:
   https://doi.org/10.1109/ICDMW.2018.00153. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import Papers.arxiv_1903_02755.CoverSlicing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith

/-!
# Handling Degeneracy via Multimapper

This module formalizes lens degeneracy under image-based refinement, one-step glued Multimapper,
general piecewise Multimapper, and global Mapper / local Multiscale Mapper stability of Multimapper
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, under standard Lean axioms.

## Main declarations

- `magnifiedSubset_subset_preimage_image`, `exists_strict_preimage_image_degeneracy`: lens
  degeneracy under image-based refinement and a concrete strict-inclusion witness on `ℝ ⊕ ℝ`.
- `preservedSubset`, `retainedIdx`, `gluedClusters`, `gluedMapper`: one-step Multimapper gluing,
  exact characterization `retainedIdx_eq_compl_iff` with concrete strict-subset counterexample
  `exists_retainedIdx_ssubset_compl`, face-poset order isomorphisms on retained and refined
  restrictions, and mixed-simplex gluing characterization `gluedMapper_mem_mixed_iff`.
- `MultimapperIdx`, `multimapperCover`, `multimapper`: general piecewise Multimapper over a cover
  of subsets with local image covers, recovery of local piece Mappers and single-piece Mapper, and
  a concrete multi-scale two-sheet witness.
- `nerveSimplicialMap_areContiguous`, `pullbackNerveSimplicialMap_areContiguous`: the
  Dey–Mémoli–Wang cover-map contiguity lemma for nerves and Mapper, stated via canonical
  `PreAbstractSimplicialComplex.AreContiguous`.
- `multimapperCoverOn`, `multimapperCoverMap`, `multimapperGlobalCoverMap_areContiguous`,
  `multimapperSimplicialMap_areContiguous`: global cover packaging of Multimapper and its global
  Mapper/nerve contiguity stability.
- `CoverOn.ofImage`, `CoverTower.ofImage`, `multimapperCoverTower`, `multimapperTower`,
  `multimapperTower_piece_faceOrderIso`, `multimapperTower_map_piece`,
  `witnessMultimapperStability_nondegenerate`: multiscale Multimapper tower, scalewise piece
  face-poset isomorphism and transition-map compatibility with local `multiscaleMapper`, and a
  non-degenerate two-sheet stability witness.

## Source correspondence

Formalizes Section `sec:multimapper`, Subsection `multi app 2` ("Handling Degeneracy via
Multimapper") of `main.tex` (`arXiv:1903.02755v2`):
- Lens degeneracy witness `exists_strict_preimage_image_degeneracy`, one-step Multimapper gluing
  (`preservedSubset`, `retainedIdx`, `gluedClusters`, `gluedMapper`, `retainedIdx_eq_compl_iff`,
  and `exists_retainedIdx_ssubset_compl`), and face-poset restriction isomorphisms.
- Definition (Multimapper): `MultimapperIdx`, `multimapperCover`, `multimapper`, local piece
  recovery (`multimapperPieceFaceOrderIso`), single-piece recovery (`multimapperUnitFaceOrderIso`),
  and the non-degenerate two-sheet witness `witnessMultimapper_nondegenerate`.
- Stability remarks (`main.tex` line 372, citing Dey–Mémoli–Wang 2016): global Mapper stability
  (`nerveSimplicialMap_areContiguous`, `pullbackNerveSimplicialMap_areContiguous`,
  `multimapperCoverOn`, `multimapperCoverMap`, `multimapperGlobalCoverMap_areContiguous`,
  `multimapperSimplicialMap_areContiguous`) and local Multiscale Mapper stability
  (`multimapperCoverTower`, `multimapperTower`, `multimapperTower_piece_faceOrderIso`,
  `multimapperTower_map_piece`, `witnessMultimapperStability_nondegenerate`).
-/

public section

namespace Papers.arxiv_1903_02755

universe u v v' v'' v''' w

private theorem finset_image_eq_map {α β : Type*} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (s : Finset α) :
    s.image f = s.map ⟨f, hf⟩ :=
  (Finset.map_eq_image ⟨f, hf⟩ s).symm

/-! ### Lens degeneracy and one-step Multimapper gluing -/

section GluingAndDegeneracy

/-- Image-based magnification always contains `magnifiedSubset C S` in `f ⁻¹' (f '' X̃)`. -/
theorem magnifiedSubset_subset_preimage_image {X V Z : Type*} (f : X → Z) (C : V → Set X)
    (S : Set V) : magnifiedSubset C S ⊆ f ⁻¹' (f '' magnifiedSubset C S) :=
  Set.subset_preimage_image f (magnifiedSubset C S)

/-- Two-sheeted continuous lens collapsing `ℝ ⊕ ℝ` onto `ℝ`. -/
def twoSheetLens : ℝ ⊕ ℝ → ℝ := Sum.elim id id

theorem twoSheetLens_def : twoSheetLens = Sum.elim id id := by rfl

@[simp] theorem twoSheetLens_inl (x : ℝ) : twoSheetLens (Sum.inl x) = x := by rfl
@[simp] theorem twoSheetLens_inr (y : ℝ) : twoSheetLens (Sum.inr y) = y := by rfl

theorem twoSheetLens_continuous : Continuous twoSheetLens := continuous_id.sumElim continuous_id

private theorem not_joined_twoSheet (x y : ℝ) :
    ¬ Joined (Sum.inl x : ℝ ⊕ ℝ) (Sum.inr y : ℝ ⊕ ℝ) := by
  rintro ⟨γ⟩
  have hconn : IsPreconnected (Set.range γ) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image γ γ.continuous.continuousOn
  obtain ⟨z, hz⟩ := hconn.subset_isClopen isClopen_range_inl
    ⟨Sum.inl x, ⟨0, γ.source⟩, ⟨x, rfl⟩⟩ ⟨1, γ.target⟩
  exact Sum.inl_ne_inr hz

/-- Concrete witness of lens degeneracy: for the continuous two-sheeted lens `twoSheetLens` on
`ℝ ⊕ ℝ` and a two-bin open cover `U` of `ℝ`, magnifying a left-sheet node strictly enlarges `X̃`
under `f ⁻¹' (f '' X̃)` by pulling in the distant right-sheet component. -/
theorem exists_strict_preimage_image_degeneracy :
    ∃ (U : Fin 2 → Set ℝ) (S : Set (PullbackIdx twoSheetLens U)),
      IsOpenCover U ∧
        magnifiedSubset (pullbackCover twoSheetLens U) S ⊂
          twoSheetLens ⁻¹' (twoSheetLens ''
            magnifiedSubset (pullbackCover twoSheetLens U) S) := by
  let U : Fin 2 → Set ℝ := ![Set.Iio (1 : ℝ), Set.Ioi (-1 : ℝ)]
  have hU_open : IsOpenCover U := by
    rw [isOpenCover_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact isOpen_Iio
      · exact isOpen_Ioi
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases lt_or_ge x (1 : ℝ) with hx | hx
      · exact ⟨0, hx⟩
      · exact ⟨1, by change (-1 : ℝ) < x; linarith⟩
  have hin0 : (Sum.inl (0 : ℝ) : ℝ ⊕ ℝ) ∈ twoSheetLens ⁻¹' U 0 := by
    change (0 : ℝ) < 1; norm_num
  let v0L : PullbackIdx twoSheetLens U := ⟨0, pathComponentMk ⟨Sum.inl 0, hin0⟩⟩
  refine ⟨U, {v0L}, hU_open, magnifiedSubset_subset_preimage_image _ _ _, fun hsub ↦ ?_⟩
  have hinL : (Sum.inl 0 : ℝ ⊕ ℝ) ∈
      magnifiedSubset (pullbackCover twoSheetLens U) {v0L} := by
    refine mem_magnifiedSubset_iff.mpr ⟨v0L, rfl, ?_⟩
    rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
    exact mem_pathComponentIn_self hin0
  have hinR_pre : (Sum.inr 0 : ℝ ⊕ ℝ) ∈ twoSheetLens ⁻¹' (twoSheetLens ''
      magnifiedSubset (pullbackCover twoSheetLens U) {v0L}) :=
    ⟨Sum.inl 0, hinL, rfl⟩
  obtain ⟨w, hwS, hw⟩ := mem_magnifiedSubset_iff.mp (hsub hinR_pre)
  rw [Set.mem_singleton_iff.mp hwS, pullbackCover_apply,
    pathComponentSet_eq_pathComponentIn] at hw
  exact not_joined_twoSheet 0 0 hw.joined

/-- Data region `X' = X \ X̃` preserved at the original scale. -/
def preservedSubset {X V : Type*} (C : V → Set X) (S : Set V) : Set X :=
  (magnifiedSubset C S)ᶜ

theorem preservedSubset_def {X V : Type*} (C : V → Set X) (S : Set V) :
    preservedSubset C S = (magnifiedSubset C S)ᶜ := by rfl

@[simp] theorem mem_preservedSubset_iff {X V : Type*} {C : V → Set X} {S : Set V} {x : X} :
    x ∈ preservedSubset C S ↔ x ∉ magnifiedSubset C S := by rfl

/-- Retained node set `C' = {v | (C v ∩ X').Nonempty}` whose clusters are not contained in `X̃`. -/
def retainedIdx {X V : Type*} (C : V → Set X) (S : Set V) : Set V :=
  {v : V | (C v ∩ preservedSubset C S).Nonempty}

theorem retainedIdx_def {X V : Type*} (C : V → Set X) (S : Set V) :
    retainedIdx C S = {v : V | (C v ∩ preservedSubset C S).Nonempty} := by rfl

@[simp] theorem mem_retainedIdx_iff {X V : Type*} {C : V → Set X} {S : Set V} {v : V} :
    v ∈ retainedIdx C S ↔ (C v ∩ preservedSubset C S).Nonempty := by rfl

/-- Glued cluster family `Ĉ = C' ⊔ C̃` combining retained coarse clusters and new fine clusters. -/
def gluedClusters {X V W : Type*} (C : V → Set X) (S : Set V) (Ctilde : W → Set X) :
    ↥(retainedIdx C S) ⊕ W → Set X :=
  Sum.elim (fun v ↦ C v.1) Ctilde

theorem gluedClusters_def {X V W : Type*} (C : V → Set X) (S : Set V) (Ctilde : W → Set X) :
    gluedClusters C S Ctilde = Sum.elim (fun v ↦ C v.1) Ctilde := by rfl

@[simp] theorem gluedClusters_inl {X V W : Type*} (C : V → Set X) (S : Set V)
    (Ctilde : W → Set X) (v : ↥(retainedIdx C S)) :
    gluedClusters C S Ctilde (Sum.inl v) = C v.1 := by rfl

@[simp] theorem gluedClusters_inr {X V W : Type*} (C : V → Set X) (S : Set V)
    (Ctilde : W → Set X) (w : W) :
    gluedClusters C S Ctilde (Sum.inr w) = Ctilde w := by rfl

theorem gluedClusters_nonempty {X V W : Type*} (C : V → Set X) (S : Set V) (Ctilde : W → Set X)
    (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty) :
    ∀ u : ↥(retainedIdx C S) ⊕ W, (gluedClusters C S Ctilde u).Nonempty
  | Sum.inl v => hC_ne v.1
  | Sum.inr w => hCt_ne w

/-- One-step glued Multimapper `M̂ = N(Ĉ)` on `↥(retainedIdx C S) ⊕ W`. -/
def gluedMapper {X V W : Type*} (C : V → Set X) (S : Set V) (Ctilde : W → Set X)
    (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty) :
    AbstractSimplicialComplex (↥(retainedIdx C S) ⊕ W) :=
  coverNerve (gluedClusters C S Ctilde) (gluedClusters_nonempty C S Ctilde hC_ne hCt_ne)

theorem gluedMapper_def {X V W : Type*} (C : V → Set X) (S : Set V) (Ctilde : W → Set X)
    (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty) :
    gluedMapper C S Ctilde hC_ne hCt_ne =
      coverNerve (gluedClusters C S Ctilde) (gluedClusters_nonempty C S Ctilde hC_ne hCt_ne) := by
  rfl

@[simp] theorem mem_gluedMapper_iff {X V W : Type*} {C : V → Set X} {S : Set V}
    {Ctilde : W → Set X} {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    {σ : Finset (↥(retainedIdx C S) ⊕ W)} :
    σ ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      σ.Nonempty ∧ (⋂ u ∈ σ, gluedClusters C S Ctilde u).Nonempty := by
  rw [gluedMapper_def, mem_coverNerve_iff]

/-- Retained clusters cover the preserved complement `X' = X \ X̃`. -/
theorem preservedSubset_subset_iUnion_retained {X V : Type*} {C : V → Set X}
    (hC_cov : ⋃ v, C v = Set.univ) (S : Set V) :
    preservedSubset C S ⊆ ⋃ v : ↥(retainedIdx C S), C v.1 := by
  intro x hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hC_cov ▸ Set.mem_univ x)
  exact Set.mem_iUnion.mpr ⟨⟨v, mem_retainedIdx_iff.mpr ⟨x, hv, hx⟩⟩, hv⟩

/-- The glued cluster family `Ĉ = C' ∪ C̃` covers the whole space `X`. -/
theorem iUnion_gluedClusters_eq_univ {X V W : Type*} {C : V → Set X} {S : Set V}
    {Ctilde : W → Set X} (hC_cov : ⋃ v, C v = Set.univ)
    (hCt_eq : ⋃ w, Ctilde w = magnifiedSubset C S) :
    ⋃ u : ↥(retainedIdx C S) ⊕ W, gluedClusters C S Ctilde u = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : x ∈ magnifiedSubset C S
  · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hCt_eq.symm ▸ hx)
    exact ⟨Sum.inr w, hw⟩
  · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (preservedSubset_subset_iUnion_retained hC_cov S hx)
    exact ⟨Sum.inl v, hv⟩

/-- Every node `w ∈ S` selected for magnification is discarded from `retainedIdx C S`. -/
theorem retainedIdx_subset_compl {X V : Type*} (C : V → Set X) (S : Set V) :
    retainedIdx C S ⊆ Sᶜ := by
  intro v hv hvS
  obtain ⟨x, hxC, hxP⟩ := mem_retainedIdx_iff.mp hv
  exact mem_preservedSubset_iff.mp hxP (mem_magnifiedSubset_iff.mpr ⟨v, hvS, hxC⟩)

/-- `retainedIdx C S` equals `Sᶜ` if and only if no unselected node `v ∉ S` has its cluster
contained entirely inside `magnifiedSubset C S`. -/
theorem retainedIdx_eq_compl_iff {X V : Type*} (C : V → Set X) (S : Set V) :
    retainedIdx C S = Sᶜ ↔ ∀ v ∉ S, ¬ (C v ⊆ magnifiedSubset C S) := by
  rw [Set.Subset.antisymm_iff, and_iff_right (retainedIdx_subset_compl C S)]
  constructor
  · intro hsub v hvS hCsub
    obtain ⟨x, hxC, hxP⟩ := mem_retainedIdx_iff.mp (hsub hvS)
    exact mem_preservedSubset_iff.mp hxP (hCsub hxC)
  · intro h v hvS
    rw [mem_retainedIdx_iff]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact h v hvS fun x hxC ↦ by_contra fun hxM ↦
      Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxC, hxM⟩

/-- Concrete three-interval open cover on `ℝ` showing that `retainedIdx C S` can be a strict
subset of `Sᶜ`: selecting `S = {0}` discards the unselected middle bin `1 ∉ S` because
`(-1, 1) ⊆ (-∞, 1) = magnifiedSubset C S`. -/
theorem exists_retainedIdx_ssubset_compl :
    ∃ (C : Fin 3 → Set ℝ) (S : Set (Fin 3)),
      IsOpenCover C ∧ (∀ i, (C i).Nonempty) ∧ (∀ i, IsPathConnected (C i)) ∧
        retainedIdx C S ⊂ Sᶜ := by
  let C : Fin 3 → Set ℝ := ![Set.Iio 1, Set.Ioo (-1) 1, Set.Ioi 0]
  refine ⟨C, {0}, isOpenCover_iff.mpr ⟨?_, ?_⟩, ?_, ?_, retainedIdx_subset_compl C {0}, ?_⟩
  · intro i
    fin_cases i
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_or_ge x 1 with hx | hx
    · exact ⟨0, hx⟩
    · exact ⟨2, by change (0 : ℝ) < x; linarith⟩
  · intro i
    fin_cases i
    · exact ⟨0, by simp [C]⟩
    · exact ⟨0, by simp [C]⟩
    · exact ⟨1, by simp [C]⟩
  · intro i
    fin_cases i
    · exact (convex_Iio 1).isPathConnected ⟨0, by simp⟩
    · exact (convex_Ioo (-1) 1).isPathConnected ⟨0, by simp⟩
    · exact (convex_Ioi 0).isPathConnected ⟨1, by simp⟩
  · intro hsub
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3))ᶜ := by decide
    obtain ⟨x, hx1, hxP⟩ := mem_retainedIdx_iff.mp (hsub h1)
    have hx0 : x ∈ C 0 := hx1.2
    exact mem_preservedSubset_iff.mp hxP (mem_magnifiedSubset_iff.mpr ⟨0, rfl, hx0⟩)

/-- Helper constructing a face-poset order isomorphism from `K.restrict (Set.range f)` to `L`
whenever an injection `f : α → β` preserves and reflects faces. -/
private noncomputable def restrictRangeFaceOrderIso {α β : Type*}
    (K : AbstractSimplicialComplex β) (L : AbstractSimplicialComplex α)
    (f : α → β) (hf : Function.Injective f)
    (hmem : ∀ σ : Finset α, σ.map ⟨f, hf⟩ ∈ K ↔ σ ∈ L) :
    TauCeti.SetLike.Face (K.restrict (Set.range f)) ≃o TauCeti.SetLike.Face L where
  toFun τ := ⟨τ.1.map (Equiv.ofInjective f hf).symm.toEmbedding, by
    classical
    have hτ := τ.2
    rw [AbstractSimplicialComplex.mem_restrict_iff,
      finset_image_eq_map Subtype.val Subtype.val_injective] at hτ
    rw [← hmem, Finset.map_map]
    have hemb : ((Equiv.ofInjective f hf).symm.toEmbedding.trans ⟨f, hf⟩) =
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y; exact Equiv.apply_ofInjective_symm hf y
    rwa [hemb]⟩
  invFun σ := ⟨σ.1.map (Equiv.ofInjective f hf).toEmbedding, by
    classical
    rw [AbstractSimplicialComplex.mem_restrict_iff,
      finset_image_eq_map Subtype.val Subtype.val_injective, Finset.map_map]
    have hemb : ((Equiv.ofInjective f hf).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) =
        ⟨f, hf⟩ := by
      ext x; rfl
    rw [hemb]
    exact (hmem σ.1).mpr σ.2⟩
  left_inv τ := Subtype.ext (by ext y; simp)
  right_inv σ := Subtype.ext (by ext x; simp)
  map_rel_iff' := fun {_ _} ↦
    (TauCeti.SetLike.face_le_iff.trans Finset.map_subset_map).trans
      TauCeti.SetLike.face_le_iff.symm

/-- Faces on retained vertices in `gluedMapper` match faces of `coverNerve C hC_ne` on
`retainedIdx C S` without decidability hypotheses. -/
theorem gluedMapper_map_inl_mem_iff {X V W : Type*} {C : V → Set X} {S : Set V}
    {Ctilde : W → Set X} {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    (σ : Finset ↥(retainedIdx C S)) :
    σ.map ⟨Sum.inl, Sum.inl_injective⟩ ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ coverNerve C hC_ne := by
  rw [mem_gluedMapper_iff, mem_coverNerve_iff, Finset.map_nonempty, Finset.map_nonempty]
  refine and_congr_right fun _ ↦ ?_
  have hinter : (⋂ u ∈ σ.map ⟨Sum.inl, Sum.inl_injective⟩, gluedClusters C S Ctilde u) =
      ⋂ v ∈ σ.map ⟨Subtype.val, Subtype.val_injective⟩, C v := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro h v ⟨u, hu, rfl⟩
      exact h (Sum.inl u) ⟨u, hu, rfl⟩
    · rintro h u ⟨v, hv, rfl⟩
      exact h v.1 ⟨v, hv, rfl⟩
  rw [hinter]

/-- Faces on retained vertices in `gluedMapper` match faces of `coverNerve C hC_ne` via
`Finset.image`. -/
theorem gluedMapper_image_inl_mem_iff {X V W : Type*} [DecidableEq V] [DecidableEq W]
    {C : V → Set X} {S : Set V} {Ctilde : W → Set X}
    {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    (σ : Finset ↥(retainedIdx C S)) :
    σ.image Sum.inl ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      σ.image Subtype.val ∈ coverNerve C hC_ne := by
  rw [finset_image_eq_map Sum.inl Sum.inl_injective,
    finset_image_eq_map Subtype.val Subtype.val_injective,
    gluedMapper_map_inl_mem_iff]

/-- Canonical face-poset order isomorphism between `gluedMapper` restricted to retained vertices
and `(coverNerve C hC_ne).restrict (retainedIdx C S)`. -/
noncomputable def gluedMapper_restrict_retained {X V W : Type*} (C : V → Set X) (S : Set V)
    (Ctilde : W → Set X) (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty) :
    TauCeti.SetLike.Face ((gluedMapper C S Ctilde hC_ne hCt_ne).restrict (Set.range Sum.inl)) ≃o
      TauCeti.SetLike.Face ((coverNerve C hC_ne).restrict (retainedIdx C S)) :=
  restrictRangeFaceOrderIso _ _ Sum.inl Sum.inl_injective fun σ ↦ by
    classical
    rw [AbstractSimplicialComplex.mem_restrict_iff,
      finset_image_eq_map Subtype.val Subtype.val_injective,
      gluedMapper_map_inl_mem_iff]

/-- When no unselected cluster lies inside `magnifiedSubset C S`, `gluedMapper` restricted to
retained vertices matches `(coverNerve C hC_ne).restrict Sᶜ` up to canonical face-poset order
isomorphism. -/
noncomputable def gluedMapper_restrict_compl {X V W : Type*} (C : V → Set X) (S : Set V)
    (Ctilde : W → Set X) (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty)
    (hno_sub : ∀ v ∉ S, ¬ (C v ⊆ magnifiedSubset C S)) :
    TauCeti.SetLike.Face ((gluedMapper C S Ctilde hC_ne hCt_ne).restrict (Set.range Sum.inl)) ≃o
      TauCeti.SetLike.Face ((coverNerve C hC_ne).restrict Sᶜ) :=
  let hEq : retainedIdx C S = Sᶜ := (retainedIdx_eq_compl_iff C S).mpr hno_sub
  let e : ↥(retainedIdx C S) ≃ ↥(Sᶜ) :=
    { toFun := fun v ↦ ⟨v.1, hEq ▸ v.2⟩
      invFun := fun v ↦ ⟨v.1, hEq.symm ▸ v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (gluedMapper_restrict_retained C S Ctilde hC_ne hCt_ne).trans
    { toFun σ := ⟨σ.1.map e.toEmbedding, by
        classical
        have hσ := σ.2
        rw [AbstractSimplicialComplex.mem_restrict_iff,
          finset_image_eq_map Subtype.val Subtype.val_injective] at hσ ⊢
        rw [Finset.map_map]
        have hemb : e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩ =
            ⟨Subtype.val, Subtype.val_injective⟩ := by ext _; rfl
        rwa [hemb]⟩
      invFun τ := ⟨τ.1.map e.symm.toEmbedding, by
        classical
        have hτ := τ.2
        rw [AbstractSimplicialComplex.mem_restrict_iff,
          finset_image_eq_map Subtype.val Subtype.val_injective] at hτ ⊢
        rw [Finset.map_map]
        have hemb : e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩ =
            ⟨Subtype.val, Subtype.val_injective⟩ := by ext _; rfl
        rwa [hemb]⟩
      left_inv σ := Subtype.ext (by ext x; simp)
      right_inv τ := Subtype.ext (by ext y; simp)
      map_rel_iff' := fun {_ _} ↦
        (TauCeti.SetLike.face_le_iff.trans Finset.map_subset_map).trans
          TauCeti.SetLike.face_le_iff.symm }

/-- Faces on refined vertices in `gluedMapper` match faces of `coverNerve Ctilde hCt_ne`. -/
theorem gluedMapper_map_inr_mem_iff {X V W : Type*} {C : V → Set X} {S : Set V}
    {Ctilde : W → Set X} {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    (τ : Finset W) :
    τ.map ⟨Sum.inr, Sum.inr_injective⟩ ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      τ ∈ coverNerve Ctilde hCt_ne := by
  rw [mem_gluedMapper_iff, mem_coverNerve_iff, Finset.map_nonempty]
  refine and_congr_right fun _ ↦ ?_
  have hinter : (⋂ u ∈ τ.map ⟨Sum.inr, Sum.inr_injective⟩, gluedClusters C S Ctilde u) =
      ⋂ w ∈ τ, Ctilde w := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h w hw
      exact h (Sum.inr w) ⟨w, hw, rfl⟩
    · rintro h u ⟨w, hw, rfl⟩
      exact h w hw
  rw [hinter]

/-- Faces on refined vertices in `gluedMapper` match faces of `coverNerve Ctilde hCt_ne` via
`Finset.image`. -/
theorem gluedMapper_image_inr_mem_iff {X V W : Type*} [DecidableEq V] [DecidableEq W]
    {C : V → Set X} {S : Set V} {Ctilde : W → Set X}
    {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    (τ : Finset W) :
    τ.image Sum.inr ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      τ ∈ coverNerve Ctilde hCt_ne := by
  rw [finset_image_eq_map Sum.inr Sum.inr_injective, gluedMapper_map_inr_mem_iff]

/-- Canonical face-poset order isomorphism between `gluedMapper` restricted to refined vertices and
`coverNerve Ctilde hCt_ne`. -/
noncomputable def gluedMapper_restrict_refined {X V W : Type*} (C : V → Set X) (S : Set V)
    (Ctilde : W → Set X) (hC_ne : ∀ v, (C v).Nonempty) (hCt_ne : ∀ w, (Ctilde w).Nonempty) :
    TauCeti.SetLike.Face ((gluedMapper C S Ctilde hC_ne hCt_ne).restrict (Set.range Sum.inr)) ≃o
      TauCeti.SetLike.Face (coverNerve Ctilde hCt_ne) :=
  restrictRangeFaceOrderIso _ _ Sum.inr Sum.inr_injective gluedMapper_map_inr_mem_iff

/-- Mixed simplices of `gluedMapper` are governed by simultaneous intersection of the retained
clusters in `σ₁` and the refined clusters in `σ₂`. -/
theorem gluedMapper_mem_mixed_iff {X V W : Type*} [DecidableEq V] [DecidableEq W]
    {C : V → Set X} {S : Set V} {Ctilde : W → Set X}
    {hC_ne : ∀ v, (C v).Nonempty} {hCt_ne : ∀ w, (Ctilde w).Nonempty}
    {σ₁ : Finset ↥(retainedIdx C S)} {σ₂ : Finset W}
    (hne : (σ₁.image Sum.inl ∪ σ₂.image Sum.inr).Nonempty) :
    σ₁.image Sum.inl ∪ σ₂.image Sum.inr ∈ gluedMapper C S Ctilde hC_ne hCt_ne ↔
      ((⋂ v ∈ σ₁, C v.1) ∩ (⋂ w ∈ σ₂, Ctilde w)).Nonempty := by
  rw [mem_gluedMapper_iff, and_iff_right hne]
  have hinter : (⋂ u ∈ σ₁.image Sum.inl ∪ σ₂.image Sum.inr, gluedClusters C S Ctilde u) =
      (⋂ v ∈ σ₁, C v.1) ∩ (⋂ w ∈ σ₂, Ctilde w) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      exact ⟨fun v hv ↦ h (Sum.inl v) (Or.inl ⟨v, hv, rfl⟩),
        fun w hw ↦ h (Sum.inr w) (Or.inr ⟨w, hw, rfl⟩)⟩
    · rintro ⟨h1, h2⟩ u (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact h1 v hv
      · exact h2 w hw
  rw [hinter]

end GluingAndDegeneracy

/-! ### General piecewise Multimapper -/

section GeneralMultimapper

section PiecewiseDefs

variable {X : Type u} {Z : Type w} {κ : Type*} [TopologicalSpace X]

/-- Vertex index type of Multimapper over pieces `Y : κ → Set X` and local image covers
`U : ∀ k, CoverOn (f '' Y k)`. -/
abbrev MultimapperIdx (f : X → Z) (Y : κ → Set X) (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    Type _ :=
  Σ k : κ, PullbackIdx (fun y : ↥(Y k) ↦ f y.1) (U k).sets

/-- Piecewise pullback cluster family `⋃_Y f|_Y^*(U_Y)` pushed forward into `X`. -/
def multimapperCover (f : X → Z) (Y : κ → Set X) (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    MultimapperIdx f Y U → Set X :=
  fun idx ↦ Subtype.val '' pullbackCover (fun y : ↥(Y idx.1) ↦ f y.1) (U idx.1).sets idx.2

theorem multimapperCover_def (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    multimapperCover f Y U = fun idx ↦
      Subtype.val '' pullbackCover (fun y : ↥(Y idx.1) ↦ f y.1) (U idx.1).sets idx.2 := by rfl

@[simp] theorem multimapperCover_apply (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (k : κ)
    (p : PullbackIdx (fun y : ↥(Y k) ↦ f y.1) (U k).sets) :
    multimapperCover f Y U ⟨k, p⟩ =
      Subtype.val '' pullbackCover (fun y : ↥(Y k) ↦ f y.1) (U k).sets p := by rfl

theorem multimapperCover_nonempty (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (idx : MultimapperIdx f Y U) :
    (multimapperCover f Y U idx).Nonempty :=
  (pullbackCover_nonempty (fun y : ↥(Y idx.1) ↦ f y.1) (U idx.1).sets idx.2).image Subtype.val

theorem multimapperCover_subset_piece (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (idx : MultimapperIdx f Y U) :
    multimapperCover f Y U idx ⊆ Y idx.1 := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

/-- When the pieces `Y k` cover `X`, `multimapperCover f Y U` covers `X`. -/
theorem iUnion_multimapperCover_eq_univ {f : X → Z} {Y : κ → Set X}
    (hY : ⋃ k, Y k = Set.univ) (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    ⋃ idx : MultimapperIdx f Y U, multimapperCover f Y U idx = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hY ▸ Set.mem_univ x)
  have hcov : IsCoverOf (Set.range fun y : ↥(Y k) ↦ f y.1) (U k).sets := by
    have hrng : (Set.range fun y : ↥(Y k) ↦ f y.1) = f '' Y k := by
      ext z; exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨x', hx', hfx⟩ ↦ ⟨⟨x', hx'⟩, hfx⟩⟩
    rw [hrng]
    exact (U k).isCoverOf
  have huniv := iUnion_pullbackCover_eq_univ hcov
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ (⟨x, hxk⟩ : ↥(Y k)))
  exact ⟨⟨k, p⟩, ⟨⟨x, hxk⟩, hp, rfl⟩⟩

/-- The Multimapper simplicial complex `M(X, {U_Y}) = N(⋃_Y f|_Y^*(U_Y))`. -/
def multimapper (f : X → Z) (Y : κ → Set X) (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    AbstractSimplicialComplex (MultimapperIdx f Y U) :=
  coverNerve (multimapperCover f Y U) (multimapperCover_nonempty f Y U)

theorem multimapper_def (f : X → Z) (Y : κ → Set X) (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    multimapper f Y U = coverNerve (multimapperCover f Y U) (multimapperCover_nonempty f Y U) := by
  rfl

@[simp] theorem mem_multimapper_iff {f : X → Z} {Y : κ → Set X}
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {σ : Finset (MultimapperIdx f Y U)} :
    σ ∈ multimapper f Y U ↔ σ.Nonempty ∧ (⋂ idx ∈ σ, multimapperCover f Y U idx).Nonempty := by
  rw [multimapper_def, mem_coverNerve_iff]

theorem multimapper_singleton_mem (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (idx : MultimapperIdx f Y U) :
    ({idx} : Finset (MultimapperIdx f Y U)) ∈ multimapper f Y U :=
  (multimapper f Y U).singleton_mem idx

/-- Over a finite piece index `[Finite κ]` with finite local pullback vertex sets, Multimapper has
finitely many vertices and faces. -/
theorem finite_multimapperIdx (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) [Finite κ]
    [∀ k, Finite (PullbackIdx (fun y : ↥(Y k) ↦ f y.1) (U k).sets)] :
    Finite (MultimapperIdx f Y U) :=
  Finite.instSigma

/-- Restricting `multimapper f Y U` to piece `k` recovers the local Mapper on `Y k`. -/
theorem mem_multimapper_piece_map_iff {f : X → Z} {Y : κ → Set X}
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} (k : κ)
    (σ : Finset (PullbackIdx (fun y : ↥(Y k) ↦ f y.1) (U k).sets)) :
    σ.map ⟨Sigma.mk k, sigma_mk_injective⟩ ∈ multimapper f Y U ↔
      σ ∈ mapper (fun y : ↥(Y k) ↦ f y.1) (U k).sets := by
  rw [mem_multimapper_iff, mem_mapper_iff, Finset.map_nonempty]
  refine and_congr_right fun ⟨p₀, hp₀⟩ ↦ ?_
  constructor
  · rintro ⟨x, hx⟩
    have hx₀ : x ∈ multimapperCover f Y U ⟨k, p₀⟩ :=
      Set.mem_iInter₂.mp hx ⟨k, p₀⟩ (Finset.mem_map_of_mem _ hp₀)
    obtain ⟨y, _, rfl⟩ := hx₀
    refine ⟨y, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
    obtain ⟨y', hy', hyval⟩ :=
      Set.mem_iInter₂.mp hx ⟨k, p⟩ (Finset.mem_map_of_mem _ hp)
    exact Subtype.val_injective hyval ▸ hy'
  · rintro ⟨y, hy⟩
    refine ⟨y.1, Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hidx
    exact ⟨y, Set.mem_iInter₂.mp hy p hp, rfl⟩

/-- Restricting `multimapper f Y U` to piece `k` via `Finset.image` recovers the local Mapper. -/
theorem mem_multimapper_piece_iff {f : X → Z} {Y : κ → Set X}
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} [DecidableEq (MultimapperIdx f Y U)] (k : κ)
    (σ : Finset (PullbackIdx (fun y : ↥(Y k) ↦ f y.1) (U k).sets)) :
    σ.image (Sigma.mk k) ∈ multimapper f Y U ↔
      σ ∈ mapper (fun y : ↥(Y k) ↦ f y.1) (U k).sets := by
  rw [finset_image_eq_map (Sigma.mk k) sigma_mk_injective, mem_multimapper_piece_map_iff]

/-- Canonical face-poset order isomorphism between `multimapper f Y U` restricted to piece `k` and
the local piece Mapper `mapper (fun y : ↥(Y k) ↦ f y.1) (U k).sets`. -/
noncomputable def multimapperPieceFaceOrderIso (f : X → Z) (Y : κ → Set X)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (k : κ) :
    TauCeti.SetLike.Face ((multimapper f Y U).restrict (Set.range (Sigma.mk k))) ≃o
      TauCeti.SetLike.Face (mapper (fun y : ↥(Y k) ↦ f y.1) (U k).sets) :=
  restrictRangeFaceOrderIso _ _ (Sigma.mk k) sigma_mk_injective (mem_multimapper_piece_map_iff k)

end PiecewiseDefs

section UnitRecovery

variable {X : Type u} {Z : Type w} [TopologicalSpace X]

private theorem joinedIn_univ_piece_iff {f : X → Z} {Y : Unit → Set X} (hY : Y () = Set.univ)
    {A : Set Z} {y₁ y₂ : ↥((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A)} :
    JoinedIn ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A) y₁.1 y₂.1 ↔
      JoinedIn (f ⁻¹' A) y₁.1.1 y₂.1.1 := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.map continuous_subtype_val, fun t ↦ hγ t⟩
  · rintro ⟨γ, hγ⟩
    let invY : X → ↥(Y ()) := fun x ↦ ⟨x, by rw [hY]; trivial⟩
    have hcont : Continuous invY := continuous_id.subtype_mk _
    exact ⟨(γ.map hcont).cast rfl rfl, fun t ↦ hγ t⟩

private noncomputable def unitPieceLift {f : X → Z} {Y : Unit → Set X} (A : Set Z) :
    PathComponentIdx ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A) → PathComponentIdx (f ⁻¹' A) :=
  fun c ↦
    let y := Function.surjInv
      (pathComponentMk_surjective ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A)) c
    pathComponentMk ⟨y.1.1, y.2⟩

private theorem unitPieceLift_mk {f : X → Z} {Y : Unit → Set X} (hY : Y () = Set.univ)
    (A : Set Z) (y : ↥((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A)) :
    unitPieceLift (f := f) (Y := Y) A (pathComponentMk y) =
      pathComponentMk ⟨y.1.1, y.2⟩ := by
  have hy := Function.surjInv_eq
    (pathComponentMk_surjective ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A)) (pathComponentMk y)
  exact pathComponentMk_eq_iff.mpr
    ((joinedIn_univ_piece_iff hY).mp (pathComponentMk_eq_iff.mp hy))

private noncomputable def unitPieceUnlift {f : X → Z} {Y : Unit → Set X}
    (hY : Y () = Set.univ) (A : Set Z) :
    PathComponentIdx (f ⁻¹' A) → PathComponentIdx ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' A) :=
  fun c ↦
    let x := Function.surjInv (pathComponentMk_surjective (f ⁻¹' A)) c
    pathComponentMk ⟨⟨x.1, by rw [hY]; trivial⟩, x.2⟩

private theorem unitPieceUnlift_mk {f : X → Z} {Y : Unit → Set X} (hY : Y () = Set.univ)
    (A : Set Z) (x : ↥(f ⁻¹' A)) :
    unitPieceUnlift (f := f) (Y := Y) hY A (pathComponentMk x) =
      pathComponentMk ⟨⟨x.1, by rw [hY]; trivial⟩, x.2⟩ := by
  have hx := Function.surjInv_eq (pathComponentMk_surjective (f ⁻¹' A)) (pathComponentMk x)
  exact pathComponentMk_eq_iff.mpr
    ((joinedIn_univ_piece_iff hY).mpr (pathComponentMk_eq_iff.mp hx))

/-- Canonical vertex bijection identifying `MultimapperIdx f Y U` over a single whole-space piece
`Y () = Set.univ` with the global `PullbackIdx f (U ()).sets`. -/
noncomputable def multimapperUnitEquiv (f : X → Z) (Y : Unit → Set X) (hY : Y () = Set.univ)
    (U : ∀ k : Unit, CoverOn.{w, v} (f '' Y k)) :
    MultimapperIdx f Y U ≃ PullbackIdx f (U ()).sets where
  toFun idx := ⟨idx.2.1, unitPieceLift (f := f) (Y := Y) ((U ()).sets idx.2.1) idx.2.2⟩
  invFun idx := ⟨(), ⟨idx.1, unitPieceUnlift (f := f) (Y := Y) hY ((U ()).sets idx.1) idx.2⟩⟩
  left_inv := by
    rintro ⟨⟨⟩, i, c⟩
    obtain ⟨y, rfl⟩ :=
      pathComponentMk_surjective ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' (U ()).sets i) c
    dsimp only
    rw [unitPieceLift_mk hY, unitPieceUnlift_mk hY]
  right_inv := by
    rintro ⟨i, c⟩
    obtain ⟨x, rfl⟩ := pathComponentMk_surjective (f ⁻¹' (U ()).sets i) c
    dsimp only
    rw [unitPieceUnlift_mk hY, unitPieceLift_mk hY]

theorem multimapperCover_eq_pullbackCover_unit (f : X → Z) (Y : Unit → Set X)
    (hY : Y () = Set.univ) (U : ∀ k : Unit, CoverOn.{w, v} (f '' Y k))
    (idx : MultimapperIdx f Y U) :
    multimapperCover f Y U idx =
      pullbackCover f (U ()).sets (multimapperUnitEquiv f Y hY U idx) := by
  rcases idx with ⟨⟨⟩, i, c⟩
  obtain ⟨y, rfl⟩ :=
    pathComponentMk_surjective ((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' (U ()).sets i) c
  have hmk : multimapperUnitEquiv f Y hY U ⟨(), ⟨i, pathComponentMk y⟩⟩ =
      ⟨i, pathComponentMk ⟨y.1.1, y.2⟩⟩ := by
    dsimp only [multimapperUnitEquiv, Equiv.coe_fn_mk]
    rw [unitPieceLift_mk hY]
  rw [hmk, multimapperCover_apply, pullbackCover_apply, pullbackCover_apply,
    pathComponentSet_eq_pathComponentIn, pathComponentSet_eq_pathComponentIn]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (joinedIn_univ_piece_iff (y₁ := y) (y₂ := ⟨z, hz.target_mem⟩) hY).mp hz
  · intro hx
    let zx : ↥((fun y : ↥(Y ()) ↦ f y.1) ⁻¹' (U ()).sets i) :=
      ⟨⟨x, by rw [hY]; trivial⟩, hx.target_mem⟩
    exact ⟨zx.1, (joinedIn_univ_piece_iff (y₁ := y) (y₂ := zx) hY).mpr hx, rfl⟩

/-- Over `κ = Unit` with `Y () = Set.univ`, `multimapper` recovers standard `mapper`. -/
theorem multimapper_unit_iff (f : X → Z) (Y : Unit → Set X) (hY : Y () = Set.univ)
    (U : ∀ k : Unit, CoverOn.{w, v} (f '' Y k)) (σ : Finset (MultimapperIdx f Y U)) :
    σ ∈ multimapper f Y U ↔
      σ.map (multimapperUnitEquiv f Y hY U).toEmbedding ∈ mapper f (U ()).sets := by
  rw [mem_multimapper_iff, mem_mapper_iff, Finset.map_nonempty]
  refine and_congr_right fun _ ↦ ?_
  have hinter : (⋂ p ∈ σ.map (multimapperUnitEquiv f Y hY U).toEmbedding,
      pullbackCover f (U ()).sets p) = ⋂ idx ∈ σ, multimapperCover f Y U idx := by
    ext x
    simp only [Set.mem_iInter, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h idx hidx
      rw [multimapperCover_eq_pullbackCover_unit f Y hY U idx]
      exact h _ ⟨idx, hidx, rfl⟩
    · rintro h p ⟨idx, hidx, rfl⟩
      rw [← multimapperCover_eq_pullbackCover_unit f Y hY U idx]
      exact h idx hidx
  rw [hinter]

/-- Canonical face-poset order isomorphism identifying `multimapper` on `(Unit, Set.univ)` with
standard `mapper`. -/
noncomputable def multimapperUnitFaceOrderIso (f : X → Z) (Y : Unit → Set X)
    (hY : Y () = Set.univ) (U : ∀ k : Unit, CoverOn.{w, v} (f '' Y k)) :
    TauCeti.SetLike.Face (multimapper f Y U) ≃o TauCeti.SetLike.Face (mapper f (U ()).sets) where
  toFun σ := ⟨σ.1.map (multimapperUnitEquiv f Y hY U).toEmbedding,
    (multimapper_unit_iff f Y hY U σ.1).mp σ.2⟩
  invFun τ := ⟨τ.1.map (multimapperUnitEquiv f Y hY U).symm.toEmbedding, by
    rw [multimapper_unit_iff f Y hY U, Finset.map_map]
    simp⟩
  left_inv σ := Subtype.ext (by ext x; simp)
  right_inv τ := Subtype.ext (by ext y; simp)
  map_rel_iff' := fun {_ _} ↦
    (TauCeti.SetLike.face_le_iff.trans Finset.map_subset_map).trans
      TauCeti.SetLike.face_le_iff.symm

end UnitRecovery

/-! ### Non-degenerate multi-scale Multimapper witness on two sheets -/

section MultimapperWitness

/-- Two-piece decomposition of `ℝ ⊕ ℝ` into its left sheet (`false`) and right sheet (`true`). -/
@[expose] def twoSheetPieces : Bool → Set (ℝ ⊕ ℝ)
  | false => Set.range Sum.inl
  | true => Set.range Sum.inr

@[simp] theorem twoSheetPieces_false : twoSheetPieces false = Set.range Sum.inl := by rfl
@[simp] theorem twoSheetPieces_true : twoSheetPieces true = Set.range Sum.inr := by rfl

theorem iUnion_twoSheetPieces : ⋃ b : Bool, twoSheetPieces b = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases x with x | y
  · exact ⟨false, x, rfl⟩
  · exact ⟨true, y, rfl⟩

/-- Fine three-bin cover of `ℝ` on the left sheet (`false`) paired with a single unshattered coarse
bin on the right sheet (`true`). -/
@[expose] def twoSheetLocalCovers : ∀ b : Bool, CoverOn (twoSheetLens '' twoSheetPieces b)
  | false =>
      ⟨Fin 3, ![Set.Iio 1, Set.Ioo (-1) 2, Set.Ioi 1], fun z _ ↦ by
        rcases lt_or_ge z 1 with hz | hz
        · exact Set.mem_iUnion.mpr ⟨0, hz⟩
        · rcases lt_or_ge z 2 with hz2 | hz2
          · exact Set.mem_iUnion.mpr ⟨1, by change -1 < z ∧ z < 2; exact ⟨by linarith, hz2⟩⟩
          · exact Set.mem_iUnion.mpr ⟨2, by change 1 < z; linarith⟩⟩
  | true => ⟨Unit, fun _ ↦ Set.univ, fun _ _ ↦ Set.mem_iUnion.mpr ⟨(), trivial⟩⟩

/-- Fine cluster `0` (`(-∞, 1)`) on the left sheet of the multi-scale Multimapper witness. -/
def witnessFineV0 : MultimapperIdx twoSheetLens twoSheetPieces twoSheetLocalCovers :=
  ⟨false, ⟨(0 : Fin 3), pathComponentMk ⟨⟨Sum.inl 0, 0, rfl⟩, by simp [twoSheetLocalCovers]⟩⟩⟩

/-- Fine cluster `1` (`(-1, 2)`) on the left sheet of the multi-scale Multimapper witness. -/
def witnessFineV1 : MultimapperIdx twoSheetLens twoSheetPieces twoSheetLocalCovers :=
  ⟨false, ⟨(1 : Fin 3), pathComponentMk ⟨⟨Sum.inl 0, 0, rfl⟩, by simp [twoSheetLocalCovers]⟩⟩⟩

/-- Fine cluster `2` (`(1, ∞)`) on the left sheet of the multi-scale Multimapper witness. -/
def witnessFineV2 : MultimapperIdx twoSheetLens twoSheetPieces twoSheetLocalCovers :=
  ⟨false, ⟨(2 : Fin 3), pathComponentMk ⟨⟨Sum.inl 2, 2, rfl⟩, by simp [twoSheetLocalCovers]⟩⟩⟩

/-- Coarse single-bin cluster on the right sheet of the multi-scale Multimapper witness. -/
def witnessCoarseW : MultimapperIdx twoSheetLens twoSheetPieces twoSheetLocalCovers :=
  ⟨true, ⟨(), pathComponentMk ⟨⟨Sum.inr 0, 0, rfl⟩, trivial⟩⟩⟩

theorem witnessFineV0_ne_witnessFineV1 : witnessFineV0 ≠ witnessFineV1 := fun h ↦ by
  injection h with _ h2
  have h01 : (0 : Fin 3) = 1 := congrArg Sigma.fst h2
  exact absurd h01 (by decide)

theorem witnessFineV1_ne_witnessFineV2 : witnessFineV1 ≠ witnessFineV2 := fun h ↦ by
  injection h with _ h2
  have h12 : (1 : Fin 3) = 2 := congrArg Sigma.fst h2
  exact absurd h12 (by decide)

theorem witnessFineV0_ne_witnessFineV2 : witnessFineV0 ≠ witnessFineV2 := fun h ↦ by
  injection h with _ h2
  have h02 : (0 : Fin 3) = 2 := congrArg Sigma.fst h2
  exact absurd h02 (by decide)

/-- Adjacent fine bins on the left sheet share an edge in `multimapper`, non-adjacent fine bins do
not share an edge, and the right sheet remains a distinct unshattered coarse component. -/
theorem witnessMultimapper_nondegenerate :
    witnessFineV0 ≠ witnessFineV1 ∧ witnessFineV1 ≠ witnessFineV2 ∧
      witnessFineV0 ≠ witnessCoarseW ∧
      Finset.cons witnessFineV0 {witnessFineV1}
          (Finset.notMem_singleton.mpr witnessFineV0_ne_witnessFineV1) ∈
        multimapper twoSheetLens twoSheetPieces twoSheetLocalCovers ∧
      Finset.cons witnessFineV1 {witnessFineV2}
          (Finset.notMem_singleton.mpr witnessFineV1_ne_witnessFineV2) ∈
        multimapper twoSheetLens twoSheetPieces twoSheetLocalCovers ∧
      Finset.cons witnessFineV0 {witnessFineV2}
          (Finset.notMem_singleton.mpr witnessFineV0_ne_witnessFineV2) ∉
        multimapper twoSheetLens twoSheetPieces twoSheetLocalCovers := by
  refine ⟨witnessFineV0_ne_witnessFineV1, witnessFineV1_ne_witnessFineV2,
    fun h ↦ Bool.false_ne_true (congrArg Sigma.fst h), ?_, ?_, ?_⟩
  · rw [mem_multimapper_iff]
    refine ⟨Finset.cons_nonempty _, ⟨Sum.inl 0, Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩⟩
    rcases Finset.mem_cons.mp hidx with rfl | hidx
    · rw [witnessFineV0, multimapperCover_apply]
      refine ⟨⟨Sum.inl 0, 0, rfl⟩, ?_, rfl⟩
      dsimp only [twoSheetLocalCovers]
      rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
      exact mem_pathComponentIn_self (by simp)
    · rw [Finset.mem_singleton.mp hidx, witnessFineV1, multimapperCover_apply]
      refine ⟨⟨Sum.inl 0, 0, rfl⟩, ?_, rfl⟩
      dsimp only [twoSheetLocalCovers]
      rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
      exact mem_pathComponentIn_self (by simp)
  · rw [mem_multimapper_iff]
    refine ⟨Finset.cons_nonempty _, ⟨Sum.inl (3 / 2), Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩⟩
    have hcont : Continuous (fun r : ℝ ↦ (⟨Sum.inl r, r, rfl⟩ : ↥(twoSheetPieces false))) :=
      continuous_inl.subtype_mk _
    rcases Finset.mem_cons.mp hidx with rfl | hidx
    · rw [witnessFineV1, multimapperCover_apply]
      refine ⟨⟨Sum.inl (3 / 2), 3 / 2, rfl⟩, ?_, rfl⟩
      dsimp only [twoSheetLocalCovers]
      rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
      have hj : JoinedIn (Set.Ioo (-1 : ℝ) 2) 0 (3 / 2) :=
        ((convex_Ioo (-1 : ℝ) 2).isPathConnected ⟨0, by norm_num⟩).joinedIn
          0 (by norm_num) (3 / 2) (by norm_num)
      obtain ⟨γ, hγ⟩ := hj
      exact ⟨γ.map hcont, fun t ↦ hγ t⟩
    · rw [Finset.mem_singleton.mp hidx, witnessFineV2, multimapperCover_apply]
      refine ⟨⟨Sum.inl (3 / 2), 3 / 2, rfl⟩, ?_, rfl⟩
      dsimp only [twoSheetLocalCovers]
      rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
      have hj : JoinedIn (Set.Ioi (1 : ℝ)) 2 (3 / 2) :=
        ((convex_Ioi (1 : ℝ)).isPathConnected ⟨2, by norm_num⟩).joinedIn
          2 (by norm_num) (3 / 2) (by norm_num)
      obtain ⟨γ, hγ⟩ := hj
      exact ⟨γ.map hcont, fun t ↦ hγ t⟩
  · rw [mem_multimapper_iff]
    rintro ⟨_, x, hx⟩
    have h0 := Set.mem_iInter₂.mp hx witnessFineV0 (Finset.mem_cons_self _ _)
    have h2 := Set.mem_iInter₂.mp hx witnessFineV2
      (Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self _)))
    rw [witnessFineV0, multimapperCover_apply] at h0
    rw [witnessFineV2, multimapperCover_apply] at h2
    obtain ⟨y0, hy0, rfl⟩ := h0
    obtain ⟨y2, hy2, hyval⟩ := h2
    have hy0' := pullbackCover_subset_preimage _ _ _ hy0
    have hy2' := pullbackCover_subset_preimage _ _ _ (Subtype.val_injective hyval ▸ hy2)
    simp only [Set.mem_preimage, twoSheetLocalCovers, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Set.mem_Iio,
      Set.mem_Ioi] at hy0' hy2'
    linarith

end MultimapperWitness

/-! ### Global Mapper stability and local Multiscale Mapper stability of Multimapper -/

section MultimapperStability

/-- **Cover-map contiguity (Dey–Mémoli–Wang, Lemma 2.1):** any two maps of covers
`ξ, ζ : CoverMap U V` induce contiguous simplicial maps on cover nerves. -/
theorem nerveSimplicialMap_areContiguous {X : Type u} {S : Set X}
    {U : CoverOn.{u, v} S} {V : CoverOn.{u, w} S} [DecidableEq V.Idx]
    (ξ ζ : CoverMap U V) :
    PreAbstractSimplicialComplex.AreContiguous (nerveMap ξ) (nerveMap ζ) := by
  intro σ hσ
  rw [mem_preCoverNerve_iff] at hσ ⊢
  obtain ⟨hne, x, hx⟩ := hσ
  refine ⟨(hne.image _).mono Finset.subset_union_left, x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [nerveMap_apply]
    exact ξ.subset i (Set.mem_iInter₂.mp hx i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [nerveMap_apply]
    exact ζ.subset i (Set.mem_iInter₂.mp hx i hi)

/-- Any two maps of covers `ξ, ζ : CoverMap U V` on `Set.range f` induce contiguous simplicial
maps on Mapper nerves via `pullbackCoverMap`. -/
theorem pullbackNerveSimplicialMap_areContiguous {X : Type u} {Z : Type w} [TopologicalSpace X]
    (f : X → Z) {U : CoverOn.{w, v} (Set.range f)} {V : CoverOn.{w, v'} (Set.range f)}
    [DecidableEq (pullbackCoverOn f V).Idx] (ξ ζ : CoverMap U V) :
    PreAbstractSimplicialComplex.AreContiguous
      (nerveMap (pullbackCoverMap f ξ)) (nerveMap (pullbackCoverMap f ζ)) :=
  nerveSimplicialMap_areContiguous (pullbackCoverMap f ξ) (pullbackCoverMap f ζ)

/-- When `⋃ k, Y k = Set.univ`, `multimapperCover f Y U` forms a global `Cover` of `X`. -/
@[expose] def multimapperCoverOn {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) : Cover.{u, max v' v u} X :=
  ⟨MultimapperIdx f Y U, multimapperCover f Y U,
    (iUnion_multimapperCover_eq_univ hY U).symm.subset⟩

theorem multimapperCoverOn_def {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    multimapperCoverOn f Y hY U =
      ⟨MultimapperIdx f Y U, multimapperCover f Y U,
        (iUnion_multimapperCover_eq_univ hY U).symm.subset⟩ := by rfl

@[simp] theorem multimapperCoverOn_sets {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) (idx : MultimapperIdx f Y U) :
    (multimapperCoverOn f Y hY U).sets idx = multimapperCover f Y U idx := by rfl

/-- `multimapper f Y U` coincides with the cover nerve of `multimapperCoverOn f Y hY U`. -/
theorem multimapper_eq_coverNerve_multimapperCoverOn {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    multimapper f Y U =
      coverNerve (multimapperCoverOn f Y hY U).sets (multimapperCover_nonempty f Y U) := by rfl

/-- As a `PreAbstractSimplicialComplex`, `multimapper f Y U` coincides with
`preCoverNerve (multimapperCoverOn f Y hY U).sets`. -/
theorem multimapper_toPreAbstractSimplicialComplex {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    (multimapper f Y U).toPreAbstractSimplicialComplex =
      preCoverNerve (multimapperCoverOn f Y hY U).sets :=
  coverNerve_toPreAbstractSimplicialComplex (multimapperCover f Y U)
    (multimapperCover_nonempty f Y U)

/-- A family of per-piece cover maps `ξ k : CoverMap (U k) (V k)` on `f '' Y k` induces a global
`CoverMap` between the Multimapper covers on `X`. -/
def multimapperCoverMap {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    (ξ : ∀ k, CoverMap (U k) (V k)) :
    CoverMap (multimapperCoverOn f Y hY U) (multimapperCoverOn f Y hY V) where
  toFun idx :=
    ⟨idx.1, ⟨ξ idx.1 idx.2.1,
      pathComponentMap (Set.preimage_mono ((ξ idx.1).subset idx.2.1)) idx.2.2⟩⟩
  subset idx := by
    rcases idx with ⟨k, ⟨i, c⟩⟩
    rw [multimapperCoverOn_sets, multimapperCoverOn_sets, multimapperCover_apply,
      multimapperCover_apply, pullbackCover_apply, pullbackCover_apply]
    exact Set.image_mono (pathComponentSet_subset_map (Set.preimage_mono ((ξ k).subset i)) c)

theorem multimapperCoverMap_def {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    (ξ : ∀ k, CoverMap (U k) (V k)) :
    ⇑(multimapperCoverMap f Y hY ξ) = fun idx ↦
      ⟨idx.1, ⟨ξ idx.1 idx.2.1,
        pathComponentMap (Set.preimage_mono ((ξ idx.1).subset idx.2.1)) idx.2.2⟩⟩ := by rfl

@[simp] theorem multimapperCoverMap_apply {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    (ξ : ∀ k, CoverMap (U k) (V k)) (k : κ) (i : (U k).Idx)
    (c : PathComponentIdx ((fun y : ↥(Y k) ↦ f y.1) ⁻¹' (U k).sets i)) :
    multimapperCoverMap f Y hY ξ ⟨k, ⟨i, c⟩⟩ =
      ⟨k, ⟨ξ k i, pathComponentMap (Set.preimage_mono ((ξ k).subset i)) c⟩⟩ := by rfl

@[simp] theorem multimapperCoverMap_id {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (U : ∀ k, CoverOn.{w, v} (f '' Y k)) :
    multimapperCoverMap f Y hY (fun k ↦ CoverMap.id (U k)) =
      CoverMap.id (multimapperCoverOn f Y hY U) := by
  have hfun : (fun k ↦ CoverMap.id (U k)) = fun k ↦ ⟨_root_.id, fun _ ↦ Set.Subset.rfl⟩ :=
    funext fun k ↦ CoverMap.id_def (U k)
  rw [hfun, CoverMap.id_def]
  ext ⟨k, ⟨i, c⟩⟩
  refine (multimapperCoverMap_apply f Y hY (fun k ↦ ⟨_root_.id, fun _ ↦ Set.Subset.rfl⟩)
    k i c).trans ?_
  change (⟨k, ⟨i, pathComponentMap (Set.Subset.refl _) c⟩⟩ : MultimapperIdx f Y U) = ⟨k, ⟨i, c⟩⟩
  rw [pathComponentMap_id]

@[simp] theorem multimapperCoverMap_comp {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    {W : ∀ k, CoverOn.{w, v'''} (f '' Y k)}
    (η : ∀ k, CoverMap (V k) (W k)) (ξ : ∀ k, CoverMap (U k) (V k)) :
    multimapperCoverMap f Y hY (fun k ↦ (η k).comp (ξ k)) =
      (multimapperCoverMap f Y hY η).comp (multimapperCoverMap f Y hY ξ) := by
  have hfun : (fun k ↦ (η k).comp (ξ k)) =
      fun k ↦ ⟨η k ∘ ξ k, fun a ↦ ((ξ k).subset a).trans ((η k).subset (ξ k a))⟩ :=
    funext fun k ↦ CoverMap.comp_def (η k) (ξ k)
  rw [hfun, CoverMap.comp_def]
  ext ⟨k, ⟨i, c⟩⟩
  refine (multimapperCoverMap_apply f Y hY
    (fun k ↦ ⟨η k ∘ ξ k, fun a ↦ ((ξ k).subset a).trans ((η k).subset (ξ k a))⟩) k i c).trans ?_
  change (⟨k, ⟨η k (ξ k i), pathComponentMap
    ((Set.preimage_mono ((ξ k).subset i)).trans
      (Set.preimage_mono ((η k).subset (ξ k i)))) c⟩⟩ : MultimapperIdx f Y W) =
    multimapperCoverMap f Y hY η (multimapperCoverMap f Y hY ξ ⟨k, ⟨i, c⟩⟩)
  rw [multimapperCoverMap_apply, multimapperCoverMap_apply, pathComponentMap_comp]

/-- **Global Mapper stability of Multimapper (`main.tex` line 372):** since Multimapper arises as
the nerve of the global cover `multimapperCoverOn f Y hY U`, any two global cover maps between
Multimapper covers induce contiguous simplicial maps on their nerves. -/
theorem multimapperGlobalCoverMap_areContiguous {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    [DecidableEq (multimapperCoverOn f Y hY V).Idx]
    (ξ ζ : CoverMap (multimapperCoverOn f Y hY U) (multimapperCoverOn f Y hY V)) :
    PreAbstractSimplicialComplex.AreContiguous (nerveMap ξ) (nerveMap ζ) :=
  nerveSimplicialMap_areContiguous ξ ζ

/-- Any two families of per-piece cover maps `ξ, ζ : ∀ k, CoverMap (U k) (V k)` induce contiguous
simplicial maps on the corresponding Multimapper nerves. -/
theorem multimapperSimplicialMap_areContiguous {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    {U : ∀ k, CoverOn.{w, v} (f '' Y k)} {V : ∀ k, CoverOn.{w, v''} (f '' Y k)}
    [DecidableEq (multimapperCoverOn f Y hY V).Idx]
    (ξ ζ : ∀ k, CoverMap (U k) (V k)) :
    PreAbstractSimplicialComplex.AreContiguous (nerveMap (multimapperCoverMap f Y hY ξ))
      (nerveMap (multimapperCoverMap f Y hY ζ)) :=
  nerveSimplicialMap_areContiguous (multimapperCoverMap f Y hY ξ)
    (multimapperCoverMap f Y hY ζ)

/-- View a cover of `f '' S` as a cover of `Set.range (fun y : ↥S ↦ f y.1)` without changing its
index type or bins. -/
@[expose] def CoverOn.ofImage {X : Type u} {Z : Type w} (f : X → Z) (S : Set X)
    (U : CoverOn.{w, v} (f '' S)) : CoverOn.{w, v} (Set.range (fun y : ↥S ↦ f y.1)) :=
  ⟨U.Idx, U.sets, fun _ ⟨y, hy⟩ ↦ U.cover ⟨y.1, y.2, hy⟩⟩

theorem CoverOn.ofImage_def {X : Type u} {Z : Type w} (f : X → Z) (S : Set X)
    (U : CoverOn.{w, v} (f '' S)) :
    CoverOn.ofImage f S U = ⟨U.Idx, U.sets, fun _ ⟨y, hy⟩ ↦ U.cover ⟨y.1, y.2, hy⟩⟩ := by rfl

/-- View a cover tower on `f '' S` as a cover tower on `Set.range (fun y : ↥S ↦ f y.1)` without
changing its indices, bins, or transition maps. -/
@[expose] def CoverTower.ofImage {X : Type u} {Z : Type w} {r : ℝ} (f : X → Z) (S : Set X)
    (T : CoverTower.{w, v} (f '' S) r) :
    CoverTower.{w, v} (Set.range (fun y : ↥S ↦ f y.1)) r where
  obj ε := CoverOn.ofImage f S (T.obj ε)
  map h := ⟨(T.map h).toFun, (T.map h).subset⟩
  map_id ε := by
    rw [CoverMap.id_def]
    ext a
    exact (congrFun (congrArg DFunLike.coe (T.map_id ε)) a).trans (CoverMap.id_apply (T.obj ε) a)
  map_comp h₁ h₂ := by
    rw [CoverMap.comp_def]
    ext a
    exact (CoverMap.comp_apply (T.map h₂) (T.map h₁) a).symm.trans
      (congrFun (congrArg DFunLike.coe (T.map_comp h₁ h₂)) a)

theorem CoverTower.ofImage_obj {X : Type u} {Z : Type w} {r : ℝ} (f : X → Z) (S : Set X)
    (T : CoverTower.{w, v} (f '' S) r) (ε : {ε : ℝ // r ≤ ε}) :
    (CoverTower.ofImage f S T).obj ε = CoverOn.ofImage f S (T.obj ε) := by rfl

@[simp] theorem CoverTower.ofImage_map_apply {X : Type u} {Z : Type w} {r : ℝ} (f : X → Z)
    (S : Set X) (T : CoverTower.{w, v} (f '' S) r) {ε ε' : {ε : ℝ // r ≤ ε}}
    (h : ε.1 ≤ ε'.1) (a : (T.obj ε).Idx) :
    (CoverTower.ofImage f S T).map h a = T.map h a := by rfl

/-- Global cover tower on `X` assembled from per-piece cover towers `T k` on `f '' Y k`. -/
@[expose] def multimapperCoverTower {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) :
    CoverTower.{u, max v' v u} (Set.univ : Set X) r where
  obj ε := multimapperCoverOn f Y hY (fun k ↦ (T k).obj ε)
  map h := multimapperCoverMap f Y hY (fun k ↦ (T k).map h)
  map_id ε := by
    have hfun : (fun k ↦ (T k).map (le_refl ε.1)) = fun k ↦ CoverMap.id ((T k).obj ε) :=
      funext fun k ↦ (T k).map_id ε
    rw [hfun, multimapperCoverMap_id]
  map_comp h₁ h₂ := by
    have hfun : (fun k ↦ ((T k).map h₂).comp ((T k).map h₁)) =
        fun k ↦ (T k).map (h₁.trans h₂) :=
      funext fun k ↦ (T k).map_comp h₁ h₂
    rw [← multimapperCoverMap_comp, hfun]

theorem multimapperCoverTower_obj {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) (ε : {ε : ℝ // r ≤ ε}) :
    (multimapperCoverTower f Y hY T).obj ε =
      multimapperCoverOn f Y hY (fun k ↦ (T k).obj ε) := by rfl

theorem multimapperCoverTower_map {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε.1 ≤ ε'.1) :
    (multimapperCoverTower f Y hY T).map h =
      multimapperCoverMap f Y hY (fun k ↦ (T k).map h) := by rfl

/-- Multiscale Multimapper simplicial tower `N(multimapperCoverTower f Y hY T)`. -/
@[expose] noncomputable def multimapperTower {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) : SimplicialComplexTower.{max v' v u} r :=
  nerveTower (multimapperCoverTower f Y hY T)

theorem multimapperTower_def {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) :
    multimapperTower f Y hY T = nerveTower (multimapperCoverTower f Y hY T) := by rfl

/-- At every scale `ε`, `multimapperTower f Y hY T` recovers
`multimapper f Y (fun k ↦ (T k).obj ε)`. -/
theorem multimapperTower_complex_eq_multimapper {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) (ε : {ε : ℝ // r ≤ ε}) :
    ((multimapperTower f Y hY T).obj ε).complex =
      (multimapper f Y (fun k ↦ (T k).obj ε)).toPreAbstractSimplicialComplex :=
  (multimapper_toPreAbstractSimplicialComplex f Y hY (fun k ↦ (T k).obj ε)).symm

/-- At every scale `ε`, faces of `multimapperTower` supported in piece `k` coincide with faces of
the local `multiscaleMapper` tower on `Y k`. -/
theorem multimapperTower_mem_piece_map_iff {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) (ε : {ε : ℝ // r ≤ ε}) (k : κ)
    (σ : Finset (PullbackIdx (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets)) :
    σ.map ⟨Sigma.mk k, sigma_mk_injective⟩ ∈ ((multimapperTower f Y hY T).obj ε).complex ↔
      σ ∈ ((multiscaleMapper (fun y : ↥(Y k) ↦ f y.1)
        (CoverTower.ofImage f (Y k) (T k))).obj ε).complex := by
  change σ.map ⟨Sigma.mk k, sigma_mk_injective⟩ ∈
      preCoverNerve (multimapperCover f Y (fun k ↦ (T k).obj ε)) ↔
    σ ∈ preCoverNerve (pullbackCover (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets)
  rw [mem_preCoverNerve_iff, mem_preCoverNerve_iff, ← mem_multimapper_iff, ← mem_mapper_iff]
  exact mem_multimapper_piece_map_iff (U := fun k ↦ (T k).obj ε) k σ

/-- **Local Multiscale Mapper identification at every scale (`main.tex` line 372):** restricting
`multimapperTower` at scale `ε` to piece `k` is canonically face-poset order-isomorphic to the
local Multiscale Mapper complex at scale `ε`. -/
noncomputable def multimapperTower_piece_faceOrderIso {X : Type u} {Z : Type w} {κ : Type v'}
    [TopologicalSpace X] {r : ℝ} (f : X → Z) (Y : κ → Set X)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) (ε : {ε : ℝ // r ≤ ε}) (k : κ) :
    TauCeti.SetLike.Face
        ((multimapper f Y (fun k ↦ (T k).obj ε)).restrict (Set.range (Sigma.mk k))) ≃o
      TauCeti.SetLike.Face
        (((multiscaleMapper (fun y : ↥(Y k) ↦ f y.1)
          (CoverTower.ofImage f (Y k) (T k))).obj ε).complex) :=
  (multimapperPieceFaceOrderIso f Y (fun k ↦ (T k).obj ε) k).trans
    { toFun σ := ⟨σ.1, by
        change σ.1 ∈ preCoverNerve (pullbackCover (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets)
        exact mem_preCoverNerve_iff.mpr (mem_mapper_iff.mp σ.2)⟩
      invFun τ := ⟨τ.1, by
        let s : Finset (PullbackIdx (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets) := τ.1
        have hτ : s ∈ preCoverNerve (pullbackCover (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets) :=
          τ.2
        exact mem_mapper_iff.mpr (mem_preCoverNerve_iff.mp hτ)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }

/-- **Local Multiscale Mapper transition compatibility (`main.tex` line 372):** every transition
simplicial map `(multimapperTower f Y hY T).map h` preserves piece `k` and acts on piece-`k`
vertices identically to the local `multiscaleMapper` transition map. -/
theorem multimapperTower_map_piece {X : Type u} {Z : Type w} {κ : Type v'} [TopologicalSpace X]
    {r : ℝ} (f : X → Z) (Y : κ → Set X) (hY : ⋃ k, Y k = Set.univ)
    (T : ∀ k, CoverTower.{w, v} (f '' Y k) r) {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε.1 ≤ ε'.1)
    (k : κ) (p : PullbackIdx (fun y : ↥(Y k) ↦ f y.1) ((T k).obj ε).sets) :
    (multimapperTower f Y hY T).map h ⟨k, p⟩ =
      ⟨k, (multiscaleMapper (fun y : ↥(Y k) ↦ f y.1)
        (CoverTower.ofImage f (Y k) (T k))).map h p⟩ := by
  rcases p with ⟨i, c⟩
  refine (nerveTower_map_apply (multimapperCoverTower f Y hY T) h ⟨k, ⟨i, c⟩⟩).trans ?_
  refine (multimapperCoverMap_apply f Y hY (fun k ↦ (T k).map h) k i c).trans ?_
  exact congrArg (Sigma.mk k)
    ((multiscaleMapper_map_apply (fun y : ↥(Y k) ↦ f y.1)
      (CoverTower.ofImage f (Y k) (T k)) h ⟨i, c⟩).trans
      (pullbackCoverMap_apply (fun y : ↥(Y k) ↦ f y.1)
        ((CoverTower.ofImage f (Y k) (T k)).map h) i c)).symm

/-- Concrete two-sheet multi-scale cover tower on `ℝ ⊕ ℝ` with resolution `r = 1`: the left sheet
carries a growing 3-bin open cover agreeing with `twoSheetLocalCovers false` at `ε = 1`, while the
right sheet stays at the single unshattered coarse bin. -/
@[expose] def twoSheetCoverTowers :
    ∀ b : Bool, CoverTower.{0, 0} (twoSheetLens '' twoSheetPieces b) 1
  | false =>
      { obj := fun ε ↦
          ⟨Fin 3, ![Set.Iio ε.1, Set.Ioo (-ε.1) (ε.1 + 1), Set.Ioi (2 - ε.1)], fun z _ ↦ by
            rcases lt_or_ge z ε.1 with hz | hz
            · exact Set.mem_iUnion.mpr ⟨0, hz⟩
            · rcases lt_or_ge z (ε.1 + 1) with hz2 | hz2
              · exact Set.mem_iUnion.mpr
                  ⟨1, by change -ε.1 < z ∧ z < ε.1 + 1; exact ⟨by linarith [ε.2], hz2⟩⟩
              · exact Set.mem_iUnion.mpr ⟨2, by change 2 - ε.1 < z; linarith [ε.2]⟩⟩
        map := fun {ε ε'} h ↦
          ⟨id, fun i z hz ↦ by
            fin_cases i
            · change z < ε.1 at hz
              change z < ε'.1
              linarith
            · change -ε.1 < z ∧ z < ε.1 + 1 at hz
              change -ε'.1 < z ∧ z < ε'.1 + 1
              exact ⟨by linarith, by linarith⟩
            · change 2 - ε.1 < z at hz
              change 2 - ε'.1 < z
              linarith⟩
        map_id := fun _ ↦ by rw [CoverMap.id_def]
        map_comp := fun _ _ ↦ by rw [CoverMap.comp_def]; rfl }
  | true =>
      { obj := fun _ ↦ ⟨Unit, fun _ ↦ Set.univ, fun _ _ ↦ Set.mem_iUnion.mpr ⟨(), trivial⟩⟩
        map := fun _ ↦ ⟨id, fun _ ↦ Set.Subset.rfl⟩
        map_id := fun _ ↦ by ext _
        map_comp := fun _ _ ↦ by ext _ }

/-- Non-degenerate witness instantiating global contiguity stability and local Multiscale Mapper
compatibility of `multimapperTower` on `twoSheetLens` / `twoSheetPieces`:
1. Two distinct per-piece cover-map families into a two-copy coarse cover induce contiguous
   simplicial maps on Multimapper nerves.
2. The `multimapperTower` transition map from `ε = 1` to `ε' = 2` acts on a concrete left-sheet
   vertex identically to the local `multiscaleMapper` transition map. -/
theorem witnessMultimapperStability_nondegenerate :
    ∃ (V : ∀ b : Bool, CoverOn.{0, 0} (twoSheetLens '' twoSheetPieces b))
      (ξ ζ : ∀ b : Bool, CoverMap (twoSheetLocalCovers b) (V b)),
      ξ false (0 : Fin 3) ≠ ζ false (0 : Fin 3) ∧
      (∀ [DecidableEq (multimapperCoverOn twoSheetLens twoSheetPieces iUnion_twoSheetPieces V).Idx],
        PreAbstractSimplicialComplex.AreContiguous
          (nerveMap (multimapperCoverMap twoSheetLens twoSheetPieces iUnion_twoSheetPieces ξ))
          (nerveMap (multimapperCoverMap twoSheetLens twoSheetPieces iUnion_twoSheetPieces ζ))) ∧
      ∃ p : PullbackIdx (fun y : ↥(twoSheetPieces false) ↦ twoSheetLens y.1)
          ((twoSheetCoverTowers false).obj ⟨1, le_refl 1⟩).sets,
        (multimapperTower twoSheetLens twoSheetPieces iUnion_twoSheetPieces twoSheetCoverTowers).map
            (ε := ⟨1, le_refl 1⟩) (ε' := ⟨2, by norm_num⟩) (by norm_num) ⟨false, p⟩ =
          ⟨false, (multiscaleMapper (fun y : ↥(twoSheetPieces false) ↦ twoSheetLens y.1)
            (CoverTower.ofImage twoSheetLens (twoSheetPieces false)
              (twoSheetCoverTowers false))).map
              (ε := ⟨1, le_refl 1⟩) (ε' := ⟨2, by norm_num⟩) (by norm_num) p⟩ := by
  let V : ∀ b : Bool, CoverOn.{0, 0} (twoSheetLens '' twoSheetPieces b) :=
    fun _ ↦ ⟨Bool, fun _ ↦ Set.univ, fun _ _ ↦ Set.mem_iUnion.mpr ⟨false, trivial⟩⟩
  let ξ : ∀ b : Bool, CoverMap (twoSheetLocalCovers b) (V b) :=
    fun _ ↦ ⟨fun _ ↦ false, fun _ _ _ ↦ trivial⟩
  let ζ : ∀ b : Bool, CoverMap (twoSheetLocalCovers b) (V b) :=
    fun _ ↦ ⟨fun _ ↦ true, fun _ _ _ ↦ trivial⟩
  let p₀ : PullbackIdx (fun y : ↥(twoSheetPieces false) ↦ twoSheetLens y.1)
      ((twoSheetCoverTowers false).obj ⟨1, le_refl 1⟩).sets :=
    ⟨(0 : Fin 3), pathComponentMk ⟨⟨Sum.inl 0, 0, rfl⟩, by change (0 : ℝ) < 1; norm_num⟩⟩
  refine ⟨V, ξ, ζ, Bool.false_ne_true, ?_, p₀,
    multimapperTower_map_piece twoSheetLens twoSheetPieces iUnion_twoSheetPieces
      twoSheetCoverTowers (ε := ⟨1, le_refl 1⟩) (ε' := ⟨2, by norm_num⟩) (by norm_num) false p₀⟩
  intro _
  exact multimapperSimplicialMap_areContiguous twoSheetLens twoSheetPieces
    iUnion_twoSheetPieces ξ ζ

end MultimapperStability

end GeneralMultimapper

end Papers.arxiv_1903_02755
