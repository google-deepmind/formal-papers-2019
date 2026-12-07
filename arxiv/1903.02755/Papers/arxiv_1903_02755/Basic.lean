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

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Connected.LocallyPathConnected
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Theoretical Background: Covers, Simplicial Complexes, Mapper, and Multiscale Mapper

This module formalizes Section 2 (`arXiv:1903.02755v2`, `main.tex` lines 160–273) on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers, under standard Lean axioms.

## Main declarations

- `IsCoverOf`, `IsOpenCover`, `metric_space_paracompact`: covers, open covers, and
  paracompactness of pseudometric spaces.
- `affineIndependent_iff_linearIndependent_sub`, `geomSimplex`, `IsProperFace`,
  `geometrySimplicialComplex_inter_eq_convexHull`: geometric simplices, proper faces, and
  geometric simplicial complexes.
- `coverNerve`, `preCoverNerve`, `nerve_theorem`, `nerve_theorem_of_t2`,
  `nerve_theorem_of_pseudoMetric`: cover nerves and Hatcher's Homotopy Nerve Theorem.
- `preimageCover`, `PathComponentIdx`, `pathComponentSet`, `pathComponentMap`, `PullbackIdx`,
  `pullbackCover`, `mapper`, `mapperGraph`: path-component decomposition, pullback covers,
  Mapper, and the 1-skeleton Mapper graph.
- `CoverOn`, `Cover`, `CoverMap`, `Tower`, `CoverTower`, `SimplicialComplexObj`,
  `SimplicialComplexHom`, `SimplicialComplexTower`, `nerveMap`, `absNerveMap`, `nerveTower`,
  `pullbackCoverOn`, `pullbackCoverMap`, `pullbackTower`, `multiscaleMapper`: maps of covers,
  towers, functoriality of nerves and pullbacks, and Multiscale Mapper.
- Non-degenerate witnesses on `ℝ` and `ℝ ⊕ ℝ` demonstrating the Nerve Theorem, nontrivial pullback
  components, edges, non-edges, and a multiscale cover tower.

## Source correspondence

- `main.tex` (`arXiv:1903.02755v2`), Section 2:
  - : `IsCoverOf`, `IsOpenCover`, `metric_space_paracompact`.
  - : `affineIndependent_iff_linearIndependent_sub`, `geomSimplex`.
  - : `IsProperFace`, `isProperFace_face_of_lt`.
  - : `geometrySimplicialComplex_inter_eq_convexHull`.
  - : `coverNerve`, `preCoverNerve`.
  - : `nerve_theorem`, `nerve_theorem_of_t2`, `nerve_theorem_of_pseudoMetric`.
  - : `preimageCover`,
    `pullbackCover`, `mapper`, `mapperGraph`.
  - : `Tower`.
  - , : `CoverOn`, `Cover`, `CoverMap`,
    `CoverTower`.
  - , : `SimplicialComplexObj`,
    `SimplicialComplexHom`, `SimplicialComplexTower`, `simplicialMap_face_card_lt_of_not_injOn`.
  - , : `nerveMap`, `absNerveMap`, `nerveTower`, `pullbackCoverOn`,
    `pullbackCoverMap`, `pullbackTower`, `multiscaleMapper`.

## Formalization Notes

None (minor typesetting slips in  — `w_{\eps,\eps'} = \mathrm{id}` and
`\mathcal{W}'_\eps` for `w_{\eps,\eps} = \mathrm{id}` and `\mathcal{W}_{\eps'}` — are normalized
directly in `Tower`).
-/

public section

namespace Papers.arxiv_1903_02755

open scoped ContinuousMap

universe u v v' v'' w

/-! ### Open covers and paracompactness -/

section OpenCovers

variable {X ι : Type*}

/-- A family `U : ι → Set X` covers `S : Set X` when `S ⊆ ⋃ i, U i`. -/
def IsCoverOf (S : Set X) (U : ι → Set X) : Prop := S ⊆ ⋃ i, U i

theorem isCoverOf_def (S : Set X) (U : ι → Set X) : IsCoverOf S U = (S ⊆ ⋃ i, U i) := by rfl
@[simp] theorem isCoverOf_iff {S : Set X} {U : ι → Set X} : IsCoverOf S U ↔ S ⊆ ⋃ i, U i := by
  rfl

theorem IsCoverOf.exists_mem {S : Set X} {U : ι → Set X} (hU : IsCoverOf S U) {x : X}
    (hx : x ∈ S) : ∃ i, x ∈ U i := Set.mem_iUnion.mp (hU hx)

theorem isCoverOf_univ_iff {U : ι → Set X} :
    IsCoverOf (Set.univ : Set X) U ↔ ⋃ i, U i = Set.univ := by
  rw [isCoverOf_iff, Set.univ_subset_iff]

/-- An open cover of `X` is a family of open sets whose union is `Set.univ`. -/
def IsOpenCover [TopologicalSpace X] (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = Set.univ

theorem isOpenCover_def [TopologicalSpace X] (U : ι → Set X) :
    IsOpenCover U = ((∀ i, IsOpen (U i)) ∧ ⋃ i, U i = Set.univ) := by rfl
@[simp] theorem isOpenCover_iff [TopologicalSpace X] {U : ι → Set X} :
    IsOpenCover U ↔ (∀ i, IsOpen (U i)) ∧ ⋃ i, U i = Set.univ := by rfl

theorem IsOpenCover.isOpen [TopologicalSpace X] {U : ι → Set X} (hU : IsOpenCover U) (i : ι) :
    IsOpen (U i) := hU.1 i
theorem IsOpenCover.iUnion_eq_univ [TopologicalSpace X] {U : ι → Set X} (hU : IsOpenCover U) :
    ⋃ i, U i = Set.univ := hU.2
theorem IsOpenCover.exists_mem [TopologicalSpace X] {U : ι → Set X} (hU : IsOpenCover U) (x : X) :
    ∃ i, x ∈ U i := Set.mem_iUnion.mp (hU.2 ▸ Set.mem_univ x)
theorem IsOpenCover.isCoverOf [TopologicalSpace X] {U : ι → Set X} (hU : IsOpenCover U)
    (S : Set X) : IsCoverOf S U := isCoverOf_iff.mpr (hU.2.symm ▸ Set.subset_univ S)

/-- Every pseudometric space is paracompact. -/
theorem metric_space_paracompact (Y : Type*) [PseudoMetricSpace Y] : ParacompactSpace Y :=
  Metric.instParacompactSpace

end OpenCovers

/-! ### Simplices, proper faces, and geometric simplicial complexes -/

section Simplices

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Points `v 0, ..., v k` in a real vector space are affinely independent iff the differences
`v (i + 1) - v 0` (`i : Fin k`) are linearly independent. -/
theorem affineIndependent_iff_linearIndependent_sub {k : ℕ} (v : Fin (k + 1) → E) :
    AffineIndependent ℝ v ↔ LinearIndependent ℝ (fun i : Fin k ↦ v i.succ - v 0) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin (k + 1))]
  let e : Fin k ≃ {x : Fin (k + 1) // x ≠ 0} :=
    ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun x ↦ x.1.pred x.2, fun i ↦ Fin.pred_succ i,
      fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2)⟩
  simpa [e, vsub_eq_sub, Function.comp_def] using
    (linearIndependent_equiv e (R := ℝ)
      (f := fun x : {x : Fin (k + 1) // x ≠ 0} ↦ v x.1 - v 0)).symm

/-- The geometric `k`-simplex spanned by `k + 1` affinely independent points (convex hull). -/
def geomSimplex {k : ℕ} (s : Affine.Simplex ℝ E k) : Set E := convexHull ℝ (Set.range s.points)

theorem geomSimplex_def {k : ℕ} (s : Affine.Simplex ℝ E k) :
    geomSimplex s = convexHull ℝ (Set.range s.points) := by rfl

theorem geomSimplex_convex {k : ℕ} (s : Affine.Simplex ℝ E k) : Convex ℝ (geomSimplex s) := by
  rw [geomSimplex_def]; exact convex_convexHull ℝ (Set.range s.points)

/-- The geometric `k`-simplex is the smallest convex set containing its vertices. -/
theorem geomSimplex_eq_sInter_convex {k : ℕ} (s : Affine.Simplex ℝ E k) :
    geomSimplex s = ⋂ (C : Set E) (_ : Set.range s.points ⊆ C) (_ : Convex ℝ C), C := by
  rw [geomSimplex_def]
  exact Set.Subset.antisymm
    (Set.subset_iInter fun C ↦ Set.subset_iInter fun hsub ↦ Set.subset_iInter (convexHull_min hsub))
    (Set.iInter_subset_of_subset _ (Set.iInter_subset_of_subset (subset_convexHull ℝ _)
      (Set.iInter_subset_of_subset (convex_convexHull ℝ _) Set.Subset.rfl)))

/-- An `m`-simplex `σ'` is a proper `m`-face of a `k`-simplex `σ` when `m < k` and its vertex set
is a proper subset of that of `σ`. -/
def IsProperFace {m k : ℕ} (σ' : Affine.Simplex ℝ E m) (σ : Affine.Simplex ℝ E k) : Prop :=
  m < k ∧ Set.range σ'.points ⊂ Set.range σ.points

theorem isProperFace_def {m k : ℕ} (σ' : Affine.Simplex ℝ E m) (σ : Affine.Simplex ℝ E k) :
    IsProperFace σ' σ = (m < k ∧ Set.range σ'.points ⊂ Set.range σ.points) := by rfl

@[simp] theorem isProperFace_iff {m k : ℕ} {σ' : Affine.Simplex ℝ E m}
    {σ : Affine.Simplex ℝ E k} :
    IsProperFace σ' σ ↔ m < k ∧ Set.range σ'.points ⊂ Set.range σ.points := by rfl

/-- Every proper face of a geometric simplex is contained in that simplex. -/
theorem IsProperFace.convexHull_subset {m k : ℕ} {σ' : Affine.Simplex ℝ E m}
    {σ : Affine.Simplex ℝ E k} (h : IsProperFace σ' σ) : geomSimplex σ' ⊆ geomSimplex σ := by
  rw [geomSimplex_def, geomSimplex_def]; exact convexHull_mono h.2.subset

/-- A face `σ.face hcard` on `m + 1` vertices with `m < k` is a proper face of `σ`. -/
theorem isProperFace_face_of_lt {m k : ℕ} (σ : Affine.Simplex ℝ E k)
    {fs : Finset (Fin (k + 1))} (hcard : fs.card = m + 1) (hmk : m < k) :
    IsProperFace (σ.face hcard) σ := by
  refine ⟨hmk, fun _ ⟨i, h⟩ ↦ ⟨fs.orderEmbOfFin hcard i, h⟩, fun hsub ↦ ?_⟩
  have hlt : fs.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    rw [hcard, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨i, hi⟩ := hsub ⟨j, rfl⟩
  exact hj (σ.independent.injective hi ▸ Finset.orderEmbOfFin_mem fs hcard i)

/-- A geometric simplicial complex satisfies both defining axioms: faces of simplices remain in the
complex, and any intersection of two simplices is either empty or a common face of both. -/
theorem geometrySimplicialComplex_inter_eq_convexHull (K : Geometry.SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    (∀ r : Finset E, r ⊆ s → r.Nonempty → r ∈ K.faces) ∧
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ ((s ∩ t : Set E)) ∧
    (Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
      ∃ u ∈ K.faces, u ⊆ s ∧ u ⊆ t ∧
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ (u : Set E)) := by
  classical
  refine ⟨fun r hrs hr ↦ K.down_closed hs hrs hr, K.convexHull_inter_convexHull hs ht, ?_⟩
  by_cases hdisj : Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E))
  · exact Or.inl hdisj
  · refine Or.inr ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left ?_,
      Finset.inter_subset_left, Finset.inter_subset_right,
      by rw [Finset.coe_inter, K.convexHull_inter_convexHull hs ht]⟩
    rw [Set.not_disjoint_iff_nonempty_inter, K.convexHull_inter_convexHull hs ht,
      ← Finset.coe_inter] at hdisj
    exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp hdisj)

end Simplices

/-! ### Cover nerves -/

section CoverNerve

variable {X ι : Type*}

/-- The nerve of a family of nonempty sets `U : ι → Set X` as an `AbstractSimplicialComplex`. -/
def coverNerve (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) : AbstractSimplicialComplex ι :=
  AbstractSimplicialComplex.nerve U hU

theorem coverNerve_def (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    coverNerve U hU = AbstractSimplicialComplex.nerve U hU := by rfl
@[simp] theorem mem_coverNerve_iff {U : ι → Set X} {hU : ∀ i, (U i).Nonempty} {σ : Finset ι} :
    σ ∈ coverNerve U hU ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty := by
  rw [coverNerve_def, AbstractSimplicialComplex.mem_nerve_iff]
theorem coverNerve_singleton_mem (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) (i : ι) :
    ({i} : Finset ι) ∈ coverNerve U hU := (coverNerve U hU).singleton_mem i

/-- The nerve of an arbitrary family of sets `U : ι → Set X` as a `PreAbstractSimplicialComplex`. -/
def preCoverNerve (U : ι → Set X) : PreAbstractSimplicialComplex ι :=
  PreAbstractSimplicialComplex.nerve Set.univ U

theorem preCoverNerve_def (U : ι → Set X) :
    preCoverNerve U = PreAbstractSimplicialComplex.nerve Set.univ U := by rfl
@[simp] theorem mem_preCoverNerve_iff {U : ι → Set X} {σ : Finset ι} :
    σ ∈ preCoverNerve U ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty := by
  rw [preCoverNerve_def, PreAbstractSimplicialComplex.mem_nerve_iff]; simp
theorem preCoverNerve_singleton_mem_iff {U : ι → Set X} {i : ι} :
    ({i} : Finset ι) ∈ preCoverNerve U ↔ (U i).Nonempty := by simp [mem_preCoverNerve_iff]

/-- When every bin of `U` is nonempty, `coverNerve U hU` agrees with `preCoverNerve U`. -/
theorem coverNerve_toPreAbstractSimplicialComplex (U : ι → Set X) (hU : ∀ i, (U i).Nonempty) :
    (coverNerve U hU).toPreAbstractSimplicialComplex = preCoverNerve U :=
  SetLike.ext fun _ ↦ by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_coverNerve_iff, mem_preCoverNerve_iff]

/-- **Nerve Theorem (Hatcher, Corollary 4G.3):** If `U` is an open cover of a paracompact normal
space `X` by nonempty open sets such that every nonempty finite intersection of sets in `U` is
contractible, then `X` is homotopy equivalent to the geometric realization of its nerve
`(coverNerve U hU).Realization`. -/
theorem nerve_theorem {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : IsOpenCover U) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (coverNerve U hU).Realization) := by
  rw [coverNerve_def]
  exact AbstractSimplicialComplex.nerveHomotopyEquiv U hopen.isOpen hU hopen.iUnion_eq_univ hgood

/-- **Nerve Theorem for paracompact Hausdorff spaces** (Hatcher's convention where paracompact
spaces are Hausdorff, hence normal by Dieudonné's theorem). -/
theorem nerve_theorem_of_t2 {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {ι : Type v} (U : ι → Set X) (hopen : IsOpenCover U) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (coverNerve U hU).Realization) :=
  nerve_theorem U hopen hU hgood

/-- **Nerve Theorem for pseudometric spaces** (via Stone's theorem that every pseudometric space
is paracompact and normal). -/
theorem nerve_theorem_of_pseudoMetric {X : Type u} [PseudoMetricSpace X]
    {ι : Type v} (U : ι → Set X) (hopen : IsOpenCover U) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ σ : Finset ι, σ.Nonempty → (⋂ i ∈ σ, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, U i)) :
    Nonempty (X ≃ₕ (coverNerve U hU).Realization) :=
  nerve_theorem U hopen hU hgood

end CoverNerve

/-! ### Preimage covers, path-connected components, pullback covers, and Mapper -/

section PullbackAndMapper

/-- The preimage cover `{f ⁻¹' U i}` of `U : ι → Set Z` under a lens function `f : X → Z`. -/
def preimageCover {X Z ι : Type*} (f : X → Z) (U : ι → Set Z) : ι → Set X := fun i ↦ f ⁻¹' U i

theorem preimageCover_def {X Z ι : Type*} (f : X → Z) (U : ι → Set Z) :
    preimageCover f U = fun i ↦ f ⁻¹' U i := by rfl

@[simp] theorem preimageCover_apply {X Z ι : Type*} (f : X → Z) (U : ι → Set Z) (i : ι) :
    preimageCover f U i = f ⁻¹' U i := by rfl

theorem iUnion_preimageCover_eq_univ {X Z ι : Type*} {f : X → Z} {U : ι → Set Z}
    (hcov : IsCoverOf (Set.range f) U) : ⋃ i, preimageCover f U i = Set.univ := by
  ext x; simp only [Set.mem_iUnion, preimageCover_apply, Set.mem_preimage, Set.mem_univ, iff_true]
  exact hcov.exists_mem ⟨x, rfl⟩

theorem isCoverOf_univ_preimageCover {X Z ι : Type*} {f : X → Z} {U : ι → Set Z}
    (hcov : IsCoverOf (Set.range f) U) : IsCoverOf (Set.univ : Set X) (preimageCover f U) :=
  isCoverOf_univ_iff.mpr (iUnion_preimageCover_eq_univ hcov)

theorem isOpenCover_preimageCover {X Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Continuous f) {U : ι → Set Z} (hopen : ∀ i, IsOpen (U i))
    (hcov : IsCoverOf (Set.range f) U) : IsOpenCover (preimageCover f U) :=
  ⟨fun i ↦ (hopen i).preimage hf, iUnion_preimageCover_eq_univ hcov⟩

theorem isOpenCover_preimageCover_of_isOpenCover {X Z ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : X → Z} (hf : Continuous f) {U : ι → Set Z}
    (hU : IsOpenCover U) : IsOpenCover (preimageCover f U) :=
  isOpenCover_preimageCover hf hU.isOpen (hU.isCoverOf (Set.range f))

section PathComponents

variable {X : Type*} [TopologicalSpace X]

/-- The type of path-connected components of `V : Set X`, as `Quotient (pathSetoid ↥V)`. -/
def PathComponentIdx (V : Set X) : Type _ := Quotient (pathSetoid ↥V)

/-- Projection sending `x : ↥V` to its path-connected component in `V`. -/
def pathComponentMk {V : Set X} (x : ↥V) : PathComponentIdx V := Quotient.mk (pathSetoid ↥V) x

theorem pathComponentMk_eq_iff {V : Set X} {x y : ↥V} :
    pathComponentMk x = pathComponentMk y ↔ JoinedIn V x.1 y.1 := by
  change Quotient.mk (pathSetoid ↥V) x = Quotient.mk (pathSetoid ↥V) y ↔ JoinedIn V x.1 y.1
  rw [Quotient.eq, joinedIn_iff_joined x.2 y.2]; rfl

theorem pathComponentMk_surjective (V : Set X) : Function.Surjective (pathComponentMk (V := V)) :=
  Quotient.mk_surjective

/-- The underlying subset of `X` corresponding to a path-connected component `c`. -/
def pathComponentSet (V : Set X) (c : PathComponentIdx V) : Set X :=
  Subtype.val '' {x : ↥V | pathComponentMk x = c}

theorem pathComponentSet_def (V : Set X) (c : PathComponentIdx V) :
    pathComponentSet V c = Subtype.val '' {x : ↥V | pathComponentMk x = c} := by rfl

@[simp] theorem mem_pathComponentSet_iff {V : Set X} {c : PathComponentIdx V} {x : X} :
    x ∈ pathComponentSet V c ↔ ∃ hx : x ∈ V, pathComponentMk ⟨x, hx⟩ = c := by
  rw [pathComponentSet_def]
  exact ⟨fun ⟨⟨_, hy⟩, hmk, hval⟩ ↦ ⟨hval ▸ hy, by subst hval; exact hmk⟩,
    fun ⟨hx, hmk⟩ ↦ ⟨⟨x, hx⟩, hmk, rfl⟩⟩

/-- The underlying set of the component of `x : ↥V` coincides with `pathComponentIn V x.1`. -/
@[simp] theorem pathComponentSet_eq_pathComponentIn {V : Set X} (x : ↥V) :
    pathComponentSet V (pathComponentMk x) = pathComponentIn V x.1 := by
  ext y; rw [mem_pathComponentSet_iff]
  exact ⟨fun ⟨_, hmk⟩ ↦ (pathComponentMk_eq_iff.mp hmk).symm,
    fun hxy ↦ ⟨hxy.target_mem, pathComponentMk_eq_iff.mpr hxy.symm⟩⟩

theorem pathComponentSet_nonempty (V : Set X) (c : PathComponentIdx V) :
    (pathComponentSet V c).Nonempty := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective V c
  rw [pathComponentSet_eq_pathComponentIn]; exact ⟨x.1, mem_pathComponentIn_self x.2⟩

theorem pathComponentSet_subset (V : Set X) (c : PathComponentIdx V) :
    pathComponentSet V c ⊆ V := fun _ hx ↦ (mem_pathComponentSet_iff.mp hx).1

theorem iUnion_pathComponentSet (V : Set X) :
    ⋃ c : PathComponentIdx V, pathComponentSet V c = V := by
  ext x; simp only [Set.mem_iUnion, mem_pathComponentSet_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨pathComponentMk ⟨x, hx⟩, hx, rfl⟩⟩

theorem pathComponentSet_disjoint {V : Set X} {c₁ c₂ : PathComponentIdx V} (hne : c₁ ≠ c₂) :
    Disjoint (pathComponentSet V c₁) (pathComponentSet V c₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((mem_pathComponentSet_iff.mp hx₁).2.symm.trans (mem_pathComponentSet_iff.mp hx₂).2)

theorem isPathConnected_pathComponentSet (V : Set X) (c : PathComponentIdx V) :
    IsPathConnected (pathComponentSet V c) := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective V c
  rw [pathComponentSet_eq_pathComponentIn]; exact isPathConnected_pathComponentIn x.2

theorem isOpen_pathComponentSet [LocallyPathConnectedSpace X] {V : Set X} (hV : IsOpen V)
    (c : PathComponentIdx V) : IsOpen (pathComponentSet V c) := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective V c
  rw [pathComponentSet_eq_pathComponentIn]; exact hV.pathComponentIn x.1

/-- Inclusion `V ⊆ W` induces a map on path-connected components. -/
def pathComponentMap {V W : Set X} (hVW : V ⊆ W) : PathComponentIdx V → PathComponentIdx W :=
  Quotient.lift (fun x : ↥V ↦ pathComponentMk (V := W) ⟨x.1, hVW x.2⟩) fun x y hxy ↦
    pathComponentMk_eq_iff.mpr (((joinedIn_iff_joined x.2 y.2).mpr hxy).mono hVW)

@[simp] theorem pathComponentMap_mk {V W : Set X} (hVW : V ⊆ W) (x : ↥V) :
    pathComponentMap hVW (pathComponentMk x) = pathComponentMk ⟨x.1, hVW x.2⟩ := by rfl

@[simp] theorem pathComponentMap_id (V : Set X) (c : PathComponentIdx V) :
    pathComponentMap (Set.Subset.refl V) c = c := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective V c; rfl

@[simp] theorem pathComponentMap_comp {U V W : Set X} (hUV : U ⊆ V) (hVW : V ⊆ W)
    (c : PathComponentIdx U) :
    pathComponentMap hVW (pathComponentMap hUV c) = pathComponentMap (hUV.trans hVW) c := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective U c; rfl

theorem pathComponentSet_subset_map {V W : Set X} (hVW : V ⊆ W) (c : PathComponentIdx V) :
    pathComponentSet V c ⊆ pathComponentSet W (pathComponentMap hVW c) := by
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective V c
  rw [pathComponentMap_mk, pathComponentSet_eq_pathComponentIn, pathComponentSet_eq_pathComponentIn]
  exact pathComponentIn_mono hVW

end PathComponents

section PullbackAndMapperDefs

variable {X Z ι : Type*} [TopologicalSpace X]

/-- Index type for the pullback cover of `U : ι → Set Z` under `f : X → Z`. -/
abbrev PullbackIdx (f : X → Z) (U : ι → Set Z) : Type _ :=
  Σ i : ι, PathComponentIdx (f ⁻¹' U i)

/-- The pullback cover `f^*(U)` consisting of all path-connected components of `f ⁻¹' U i`. -/
def pullbackCover (f : X → Z) (U : ι → Set Z) : PullbackIdx f U → Set X :=
  fun idx ↦ pathComponentSet (f ⁻¹' U idx.1) idx.2

theorem pullbackCover_def (f : X → Z) (U : ι → Set Z) :
    pullbackCover f U = fun idx ↦ pathComponentSet (f ⁻¹' U idx.1) idx.2 := by rfl

@[simp] theorem pullbackCover_apply (f : X → Z) (U : ι → Set Z) (i : ι)
    (c : PathComponentIdx (f ⁻¹' U i)) :
    pullbackCover f U ⟨i, c⟩ = pathComponentSet (f ⁻¹' U i) c := by rfl

theorem pullbackCover_nonempty (f : X → Z) (U : ι → Set Z) (idx : PullbackIdx f U) :
    (pullbackCover f U idx).Nonempty := pathComponentSet_nonempty (f ⁻¹' U idx.1) idx.2

theorem pullbackCover_subset_preimage (f : X → Z) (U : ι → Set Z) (idx : PullbackIdx f U) :
    pullbackCover f U idx ⊆ f ⁻¹' U idx.1 := pathComponentSet_subset (f ⁻¹' U idx.1) idx.2

theorem iUnion_pullbackCover_eq_univ {f : X → Z} {U : ι → Set Z}
    (hcov : IsCoverOf (Set.range f) U) : ⋃ idx, pullbackCover f U idx = Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := hcov.exists_mem ⟨x, rfl⟩
  refine ⟨⟨i, pathComponentMk ⟨x, hi⟩⟩, ?_⟩
  rw [pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
  exact mem_pathComponentIn_self hi

/-- `Set.range (pullbackCover f U)` equals all path-connected components of `f ⁻¹' U i`. -/
theorem range_pullbackCover (f : X → Z) (U : ι → Set Z) :
    Set.range (pullbackCover f U) =
      {C : Set X | ∃ i : ι, ∃ x ∈ f ⁻¹' U i, C = pathComponentIn (f ⁻¹' U i) x} := by
  ext C; refine ⟨?_, fun ⟨i, x, hx, h⟩ ↦ ⟨⟨i, pathComponentMk ⟨x, hx⟩⟩,
    (pathComponentSet_eq_pathComponentIn ⟨x, hx⟩).trans h.symm⟩⟩
  rintro ⟨⟨i, c⟩, rfl⟩
  obtain ⟨x, rfl⟩ := pathComponentMk_surjective (f ⁻¹' U i) c
  exact ⟨i, x.1, x.2, pathComponentSet_eq_pathComponentIn x⟩

theorem isOpen_pullbackCover [TopologicalSpace Z] [LocallyPathConnectedSpace X]
    {f : X → Z} (hf : Continuous f) {U : ι → Set Z} (hU : ∀ i, IsOpen (U i))
    (idx : PullbackIdx f U) : IsOpen (pullbackCover f U idx) :=
  isOpen_pathComponentSet ((hU idx.1).preimage hf) idx.2

theorem isOpenCover_pullbackCover [TopologicalSpace Z] [LocallyPathConnectedSpace X]
    {f : X → Z} (hf : Continuous f) {U : ι → Set Z} (hU : ∀ i, IsOpen (U i))
    (hcov : IsCoverOf (Set.range f) U) : IsOpenCover (pullbackCover f U) :=
  ⟨isOpen_pullbackCover hf hU, iUnion_pullbackCover_eq_univ hcov⟩

/-- The Mapper simplicial complex `M(X, U, f)` is the nerve of `pullbackCover f U`. -/
def mapper (f : X → Z) (U : ι → Set Z) : AbstractSimplicialComplex (PullbackIdx f U) :=
  AbstractSimplicialComplex.nerve (pullbackCover f U) (pullbackCover_nonempty f U)

theorem mapper_def (f : X → Z) (U : ι → Set Z) :
    mapper f U = AbstractSimplicialComplex.nerve (pullbackCover f U)
      (pullbackCover_nonempty f U) := by rfl

@[simp] theorem mem_mapper_iff {f : X → Z} {U : ι → Set Z} {σ : Finset (PullbackIdx f U)} :
    σ ∈ mapper f U ↔ σ.Nonempty ∧ (⋂ idx ∈ σ, pullbackCover f U idx).Nonempty := by
  rw [mapper_def, AbstractSimplicialComplex.mem_nerve_iff]

theorem mapper_singleton_mem (f : X → Z) (U : ι → Set Z) (idx : PullbackIdx f U) :
    ({idx} : Finset (PullbackIdx f U)) ∈ mapper f U := (mapper f U).singleton_mem idx

/-- The Mapper graph is the `1`-skeleton of `mapper f U`. -/
def mapperGraph (f : X → Z) (U : ι → Set Z) : AbstractSimplicialComplex (PullbackIdx f U) :=
  (mapper f U).skeleton 1

theorem mapperGraph_def (f : X → Z) (U : ι → Set Z) :
    mapperGraph f U = (mapper f U).skeleton 1 := by rfl

@[simp] theorem mem_mapperGraph_iff {f : X → Z} {U : ι → Set Z} {σ : Finset (PullbackIdx f U)} :
    σ ∈ mapperGraph f U ↔
      (σ.Nonempty ∧ (⋂ idx ∈ σ, pullbackCover f U idx).Nonempty) ∧ σ.card ≤ 2 := by
  rw [mapperGraph_def, AbstractSimplicialComplex.mem_skeleton, mem_mapper_iff]

theorem mapperGraph_le_mapper (f : X → Z) (U : ι → Set Z) : mapperGraph f U ≤ mapper f U :=
  (mapper f U).skeleton_le 1

end PullbackAndMapperDefs

end PullbackAndMapper

/-! ### Covers, maps of covers, towers, functoriality, and Multiscale Mapper -/

section TowersAndFunctoriality

/-- An indexed cover of a subset `S : Set X`. -/
structure CoverOn {X : Type u} (S : Set X) : Type (max u (v + 1)) where
  /-- Index type for the bins of the cover. -/
  Idx : Type v
  /-- Family of bins covering `S`. -/
  sets : Idx → Set X
  /-- Every point of `S` belongs to at least one bin. -/
  cover : S ⊆ ⋃ i, sets i

/-- An indexed cover of the whole space `X`. -/
abbrev Cover (X : Type u) : Type (max u (v + 1)) := CoverOn.{u, v} (Set.univ : Set X)

theorem CoverOn.isCoverOf {X : Type u} {S : Set X} (U : CoverOn.{u, v} S) :
    IsCoverOf S U.sets := isCoverOf_iff.mpr U.cover

theorem CoverOn.exists_mem {X : Type u} {S : Set X} (U : CoverOn.{u, v} S) {x : X} (hx : x ∈ S) :
    ∃ i : U.Idx, x ∈ U.sets i := Set.mem_iUnion.mp (U.cover hx)

/-- A map of covers from `U` to `V` is an index map `ξ : U.Idx → V.Idx` with `U_a ⊆ V_{ξ(a)}`. -/
@[ext]
structure CoverMap {X : Type u} {S : Set X} (U : CoverOn.{u, v} S) (V : CoverOn.{u, v'} S) where
  /-- The underlying map on bin indices. -/
  toFun : U.Idx → V.Idx
  /-- Inclusion of each source bin into its image bin. -/
  subset : ∀ a : U.Idx, U.sets a ⊆ V.sets (toFun a)

namespace CoverMap

section Basic

variable {X : Type u} {S : Set X}
variable {U : CoverOn.{u, v} S} {V : CoverOn.{u, v'} S} {W : CoverOn.{u, v''} S}

instance : FunLike (CoverMap U V) U.Idx V.Idx where
  coe := toFun
  coe_injective f g h := by cases f; cases g; simp_all

@[simp] theorem coe_mk (f : U.Idx → V.Idx) (hf : ∀ a, U.sets a ⊆ V.sets (f a)) :
    ⇑(CoverMap.mk f hf : CoverMap U V) = f := by rfl

/-- The identity map of covers on `U`. -/
def id (U : CoverOn.{u, v} S) : CoverMap U U := ⟨_root_.id, fun _ ↦ Set.Subset.rfl⟩

theorem id_def (U : CoverOn.{u, v} S) : id U = ⟨_root_.id, fun _ ↦ Set.Subset.rfl⟩ := by rfl

@[simp] theorem id_apply (U : CoverOn.{u, v} S) (a : U.Idx) : id U a = a := by rfl

/-- Composition of maps of covers. -/
def comp (η : CoverMap V W) (ξ : CoverMap U V) : CoverMap U W :=
  ⟨η ∘ ξ, fun a ↦ (ξ.subset a).trans (η.subset (ξ a))⟩

theorem comp_def (η : CoverMap V W) (ξ : CoverMap U V) :
    η.comp ξ = ⟨η ∘ ξ, fun a ↦ (ξ.subset a).trans (η.subset (ξ a))⟩ := by rfl

@[simp] theorem comp_apply (η : CoverMap V W) (ξ : CoverMap U V) (a : U.Idx) :
    η.comp ξ a = η (ξ a) := by rfl

@[simp] theorem comp_id (ξ : CoverMap U V) : ξ.comp (id U) = ξ := by ext; rfl

@[simp] theorem id_comp (ξ : CoverMap U V) : (id V).comp ξ = ξ := by ext; rfl

@[simp] theorem comp_assoc {Z : CoverOn.{u, w} S}
    (ζ : CoverMap W Z) (η : CoverMap V W) (ξ : CoverMap U V) :
    (ζ.comp η).comp ξ = ζ.comp (η.comp ξ) := by ext; rfl

end Basic

end CoverMap

/-- A tower of objects with resolution `r : ℝ`, indexed by scales `ε ≥ r`, with functorial
transition maps for `ε ≤ ε'`. -/
structure Tower (Obj : Type u) (Hom : Obj → Obj → Type v) (idHom : ∀ A : Obj, Hom A A)
    (compHom : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C) (r : ℝ) where
  /-- The object at scale `ε ≥ r`. -/
  obj : {ε : ℝ // r ≤ ε} → Obj
  /-- Transition map from scale `ε` to scale `ε'` whenever `ε ≤ ε'`. -/
  map : ∀ {ε ε' : {ε : ℝ // r ≤ ε}}, ε.1 ≤ ε'.1 → Hom (obj ε) (obj ε')
  /-- Self-transitions are identity morphisms. -/
  map_id : ∀ ε : {ε : ℝ // r ≤ ε}, map (le_refl ε.1) = idHom (obj ε)
  /-- Transitions compose functorially. -/
  map_comp : ∀ {ε ε' ε'' : {ε : ℝ // r ≤ ε}} (h₁ : ε.1 ≤ ε'.1) (h₂ : ε'.1 ≤ ε''.1),
    compHom (map h₂) (map h₁) = map (h₁.trans h₂)

/-- A tower of covers of `S : Set X` with resolution `r : ℝ`. -/
abbrev CoverTower {X : Type u} (S : Set X) (r : ℝ) :=
  Tower (CoverOn.{u, v} S) CoverMap CoverMap.id CoverMap.comp r

/-- A bundled pre-abstract simplicial complex equipped with its vertex type and decidable equality,
used as objects in towers of simplicial complexes whose vertex sets vary with scale. -/
structure SimplicialComplexObj : Type (v + 1) where
  /-- Vertex type of the simplicial complex. -/
  Vertex : Type v
  /-- Decidable equality on vertices for finite image operations. -/
  decEq : DecidableEq Vertex
  /-- The underlying pre-abstract simplicial complex. -/
  complex : PreAbstractSimplicialComplex Vertex

/-- A simplicial map between two bundled simplicial complex objects. -/
abbrev SimplicialComplexHom (A B : SimplicialComplexObj.{v}) : Type v :=
  @PreAbstractSimplicialComplex.SimplicialMap A.Vertex B.Vertex B.decEq A.complex B.complex

/-- The identity morphism on a bundled simplicial complex object. -/
def SimplicialComplexHom.id (A : SimplicialComplexObj.{v}) : SimplicialComplexHom A A :=
  @PreAbstractSimplicialComplex.SimplicialMap.id A.Vertex A.decEq A.complex

@[simp] theorem SimplicialComplexHom.id_apply (A : SimplicialComplexObj.{v}) (a : A.Vertex) :
    SimplicialComplexHom.id A a = a :=
  @PreAbstractSimplicialComplex.SimplicialMap.id_apply A.Vertex A.complex A.decEq a

/-- Composition of morphisms between bundled simplicial complex objects. -/
def SimplicialComplexHom.comp {A B C : SimplicialComplexObj.{v}}
    (g : SimplicialComplexHom B C) (f : SimplicialComplexHom A B) : SimplicialComplexHom A C :=
  @PreAbstractSimplicialComplex.SimplicialMap.comp A.Vertex B.Vertex C.Vertex
    B.decEq C.decEq A.complex B.complex C.complex g f

@[simp] theorem SimplicialComplexHom.comp_apply {A B C : SimplicialComplexObj.{v}}
    (g : SimplicialComplexHom B C) (f : SimplicialComplexHom A B) (a : A.Vertex) :
    SimplicialComplexHom.comp g f a = g (f a) :=
  @PreAbstractSimplicialComplex.SimplicialMap.comp_apply A.Vertex B.Vertex C.Vertex
    B.decEq C.decEq A.complex B.complex C.complex g f a

/-- A tower of simplicial complexes with resolution `r : ℝ`. -/
abbrev SimplicialComplexTower (r : ℝ) :=
  Tower SimplicialComplexObj.{v} SimplicialComplexHom
    SimplicialComplexHom.id SimplicialComplexHom.comp r

/-- Transition maps of a `SimplicialComplexTower` send faces to faces under any `DecidableEq`. -/
theorem SimplicialComplexTower.map_face {r : ℝ} (T : SimplicialComplexTower.{v} r)
    {ε ε' : {ε : ℝ // r ≤ ε}} [DecidableEq (T.obj ε').Vertex] (h : ε.1 ≤ ε'.1)
    {σ : Finset (T.obj ε).Vertex} (hσ : σ ∈ (T.obj ε).complex) :
    σ.image (T.map h) ∈ (T.obj ε').complex := by
  have hdec : (T.obj ε').decEq = ‹DecidableEq (T.obj ε').Vertex› := Subsingleton.elim _ _
  rw [← hdec]
  exact @PreAbstractSimplicialComplex.SimplicialMap.map_face _ _ (T.obj ε').decEq _ _
    (T.map h) σ hσ

/-- If a simplicial map is not injective on `σ`, its image has strictly smaller cardinality. -/
theorem simplicialMap_card_image_lt_of_not_injOn {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {σ : Finset α}
    (hnot : ¬ Set.InjOn ξ (σ : Set α)) : (σ.image ξ).card < σ.card :=
  lt_of_le_of_ne Finset.card_image_le fun heq ↦ hnot (Finset.card_image_iff.mp heq)

/-- A non-injective simplicial map on a face yields a strictly lower-dimensional target face. -/
theorem simplicialMap_face_card_lt_of_not_injOn {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (ξ : PreAbstractSimplicialComplex.SimplicialMap K L) {σ : Finset α}
    (hσ : σ ∈ K) (hnot : ¬ Set.InjOn ξ (σ : Set α)) :
    σ.image ξ ∈ L ∧ (σ.image ξ).card < σ.card :=
  ⟨ξ.map_face hσ, simplicialMap_card_image_lt_of_not_injOn ξ hnot⟩

section NerveFunctoriality

variable {X : Type u} {S : Set X}
variable {U : CoverOn.{u, v} S} {V : CoverOn.{u, v'} S} {W : CoverOn.{u, v''} S}

/-- A map of covers `ξ : CoverMap U V` induces a simplicial map `N(ξ)` between their nerves. -/
def nerveMap [DecidableEq V.Idx] (ξ : CoverMap U V) :
    PreAbstractSimplicialComplex.SimplicialMap (preCoverNerve U.sets) (preCoverNerve V.sets) where
  toFun := ξ
  map_face' σ hσ := by
    rw [mem_preCoverNerve_iff] at hσ ⊢
    obtain ⟨hne, x, hx⟩ := hσ
    refine ⟨hne.image ξ, x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ξ.subset i (Set.mem_iInter₂.mp hx i hi)

theorem nerveMap_def [DecidableEq V.Idx] (ξ : CoverMap U V) : ⇑(nerveMap ξ) = ⇑ξ := by rfl

@[simp] theorem nerveMap_apply [DecidableEq V.Idx] (ξ : CoverMap U V) (a : U.Idx) :
    nerveMap ξ a = ξ a := by rfl

@[simp] theorem nerveMap_id (U : CoverOn.{u, v} S) [DecidableEq U.Idx] :
    nerveMap (CoverMap.id U) =
      PreAbstractSimplicialComplex.SimplicialMap.id (preCoverNerve U.sets) :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem nerveMap_comp [DecidableEq V.Idx] [DecidableEq W.Idx]
    (η : CoverMap V W) (ξ : CoverMap U V) :
    nerveMap (η.comp ξ) = (nerveMap η).comp (nerveMap ξ) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Functorial simplicial map between `AbstractSimplicialComplex` nerves of nonempty-bin covers. -/
def absNerveMap [DecidableEq V.Idx] (hU : ∀ i, (U.sets i).Nonempty)
    (hV : ∀ j, (V.sets j).Nonempty) (ξ : CoverMap U V) :
    PreAbstractSimplicialComplex.SimplicialMap
      (coverNerve U.sets hU).toPreAbstractSimplicialComplex
      (coverNerve V.sets hV).toPreAbstractSimplicialComplex where
  toFun := ξ
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_coverNerve_iff] at hσ ⊢
    obtain ⟨hne, x, hx⟩ := hσ
    refine ⟨hne.image ξ, x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ξ.subset i (Set.mem_iInter₂.mp hx i hi)

theorem absNerveMap_def [DecidableEq V.Idx] (hU : ∀ i, (U.sets i).Nonempty)
    (hV : ∀ j, (V.sets j).Nonempty) (ξ : CoverMap U V) : ⇑(absNerveMap hU hV ξ) = ⇑ξ := by rfl

@[simp] theorem absNerveMap_apply [DecidableEq V.Idx] (hU : ∀ i, (U.sets i).Nonempty)
    (hV : ∀ j, (V.sets j).Nonempty) (ξ : CoverMap U V) (a : U.Idx) :
    absNerveMap hU hV ξ a = ξ a := by rfl

@[simp] theorem absNerveMap_id (U : CoverOn.{u, v} S) [DecidableEq U.Idx]
    (hU : ∀ i, (U.sets i).Nonempty) :
    absNerveMap hU hU (CoverMap.id U) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (coverNerve U.sets hU).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem absNerveMap_comp [DecidableEq V.Idx] [DecidableEq W.Idx]
    (hU : ∀ i, (U.sets i).Nonempty) (hV : ∀ j, (V.sets j).Nonempty)
    (hW : ∀ k, (W.sets k).Nonempty) (η : CoverMap V W) (ξ : CoverMap U V) :
    absNerveMap hU hW (η.comp ξ) = (absNerveMap hV hW η).comp (absNerveMap hU hV ξ) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Applying the nerve construction levelwise to a tower of covers yields a simplicial tower. -/
@[expose] noncomputable def nerveTower {r : ℝ} (T : CoverTower.{u, v} S r) :
    SimplicialComplexTower.{v} r where
  obj ε := ⟨(T.obj ε).Idx, Classical.decEq _, preCoverNerve (T.obj ε).sets⟩
  map h := @nerveMap _ _ _ _ (Classical.decEq _) (T.map h)
  map_id ε := by
    let _ := Classical.decEq (T.obj ε).Idx
    refine DFunLike.ext _ _ fun a ↦ ?_
    rw [SimplicialComplexHom.id_apply, nerveMap_apply, T.map_id ε, CoverMap.id_apply]
  map_comp {ε ε' ε''} h₁ h₂ := by
    let _ := Classical.decEq (T.obj ε').Idx
    let _ := Classical.decEq (T.obj ε'').Idx
    refine DFunLike.ext _ _ fun a ↦ ?_
    rw [SimplicialComplexHom.comp_apply, nerveMap_apply, nerveMap_apply, nerveMap_apply,
      ← CoverMap.comp_apply, T.map_comp h₁ h₂]

theorem nerveTower_vertex {r : ℝ} (T : CoverTower.{u, v} S r) (ε : {ε : ℝ // r ≤ ε}) :
    ((nerveTower T).obj ε).Vertex = (T.obj ε).Idx := rfl

theorem nerveTower_complex {r : ℝ} (T : CoverTower.{u, v} S r) (ε : {ε : ℝ // r ≤ ε}) :
    ((nerveTower T).obj ε).complex = preCoverNerve (T.obj ε).sets := rfl

@[simp] theorem nerveTower_map_apply {r : ℝ} (T : CoverTower.{u, v} S r)
    {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε.1 ≤ ε'.1) (a : (T.obj ε).Idx) :
    (nerveTower T).map h a = T.map h a := by rfl

end NerveFunctoriality

section PullbackFunctoriality

variable {X : Type u} {Z : Type w} [TopologicalSpace X]

/-- The pullback of `U : CoverOn (Set.range f)` under `f : X → Z`, yielding a cover of `X`. -/
@[expose] def pullbackCoverOn (f : X → Z) (U : CoverOn.{w, v} (Set.range f)) :
    Cover.{u, max v u} X :=
  ⟨PullbackIdx f U.sets, pullbackCover f U.sets,
    (iUnion_pullbackCover_eq_univ U.isCoverOf).symm.subset⟩

theorem pullbackCoverOn_def (f : X → Z) (U : CoverOn.{w, v} (Set.range f)) :
    pullbackCoverOn f U =
      ⟨PullbackIdx f U.sets, pullbackCover f U.sets,
        (iUnion_pullbackCover_eq_univ U.isCoverOf).symm.subset⟩ := rfl

@[simp] theorem pullbackCoverOn_sets (f : X → Z) (U : CoverOn.{w, v} (Set.range f))
    (idx : PullbackIdx f U.sets) :
    (pullbackCoverOn f U).sets idx = pullbackCover f U.sets idx := rfl

theorem pullbackCoverOn_nonempty (f : X → Z) (U : CoverOn.{w, v} (Set.range f))
    (idx : PullbackIdx f U.sets) : ((pullbackCoverOn f U).sets idx).Nonempty :=
  pullbackCover_nonempty f U.sets idx

/-- A map of covers `ξ : CoverMap U V` on `Set.range f` induces `f^*(ξ)` between pullbacks. -/
def pullbackCoverMap (f : X → Z) {U : CoverOn.{w, v} (Set.range f)}
    {V : CoverOn.{w, v'} (Set.range f)} (ξ : CoverMap U V) :
    CoverMap (pullbackCoverOn f U) (pullbackCoverOn f V) :=
  ⟨fun idx ↦ ⟨ξ idx.1, pathComponentMap (Set.preimage_mono (ξ.subset idx.1)) idx.2⟩,
    fun idx ↦ pathComponentSet_subset_map (Set.preimage_mono (ξ.subset idx.1)) idx.2⟩

theorem pullbackCoverMap_def (f : X → Z) {U : CoverOn.{w, v} (Set.range f)}
    {V : CoverOn.{w, v'} (Set.range f)} (ξ : CoverMap U V) :
    ⇑(pullbackCoverMap f ξ) =
      fun idx ↦ ⟨ξ idx.1, pathComponentMap (Set.preimage_mono (ξ.subset idx.1)) idx.2⟩ := by rfl

@[simp] theorem pullbackCoverMap_apply (f : X → Z) {U : CoverOn.{w, v} (Set.range f)}
    {V : CoverOn.{w, v'} (Set.range f)} (ξ : CoverMap U V) (i : U.Idx)
    (c : PathComponentIdx (f ⁻¹' U.sets i)) :
    pullbackCoverMap f ξ ⟨i, c⟩ =
      ⟨ξ i, pathComponentMap (Set.preimage_mono (ξ.subset i)) c⟩ := by rfl

@[simp] theorem pullbackCoverMap_id (f : X → Z) (U : CoverOn.{w, v} (Set.range f)) :
    pullbackCoverMap f (CoverMap.id U) = CoverMap.id (pullbackCoverOn f U) :=
  DFunLike.ext _ _ fun ⟨i, c⟩ ↦ by
    change (⟨i, pathComponentMap (Set.Subset.refl _) c⟩ : PullbackIdx f U.sets) = ⟨i, c⟩
    rw [pathComponentMap_id]

@[simp] theorem pullbackCoverMap_comp (f : X → Z) {U : CoverOn.{w, v} (Set.range f)}
    {V : CoverOn.{w, v'} (Set.range f)} {W : CoverOn.{w, v''} (Set.range f)}
    (η : CoverMap V W) (ξ : CoverMap U V) :
    pullbackCoverMap f (η.comp ξ) = (pullbackCoverMap f η).comp (pullbackCoverMap f ξ) :=
  DFunLike.ext _ _ fun ⟨i, c⟩ ↦ by
    change (⟨η (ξ i), pathComponentMap
      ((Set.preimage_mono (ξ.subset i)).trans (Set.preimage_mono (η.subset (ξ i)))) c⟩ :
      PullbackIdx f W.sets) =
      ⟨η (ξ i), pathComponentMap (Set.preimage_mono (η.subset (ξ i)))
        (pathComponentMap (Set.preimage_mono (ξ.subset i)) c)⟩
    rw [pathComponentMap_comp]

/-- The pullback of a tower of covers `T` of `Set.range f` under `f : X → Z`. -/
@[expose] def pullbackTower {r : ℝ} (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) :
    CoverTower.{u, max v u} (Set.univ : Set X) r where
  obj ε := pullbackCoverOn f (T.obj ε)
  map h := pullbackCoverMap f (T.map h)
  map_id ε := by rw [T.map_id ε, pullbackCoverMap_id]
  map_comp h₁ h₂ := by rw [← pullbackCoverMap_comp, T.map_comp h₁ h₂]

theorem pullbackTower_obj {r : ℝ} (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r)
    (ε : {ε : ℝ // r ≤ ε}) : (pullbackTower f T).obj ε = pullbackCoverOn f (T.obj ε) := rfl

theorem pullbackTower_map {r : ℝ} (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r)
    {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε.1 ≤ ε'.1) :
    (pullbackTower f T).map h = pullbackCoverMap f (T.map h) := rfl

/-- Multiscale Mapper `MM(X, T, f)` is the nerve tower of the pullback tower `f^*(T)`. -/
@[expose] noncomputable def multiscaleMapper {r : ℝ} (f : X → Z)
    (T : CoverTower.{w, v} (Set.range f) r) : SimplicialComplexTower.{max v u} r :=
  nerveTower (pullbackTower f T)

theorem multiscaleMapper_def {r : ℝ} (f : X → Z) (T : CoverTower.{w, v} (Set.range f) r) :
    multiscaleMapper f T = nerveTower (pullbackTower f T) := rfl

/-- At scale `ε`, `multiscaleMapper f T` recovers the Mapper complex `mapper f (T.obj ε).sets`. -/
theorem multiscaleMapper_complex_eq_mapper {r : ℝ} (f : X → Z)
    (T : CoverTower.{w, v} (Set.range f) r) (ε : {ε : ℝ // r ≤ ε}) :
    ((multiscaleMapper f T).obj ε).complex =
      (mapper f (T.obj ε).sets).toPreAbstractSimplicialComplex :=
  (coverNerve_toPreAbstractSimplicialComplex (pullbackCover f (T.obj ε).sets)
    (pullbackCover_nonempty f (T.obj ε).sets)).symm

theorem multiscaleMapper_map_apply {r : ℝ} (f : X → Z)
    (T : CoverTower.{w, v} (Set.range f) r) {ε ε' : {ε : ℝ // r ≤ ε}} (h : ε.1 ≤ ε'.1)
    (idx : PullbackIdx f (T.obj ε).sets) :
    (multiscaleMapper f T).map h idx = pullbackCoverMap f (T.map h) idx := by rfl

end PullbackFunctoriality

end TowersAndFunctoriality

/-! ### Non-degenerate witness on two real lines -/

section Witness

/-- A two-sheeted continuous lens function collapsing `ℝ ⊕ ℝ` onto `ℝ`. -/
def witnessLens : ℝ ⊕ ℝ → ℝ := Sum.elim id id

theorem witnessLens_continuous : Continuous witnessLens := continuous_id.sumElim continuous_id

/-- A two-bin open cover of `ℝ` by `(-∞, 1)` and `(-1, ∞)`. -/
@[expose] def witnessCover : Fin 2 → Set ℝ :=
  fun i ↦ if i = 0 then Set.Iio (1 : ℝ) else Set.Ioi (-1 : ℝ)

theorem witnessCover_isOpenCover : IsOpenCover witnessCover := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = 0
    · simpa [witnessCover, hi] using isOpen_Iio
    · simpa [witnessCover, hi] using isOpen_Ioi
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases lt_or_ge x (1 : ℝ) with hx | hx
    · exact ⟨0, by simpa [witnessCover] using hx⟩
    · refine ⟨1, ?_⟩
      simp only [witnessCover, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_Ioi]; linarith

theorem witnessPullback_isOpenCover : IsOpenCover (pullbackCover witnessLens witnessCover) :=
  isOpenCover_pullbackCover witnessLens_continuous witnessCover_isOpenCover.isOpen
    (witnessCover_isOpenCover.isCoverOf (Set.range witnessLens))

private theorem not_joined_inl_inr (x y : ℝ) :
    ¬ Joined (Sum.inl x : ℝ ⊕ ℝ) (Sum.inr y : ℝ ⊕ ℝ) := by
  rintro ⟨γ⟩
  have hconn : IsPreconnected (Set.range γ) := by
    rw [← Set.image_univ]; exact isPreconnected_univ.image γ γ.continuous.continuousOn
  obtain ⟨z, hz⟩ := hconn.subset_isClopen isClopen_range_inl
    ⟨Sum.inl x, ⟨0, γ.source⟩, ⟨x, rfl⟩⟩ ⟨1, γ.target⟩
  exact Sum.inl_ne_inr hz

/-- Left-sheet component in bin `0` of the witness cover. -/
def witnessV0L : PullbackIdx witnessLens witnessCover :=
  ⟨0, pathComponentMk ⟨Sum.inl 0, by simp [witnessLens, witnessCover]⟩⟩

/-- Right-sheet component in bin `0` of the witness cover. -/
def witnessV0R : PullbackIdx witnessLens witnessCover :=
  ⟨0, pathComponentMk ⟨Sum.inr 0, by simp [witnessLens, witnessCover]⟩⟩

/-- Left-sheet component in bin `1` of the witness cover. -/
def witnessV1L : PullbackIdx witnessLens witnessCover :=
  ⟨1, pathComponentMk ⟨Sum.inl 0, by
    simp [witnessLens, witnessCover, show (1 : Fin 2) ≠ 0 by decide]⟩⟩

/-- Right-sheet component in bin `1` of the witness cover. -/
def witnessV1R : PullbackIdx witnessLens witnessCover :=
  ⟨1, pathComponentMk ⟨Sum.inr 0, by
    simp [witnessLens, witnessCover, show (1 : Fin 2) ≠ 0 by decide]⟩⟩

/-- The single bin `(-∞, 1)` splits into at least two distinct pullback clusters in `ℝ ⊕ ℝ`. -/
theorem witnessV0L_ne_witnessV0R : witnessV0L ≠ witnessV0R := fun h ↦
  not_joined_inl_inr 0 0 (pathComponentMk_eq_iff.mp (eq_of_heq (Sigma.mk.inj h).2)).joined

theorem witnessV0L_ne_witnessV1L : witnessV0L ≠ witnessV1L := fun h ↦
  absurd (congrArg Sigma.fst h) (by decide)

theorem witnessV0L_ne_witnessV1R : witnessV0L ≠ witnessV1R := fun h ↦
  absurd (congrArg Sigma.fst h) (by decide)

/-- The left-sheet clusters in bins `0` and `1` form a genuine edge of the Mapper graph. -/
theorem witnessEdge_mem_mapperGraph :
    Finset.cons witnessV0L {witnessV1L} (Finset.notMem_singleton.mpr witnessV0L_ne_witnessV1L) ∈
      mapperGraph witnessLens witnessCover := by
  rw [mem_mapperGraph_iff]
  refine ⟨⟨Finset.cons_nonempty _, ⟨Sum.inl 0, Set.mem_iInter₂.mpr fun idx hidx ↦ ?_⟩⟩, ?_⟩
  · rcases Finset.mem_cons.mp hidx with rfl | hidx
    · rw [witnessV0L, pullbackCover_apply, pathComponentSet_eq_pathComponentIn]
      exact mem_pathComponentIn_self (by simp [witnessLens, witnessCover])
    · rw [Finset.mem_singleton.mp hidx, witnessV1L, pullbackCover_apply,
        pathComponentSet_eq_pathComponentIn]
      exact mem_pathComponentIn_self
        (by simp [witnessLens, witnessCover, show (1 : Fin 2) ≠ 0 by decide])
  · rw [Finset.card_cons, Finset.card_singleton]

/-- Clusters on opposite sheets of `ℝ ⊕ ℝ` do not share an edge in the Mapper complex. -/
theorem witnessCrossPair_notMem_mapper :
    Finset.cons witnessV0L {witnessV1R} (Finset.notMem_singleton.mpr witnessV0L_ne_witnessV1R) ∉
      mapper witnessLens witnessCover := by
  rw [mem_mapper_iff]; rintro ⟨_, x, hx⟩
  have hL := Set.mem_iInter₂.mp hx witnessV0L (Finset.mem_cons_self _ _)
  have hR := Set.mem_iInter₂.mp hx witnessV1R
    (Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self _)))
  rw [witnessV0L, pullbackCover_apply, pathComponentSet_eq_pathComponentIn] at hL
  rw [witnessV1R, pullbackCover_apply, pathComponentSet_eq_pathComponentIn] at hR
  exact not_joined_inl_inr 0 0 (hL.joined.trans hR.joined.symm)

/-- A monotone cover tower on `Set.range witnessLens` over scales `ε ≥ 1`. -/
@[expose] def witnessCoverTower : CoverTower.{0, 0} (Set.range witnessLens) 1 where
  obj ε := ⟨Fin 2, fun i ↦ if i = 0 then Set.Iio ε.1 else Set.Ioi (-ε.1), fun x _ ↦ by
    rcases lt_or_ge x ε.1 with hx | hx
    · exact Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
    · exact Set.mem_iUnion.mpr ⟨1, by
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_Ioi]
        linarith [ε.2]⟩⟩
  map h := ⟨id, fun i x hx ↦ by
    by_cases hi : i = 0
    · simp only [hi, id_eq, ↓reduceIte, Set.mem_Iio] at hx ⊢; linarith
    · simp only [hi, id_eq, ↓reduceIte, Set.mem_Ioi] at hx ⊢; linarith⟩
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- At scale `1`, `multiscaleMapper` of `witnessCoverTower` contains the left-sheet edge. -/
theorem witnessMultiscaleMapper_edge_mem :
    Finset.cons witnessV0L {witnessV1L} (Finset.notMem_singleton.mpr witnessV0L_ne_witnessV1L) ∈
      ((multiscaleMapper witnessLens witnessCoverTower).obj ⟨1, le_refl 1⟩).complex := by
  change Finset.cons witnessV0L {witnessV1L}
      (Finset.notMem_singleton.mpr witnessV0L_ne_witnessV1L) ∈
    preCoverNerve (pullbackCover witnessLens witnessCover)
  rw [← coverNerve_toPreAbstractSimplicialComplex (pullbackCover witnessLens witnessCover)
    (pullbackCover_nonempty witnessLens witnessCover),
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
  exact mapperGraph_le_mapper witnessLens witnessCover witnessEdge_mem_mapperGraph

/-- Every bin of `witnessCover` is nonempty (containing `0`). -/
theorem witnessCover_nonempty (i : Fin 2) : (witnessCover i).Nonempty := by
  fin_cases i
  · exact ⟨0, by simp [witnessCover]⟩
  · exact ⟨0, by simp [witnessCover, show (1 : Fin 2) ≠ 0 by decide]⟩

/-- Concrete instantiation of `nerve_theorem_of_pseudoMetric` on `ℝ` covered by `witnessCover`:
every nonempty finite intersection of open rays is convex hence contractible, yielding a homotopy
equivalence `ℝ ≃ₕ (coverNerve witnessCover witnessCover_nonempty).Realization`. -/
theorem witnessCover_nerve_homotopyEquiv :
    Nonempty (ℝ ≃ₕ (coverNerve witnessCover witnessCover_nonempty).Realization) :=
  nerve_theorem_of_pseudoMetric witnessCover witnessCover_isOpenCover witnessCover_nonempty
    fun σ _ hne ↦ by
      have hconv : Convex ℝ (⋂ i ∈ σ, witnessCover i) :=
        convex_iInter fun i ↦ convex_iInter fun _ ↦ by
          fin_cases i
          · simpa [witnessCover] using convex_Iio (1 : ℝ)
          · simpa [witnessCover, show (1 : Fin 2) ≠ 0 by decide] using convex_Ioi (-1 : ℝ)
      exact hconv.contractibleSpace hne

end Witness

end Papers.arxiv_1903_02755
