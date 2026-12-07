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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.Connected.Clopen
public import Papers.arxiv_1903_02755.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.Topology.Homotopy.HomotopyEquiv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone

/-!
# Detecting a Bad Mapper: Reeb Spaces, Topologist's Sine Curve, and Non-Contractibility

This module formalizes Reeb spaces, topological obstructions to good-cover contractibility, and
single-edge Reeb-space non-equivalence on canonical `Mathlib` and `TauCeti` carriers, under
standard Lean axioms:

- `reebRel`, `reebSetoid`, `ReebSpace`, `ReebGraph`, `reebQuotientMap`, `reebFactorMap`: the Reeb
  equivalence relation, quotient space, universal factorization of continuous lens maps, and
  coincidence with fiberwise path-connectedness when fibers are locally path-connected.
- `topologistsSineCurve`, `isConnected_topologistsSineCurve`,
  `not_isPathConnected_topologistsSineCurve`, `exists_reebRel_not_joined_real_codomain`:
  counterexample showing that even for codomain `ℝ`, connected components of fibers need not
  coincide with path-connected components without fiberwise local path-connectedness.
- `pathConnectedSpace_of_contractibleSpace`, `not_contractibleSpace_of_two_pathComponents`,
  `nerve_contractibility_violated_of_multiple_components`, `connectedSpace_reebSpace_iff`,
  `connectedComponentsHomeomorphReebSpace`, `connectedComponentsEquivReebSpace`,
  `mapperEdgeComplex`, `not_homotopyEquiv_edge_of_disconnected_intersection`,
  `not_homotopyEquiv_edge_of_multiple_pathComponents`: topological obstructions to good-cover
  contractibility and homotopy equivalence between restricted Reeb spaces and single Mapper edges.

## Source correspondence

Formalizes Section `sec:det bad` ("Detecting a Bad Mapper") of `main.tex` (`arXiv:1903.02755v2`):
- Definition  (Reeb space and Reeb graph) and the fiber path-connectedness
  remark (`reebRel_iff_joined_of_locallyPathConnected`, `exists_reebRel_not_joined_real_codomain`).
- Good-cover contractibility violation criterion (`β₀ > 1`) and Subsection
  ("Clustering-Dependent Version": `not_homotopyEquiv_edge_of_disconnected_intersection`,
  `not_homotopyEquiv_edge_of_multiple_pathComponents`).
-/

public section

namespace Papers.arxiv_1903_02755

open scoped ContinuousMap

/-! ### Reeb equivalence relation and Reeb space -/

section ReebSpace

variable {X Y : Type*} [TopologicalSpace X]

/-- Two points `p, q : X` are Reeb-equivalent under `f : X → Y` when they lie in the same connected
component of some fiber `f ⁻¹' {c}`. -/
def reebRel (f : X → Y) (p q : X) : Prop :=
  ∃ (c : Y) (hp : p ∈ f ⁻¹' {c}) (hq : q ∈ f ⁻¹' {c}),
    connectedComponent (⟨p, hp⟩ : ↥(f ⁻¹' {c})) = connectedComponent ⟨q, hq⟩

theorem reebRel_def (f : X → Y) (p q : X) :
    reebRel f p q = ∃ (c : Y) (hp : p ∈ f ⁻¹' {c}) (hq : q ∈ f ⁻¹' {c}),
      connectedComponent (⟨p, hp⟩ : ↥(f ⁻¹' {c})) = connectedComponent ⟨q, hq⟩ := by rfl

/-- Characterization of `reebRel` eliminating the auxiliary fiber value `c`. -/
@[simp] theorem reebRel_iff {f : X → Y} {p q : X} :
    reebRel f p q ↔ ∃ h : f p = f q,
      connectedComponent (⟨p, rfl⟩ : ↥(f ⁻¹' {f p})) = connectedComponent ⟨q, h.symm⟩ := by
  rw [reebRel_def]
  refine ⟨fun ⟨c, hp, hq, hcc⟩ ↦ ?_, fun ⟨h, hcc⟩ ↦ ⟨f p, rfl, h.symm, hcc⟩⟩
  obtain rfl : f p = c := hp
  exact ⟨hq.symm, hcc⟩

theorem reebRel_eq_image {f : X → Y} {p q : X} (h : reebRel f p q) : f p = f q :=
  (reebRel_iff.mp h).1

theorem reebRel_refl (f : X → Y) (p : X) : reebRel f p p := ⟨f p, rfl, rfl, rfl⟩

theorem reebRel_symm {f : X → Y} {p q : X} : reebRel f p q → reebRel f q p :=
  fun ⟨c, hp, hq, hcc⟩ ↦ ⟨c, hq, hp, hcc.symm⟩

theorem reebRel_trans {f : X → Y} {p q r : X} (h₁ : reebRel f p q) (h₂ : reebRel f q r) :
    reebRel f p r := by
  obtain ⟨c₁, hp₁, hq₁, hcc₁⟩ := h₁
  obtain ⟨c₂, hq₂, hr₂, hcc₂⟩ := h₂
  obtain rfl : c₁ = c₂ := hq₁.symm.trans hq₂
  exact ⟨c₁, hp₁, hr₂, hcc₁.trans hcc₂⟩

/-- `reebRel f` is an equivalence relation on `X`. -/
theorem reebRel_equivalence (f : X → Y) : Equivalence (reebRel f) :=
  ⟨reebRel_refl f, reebRel_symm, reebRel_trans⟩

/-- The setoid on `X` identifying points in the same connected component of a fiber of `f`. -/
def reebSetoid (f : X → Y) : Setoid X := ⟨reebRel f, reebRel_equivalence f⟩

theorem reebSetoid_def (f : X → Y) : reebSetoid f = ⟨reebRel f, reebRel_equivalence f⟩ := by rfl

@[simp] theorem reebSetoid_r (f : X → Y) (p q : X) :
    (reebSetoid f).r p q ↔ reebRel f p q := Iff.rfl

/-- The Reeb space `R_f(X) = X / ~` equipped with the quotient topology. -/
@[expose] def ReebSpace (f : X → Y) : Type _ := Quotient (reebSetoid f)

/-- When `Y = ℝ`, the Reeb space is called the Reeb graph of `f`. -/
abbrev ReebGraph (f : X → ℝ) : Type _ := ReebSpace f

instance instTopologicalSpaceReebSpace (f : X → Y) : TopologicalSpace (ReebSpace f) :=
  instTopologicalSpaceQuotient

instance instNonemptyReebSpace [Nonempty X] (f : X → Y) : Nonempty (ReebSpace f) :=
  Nonempty.map (Quotient.mk (reebSetoid f)) ‹Nonempty X›

/-- The canonical continuous quotient projection `X → ReebSpace f`. -/
def reebQuotientMap (f : X → Y) : C(X, ReebSpace f) :=
  ⟨Quotient.mk (reebSetoid f), continuous_quot_mk⟩

theorem isQuotientMap_reebQuotientMap (f : X → Y) : Topology.IsQuotientMap (reebQuotientMap f) := by
  exact isQuotientMap_quot_mk

theorem reebQuotientMap_surjective (f : X → Y) : Function.Surjective (reebQuotientMap f) := by
  exact Quotient.mk_surjective

@[simp] theorem reebQuotientMap_eq_iff {f : X → Y} {p q : X} :
    reebQuotientMap f p = reebQuotientMap f q ↔ reebRel f p q := by
  exact Quotient.eq

/-- A continuous lens map `f : X → Y` factors continuously through `ReebSpace f`. -/
def reebFactorMap [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) : C(ReebSpace f, Y) :=
  ⟨Quotient.lift f fun _ _ h ↦ reebRel_eq_image h, hf.quotient_lift _⟩

@[simp] theorem reebFactorMap_comp_quotient [TopologicalSpace Y] (f : X → Y) (hf : Continuous f)
    (x : X) : reebFactorMap f hf (reebQuotientMap f x) = f x := by rfl

@[simp] theorem reebFactorMap_comp_reebQuotientMap [TopologicalSpace Y] (f : X → Y)
    (hf : Continuous f) : (reebFactorMap f hf).comp (reebQuotientMap f) = ⟨f, hf⟩ := by
  ext x; rfl

/-- When every fiber `f ⁻¹' {c}` is locally path-connected, Reeb equivalence coincides with being
joined by a continuous path inside the fiber. -/
theorem reebRel_iff_joined_of_locallyPathConnected (f : X → Y)
    (hloc : ∀ c : Y, LocallyPathConnectedSpace ↥(f ⁻¹' {c})) {p q : X} :
    reebRel f p q ↔ ∃ (c : Y) (hp : p ∈ f ⁻¹' {c}) (hq : q ∈ f ⁻¹' {c}),
      Joined (⟨p, hp⟩ : ↥(f ⁻¹' {c})) ⟨q, hq⟩ := by
  rw [reebRel_def]
  refine exists_congr fun c ↦ exists_congr fun hp ↦ exists_congr fun hq ↦ ?_
  have := hloc c
  rw [← pathComponent_eq_connectedComponent, ← pathComponent_eq_connectedComponent]
  constructor
  · intro h
    exact (mem_pathComponent_iff.mp (h ▸ mem_pathComponent_self (⟨p, hp⟩ : ↥(f ⁻¹' {c})))).symm
  · intro h
    ext z
    simp only [mem_pathComponent_iff]
    exact ⟨fun hpz ↦ h.symm.trans hpz, fun hqz ↦ h.trans hqz⟩

end ReebSpace

/-! ### Topologist's sine curve counterexample for fiber path-connectedness over `ℝ` -/

section TopologistsSineCurve

/-- The sinusoidal graph branch `{(x, sin (1 / x)) | x > 0}` in `ℝ × ℝ`. -/
noncomputable def sineCurveBranch : Set (ℝ × ℝ) :=
  (fun x : ℝ ↦ (x, Real.sin (1 / x))) '' Set.Ioi 0

theorem sineCurveBranch_def :
    sineCurveBranch = (fun x : ℝ ↦ (x, Real.sin (1 / x))) '' Set.Ioi 0 := by rfl

@[simp] theorem mem_sineCurveBranch_iff {z : ℝ × ℝ} :
    z ∈ sineCurveBranch ↔ 0 < z.1 ∧ z.2 = Real.sin (1 / z.1) := by
  rw [sineCurveBranch_def]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨hx, rfl⟩, fun ⟨hx, hy⟩ ↦ ⟨z.1, hx, Prod.ext rfl hy.symm⟩⟩

/-- The closed topologist's sine curve `({0} × [-1, 1]) ∪ {(x, sin (1 / x)) | x > 0}` in `ℝ²`. -/
noncomputable def topologistsSineCurve : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1} ∪ sineCurveBranch

theorem topologistsSineCurve_def :
    topologistsSineCurve =
      {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1} ∪ sineCurveBranch := by rfl

@[simp] theorem mem_topologistsSineCurve_iff {z : ℝ × ℝ} :
    z ∈ topologistsSineCurve ↔
      (z.1 = 0 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1) ∨ (0 < z.1 ∧ z.2 = Real.sin (1 / z.1)) := by
  rw [topologistsSineCurve_def, Set.mem_union, mem_sineCurveBranch_iff]; rfl

theorem zero_mem_topologistsSineCurve : ((0 : ℝ), (0 : ℝ)) ∈ topologistsSineCurve :=
  mem_topologistsSineCurve_iff.mpr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)

theorem inv_pi_mem_topologistsSineCurve : ((1 / Real.pi : ℝ), (0 : ℝ)) ∈ topologistsSineCurve :=
  mem_topologistsSineCurve_iff.mpr
    (Or.inr ⟨div_pos one_pos Real.pi_pos, by rw [one_div_one_div, Real.sin_pi]⟩)

theorem isConnected_sineCurveBranch : IsConnected sineCurveBranch := by
  rw [sineCurveBranch_def]
  refine isConnected_Ioi.image _ (continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn ?_))
  exact continuousOn_const.div continuousOn_id fun _ hx ↦ ne_of_gt hx

private theorem verticalSegment_subset_closure_sineCurveBranch :
    {z : ℝ × ℝ | z.1 = 0 ∧ z.2 ∈ Set.Icc (-1 : ℝ) 1} ⊆ closure sineCurveBranch := by
  rintro ⟨x, y⟩ ⟨rfl : x = 0, hy⟩
  let θ : ℝ := Real.arcsin y
  have hθ_ge : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin y
  let seq : ℕ → ℝ × ℝ := fun n ↦ (1 / (2 * Real.pi * ((n : ℝ) + 1) + θ), y)
  have hpos : ∀ n : ℕ, 0 < 2 * Real.pi * ((n : ℝ) + 1) + θ := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_pos]
  have hmem : ∀ n : ℕ, seq n ∈ sineCurveBranch := fun n ↦ by
    rw [mem_sineCurveBranch_iff]
    refine ⟨div_pos one_pos (hpos n), ?_⟩
    dsimp [seq]
    rw [one_div_one_div, add_comm,
      show 2 * Real.pi * ((n : ℝ) + 1) = (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_arcsin hy.1 hy.2]
  have htend : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.pi * ((n : ℝ) + 1) + θ)
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 * Real.pi * ((n : ℝ) + 1) + θ))
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp htend
  have hlim : Filter.Tendsto seq Filter.atTop (nhds ((0 : ℝ), y)) :=
    hlim1.prodMk_nhds tendsto_const_nhds
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- The topologist's sine curve is connected. -/
theorem isConnected_topologistsSineCurve : IsConnected topologistsSineCurve := by
  refine isConnected_sineCurveBranch.subset_closure Set.subset_union_right ?_
  rw [topologistsSineCurve_def]
  exact Set.union_subset verticalSegment_subset_closure_sineCurveBranch subset_closure

instance instConnectedSpaceTopologistsSineCurve : ConnectedSpace ↥topologistsSineCurve :=
  Subtype.connectedSpace isConnected_topologistsSineCurve

/-- No continuous path in `topologistsSineCurve` joins `(0, 0)` to `(1 / π, 0)`. -/
theorem not_joinedIn_topologistsSineCurve :
    ¬ JoinedIn topologistsSineCurve (0, 0) (1 / Real.pi, 0) := by
  rintro ⟨γ, hγ⟩
  let g : ℝ → ℝ × ℝ := fun t ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
  have hg_mem : ∀ t : ℝ, g t ∈ topologistsSineCurve := fun t ↦ hγ _
  have hg_zero : g 0 = (0, 0) := by simp [g, Set.projIcc_left]
  have hg_one : g 1 = (1 / Real.pi, 0) := by simp [g, Set.projIcc_right]
  let Z : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (g t).1 = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_eq (continuous_fst.comp hg_cont) continuous_const)
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hg_zero]⟩
  have hZ_bdd : BddAbove Z := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
    have hx0 : (g 1).1 = 0 := h1 ▸ ht₀_mem.2
    rw [hg_one] at hx0
    exact ne_of_gt (div_pos one_pos Real.pi_pos) hx0
  have hcont_at : Filter.Tendsto (fun t : ℝ ↦ (g t).2) (nhds t₀) (nhds (g t₀).2) :=
    (continuous_snd.comp hg_cont).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhds_nhds.mp hcont_at (1 / 2 : ℝ) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt_one (by linarith)
  have ht₁_notMem : t₁ ∉ Z := fun hmem ↦ not_le_of_gt ht₀_lt_t₁ (le_csSup hZ_bdd hmem)
  have hx₁_pos : 0 < (g t₁).1 := by
    have hne : (g t₁).1 ≠ 0 := fun h0 ↦
      ht₁_notMem ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₁.le, min_le_left _ _⟩, h0⟩
    exact (mem_topologistsSineCurve_iff.mp (hg_mem t₁)).resolve_left (fun h ↦ hne h.1) |>.1
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 / (g t₁).1) / (2 * Real.pi))
  have hk_mul : 1 / (g t₁).1 < 2 * Real.pi * (k : ℝ) := by
    have := (div_lt_iff₀ h2pi).mp hk; linarith
  let d₁ : ℝ := 2 * Real.pi * (k : ℝ) + Real.pi / 2
  let d₂ : ℝ := 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2
  have hd₁_gt : 1 / (g t₁).1 < d₁ := by dsimp only [d₁]; linarith [Real.pi_pos, hk_mul]
  have hd₂_gt : 1 / (g t₁).1 < d₂ := by dsimp only [d₂]; linarith [Real.pi_pos, hk_mul]
  have hd₁_pos : 0 < d₁ := lt_trans (div_pos one_pos hx₁_pos) hd₁_gt
  have hd₂_pos : 0 < d₂ := lt_trans (div_pos one_pos hx₁_pos) hd₂_gt
  have ha_mem : 1 / d₁ ∈ Set.Icc (g t₀).1 (g t₁).1 := by
    rw [ht₀_mem.2]
    exact ⟨(div_pos one_pos hd₁_pos).le, (one_div_le hd₁_pos hx₁_pos).mpr hd₁_gt.le⟩
  have hb_mem : 1 / d₂ ∈ Set.Icc (g t₀).1 (g t₁).1 := by
    rw [ht₀_mem.2]
    exact ⟨(div_pos one_pos hd₂_pos).le, (one_div_le hd₂_pos hx₁_pos).mpr hd₂_gt.le⟩
  have hfg_cont : ContinuousOn (fun t : ℝ ↦ (g t).1) (Set.Icc t₀ t₁) :=
    (continuous_fst.comp hg_cont).continuousOn
  obtain ⟨sa, hsa_Icc, hsa_eq⟩ := intermediate_value_Icc ht₀_lt_t₁.le hfg_cont ha_mem
  obtain ⟨sb, hsb_Icc, hsb_eq⟩ := intermediate_value_Icc ht₀_lt_t₁.le hfg_cont hb_mem
  dsimp only at hsa_eq hsb_eq
  have hsa_pos : 0 < (g sa).1 := hsa_eq ▸ div_pos one_pos hd₁_pos
  have hsb_pos : 0 < (g sb).1 := hsb_eq ▸ div_pos one_pos hd₂_pos
  have hya : (g sa).2 = 1 := by
    rcases mem_topologistsSineCurve_iff.mp (hg_mem sa) with ⟨h0, _⟩ | ⟨_, hy⟩
    · linarith
    · rw [hy, hsa_eq, one_div_one_div,
        show d₁ = Real.pi / 2 + (k : ℤ) * (2 * Real.pi) by dsimp [d₁]; push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hyb : (g sb).2 = -1 := by
    rcases mem_topologistsSineCurve_iff.mp (hg_mem sb) with ⟨h0, _⟩ | ⟨_, hy⟩
    · linarith
    · rw [hy, hsb_eq, one_div_one_div,
        show d₂ = -(Real.pi / 2) + ((k : ℤ) + 1 : ℤ) * (2 * Real.pi) by
          dsimp [d₂]; push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hbd : t₁ - t₀ ≤ δ / 2 := by linarith [min_le_right 1 (t₀ + δ / 2)]
  have hsa_dist : dist sa t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsa_Icc.1)]; linarith [hsa_Icc.2]
  have hsb_dist : dist sb t₀ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsb_Icc.1)]; linarith [hsb_Icc.2]
  have hclose_a : |(g sa).2 - (g t₀).2| < 1 / 2 := by simpa [Real.dist_eq] using hclose hsa_dist
  have hclose_b : |(g sb).2 - (g t₀).2| < 1 / 2 := by simpa [Real.dist_eq] using hclose hsb_dist
  rw [hya] at hclose_a
  rw [hyb] at hclose_b
  linarith [abs_lt.mp hclose_a, abs_lt.mp hclose_b]

/-- The topologist's sine curve is connected yet not path-connected. -/
theorem not_isPathConnected_topologistsSineCurve : ¬ IsPathConnected topologistsSineCurve :=
  fun hpc ↦ not_joinedIn_topologistsSineCurve
    (hpc.joinedIn (0, 0) zero_mem_topologistsSineCurve
      (1 / Real.pi, 0) inv_pi_mem_topologistsSineCurve)

theorem not_pathConnectedSpace_topologistsSineCurve :
    ¬ PathConnectedSpace ↥topologistsSineCurve :=
  fun _ ↦ not_isPathConnected_topologistsSineCurve
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

/-- Constant real-valued lens map `f ≡ 0` on the topologist's sine curve (`Y = ℝ`). -/
def sineCurveConstLens : ↥topologistsSineCurve → ℝ := fun _ ↦ 0

theorem sineCurveConstLens_def : sineCurveConstLens = fun _ ↦ (0 : ℝ) := by rfl

@[simp] theorem sineCurveConstLens_apply (x : ↥topologistsSineCurve) :
    sineCurveConstLens x = 0 := by rfl

theorem continuous_sineCurveConstLens : Continuous sineCurveConstLens := continuous_const

/-- Counterexample showing that codomain `Y = ℝ` alone does not make fiberwise connected components
coincide with fiberwise path-connected components: under `sineCurveConstLens : S → ℝ`, two points
lie in the same connected component of `f⁻¹(0)` (`reebRel` holds), yet cannot be joined by any path
in `f⁻¹(0)`. -/
theorem exists_reebRel_not_joined_real_codomain :
    ∃ (p q : ↥topologistsSineCurve),
      reebRel sineCurveConstLens p q ∧
      ¬ ∃ (c : ℝ) (hp : p ∈ sineCurveConstLens ⁻¹' {c}) (hq : q ∈ sineCurveConstLens ⁻¹' {c}),
          Joined (⟨p, hp⟩ : ↥(sineCurveConstLens ⁻¹' {c})) ⟨q, hq⟩ := by
  let p : ↥topologistsSineCurve := ⟨(0, 0), zero_mem_topologistsSineCurve⟩
  let q : ↥topologistsSineCurve := ⟨(1 / Real.pi, 0), inv_pi_mem_topologistsSineCurve⟩
  refine ⟨p, q, ?_, ?_⟩
  · rw [reebRel_iff]
    refine ⟨rfl, ?_⟩
    have hpre : PreconnectedSpace ↥(sineCurveConstLens ⁻¹' {sineCurveConstLens p}) :=
      Subtype.preconnectedSpace (by
        rw [show sineCurveConstLens ⁻¹' {sineCurveConstLens p} = Set.univ by ext; simp]
        exact isPreconnected_univ)
    rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ]
  · rintro ⟨_, _, _, ⟨γ⟩⟩
    refine not_joinedIn_topologistsSineCurve ?_
    rw [joinedIn_iff_joined zero_mem_topologistsSineCurve inv_pi_mem_topologistsSineCurve]
    exact ⟨γ.map continuous_subtype_val⟩

end TopologistsSineCurve

/-! ### Non-contractibility criteria and Reeb space connectedness -/

section NonContractibilityAndReebConnectedness

/-- Every contractible space is path-connected (has a single path-connected component). -/
theorem pathConnectedSpace_of_contractibleSpace {A : Type*} [TopologicalSpace A]
    [ContractibleSpace A] : PathConnectedSpace A := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit A
  exact e.symm.pathConnectedSpace

theorem connectedSpace_of_contractibleSpace {A : Type*} [TopologicalSpace A]
    [ContractibleSpace A] : ConnectedSpace A := by
  have := pathConnectedSpace_of_contractibleSpace (A := A)
  infer_instance

/-- If two points of `A` lie in distinct path-connected components, `A` is not contractible. -/
theorem not_contractibleSpace_of_not_joined {A : Type*} [TopologicalSpace A]
    (h : ∃ x y : A, ¬ Joined x y) : ¬ ContractibleSpace A := by
  intro _
  have := pathConnectedSpace_of_contractibleSpace (A := A)
  obtain ⟨x, y, hxy⟩ := h
  exact hxy (PathConnectedSpace.joined x y)

/-- A space with more than one path-connected component (`Nontrivial (ZerothHomotopy A)`) cannot be
contractible. -/
theorem not_contractibleSpace_of_two_pathComponents {A : Type*} [TopologicalSpace A]
    (h : Nontrivial (ZerothHomotopy A)) : ¬ ContractibleSpace A := by
  obtain ⟨c₁, c₂, hne⟩ := h
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective c₁
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective c₂
  exact not_contractibleSpace_of_not_joined ⟨x, y, fun hxy ↦ hne (Quotient.sound hxy)⟩

/-- `ℕ∞`-valued count `β₀(A)` of connected components of a topological space `A`. -/
noncomputable def zerothBettiCard (A : Type*) [TopologicalSpace A] : ℕ∞ :=
  ENat.card (ConnectedComponents A)

theorem zerothBettiCard_def (A : Type*) [TopologicalSpace A] :
    zerothBettiCard A = ENat.card (ConnectedComponents A) := by rfl

theorem one_lt_zerothBettiCard_iff {A : Type*} [TopologicalSpace A] :
    1 < zerothBettiCard A ↔ Nontrivial (ConnectedComponents A) := by
  rw [zerothBettiCard_def, ENat.one_lt_card_iff_nontrivial]

/-- A space with more than one connected component (`β₀(A) > 1`) is neither connected nor
contractible. -/
theorem not_connectedSpace_of_nontrivial_connectedComponents {A : Type*} [TopologicalSpace A]
    (h : Nontrivial (ConnectedComponents A)) : ¬ ConnectedSpace A :=
  fun _ ↦ not_subsingleton (ConnectedComponents A) inferInstance

theorem not_contractibleSpace_of_nontrivial_connectedComponents {A : Type*} [TopologicalSpace A]
    (h : Nontrivial (ConnectedComponents A)) : ¬ ContractibleSpace A := fun _ ↦
  not_connectedSpace_of_nontrivial_connectedComponents h
    (connectedSpace_of_contractibleSpace (A := A))

/-- Sufficient condition for Nerve Theorem contractibility failure: if a simplex `σ` of a cover
nerve has intersection `⋂ v ∈ σ, C v` with multiple path-connected components, the good-cover
contractibility condition fails at `σ`. -/
theorem nerve_contractibility_violated_of_multiple_components {X V : Type*} [TopologicalSpace X]
    {C : V → Set X} {hC : ∀ v, (C v).Nonempty}
    (h : ∃ σ ∈ coverNerve C hC, Nontrivial (ZerothHomotopy ↥(⋂ v ∈ σ, C v))) :
    ¬ ∀ σ ∈ coverNerve C hC, ContractibleSpace ↥(⋂ v ∈ σ, C v) := by
  obtain ⟨σ, hσ, hmult⟩ := h
  exact fun hgood ↦ not_contractibleSpace_of_two_pathComponents hmult (hgood σ hσ)

/-- Connected-component (`β₀ > 1`) formulation of the bad-Mapper nerve contractibility violation. -/
theorem mapper_nerve_violated_of_one_lt_zerothBettiCard {X Z ι : Type*} [TopologicalSpace X]
    {f : X → Z} {U : ι → Set Z}
    (h : ∃ σ ∈ mapper f U, 1 < zerothBettiCard ↥(⋂ idx ∈ σ, pullbackCover f U idx)) :
    ∃ σ ∈ mapper f U, ¬ ContractibleSpace ↥(⋂ idx ∈ σ, pullbackCover f U idx) := by
  obtain ⟨σ, hσ, hcard⟩ := h
  exact ⟨σ, hσ, not_contractibleSpace_of_nontrivial_connectedComponents
    (one_lt_zerothBettiCard_iff.mp hcard)⟩

/-- Every fiber of `reebQuotientMap f : A → ReebSpace f` is nonempty and connected in `A`. -/
theorem isConnected_preimage_reebQuotientMap {A Y : Type*} [TopologicalSpace A] (f : A → Y)
    (y : ReebSpace f) : IsConnected (reebQuotientMap f ⁻¹' {y}) := by
  obtain ⟨x, rfl⟩ := reebQuotientMap_surjective f y
  let x' : ↥(f ⁻¹' {f x}) := ⟨x, rfl⟩
  have hfib : reebQuotientMap f ⁻¹' {reebQuotientMap f x} =
      Subtype.val '' (connectedComponent x' : Set ↥(f ⁻¹' {f x})) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, reebQuotientMap_eq_iff, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨hxz, hcc⟩ := reebRel_iff.mp (reebRel_symm hz)
      exact ⟨⟨z, hxz.symm⟩, connectedComponent_eq_iff_mem.mp hcc.symm, rfl⟩
    · rintro ⟨⟨z, hz⟩, hmem, rfl⟩
      exact reebRel_symm (reebRel_iff.mpr ⟨hz.symm, (connectedComponent_eq_iff_mem.mpr hmem).symm⟩)
  rw [hfib]
  exact isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn

/-- The quotient projection `A → ReebSpace f` induces a canonical homeomorphism on `π₀`
(`ConnectedComponents`). -/
noncomputable def connectedComponentsHomeomorphReebSpace {A Y : Type*} [TopologicalSpace A]
    (f : A → Y) : ConnectedComponents A ≃ₜ ConnectedComponents (ReebSpace f) :=
  (isQuotientMap_reebQuotientMap f).isCoinducing.connectedComponentsHomeomorph
    (isConnected_preimage_reebQuotientMap f)

/-- Canonical bijection between connected components of `A` and connected components of
`ReebSpace f`. -/
noncomputable def connectedComponentsEquivReebSpace {A Y : Type*} [TopologicalSpace A]
    (f : A → Y) : ConnectedComponents A ≃ ConnectedComponents (ReebSpace f) :=
  (connectedComponentsHomeomorphReebSpace f).toEquiv

@[simp] theorem connectedComponentsEquivReebSpace_mk {A Y : Type*} [TopologicalSpace A]
    (f : A → Y) (x : A) :
    connectedComponentsEquivReebSpace f (.mk x) = .mk (reebQuotientMap f x) :=
  (isQuotientMap_reebQuotientMap f).isCoinducing.connectedComponentsHomeomorph_mk
    (isConnected_preimage_reebQuotientMap f) x

@[simp] theorem connectedComponentsEquivReebSpace_symm_mk {A Y : Type*} [TopologicalSpace A]
    (f : A → Y) (x : A) :
    (connectedComponentsEquivReebSpace f).symm (.mk (reebQuotientMap f x)) = .mk x :=
  (isQuotientMap_reebQuotientMap f).isCoinducing.connectedComponentsHomeomorph_symm_mk_apply
    (isConnected_preimage_reebQuotientMap f) x

@[simp] theorem zerothBettiCard_reebSpace {A Y : Type*} [TopologicalSpace A] (f : A → Y) :
    zerothBettiCard (ReebSpace f) = zerothBettiCard A :=
  ENat.card_congr (connectedComponentsEquivReebSpace f).symm

/-- `ReebSpace f` is connected if and only if `A` is connected. -/
@[simp] theorem connectedSpace_reebSpace_iff {A Y : Type*} [TopologicalSpace A] (f : A → Y) :
    ConnectedSpace (ReebSpace f) ↔ ConnectedSpace A := by
  refine ⟨fun hconn ↦ ?_, fun _ ↦
    (reebQuotientMap_surjective f).connectedSpace (reebQuotientMap f).continuous⟩
  obtain ⟨y⟩ := hconn.toNonempty
  obtain ⟨x₀, _⟩ := reebQuotientMap_surjective f y
  have hsub : Subsingleton (ConnectedComponents A) :=
    (connectedComponentsEquivReebSpace f).injective.subsingleton
  have huniv : connectedComponent x₀ = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, ← connectedComponent_eq_iff_mem]
    exact ConnectedComponents.coe_eq_coe.mp (Subsingleton.elim (x : ConnectedComponents A) x₀)
  exact @ConnectedSpace.mk A _ ⟨huniv ▸ isPreconnected_connectedComponent⟩ ⟨x₀⟩

/-- The abstract 1-simplex `⊤` on `Bool = {false, true}`, representing a single Mapper edge. -/
def mapperEdgeComplex : AbstractSimplicialComplex Bool := ⊤

theorem mapperEdgeComplex_def : mapperEdgeComplex = (⊤ : AbstractSimplicialComplex Bool) := by rfl

/-- Restricting a pair of clusters `Cu, Cv` with nonempty intersection `Cu ∩ Cv` to `↥(Cu ∩ Cv)`
has nerve equal to the single edge `mapperEdgeComplex`. -/
theorem coverNerve_restrictedPair_eq_mapperEdgeComplex {X : Type*} {Cu Cv : Set X}
    (hne : (Cu ∩ Cv).Nonempty) :
    coverNerve (fun b : Bool ↦ Subtype.val ⁻¹' (cond b Cv Cu) : Bool → Set ↥(Cu ∩ Cv))
      (fun b ↦ by
        obtain ⟨x, hx⟩ := hne
        exact ⟨⟨x, hx⟩, by cases b <;> simp [hx.1, hx.2]⟩) = mapperEdgeComplex :=
  SetLike.ext fun σ ↦ by
    rw [mapperEdgeComplex_def, mem_coverNerve_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
    refine and_iff_left_of_imp fun _ ↦ ?_
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩, Set.mem_iInter₂.mpr fun b _ ↦ by cases b <;> simp [hx.1, hx.2]⟩

/-- The geometric realization of a single Mapper edge `mapperEdgeComplex` is contractible. -/
instance instContractibleSpaceMapperEdgeRealization :
    ContractibleSpace mapperEdgeComplex.Realization := by
  rw [mapperEdgeComplex_def]
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := false) ⟨?_, ?_⟩
  · simp [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff]
  · intro σ _
    simp [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff]

instance instConnectedSpaceMapperEdgeRealization :
    ConnectedSpace mapperEdgeComplex.Realization :=
  connectedSpace_of_contractibleSpace

/-- When the intersection `Cu ∩ Cv` of two clusters is disconnected (`Nontrivial
(ConnectedComponents ↥(Cu ∩ Cv))`), the Reeb space of `Cu ∩ Cv` under `f` is also disconnected and
therefore cannot be homotopy equivalent to the realization of the single Mapper edge. -/
theorem not_homotopyEquiv_edge_of_disconnected_intersection {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) {Cu Cv : Set X}
    (hdisc : Nontrivial (ConnectedComponents ↥(Cu ∩ Cv))) :
    IsEmpty (ReebSpace (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) ≃ₕ mapperEdgeComplex.Realization) := by
  refine ⟨fun e ↦ ?_⟩
  let fR : ↥(Cu ∩ Cv) → Y := f ∘ Subtype.val
  have : ContractibleSpace (ReebSpace fR) := e.contractibleSpace
  have hconnReeb : ConnectedSpace (ReebSpace fR) := connectedSpace_of_contractibleSpace
  exact not_connectedSpace_of_nontrivial_connectedComponents hdisc
    ((connectedSpace_reebSpace_iff fR).mp hconnReeb)

/-- Direct path-component phrasing: when `Cu ∩ Cv` is locally path-connected and has more than one
path-connected component (`Nontrivial (ZerothHomotopy ↥(Cu ∩ Cv))`), the Reeb space of `Cu ∩ Cv`
under `f` cannot be homotopy equivalent to the realization of the single Mapper edge. -/
theorem not_homotopyEquiv_edge_of_multiple_pathComponents {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) {Cu Cv : Set X} [LocallyPathConnectedSpace ↥(Cu ∩ Cv)]
    (hdisc : Nontrivial (ZerothHomotopy ↥(Cu ∩ Cv))) :
    IsEmpty (ReebSpace (f ∘ (Subtype.val : ↥(Cu ∩ Cv) → X)) ≃ₕ mapperEdgeComplex.Realization) := by
  refine not_homotopyEquiv_edge_of_disconnected_intersection f ?_
  obtain ⟨c₁, c₂, hne⟩ := hdisc
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective c₁
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective c₂
  refine ⟨⟨(x : ConnectedComponents ↥(Cu ∩ Cv)), (y : ConnectedComponents ↥(Cu ∩ Cv)), fun h ↦ ?_⟩⟩
  have hcc : connectedComponent x = connectedComponent y := ConnectedComponents.coe_eq_coe.mp h
  rw [← pathComponent_eq_connectedComponent, ← pathComponent_eq_connectedComponent] at hcc
  exact hne (Quotient.sound (mem_pathComponent_iff.mp (hcc ▸ mem_pathComponent_self x)).symm)

end NonContractibilityAndReebConnectedness

end Papers.arxiv_1903_02755
