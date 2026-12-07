module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946,
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.MultiCommodity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Multiscale Transportation Networks: Topology, Flow Spaces, and Max-Flow Min-Cut

This module formalizes the network topology, incidence matrices, equilibrium flow spaces,
path-preference simplices, capacity-feasibility regions, and max-flow min-cut characterization
for multiscale dynamical transportation networks under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_00946.Link`, `Papers.arxiv_1902_00946.IsTrafficNetwork`,
  `Papers.arxiv_1902_00946.IsTrafficNetwork.link_ne`,
  `Papers.arxiv_1902_00946.IsTrafficNetwork.exists_outgoing_of_ne_sink`: directed multigraph
  carrier without self-loops, allowing cycles, where every link lies on a simple `o`–`d` path.
* `Papers.arxiv_1902_00946.toAssignment`, `Papers.arxiv_1902_00946.ofAssignment`,
  `Papers.arxiv_1902_00946.nodeLinkMatrix`, `Papers.arxiv_1902_00946.linkPathMatrix`,
  `Papers.arxiv_1902_00946.mulVec_nodeLinkMatrix_apply`,
  `Papers.arxiv_1902_00946.mulVec_linkPathMatrix_eq_pathFlowToArc`: incidence matrices and
  bridge identities to `TauCeti.excessAt` and `TauCeti.pathFlowToArc`.
* `Papers.arxiv_1902_00946.simplexProj`: orthogonal projection onto the zero-sum hyperplane.
* `Papers.arxiv_1902_00946.IsEqFlow`, `Papers.arxiv_1902_00946.pathSimplex`,
  `Papers.arxiv_1902_00946.eqFlow`: equilibrium flows, path-preference simplex, and linear
  path-to-link equilibrium map.
* `Papers.arxiv_1902_00946.feasibleFlows`, `Papers.arxiv_1902_00946.feasiblePathPrefs`,
  `Papers.arxiv_1902_00946.openPathPrefs`, `Papers.arxiv_1902_00946.minCutCapacity`,
  `Papers.arxiv_1902_00946.exists_pathFlow_and_circulation_of_isEqFlow`,
  `Papers.arxiv_1902_00946.exists_feasible_eqFlow_iff_lt_minCutCapacity`,
  `Papers.arxiv_1902_00946.nonempty_openPathPrefs_of_pos_of_lt_minCutCapacity`: convexity,
  closure, flow-cut duality, and nonempty relative interior below min-cut capacity.

## Source correspondence

Formalized from `tolls_TAC_rev_2_submitted_Arxiv.tex`
(`arXiv:1902.00946v3`), Section II.1–II.2:
* Notation (`\Phi = I - |\mathcal{A}|^{-1}\mathbf{1}\mathbf{1}'`):
  `Papers.arxiv_1902_00946.simplexProj`.
* Transportation network topology: `Papers.arxiv_1902_00946.Link`,
  `Papers.arxiv_1902_00946.IsTrafficNetwork`,
  `Papers.arxiv_1902_00946.nodeLinkMatrix`, `Papers.arxiv_1902_00946.linkPathMatrix`.
* Eq. (1): `Papers.arxiv_1902_00946.IsEqFlow`.
* Eqs. (2)–(3): `Papers.arxiv_1902_00946.pathSimplex`,
  `Papers.arxiv_1902_00946.eqFlow`, `Papers.arxiv_1902_00946.isEqFlow_eqFlow`.
* Feasible flows, path preferences, and min-cut characterization:
  `Papers.arxiv_1902_00946.feasibleFlows`, `Papers.arxiv_1902_00946.feasiblePathPrefs`,
  `Papers.arxiv_1902_00946.openPathPrefs`, `Papers.arxiv_1902_00946.minCutCapacity`,
  `Papers.arxiv_1902_00946.exists_feasible_eqFlow_iff_lt_minCutCapacity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1902_00946

open Finset
open scoped ENNReal Matrix RealInnerProductSpace

section Topology

variable {V : Type*}

/-- A directed link in the multigraph defined by an explicit arrow family `Q`, bundled with its
tail vertex `e.1` and head vertex `e.2.1`. -/
abbrev Link (Q : V → V → Type*) : Type _ := Σ u v, Q u v

/-- A transportation network topology with origin `o` and destination `d`: a finite directed
multigraph without self-loops, where `o ≠ d`, `d` is reachable from `o`, and every link lies on
some simple path from `o` to `d`. Cycles are allowed. -/
class IsTrafficNetwork (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) : Prop where
  /-- The multigraph has no self-loops. -/
  loopFree : ∀ v, IsEmpty (Q v v)
  /-- The origin and destination are distinct. -/
  ne : o ≠ d
  /-- The destination is reachable from the origin by a simple path. -/
  reachable : Nonempty (TauCeti.SimplePath Q o d)
  /-- Every link lies on at least one simple path from `o` to `d`. -/
  everyLinkOnPath : ∀ e : Link Q, ∃ γ : TauCeti.SimplePath Q o d, e ∈ γ.1.arrows

/-- Scoped `Fintype` instance on simple paths `TauCeti.SimplePath Q s t` when vertices and
arrow fibers are finite. -/
noncomputable scoped instance instFintypeSimplePath (Q : V → V → Type*) [Finite V]
    [∀ u v, Finite (Q u v)] (s t : V) : Fintype (TauCeti.SimplePath Q s t) :=
  Fintype.ofFinite _

/-- The `TauCeti.simplePathFinset Q s t` agrees with `Finset.univ`. -/
theorem simplePathFinset_eq_univ (Q : V → V → Type*) [Finite V] [∀ u v, Finite (Q u v)]
    (s t : V) : TauCeti.simplePathFinset Q s t = Finset.univ := by
  ext γ
  simp

section TrafficNetworkLemmas

variable {Q : V → V → Type*}

/-- Every link of a loop-free traffic network has distinct tail and head vertices. -/
theorem IsTrafficNetwork.link_ne [Fintype V] [∀ u v, Fintype (Q u v)] {o d : V}
    [IsTrafficNetwork Q o d] (e : Link Q) : e.1 ≠ e.2.1 := by
  intro h
  rcases e with ⟨u, v, a⟩
  dsimp only at h
  subst h
  exact (IsTrafficNetwork.loopFree (Q := Q) (o := o) (d := d) u).false a

/-- No arrow traversed by a simple `o`–`d` path has tail equal to `d`. -/
theorem simplePath_fst_ne_target {o d : V} (γ : TauCeti.SimplePath Q o d) {e : Link Q}
    (he : e ∈ γ.1.arrows) : e.1 ≠ d :=
  γ.2.fst_ne_of_mem_arrows he

/-- No arrow traversed by a simple `o`–`d` path has head equal to `o`. -/
theorem simplePath_snd_ne_source {o d : V} (γ : TauCeti.SimplePath Q o d) {e : Link Q}
    (he : e ∈ γ.1.arrows) : e.2.1 ≠ o := by
  intro h
  have hnodup : (o :: γ.1.arrows.map fun a ↦ a.2.1).Nodup := by
    rw [← TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact (TauCeti.ArrowWalk.isPath_def γ.1).1 γ.2
  have hmem : e.2.1 ∈ γ.1.arrows.map fun a ↦ a.2.1 := List.mem_map_of_mem he
  rw [h] at hmem
  exact (List.nodup_cons.1 hnodup).1 hmem

/-- Any walk between distinct vertices contains an arrow whose tail is the start vertex. -/
private theorem exists_arrow_fst_eq_of_ne {s t : V} (p : TauCeti.ArrowWalk Q s t)
    (hst : s ≠ t) : ∃ a ∈ p.arrows, a.1 = s := by
  induction p with
  | nil => exact (hst rfl).elim
  | @cons m _ q a ih =>
    by_cases hsm : s = m
    · subst hsm
      exact ⟨⟨s, _, a⟩, by simp, rfl⟩
    · obtain ⟨b, hb, hbs⟩ := ih hsm
      exact ⟨b, by simp [hb], hbs⟩

/-- Any non-destination vertex `v ≠ d` that is either the origin `o` or an endpoint of some link
has at least one outgoing link. -/
theorem IsTrafficNetwork.exists_outgoing_of_ne_sink [Fintype V] [∀ u v, Fintype (Q u v)]
    {o d : V} [IsTrafficNetwork Q o d] {v : V} (hv : v ≠ d)
    (hreach : v = o ∨ ∃ e : Link Q, e.1 = v ∨ e.2.1 = v) :
    ∃ e' : Link Q, e'.1 = v := by
  rcases hreach with rfl | ⟨e, he | he⟩
  · obtain ⟨γ⟩ := IsTrafficNetwork.reachable (Q := Q) (o := v) (d := d)
    obtain ⟨a, -, ha⟩ := exists_arrow_fst_eq_of_ne γ.1 (IsTrafficNetwork.ne (Q := Q))
    exact ⟨a, ha⟩
  · exact ⟨e, he⟩
  · obtain ⟨γ, hγ⟩ := IsTrafficNetwork.everyLinkOnPath (Q := Q) (o := o) (d := d) e
    rcases e with ⟨u, w, a⟩
    dsimp only at he
    subst he
    obtain ⟨p₁, p₂, -⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hγ
    obtain ⟨b, -, hb⟩ := exists_arrow_fst_eq_of_ne p₂ hv
    exact ⟨b, hb⟩

/-- A traffic network contains at least one link. -/
theorem IsTrafficNetwork.nonempty_link [Fintype V] [∀ u v, Fintype (Q u v)] {o d : V}
    [IsTrafficNetwork Q o d] : Nonempty (Link Q) :=
  let ⟨e, _⟩ := IsTrafficNetwork.exists_outgoing_of_ne_sink (Q := Q) (o := o) (d := d)
    (IsTrafficNetwork.ne (Q := Q)) (Or.inl rfl)
  ⟨e⟩

end TrafficNetworkLemmas

end Topology

section IncidenceAndProjection

variable {V : Type*} {Q : V → V → Type*}

/-- Converts a function on `Link Q` to a `TauCeti.Assignment Q ℝ`. -/
def toAssignment (y : Link Q → ℝ) : TauCeti.Assignment Q ℝ :=
  fun u v e ↦ y ⟨u, v, e⟩

/-- Converts a `TauCeti.Assignment Q ℝ` to a function on `Link Q`. -/
def ofAssignment (f : TauCeti.Assignment Q ℝ) : Link Q → ℝ :=
  fun e ↦ f e.2.2

/-- Definitional equality for `toAssignment`. -/
theorem toAssignment_def (y : Link Q → ℝ) : toAssignment y = fun u v e ↦ y ⟨u, v, e⟩ := by rfl

/-- Definitional equality for `ofAssignment`. -/
theorem ofAssignment_def (f : TauCeti.Assignment Q ℝ) : ofAssignment f = fun e ↦ f e.2.2 := by rfl

@[simp, grind =]
theorem toAssignment_apply (y : Link Q → ℝ) {u v : V} (e : Q u v) :
    toAssignment y e = y ⟨u, v, e⟩ := by rfl

@[simp, grind =]
theorem ofAssignment_apply (f : TauCeti.Assignment Q ℝ) (e : Link Q) :
    ofAssignment f e = f e.2.2 := by rfl

@[simp, grind =]
theorem toAssignment_ofAssignment (f : TauCeti.Assignment Q ℝ) :
    toAssignment (ofAssignment f) = f := by rfl

@[simp, grind =]
theorem ofAssignment_toAssignment (y : Link Q → ℝ) :
    ofAssignment (toAssignment y) = y := by rfl

@[simp] theorem toAssignment_zero : toAssignment (0 : Link Q → ℝ) = 0 := by rfl
@[simp] theorem toAssignment_add (y₁ y₂ : Link Q → ℝ) :
    toAssignment (y₁ + y₂) = toAssignment y₁ + toAssignment y₂ := by rfl
@[simp] theorem toAssignment_sub (y₁ y₂ : Link Q → ℝ) :
    toAssignment (y₁ - y₂) = toAssignment y₁ - toAssignment y₂ := by rfl
@[simp] theorem toAssignment_neg (y : Link Q → ℝ) : toAssignment (-y) = -toAssignment y := by rfl
@[simp] theorem toAssignment_smul (c : ℝ) (y : Link Q → ℝ) :
    toAssignment (c • y) = fun _ _ e ↦ c * toAssignment y e := by rfl
@[simp] theorem ofAssignment_zero : ofAssignment (0 : TauCeti.Assignment Q ℝ) = 0 := by rfl
@[simp] theorem ofAssignment_add (f₁ f₂ : TauCeti.Assignment Q ℝ) :
    ofAssignment (f₁ + f₂) = ofAssignment f₁ + ofAssignment f₂ := by rfl
@[simp] theorem ofAssignment_sub (f₁ f₂ : TauCeti.Assignment Q ℝ) :
    ofAssignment (f₁ - f₂) = ofAssignment f₁ - ofAssignment f₂ := by rfl
@[simp] theorem ofAssignment_neg (f : TauCeti.Assignment Q ℝ) :
    ofAssignment (-f) = -ofAssignment f := by rfl

/-- The node-link incidence matrix `B ∈ {-1, 0, 1}^{V × Link Q}` with `B_{ve} = +1` if `v = e.1`,
`-1` if `v = e.2.1`, and `0` otherwise (loops cancel to `0`). -/
noncomputable def nodeLinkMatrix (Q : V → V → Type*) [DecidableEq V] : Matrix V (Link Q) ℝ :=
  Matrix.of fun v e ↦ (if v = e.1 then 1 else 0) - (if v = e.2.1 then 1 else 0)

/-- Definitional equality for `nodeLinkMatrix`. -/
theorem nodeLinkMatrix_def (Q : V → V → Type*) [DecidableEq V] :
    nodeLinkMatrix Q =
      Matrix.of fun v e ↦ (if v = e.1 then 1 else 0) - (if v = e.2.1 then 1 else 0) := by rfl

@[simp, grind =]
theorem nodeLinkMatrix_apply [DecidableEq V] (v : V) (e : Link Q) :
    nodeLinkMatrix Q v e = (if v = e.1 then 1 else 0) - (if v = e.2.1 then 1 else 0) := by rfl

/-- The link-path incidence matrix `A ∈ {0, 1}^{Link Q × SimplePath Q o d}` with `A_{e γ} = 1`
if `e ∈ γ.1.arrows` and `0` otherwise. -/
noncomputable def linkPathMatrix (Q : V → V → Type*) [∀ u v, DecidableEq (Q u v)] (o d : V) :
    Matrix (Link Q) (TauCeti.SimplePath Q o d) ℝ := by
  classical
  exact Matrix.of fun e γ ↦ if e ∈ γ.1.arrows then 1 else 0

/-- Definitional equality for `linkPathMatrix`. -/
theorem linkPathMatrix_def (Q : V → V → Type*) [∀ u v, DecidableEq (Q u v)] (o d : V) :
    linkPathMatrix Q o d =
      (by classical exact Matrix.of fun e γ ↦ if e ∈ γ.1.arrows then 1 else 0) := by rfl

@[simp, grind =]
theorem linkPathMatrix_apply [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (e : Link Q) (γ : TauCeti.SimplePath Q o d) :
    linkPathMatrix Q o d e γ = if e ∈ γ.1.arrows then 1 else 0 := by
  classical
  simp only [linkPathMatrix_def, Matrix.of_apply]
  congr 1

/-- Evaluation of `linkPathMatrix` when the link lies on the path. -/
theorem linkPathMatrix_apply_of_mem [∀ u v, DecidableEq (Q u v)] {o d : V} {e : Link Q}
    {γ : TauCeti.SimplePath Q o d} (he : e ∈ γ.1.arrows) :
    linkPathMatrix Q o d e γ = 1 := by
  classical
  simp [he]

/-- Evaluation of `linkPathMatrix` when the link does not lie on the path. -/
theorem linkPathMatrix_apply_of_notMem [∀ u v, DecidableEq (Q u v)] {o d : V} {e : Link Q}
    {γ : TauCeti.SimplePath Q o d} (he : e ∉ γ.1.arrows) :
    linkPathMatrix Q o d e γ = 0 := by
  classical
  simp [he]

/-- Entries of `linkPathMatrix` are nonnegative. -/
theorem linkPathMatrix_nonneg [∀ u v, DecidableEq (Q u v)] (o d : V) (e : Link Q)
    (γ : TauCeti.SimplePath Q o d) : 0 ≤ linkPathMatrix Q o d e γ := by
  classical
  simp only [linkPathMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Entries of `linkPathMatrix` are at most `1`. -/
theorem linkPathMatrix_le_one [∀ u v, DecidableEq (Q u v)] (o d : V) (e : Link Q)
    (γ : TauCeti.SimplePath Q o d) : linkPathMatrix Q o d e γ ≤ 1 := by
  classical
  simp only [linkPathMatrix_def, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Multiplying the node-link incidence matrix by `y` gives minus the `TauCeti` vertex excess of
`toAssignment y` at every vertex. -/
theorem mulVec_nodeLinkMatrix_apply [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (y : Link Q → ℝ) (v : V) :
    (nodeLinkMatrix Q *ᵥ y) v = -TauCeti.excessAt (toAssignment y) v := by
  rw [Matrix.mulVec, dotProduct, TauCeti.excessAt_def, neg_sub]
  simp only [nodeLinkMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    Fintype.sum_sigma]
  congr 1
  · rw [Fintype.sum_eq_single v (fun u hu ↦ Finset.sum_eq_zero fun w _ ↦
      Finset.sum_eq_zero fun e _ ↦ by simp [Ne.symm hu])]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp
  · rw [Finset.sum_comm]
    rw [Fintype.sum_eq_single v (fun w hw ↦ Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun e _ ↦ by simp [Ne.symm hw])]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp

/-- Multiplying the link-path incidence matrix by `z` agrees with the single-commodity
`TauCeti.pathFlowToArc` projection. -/
theorem mulVec_linkPathMatrix_eq_pathFlowToArc [Finite V] [∀ u v, Finite (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (z : TauCeti.SimplePath Q o d → ℝ) :
    toAssignment (linkPathMatrix Q o d *ᵥ z) = TauCeti.pathFlowToArc (fun _ : Unit ↦ z) () := by
  classical
  funext u v e
  rw [toAssignment_apply, Matrix.mulVec, dotProduct, TauCeti.pathFlowToArc_apply_eq_sum_filter,
    simplePathFinset_eq_univ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hmem : (⟨u, v, e⟩ : Link Q) ∈ γ.1.arrows
  · simp [hmem]
  · simp [hmem]

/-- The orthogonal projection `Φ = I - |α|⁻¹ 𝟏 𝟏'` onto the zero-sum hyperplane in
`EuclideanSpace ℝ α`. When `α` is empty, `|α|⁻¹` is `0` and `Φ = I`. -/
noncomputable def simplexProj (α : Type*) [Fintype α] :
    EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α :=
  let L : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v i - (∑ j, v j) / (Fintype.card α : ℝ)
      map_add' := fun u v ↦ by
        ext i
        simp only [PiLp.add_apply, Finset.sum_add_distrib, add_div]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum, mul_div_assoc]
        ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Definitional equality for `simplexProj`. -/
theorem simplexProj_def (α : Type*) [Fintype α] (v : EuclideanSpace ℝ α) :
    simplexProj α v = WithLp.toLp 2 fun i ↦ v i - (∑ j, v j) / (Fintype.card α : ℝ) := by rfl

@[simp, grind =]
theorem simplexProj_apply (α : Type*) [Fintype α] (v : EuclideanSpace ℝ α) (i : α) :
    simplexProj α v i = v i - (∑ j, v j) / (Fintype.card α : ℝ) := by rfl

/-- The coordinates of `simplexProj α v` sum to zero. -/
theorem sum_simplexProj (α : Type*) [Fintype α] (v : EuclideanSpace ℝ α) :
    ∑ i, simplexProj α v i = 0 := by
  rcases isEmpty_or_nonempty α with h | h
  · simp
  · have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [simplexProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hcard, sub_self]

/-- The orthogonal projector `simplexProj α` is symmetric with respect to the Euclidean inner
product. -/
theorem simplexProj_isSymm (α : Type*) [Fintype α] :
    (simplexProj α : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    simplexProj_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

/-- Moving `simplexProj α` across a Euclidean inner product. -/
theorem inner_simplexProj_left (α : Type*) [Fintype α] (x y : EuclideanSpace ℝ α) :
    ⟪simplexProj α x, y⟫ = ⟪x, simplexProj α y⟫ :=
  simplexProj_isSymm α x y

/-- The orthogonal projector `simplexProj α` is idempotent. -/
theorem simplexProj_idem (α : Type*) [Fintype α] (v : EuclideanSpace ℝ α) :
    simplexProj α (simplexProj α v) = simplexProj α v := by
  ext i
  rw [simplexProj_apply, sum_simplexProj, zero_div, sub_zero]

/-- Operator form of idempotence for `simplexProj α`. -/
theorem simplexProj_comp_simplexProj (α : Type*) [Fintype α] :
    (simplexProj α).comp (simplexProj α) = simplexProj α := by
  ext v i
  simp [simplexProj_idem]

/-- Pairing `simplexProj α v` with a zero-sum difference `x - y` agrees with pairing `v` with
`x - y`. -/
theorem inner_simplexProj_eq_inner_of_sum_eq (α : Type*) [Fintype α]
    (v x y : EuclideanSpace ℝ α) (hsum : ∑ i, x i = ∑ i, y i) :
    ⟪simplexProj α v, x - y⟫ = ⟪v, x - y⟫ := by
  have hdiff : ∑ i, (x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  calc ⟪simplexProj α v, x - y⟫
      = ∑ i, (x i - y i) * (v i - (∑ j, v j) / (Fintype.card α : ℝ)) := by
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, simplexProj_apply]
    _ = ∑ i, ((x i - y i) * v i - (x i - y i) * ((∑ j, v j) / (Fintype.card α : ℝ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i, (x i - y i) * v i) -
          (∑ i, (x i - y i)) * ((∑ j, v j) / (Fintype.card α : ℝ)) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = ⟪v, x - y⟫ := by
        rw [hdiff, zero_mul, sub_zero]
        simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

end IncidenceAndProjection

section FlowsAndSimplex

variable {V : Type*}

/-- An `o`–`d` equilibrium flow vector of throughput `lam`: a nonnegative link vector `y` whose
net outflow at every vertex matches `lam * (δ^{(o)} - δ^{(d)})`. -/
def IsEqFlow (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) : Prop :=
  (∀ e, 0 ≤ y e) ∧
    ∀ v, (nodeLinkMatrix Q *ᵥ y) v = lam * ((if v = o then 1 else 0) - (if v = d then 1 else 0))

/-- Definitional equality for `IsEqFlow`. -/
theorem isEqFlow_def {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsEqFlow Q o d lam y ↔
      (∀ e, 0 ≤ y e) ∧
        ∀ v, (nodeLinkMatrix Q *ᵥ y) v =
          lam * ((if v = o then 1 else 0) - (if v = d then 1 else 0)) := by rfl

@[simp, grind =]
theorem isEqFlow_iff {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) (y : EuclideanSpace ℝ (Link Q)) :
    IsEqFlow Q o d lam y ↔
      (∀ e, 0 ≤ y e) ∧
        ∀ v, (nodeLinkMatrix Q *ᵥ y) v =
          lam * ((if v = o then 1 else 0) - (if v = d then 1 else 0)) := by rfl

/-- An equilibrium flow vector has nonnegative coordinates. -/
theorem IsEqFlow.nonneg {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
    {o d : V} {lam : ℝ} {y : EuclideanSpace ℝ (Link Q)} (hy : IsEqFlow Q o d lam y) :
    ∀ e, 0 ≤ y e := hy.1

/-- An equilibrium flow vector satisfies flow conservation `B y = λ (δ^{(o)} - δ^{(d)})`. -/
theorem IsEqFlow.mulVec_eq {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {o d : V} {lam : ℝ} {y : EuclideanSpace ℝ (Link Q)}
    (hy : IsEqFlow Q o d lam y) (v : V) :
    (nodeLinkMatrix Q *ᵥ y) v = lam * ((if v = o then 1 else 0) - (if v = d then 1 else 0)) :=
  hy.2 v

/-- In terms of `TauCeti.excessAt`, an equilibrium flow vector has excess `lam` at `d`, `-lam`
at `o`, and `0` elsewhere. -/
theorem IsEqFlow.excessAt_eq {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {o d : V} {lam : ℝ} {y : EuclideanSpace ℝ (Link Q)}
    (hy : IsEqFlow Q o d lam y) (v : V) :
    TauCeti.excessAt (toAssignment y) v =
      (if v = d then lam else 0) - (if v = o then lam else 0) := by
  have h := hy.2 v
  rw [mulVec_nodeLinkMatrix_apply] at h
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  rw [hneg]
  split_ifs <;> ring

/-- The path-preference simplex `S_λ = {z ∈ ℝ_+^Γ : 𝟏' z = λ}` over simple `o`–`d` paths. -/
def pathSimplex (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z | (∀ γ, 0 ≤ z γ) ∧ ∑ γ, z γ = lam}

/-- Definitional equality for `pathSimplex`. -/
theorem pathSimplex_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) :
    pathSimplex Q o d lam = {z | (∀ γ, 0 ≤ z γ) ∧ ∑ γ, z γ = lam} := by rfl

@[simp, grind =]
theorem mem_pathSimplex_iff (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ pathSimplex Q o d lam ↔ (∀ γ, 0 ≤ z γ) ∧ ∑ γ, z γ = lam := by rfl

/-- Every coordinate of a vector in `pathSimplex Q o d lam` is at most `lam`. -/
theorem coord_le_of_mem_pathSimplex {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {o d : V} {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ pathSimplex Q o d lam) (γ : TauCeti.SimplePath Q o d) : z γ ≤ lam :=
  (Finset.single_le_sum (fun γ' _ ↦ hz.1 γ') (Finset.mem_univ γ)).trans_eq hz.2

/-- The path-preference simplex `pathSimplex Q o d lam` is convex. -/
theorem convex_pathSimplex (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) : Convex ℝ (pathSimplex Q o d lam) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨fun γ ↦ add_nonneg (mul_nonneg ha (hz₁.1 γ)) (mul_nonneg hb (hz₂.1 γ)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz₁.2, hz₂.2]
  calc a * lam + b * lam = (a + b) * lam := by ring
    _ = lam := by rw [hab, one_mul]

/-- The path-preference simplex `pathSimplex Q o d lam` is closed. -/
theorem isClosed_pathSimplex (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) : IsClosed (pathSimplex Q o d lam) := by
  have hsum : Continuous (fun z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) ↦ ∑ γ, z γ) :=
    continuous_finsetSum Finset.univ fun γ _ ↦ (EuclideanSpace.proj γ).continuous
  have h1 : IsClosed (⋂ γ, {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | 0 ≤ z γ}) :=
    isClosed_iInter fun γ ↦ isClosed_Ici.preimage (EuclideanSpace.proj γ).continuous
  have h2 : IsClosed {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∑ γ, z γ = lam} :=
    isClosed_singleton.preimage hsum
  have hset : pathSimplex Q o d lam =
      (⋂ γ, {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | 0 ≤ z γ}) ∩
        {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∑ γ, z γ = lam} := by
    ext z
    simp [pathSimplex]
  rw [hset]
  exact h1.inter h2

/-- The path-preference simplex `pathSimplex Q o d lam` is bounded. -/
theorem isBounded_pathSimplex (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) : Bornology.IsBounded (pathSimplex Q o d lam) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨max lam 0, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ∑ γ, (z γ) ^ 2 ≤ (∑ γ, z γ) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg (fun γ _ ↦ hz.1 γ)
  rw [← EuclideanSpace.real_norm_sq_eq, hz.2] at hsq
  have hlam : 0 ≤ lam := hz.2 ▸ Finset.sum_nonneg fun γ _ ↦ hz.1 γ
  have hnorm : ‖z‖ ≤ lam := by nlinarith [norm_nonneg z]
  exact hnorm.trans (le_max_left lam 0)

/-- The path-preference simplex `pathSimplex Q o d lam` is compact. -/
theorem isCompact_pathSimplex (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) (lam : ℝ) : IsCompact (pathSimplex Q o d lam) :=
  Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_pathSimplex Q o d lam, isBounded_pathSimplex Q o d lam⟩

/-- For nonnegative throughput `lam ≥ 0`, the path-preference simplex `pathSimplex Q o d lam`
is nonempty in any traffic network. -/
theorem nonempty_pathSimplex {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (o d : V) [IsTrafficNetwork Q o d] {lam : ℝ} (hlam : 0 ≤ lam) :
    (pathSimplex Q o d lam).Nonempty := by
  classical
  obtain ⟨γ₀⟩ := IsTrafficNetwork.reachable (Q := Q) (o := o) (d := d)
  refine ⟨EuclideanSpace.single γ₀ lam, fun γ ↦ ?_, ?_⟩
  · simp only [PiLp.single_apply]
    split_ifs <;> [exact hlam; exact le_rfl]
  · simp [PiLp.single_apply]

/-- The continuous linear map `z ↦ y^z = A z` sending path preferences to link flows. -/
noncomputable def eqFlow (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) :
    EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] EuclideanSpace ℝ (Link Q) :=
  let L : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →ₗ[ℝ] EuclideanSpace ℝ (Link Q) :=
    { toFun := fun z ↦ WithLp.toLp 2 (linkPathMatrix Q o d *ᵥ z)
      map_add' := fun z₁ z₂ ↦ by
        ext e
        simp only [PiLp.add_apply, Matrix.mulVec, dotProduct]
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext e
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct]
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Definitional equality for `eqFlow`. -/
theorem eqFlow_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    eqFlow Q o d z = WithLp.toLp 2 (linkPathMatrix Q o d *ᵥ z) := by rfl

@[simp, grind =]
theorem eqFlow_apply (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (e : Link Q) :
    eqFlow Q o d z e = (linkPathMatrix Q o d *ᵥ z) e := by rfl

/-- Filtered-sum evaluation of `eqFlow Q o d z e` over simple paths traversing `e`. -/
theorem eqFlow_apply_eq_sum_filter [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (e : Link Q) :
    eqFlow Q o d z e =
      ∑ γ ∈ Finset.univ.filter (fun γ : TauCeti.SimplePath Q o d ↦ e ∈ γ.1.arrows), z γ := by
  rw [eqFlow_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp [linkPathMatrix_apply]

/-- Nonnegative path preferences project to nonnegative link flows under `eqFlow`. -/
theorem eqFlow_nonneg {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) (e : Link Q) :
    0 ≤ eqFlow Q o d z e := by
  rw [eqFlow_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun γ _ ↦ mul_nonneg (linkPathMatrix_nonneg o d e γ) (hz γ)

/-- The transpose continuous linear map `c ↦ A' c` sending link costs to total path costs. -/
noncomputable def pathCost (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) :
    EuclideanSpace ℝ (Link Q) →L[ℝ] EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
  let L : EuclideanSpace ℝ (Link Q) →ₗ[ℝ] EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
    { toFun := fun c ↦ WithLp.toLp 2 ((linkPathMatrix Q o d).transpose *ᵥ c)
      map_add' := fun c₁ c₂ ↦ by
        ext γ
        simp only [PiLp.add_apply, Matrix.mulVec, dotProduct]
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext γ
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.mulVec, dotProduct]
        simp_rw [← mul_assoc, mul_comm _ r, mul_assoc, ← Finset.mul_sum] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Definitional equality for `pathCost`. -/
theorem pathCost_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (c : EuclideanSpace ℝ (Link Q)) :
    pathCost Q o d c = WithLp.toLp 2 ((linkPathMatrix Q o d).transpose *ᵥ c) := by rfl

@[simp, grind =]
theorem pathCost_apply (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (c : EuclideanSpace ℝ (Link Q))
    (γ : TauCeti.SimplePath Q o d) :
    pathCost Q o d c γ = ((linkPathMatrix Q o d).transpose *ᵥ c) γ := by rfl

/-- Filtered-sum evaluation of `pathCost Q o d c γ` over links traversed by `γ`. -/
theorem pathCost_apply_eq_sum_filter [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (c : EuclideanSpace ℝ (Link Q)) (γ : TauCeti.SimplePath Q o d) :
    pathCost Q o d c γ =
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e ∈ γ.1.arrows), c e := by
  rw [pathCost_apply, Matrix.mulVec, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp [Matrix.transpose_apply, linkPathMatrix_apply]

/-- Adjoint identity `⟪pathCost Q o d c, z⟫ = ⟪c, eqFlow Q o d z⟫` between `pathCost` (`A'`)
and `eqFlow` (`A`). -/
theorem inner_pathCost_left {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (c : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ⟪pathCost Q o d c, z⟫ = ⟪c, eqFlow Q o d z⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pathCost_apply, eqFlow_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  ring

/-- Every vector `z ∈ pathSimplex Q o d lam` maps under `eqFlow Q o d` to an `o`–`d` equilibrium
flow vector of throughput `lam`. -/
theorem isEqFlow_eqFlow {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) :
    IsEqFlow Q o d lam (eqFlow Q o d z) := by
  refine ⟨eqFlow_nonneg hz.1, fun v ↦ ?_⟩
  rw [mulVec_nodeLinkMatrix_apply]
  have hbridge : toAssignment (eqFlow Q o d z) = TauCeti.pathFlowToArc (fun _ : Unit ↦ ⇑z) () :=
    mulVec_linkPathMatrix_eq_pathFlowToArc o d z
  rw [hbridge, TauCeti.excessAt_pathFlowToArc, simplePathFinset_eq_univ, hz.2]
  split_ifs <;> ring

/-- Every coordinate of `eqFlow Q o d z` for `z ∈ pathSimplex Q o d lam` is at most `lam`. -/
theorem eqFlow_le_lam {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam)
    (e : Link Q) : eqFlow Q o d z e ≤ lam := by
  rw [eqFlow_apply, Matrix.mulVec, dotProduct]
  calc ∑ γ, linkPathMatrix Q o d e γ * z γ
      ≤ ∑ γ, 1 * z γ := Finset.sum_le_sum fun γ _ ↦
        mul_le_mul_of_nonneg_right (linkPathMatrix_le_one o d e γ) (hz.1 γ)
    _ = lam := by simp [hz.2]

/-- Any link leaving the destination `d` carries zero flow under `eqFlow Q o d z`. -/
theorem eqFlow_eq_zero_of_fst_eq_sink {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) {e : Link Q} (he : e.1 = d) :
    eqFlow Q o d z e = 0 := by
  rw [eqFlow_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  have hnot : e ∉ γ.1.arrows := fun hmem ↦ simplePath_fst_ne_target γ hmem he
  rw [linkPathMatrix_apply_of_notMem hnot, zero_mul]

/-- Any link entering the origin `o` carries zero flow under `eqFlow Q o d z`. -/
theorem eqFlow_eq_zero_of_snd_eq_source {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) {e : Link Q} (he : e.2.1 = o) :
    eqFlow Q o d z e = 0 := by
  rw [eqFlow_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  have hnot : e ∉ γ.1.arrows := fun hmem ↦ simplePath_snd_ne_source γ hmem he
  rw [linkPathMatrix_apply_of_notMem hnot, zero_mul]

/-- Total `eqFlow` leaving the destination vertex `d` is `0`. -/
theorem outflow_eqFlow_sink_eq_zero {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 = d), eqFlow Q o d z e = 0 :=
  Finset.sum_eq_zero fun _ he ↦
    eqFlow_eq_zero_of_fst_eq_sink o d z (Finset.mem_filter.1 he).2

/-- Total `eqFlow` entering the origin vertex `o` is `0`. -/
theorem inflow_eqFlow_source_eq_zero {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 = o), eqFlow Q o d z e = 0 :=
  Finset.sum_eq_zero fun _ he ↦
    eqFlow_eq_zero_of_snd_eq_source o d z (Finset.mem_filter.1 he).2

/-- Total `eqFlow` entering any vertex `v` is at most `lam` when `z ∈ pathSimplex Q o d lam`. -/
theorem inflow_eqFlow_le_lam {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) (v : V) :
    ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 = v), eqFlow Q o d z e ≤ lam := by
  have hin :
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.2.1 = v), eqFlow Q o d z e =
        TauCeti.inflowAt (TauCeti.pathFlowToArc (fun _ : Unit ↦ ⇑z) ()) v := by
    rw [TauCeti.inflowAt_eq_sum, ← mulVec_linkPathMatrix_eq_pathFlowToArc, Finset.sum_filter,
      Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    rw [Fintype.sum_eq_single v (fun w hw ↦ Finset.sum_eq_zero fun u _ ↦
      Finset.sum_eq_zero fun e _ ↦ by simp [hw])]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp [eqFlow_apply]
  rw [hin]
  by_cases hvo : v = o
  · subst hvo
    rw [TauCeti.inflowAt_pathFlowToArc_source]
    exact hz.2 ▸ Finset.sum_nonneg fun γ _ ↦ hz.1 γ
  · rw [TauCeti.inflowAt_pathFlowToArc_of_ne_source _ () hvo, simplePathFinset_eq_univ]
    calc ∑ p ∈ Finset.univ.filter (fun p : TauCeti.SimplePath Q o d ↦ v ∈ p.1.vertices), z p
        ≤ ∑ p : TauCeti.SimplePath Q o d, z p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦ hz.1 p
      _ = lam := hz.2

end FlowsAndSimplex

section FeasibleAndMinCut

variable {V : Type*}

/-- The set of capacity-feasible link flow vectors `F = {y ∈ ℝ_+^E : y_e < C_e ∀ e ∈ E}`. -/
def feasibleFlows {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) :
    Set (EuclideanSpace ℝ (Link Q)) :=
  {y | ∀ e, 0 ≤ y e ∧ ENNReal.ofReal (y e) < C e}

/-- Definitional equality for `feasibleFlows`. -/
theorem feasibleFlows_def {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) :
    feasibleFlows C = {y | ∀ e, 0 ≤ y e ∧ ENNReal.ofReal (y e) < C e} := by rfl

@[simp, grind =]
theorem mem_feasibleFlows_iff {Q : V → V → Type*} (C : Link Q → ℝ≥0∞)
    (y : EuclideanSpace ℝ (Link Q)) :
    y ∈ feasibleFlows C ↔ ∀ e, 0 ≤ y e ∧ ENNReal.ofReal (y e) < C e := by rfl

/-- The set of feasible path preferences `Z = {z ∈ S_λ : y^z ∈ F}`. -/
def feasiblePathPrefs (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z ∈ pathSimplex Q o d lam | eqFlow Q o d z ∈ feasibleFlows C}

/-- Definitional equality for `feasiblePathPrefs`. -/
theorem feasiblePathPrefs_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    feasiblePathPrefs Q C o d lam =
      {z ∈ pathSimplex Q o d lam | eqFlow Q o d z ∈ feasibleFlows C} := by rfl

@[simp, grind =]
theorem mem_feasiblePathPrefs_iff (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ feasiblePathPrefs Q C o d lam ↔
      z ∈ pathSimplex Q o d lam ∧ eqFlow Q o d z ∈ feasibleFlows C := by rfl

/-- The relative interior `Z° = {z ∈ Z : z_γ > 0 ∀ γ ∈ Γ}` of strictly positive feasible path
preferences. -/
def openPathPrefs (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :=
  {z ∈ feasiblePathPrefs Q C o d lam | ∀ γ, 0 < z γ}

/-- Definitional equality for `openPathPrefs`. -/
theorem openPathPrefs_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    openPathPrefs Q C o d lam =
      {z ∈ feasiblePathPrefs Q C o d lam | ∀ γ, 0 < z γ} := by rfl

@[simp, grind =]
theorem mem_openPathPrefs_iff (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    z ∈ openPathPrefs Q C o d lam ↔
      z ∈ feasiblePathPrefs Q C o d lam ∧ ∀ γ, 0 < z γ := by rfl

/-- Strict capacity feasibility is preserved under convex combinations. -/
private theorem ofReal_convex_lt {x₁ x₂ a b : ℝ} {c : ℝ≥0∞} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (h₁ : ENNReal.ofReal x₁ < c) (h₂ : ENNReal.ofReal x₂ < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal (a * x₁ + b * x₂) < c := by
  by_cases htop : c = ⊤
  · subst htop
    exact ENNReal.ofReal_lt_top
  · have h₁' : x₁ < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hx₁ htop).1 h₁
    have h₂' : x₂ < c.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hx₂ htop).1 h₂
    have hlt : a * x₁ + b * x₂ < c.toReal := by
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        simpa using h₂'
      · calc a * x₁ + b * x₂ < a * c.toReal + b * c.toReal :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁' ha')
                (mul_le_mul_of_nonneg_left h₂'.le hb)
          _ = c.toReal := by rw [← add_mul, hab, one_mul]
    rw [← ENNReal.ofReal_toReal htop]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hx₂))).2 hlt

/-- The set `feasibleFlows C` of capacity-feasible link flow vectors is convex. -/
theorem convex_feasibleFlows {Q : V → V → Type*} (C : Link Q → ℝ≥0∞) :
    Convex ℝ (feasibleFlows C) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab e
  exact ⟨add_nonneg (mul_nonneg ha (hy₁ e).1) (mul_nonneg hb (hy₂ e).1),
    ofReal_convex_lt (hy₁ e).1 (hy₂ e).1 (hy₁ e).2 (hy₂ e).2 ha hb hab⟩

/-- The set `feasiblePathPrefs Q C o d lam` of feasible path preferences is convex. -/
theorem convex_feasiblePathPrefs (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Convex ℝ (feasiblePathPrefs Q C o d lam) :=
  (convex_pathSimplex Q o d lam).inter
    ((convex_feasibleFlows C).linear_preimage (eqFlow Q o d).toLinearMap)

/-- The set `openPathPrefs Q C o d lam` of strictly positive feasible path preferences is
convex. -/
theorem convex_openPathPrefs (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Convex ℝ (openPathPrefs Q C o d lam) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨convex_feasiblePathPrefs Q C o d lam hz₁.1 hz₂.1 ha hb hab, fun γ ↦ ?_⟩
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hz₂.2 γ
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hz₁.2 γ)) (mul_nonneg hb (hz₂.2 γ).le)

/-- The set `feasiblePathPrefs Q C o d lam` is bounded. -/
theorem isBounded_feasiblePathPrefs (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) (lam : ℝ) :
    Bornology.IsBounded (feasiblePathPrefs Q C o d lam) :=
  (isBounded_pathSimplex Q o d lam).subset fun _ hz ↦ hz.1

/-- When nonempty, the closure of `feasiblePathPrefs Q C o d lam` is the closed polytope where
the strict capacity bounds `y^z_e < C_e` relax to `y^z_e ≤ C_e`. -/
theorem closure_feasiblePathPrefs_eq {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V} {lam : ℝ}
    (hne : (feasiblePathPrefs Q C o d lam).Nonempty) :
    closure (feasiblePathPrefs Q C o d lam) =
      {z ∈ pathSimplex Q o d lam | ∀ e, ENNReal.ofReal (eqFlow Q o d z e) ≤ C e} := by
  apply Set.Subset.antisymm
  · refine closure_minimal (fun z hz ↦ ⟨hz.1, fun e ↦ (hz.2 e).2.le⟩) ?_
    have hclosed : ∀ e : Link Q,
        IsClosed {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
          ENNReal.ofReal (eqFlow Q o d z e) ≤ C e} := by
      intro e
      by_cases htop : C e = ⊤
      · simp [htop]
      · have heq : {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
            ENNReal.ofReal (eqFlow Q o d z e) ≤ C e} =
            {z | eqFlow Q o d z e ≤ (C e).toReal} := by
          ext z
          exact ENNReal.ofReal_le_iff_le_toReal htop
        rw [heq]
        exact isClosed_Iic.preimage
          ((EuclideanSpace.proj e).continuous.comp (eqFlow Q o d).continuous)
    have hset : {z ∈ pathSimplex Q o d lam | ∀ e, ENNReal.ofReal (eqFlow Q o d z e) ≤ C e} =
        pathSimplex Q o d lam ∩
          ⋂ e, {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) |
            ENNReal.ofReal (eqFlow Q o d z e) ≤ C e} := by
      ext z
      simp
    rw [hset]
    exact (isClosed_pathSimplex Q o d lam).inter (isClosed_iInter hclosed)
  · intro z hz
    obtain ⟨z₀, hz₀⟩ := hne
    let seq : ℕ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
      fun n ↦ (1 - ((n : ℝ) + 1)⁻¹) • z + ((n : ℝ) + 1)⁻¹ • z₀
    have hmem : ∀ n : ℕ, seq n ∈ feasiblePathPrefs Q C o d lam := by
      intro n
      set t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht_le
      refine ⟨convex_pathSimplex Q o d lam hz.1 hz₀.1 h1t ht_pos.le (by ring), fun e ↦ ?_⟩
      have hnonneg : 0 ≤ eqFlow Q o d (seq n) e :=
        eqFlow_nonneg (convex_pathSimplex Q o d lam hz.1 hz₀.1 h1t ht_pos.le (by ring)).1 e
      refine ⟨hnonneg, ?_⟩
      have heq : eqFlow Q o d (seq n) e =
          (1 - t) * eqFlow Q o d z e + t * eqFlow Q o d z₀ e := by
        change eqFlow Q o d ((1 - t) • z + t • z₀) e = _
        simp [map_add, map_smul]
      rw [heq]
      by_cases htop : C e = ⊤
      · rw [htop]
        exact ENNReal.ofReal_lt_top
      · have hle : eqFlow Q o d z e ≤ (C e).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal htop).1 (hz.2 e)
        have hlt : eqFlow Q o d z₀ e < (C e).toReal :=
          (ENNReal.ofReal_lt_iff_lt_toReal (hz₀.2 e).1 htop).1 (hz₀.2 e).2
        have hlt_real : (1 - t) * eqFlow Q o d z e + t * eqFlow Q o d z₀ e < (C e).toReal := by
          calc (1 - t) * eqFlow Q o d z e + t * eqFlow Q o d z₀ e
              < (1 - t) * (C e).toReal + t * (C e).toReal :=
                add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hle h1t)
                  (mul_lt_mul_of_pos_left hlt ht_pos)
            _ = (C e).toReal := by ring
        rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (heq ▸ hnonneg)).2 hlt_real
    have htend : Filter.Tendsto seq Filter.atTop (nhds z) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 1)⁻¹) • z) Filter.atTop
          (nhds ((1 - (0 : ℝ)) • z)) := (tendsto_const_nhds.sub h0).smul_const z
      have h2 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • z₀) Filter.atTop
          (nhds ((0 : ℝ) • z₀)) := h0.smul_const z₀
      simpa using h1.add h2
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- The total capacity of links leaving a vertex cut `U`. -/
noncomputable def cutCapacity (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) (U : Finset V) : ℝ≥0∞ :=
  ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ U ∧ e.2.1 ∉ U), C e

/-- Definitional equality for `cutCapacity`. -/
theorem cutCapacity_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) (U : Finset V) :
    cutCapacity Q C U =
      ∑ e ∈ Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ U ∧ e.2.1 ∉ U), C e := by rfl

/-- The minimum `o`–`d` cut capacity `C^{min cut}_{o, d}`. -/
noncomputable def minCutCapacity (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) : ℝ≥0∞ :=
  ⨅ U ∈ Finset.univ.filter (fun U : Finset V ↦ o ∈ U ∧ d ∉ U), cutCapacity Q C U

/-- Definitional equality for `minCutCapacity`. -/
theorem minCutCapacity_def (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) (o d : V) :
    minCutCapacity Q C o d =
      ⨅ U ∈ Finset.univ.filter (fun U : Finset V ↦ o ∈ U ∧ d ∉ U), cutCapacity Q C U := by rfl

/-- The minimum cut capacity is at most the capacity of any `o`–`d` cut `U`. -/
theorem minCutCapacity_le {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) {o d : V} {U : Finset V}
    (ho : o ∈ U) (hd : d ∉ U) :
    minCutCapacity Q C o d ≤ cutCapacity Q C U :=
  iInf₂_le U (Finset.mem_filter.2 ⟨Finset.mem_univ U, ho, hd⟩)

/-- For distinct terminals `o ≠ d`, some `o`–`d` cut attains `minCutCapacity Q C o d`. -/
theorem exists_cut_eq_minCutCapacity {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] (C : Link Q → ℝ≥0∞) {o d : V} (hne : o ≠ d) :
    ∃ U : Finset V, o ∈ U ∧ d ∉ U ∧ cutCapacity Q C U = minCutCapacity Q C o d := by
  let S : Finset (Finset V) := Finset.univ.filter (fun U : Finset V ↦ o ∈ U ∧ d ∉ U)
  have hS : S.Nonempty := ⟨{o}, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hne.symm]⟩⟩
  obtain ⟨U₀, hU₀, hmin⟩ := S.exists_min_image (cutCapacity Q C) hS
  obtain ⟨-, ho, hd⟩ := Finset.mem_filter.1 hU₀
  refine ⟨U₀, ho, hd, le_antisymm ?_ (minCutCapacity_le C ho hd)⟩
  exact le_iInf₂ fun U hU ↦ hmin U hU

/-- Every `o`–`d` equilibrium flow vector `y` of nonnegative throughput `lam ≥ 0` decomposes as
`y = eqFlow Q o d z + y_cyc` for a path preference `z ∈ pathSimplex Q o d lam` and a nonnegative
circulation `y_cyc`. If `y` is capacity-feasible, then `z ∈ feasiblePathPrefs Q C o d lam`. -/
theorem exists_pathFlow_and_circulation_of_isEqFlow {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} {lam : ℝ}
    (hlam : 0 ≤ lam) {y : EuclideanSpace ℝ (Link Q)} (hy : IsEqFlow Q o d lam y) :
    ∃ (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (y_cyc : EuclideanSpace ℝ (Link Q)),
      z ∈ pathSimplex Q o d lam ∧ (∀ e, 0 ≤ y_cyc e) ∧ (∀ e, eqFlow Q o d z e ≤ y e) ∧
      nodeLinkMatrix Q *ᵥ y_cyc = 0 ∧ y = eqFlow Q o d z + y_cyc ∧
      (∀ C : Link Q → ℝ≥0∞, y ∈ feasibleFlows C → z ∈ feasiblePathPrefs Q C o d lam) := by
  have hf : (0 : TauCeti.Assignment Q ℝ) ≤ toAssignment y := fun u v e ↦ hy.nonneg ⟨u, v, e⟩
  have hex : ∀ (_ : Unit) (v : V), TauCeti.excessAt (toAssignment y) v =
      (if v = d then lam else 0) - (if v = o then lam else 0) :=
    fun _ v ↦ hy.excessAt_eq v
  obtain ⟨x, hx_nonneg, hx_sum, hx_le, hx_circ⟩ :=
    TauCeti.exists_pathFlow_of_arcFlow (s := fun _ : Unit ↦ o) (t := fun _ : Unit ↦ d)
      (d := fun _ : Unit ↦ lam) (f := fun _ : Unit ↦ toAssignment y)
      (fun _ ↦ hf) (fun _ ↦ hlam) hex
  let z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := WithLp.toLp 2 (x ())
  let y_cyc : EuclideanSpace ℝ (Link Q) := y - eqFlow Q o d z
  have hbridge : toAssignment (eqFlow Q o d z) = TauCeti.pathFlowToArc x () :=
    mulVec_linkPathMatrix_eq_pathFlowToArc o d (x ())
  have hz_mem : z ∈ pathSimplex Q o d lam := by
    refine ⟨hx_nonneg (), ?_⟩
    simpa [z, simplePathFinset_eq_univ] using hx_sum ()
  have hle : ∀ e, eqFlow Q o d z e ≤ y e := by
    rintro ⟨u, v, a⟩
    have := hx_le () u v a
    simpa [← hbridge] using this
  have hcyc_mulVec : nodeLinkMatrix Q *ᵥ y_cyc = 0 := by
    ext v
    rw [mulVec_nodeLinkMatrix_apply]
    have hass : toAssignment y_cyc = toAssignment y - TauCeti.pathFlowToArc x () := by
      funext u w a
      simp [y_cyc, ← hbridge]
    rw [hass, (TauCeti.isCirculation_iff _).1 (hx_circ ()) v, neg_zero, Pi.zero_apply]
  refine ⟨z, y_cyc, hz_mem, fun e ↦ sub_nonneg.2 (hle e), hle, hcyc_mulVec,
    (add_sub_cancel _ _).symm, fun C hyC ↦ ⟨hz_mem, fun e ↦ ⟨eqFlow_nonneg hz_mem.1 e, ?_⟩⟩⟩
  exact (ENNReal.ofReal_le_ofReal (hle e)).trans_lt (hyC e).2

/-- Weak duality helper: `ENNReal.ofReal lam < cutCapacity Q C U` for any `o`–`d` cut `U` when
`y ∈ feasibleFlows C` is an equilibrium flow of throughput `lam`. -/
private theorem ofReal_lt_cutCapacity_of_feasible {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {y : EuclideanSpace ℝ (Link Q)} (hyF : y ∈ feasibleFlows C)
    (hyEq : IsEqFlow Q o d lam y) {U : Finset V} (ho : o ∈ U) (hd : d ∉ U) :
    ENNReal.ofReal lam < cutCapacity Q C U := by
  have hsum_U : ∑ v ∈ U, (nodeLinkMatrix Q *ᵥ y) v = lam := by
    simp_rw [hyEq.mulVec_eq, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [ho, hd]
  have hle_out : lam ≤ TauCeti.arrowSum (toAssignment y) U Uᶜ := by
    have hex : ∑ v ∈ U, TauCeti.excessAt (toAssignment y) v = -lam := by
      have hneg : ∑ v ∈ U, (-TauCeti.excessAt (toAssignment y) v) = lam := by
        simpa [mulVec_nodeLinkMatrix_apply] using hsum_U
      rw [Finset.sum_neg_distrib] at hneg
      linarith
    rw [TauCeti.sum_excessAt_eq_arrowSum_sub] at hex
    have hnonneg : 0 ≤ TauCeti.arrowSum (toAssignment y) Uᶜ U :=
      TauCeti.arrowSum_nonneg (fun _ _ e ↦ (hyF _).1) _ _
    linarith
  let F : Finset (Link Q) := Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ U ∧ e.2.1 ∉ U)
  have harrow : TauCeti.arrowSum (toAssignment y) U Uᶜ = ∑ e ∈ F, y e := by
    rw [TauCeti.arrowSum_eq_sum_ite, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by simp
  obtain ⟨γ⟩ := IsTrafficNetwork.reachable (Q := Q) (o := o) (d := d)
  obtain ⟨x, w, a, -, hxU, hwU⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem γ.1 ho hd
  have he₀ : (⟨x, w, a⟩ : Link Q) ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxU, hwU⟩
  have hofReal_sum : ENNReal.ofReal (∑ e ∈ F, y e) = ∑ e ∈ F, ENNReal.ofReal (y e) :=
    ENNReal.ofReal_sum_of_nonneg fun e _ ↦ (hyF e).1
  have hlt_sum : ∑ e ∈ F, ENNReal.ofReal (y e) < ∑ e ∈ F, C e := by
    classical
    rw [← Finset.add_sum_erase F (fun e ↦ ENNReal.ofReal (y e)) he₀,
      ← Finset.add_sum_erase F C he₀]
    refine (ENNReal.add_lt_add_right (ENNReal.sum_lt_top.2 fun e _ ↦
      ENNReal.ofReal_lt_top).ne (hyF ⟨x, w, a⟩).2).trans_le ?_
    exact add_le_add_right (Finset.sum_le_sum fun e _ ↦ (hyF e).2.le) _
  exact (ENNReal.ofReal_le_ofReal (hle_out.trans_eq harrow)).trans_lt (hofReal_sum ▸ hlt_sum)

/-- **Max-flow min-cut theorem for capacity-feasible equilibrium flows**: for nonnegative
throughput `lam ≥ 0` and strictly positive capacities `C_e > 0` in a traffic network, a
capacity-feasible `o`–`d` equilibrium flow of throughput `lam` exists if and only if
`lam < C^{min cut}_{o, d}`. -/
theorem exists_feasible_eqFlow_iff_lt_minCutCapacity {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} (hlam : 0 ≤ lam) (hC : ∀ e, 0 < C e) :
    (∃ y ∈ feasibleFlows C, IsEqFlow Q o d lam y) ↔
      ENNReal.ofReal lam < minCutCapacity Q C o d := by
  constructor
  · rintro ⟨y, hyF, hyEq⟩
    obtain ⟨U, ho, hd, hU⟩ :=
      exists_cut_eq_minCutCapacity C (IsTrafficNetwork.ne (Q := Q) (o := o) (d := d))
    rw [← hU]
    exact ofReal_lt_cutCapacity_of_feasible hyF hyEq ho hd
  · intro hlt
    let c_enn : Link Q → ℝ≥0∞ := fun e ↦ min (C e) (ENNReal.ofReal (lam + 1))
    let cap : TauCeti.Assignment Q ℝ := fun u v a ↦ (c_enn ⟨u, v, a⟩).toReal
    have hc_ne_top : ∀ e, c_enn e ≠ ⊤ := fun e ↦
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    have hc_pos : ∀ e, 0 < c_enn e := fun e ↦
      lt_min (hC e) (ENNReal.ofReal_pos.2 (by linarith))
    have hcap_pos : ∀ u v (a : Q u v), 0 < cap a := fun u v a ↦
      ENNReal.toReal_pos (hc_pos ⟨u, v, a⟩).ne' (hc_ne_top ⟨u, v, a⟩)
    obtain ⟨f, U, ho, hd, hfval⟩ := TauCeti.Flow.exists_val_eq_arrowSum (cap := cap)
      (IsTrafficNetwork.ne (Q := Q) (o := o) (d := d)) fun u v a ↦ (hcap_pos u v a).le
    let F : Finset (Link Q) := Finset.univ.filter (fun e : Link Q ↦ e.1 ∈ U ∧ e.2.1 ∉ U)
    have hM_eq : ENNReal.ofReal f.val = ∑ e ∈ F, c_enn e := by
      rw [hfval, TauCeti.arrowSum_eq_sum_ite]
      have har :
          (∑ u, ∑ w, ∑ a : Q u w, if u ∈ U ∧ w ∈ Uᶜ then cap a else 0) =
            ∑ e ∈ F, (c_enn e).toReal := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun a _ ↦ by simp [cap]
      rw [har, ENNReal.ofReal_sum_of_nonneg fun e _ ↦ ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun e _ ↦ ENNReal.ofReal_toReal (hc_ne_top e)
    have hlam_lt_M_enn : ENNReal.ofReal lam < ENNReal.ofReal f.val := by
      rw [hM_eq]
      by_cases hex : ∃ e ∈ F, ENNReal.ofReal (lam + 1) ≤ C e
      · obtain ⟨e₀, he₀, hle₀⟩ := hex
        have hce₀ : c_enn e₀ = ENNReal.ofReal (lam + 1) := min_eq_right hle₀
        have hlt_one : ENNReal.ofReal lam < ENNReal.ofReal (lam + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam).2 (by linarith)
        exact hlt_one.trans_le
          (hce₀ ▸ Finset.single_le_sum (f := c_enn) (fun _ _ ↦ bot_le) he₀)
      · push Not at hex
        have hsum_eq : ∑ e ∈ F, c_enn e = cutCapacity Q C U :=
          Finset.sum_congr rfl fun e he ↦ min_eq_left (hex e he).le
        rw [hsum_eq]
        exact hlt.trans_le (minCutCapacity_le C ho hd)
    have hlam_lt_M : lam < f.val :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam).1 hlam_lt_M_enn
    have hM_pos : 0 < f.val := hlam.trans_lt hlam_lt_M
    let s : ℝ := lam / f.val
    have hs_nonneg : 0 ≤ s := div_nonneg hlam hM_pos.le
    have hs_lt_one : s < 1 := (div_lt_one hM_pos).2 hlam_lt_M
    let y : EuclideanSpace ℝ (Link Q) := WithLp.toLp 2 fun e ↦ s * f.toFun e.2.2
    refine ⟨y, fun e ↦ ⟨mul_nonneg hs_nonneg (f.nonneg e.2.2), ?_⟩,
      fun e ↦ mul_nonneg hs_nonneg (f.nonneg e.2.2), fun v ↦ ?_⟩
    · have hylt : y e < cap e.2.2 := by
        calc y e = s * f.toFun e.2.2 := by rfl
          _ ≤ s * cap e.2.2 := mul_le_mul_of_nonneg_left (f.le_upper e.2.2) hs_nonneg
          _ < 1 * cap e.2.2 := mul_lt_mul_of_pos_right hs_lt_one (hcap_pos e.1 e.2.1 e.2.2)
          _ = cap e.2.2 := one_mul _
      have hy_enn : ENNReal.ofReal (y e) < c_enn e := by
        rw [← ENNReal.ofReal_toReal (hc_ne_top e)]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (mul_nonneg hs_nonneg (f.nonneg e.2.2))).2 hylt
      exact hy_enn.trans_le (min_le_left _ _)
    · rw [mulVec_nodeLinkMatrix_apply]
      have hass : toAssignment y = f.toFun.map (AddMonoidHom.mulLeft s) := rfl
      rw [hass, ← TauCeti.map_excessAt (AddMonoidHom.mulLeft s) f.toFun v,
        TauCeti.BoundedFlow.excessAt_eq_single_sub_single]
      simp only [AddMonoidHom.coe_mulLeft, Pi.sub_apply, Pi.single_apply]
      have hcancel : s * f.val = lam := div_mul_cancel₀ lam hM_pos.ne'
      split_ifs with hvo hvd <;> simp [hcancel]

/-- **Max-flow min-cut theorem for feasible path preferences**: for `lam ≥ 0` and `∀ e, 0 < C e`
in a traffic network, `feasiblePathPrefs Q C o d lam` is nonempty if and only if
`lam < C^{min cut}_{o, d}`. -/
theorem nonempty_feasiblePathPrefs_iff_lt_minCutCapacity {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 ≤ lam) (hC : ∀ e, 0 < C e) :
    (feasiblePathPrefs Q C o d lam).Nonempty ↔ ENNReal.ofReal lam < minCutCapacity Q C o d := by
  constructor
  · rintro ⟨z, hzS, hzF⟩
    exact (exists_feasible_eqFlow_iff_lt_minCutCapacity hlam hC).1
      ⟨eqFlow Q o d z, hzF, isEqFlow_eqFlow hzS⟩
  · intro hlt
    obtain ⟨y, hyF, hyEq⟩ := (exists_feasible_eqFlow_iff_lt_minCutCapacity hlam hC).2 hlt
    obtain ⟨z, -, -, -, -, -, -, hz⟩ := exists_pathFlow_and_circulation_of_isEqFlow hlam hyEq
    exact ⟨z, hz C hyF⟩

/-- For positive throughput `lam > 0` strictly below the min-cut capacity and `∀ e, 0 < C e`,
the relative interior `openPathPrefs Q C o d lam` is nonempty. -/
theorem nonempty_openPathPrefs_of_pos_of_lt_minCutCapacity {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    {C : Link Q → ℝ≥0∞} {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    (hlam : 0 < lam) (hC : ∀ e, 0 < C e) (hlt : ENNReal.ofReal lam < minCutCapacity Q C o d) :
    (openPathPrefs Q C o d lam).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := (nonempty_feasiblePathPrefs_iff_lt_minCutCapacity hlam.le hC).2 hlt
  have hnePath : Nonempty (TauCeti.SimplePath Q o d) := IsTrafficNetwork.reachable (Q := Q)
  have hcard : (0 : ℝ) < (Fintype.card (TauCeti.SimplePath Q o d) : ℝ) :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 hnePath)
  let z_unif : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) :=
    WithLp.toLp 2 fun _ ↦ lam / (Fintype.card (TauCeti.SimplePath Q o d) : ℝ)
  have hz_unif_pos : ∀ γ, 0 < z_unif γ := fun _ ↦ div_pos hlam hcard
  have hz_unif_mem : z_unif ∈ pathSimplex Q o d lam := by
    refine ⟨fun γ ↦ (hz_unif_pos γ).le, ?_⟩
    simp [z_unif, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  have hneLink : (Finset.univ : Finset (Link Q)).Nonempty :=
    Finset.univ_nonempty_iff.2 (IsTrafficNetwork.nonempty_link (Q := Q) (o := o) (d := d))
  let slack : Link Q → ℝ := fun e ↦
    if htop : C e = ⊤ then 1 else ((C e).toReal - eqFlow Q o d z₀ e) / (2 * lam)
  have hslack_pos : ∀ e, 0 < slack e := by
    intro e
    dsimp only [slack]
    split_ifs with htop
    · exact zero_lt_one
    · have hlt_e : eqFlow Q o d z₀ e < (C e).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal (hz₀.2 e).1 htop).1 (hz₀.2 e).2
      exact div_pos (sub_pos.2 hlt_e) (by positivity)
  let ε : ℝ := min (1 / 2) (Finset.univ.inf' hneLink slack)
  have hε_pos : 0 < ε := lt_min (by norm_num)
    ((Finset.lt_inf'_iff hneLink).2 fun e _ ↦ hslack_pos e)
  have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.2 hε_le_one
  let z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) := (1 - ε) • z₀ + ε • z_unif
  refine ⟨z, ⟨convex_pathSimplex Q o d lam hz₀.1 hz_unif_mem h1ε hε_pos.le (by ring),
    fun e ↦ ⟨eqFlow_nonneg (convex_pathSimplex Q o d lam hz₀.1 hz_unif_mem h1ε hε_pos.le
      (by ring)).1 e, ?_⟩⟩, fun γ ↦ ?_⟩
  · have heq : eqFlow Q o d z e =
        eqFlow Q o d z₀ e + ε * (eqFlow Q o d z_unif e - eqFlow Q o d z₀ e) := by
      simp only [z, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    by_cases htop : C e = ⊤
    · rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hle_slack : ε ≤ ((C e).toReal - eqFlow Q o d z₀ e) / (2 * lam) := by
        have hinf : ε ≤ slack e :=
          (min_le_right (1 / 2 : ℝ) (Finset.univ.inf' hneLink slack)).trans
            (Finset.inf'_le slack (Finset.mem_univ e))
        simpa [slack, htop] using hinf
      have hdiff_le : eqFlow Q o d z_unif e - eqFlow Q o d z₀ e ≤ lam := by
        linarith [eqFlow_le_lam hz_unif_mem e, (hz₀.2 e).1]
      have hgap : (C e).toReal - eqFlow Q o d z₀ e > 0 :=
        sub_pos.2 ((ENNReal.ofReal_lt_iff_lt_toReal (hz₀.2 e).1 htop).1 (hz₀.2 e).2)
      have hstep : eqFlow Q o d z₀ e + ε * (eqFlow Q o d z_unif e - eqFlow Q o d z₀ e) <
          (C e).toReal := by
        have hmul1 : ε * (eqFlow Q o d z_unif e - eqFlow Q o d z₀ e) ≤ ε * lam :=
          mul_le_mul_of_nonneg_left hdiff_le hε_pos.le
        have hmul2 : ε * lam ≤ ((C e).toReal - eqFlow Q o d z₀ e) / 2 := by
          calc ε * lam ≤ (((C e).toReal - eqFlow Q o d z₀ e) / (2 * lam)) * lam :=
                mul_le_mul_of_nonneg_right hle_slack hlam.le
            _ = ((C e).toReal - eqFlow Q o d z₀ e) / 2 := by field_simp [hlam.ne']
        linarith
      have hnonneg :
          0 ≤ eqFlow Q o d z₀ e + ε * (eqFlow Q o d z_unif e - eqFlow Q o d z₀ e) := by
        rw [← heq]
        exact eqFlow_nonneg (convex_pathSimplex Q o d lam hz₀.1 hz_unif_mem h1ε hε_pos.le
          (by ring)).1 e
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).2 hstep
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1ε (hz₀.1.1 γ)) (mul_pos hε_pos (hz_unif_pos γ))

end FeasibleAndMinCut

end Papers.arxiv_1902_00946
