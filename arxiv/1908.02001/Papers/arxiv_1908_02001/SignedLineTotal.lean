module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Belardo, Zoran Stanić, Thomas
   Zaslavsky, "Total graph of a signed graph", arXiv:1908.02001,
   https://arxiv.org/abs/1908.02001v3. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.TotalColoring
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_1908_02001.SignedBasics

/-!
# Orientations, Line Signed Graphs, and Total Signed Graphs

This module formalizes Sections 2.1 and 3.1 of *"Total graph of a signed graph"* by Francesco
Belardo, Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Vertex-edge orientations and incidence matrices**:
   - `Orientation` obeying Zaslavsky's axioms `(O1)–(O3)`, unit extraction `Orientation.incUnit`,
     canonical `defaultOrientation`, uniform orientations `allPosOrientationOfNeg` and
     `allNegOrientationOfNeg` on `-G`, edge reorientation `Orientation.reorient` (transitively
     relating all orientations of `(G, σ)` via `Orientation.eq_reorient_diff`), and vertex-set
     switching `Orientation.switchSet`.
   - Incidence matrix `Orientation.incMatrix` and the Laplacian factorization
     `Orientation.incMatrix_mul_transpose_eq_signedLapMatrix` ($B_\eta B_\eta^{\mathsf{T}} =
     L_\Sigma$).
2. **Combinatorial and spectral line signed graphs**:
   - Unique common vertex `lineGraph_existsUnique_common_vert` for adjacent edges of a simple
     graph.
   - `combLineSignOf` and `specLineSignOf` (and canonical `combLineSign`, `specLineSign`), matrix
     identities $A_{\mathcal{L}_S(\Sigma_\eta)} = B_\eta^{\mathsf{T}} B_\eta - 2I$ and
     $A_{\mathcal{L}_C(\Sigma_\eta)} = 2I - B_\eta^{\mathsf{T}} B_\eta$, all-negative law
     $\mathcal{L}_C(-G) = -\mathcal{L}(G)$, and switching stability under reorientation and root
     switching.
3. **Combinatorial and spectral total signed graphs and switching stability**:
   - `combTotalSignOf` and `specTotalSignOf` (and canonical `combTotalSign`, `specTotalSign`) on
     `G.totalGraph`, together with their block adjacency matrix decomposition.
   - Reorientation switching stability (`isSwitchingEquiv_combTotalSignOf`,
     `isSwitchingEquiv_specTotalSignOf`, with block switching-matrix conjugation) and root-switching
     stability (`IsSwitchingEquiv.combTotalSign`, `IsSwitchingEquiv.specTotalSign`).
   - All-negative preservation $\mathcal{T}_C(-G) = -\mathcal{T}(G)$
     (`combTotalSignOf_allNegOrientationOfNeg`, `isSwitchingEquiv_combTotalSign_allNegative`).

## Main declarations

* `Orientation`, `Orientation.incUnit`, `defaultOrientation`, `allPosOrientationOfNeg`,
  `allNegOrientationOfNeg`, `Orientation.reorient`, `Orientation.eq_reorient_diff`,
  `Orientation.switchSet`, `Orientation.incMatrix`,
  `Orientation.incMatrix_mul_transpose_eq_signedLapMatrix`.
* `lineGraph_existsUnique_common_vert`, `combLineSignOf`, `specLineSignOf`, `combLineSign`,
  `specLineSign`, `signedAdjMatrix_combLineSignOf`, `signedAdjMatrix_specLineSignOf`,
  `combLineSignOf_allPosOrientationOfNeg`, `isSwitchingEquiv_combLineSignOf`,
  `isSwitchingEquiv_specLineSignOf`, `IsSwitchingEquiv.combLineSign`,
  `IsSwitchingEquiv.specLineSign`.
* `combTotalSignOf`, `specTotalSignOf`, `combTotalSign`, `specTotalSign`,
  `signedAdjMatrix_combTotalSignOf`, `signedAdjMatrix_specTotalSignOf`,
  `isSwitchingEquiv_combTotalSignOf`, `isSwitchingEquiv_specTotalSignOf`,
  `IsSwitchingEquiv.combTotalSign`, `IsSwitchingEquiv.specTotalSign`,
  `combTotalSignOf_allNegOrientationOfNeg`, `isSwitchingEquiv_combTotalSign_allNegative`.

## Source correspondence

* **Section 2.1 (`main.tex` lines 130–228, , ,
  )**: `Orientation`, `Orientation.incMatrix`,
  `Orientation.incMatrix_mul_transpose_eq_signedLapMatrix`, `combLineSignOf`, `specLineSignOf`,
  `signedAdjMatrix_combLineSignOf`, `signedAdjMatrix_specLineSignOf`,
  `combLineSignOf_allPosOrientationOfNeg`.
* **Section 3.1 (`main.tex` lines 290–453, , , ,
  , )**: `combTotalSignOf`, `specTotalSignOf`,
  `signedAdjMatrix_combTotalSignOf`, `signedAdjMatrix_specTotalSignOf`,
  `isSwitchingEquiv_combTotalSignOf`, `isSwitchingEquiv_specTotalSignOf`,
  `IsSwitchingEquiv.combTotalSign`, `IsSwitchingEquiv.specTotalSign`,
  `combTotalSignOf_allNegOrientationOfNeg`, `isSwitchingEquiv_combTotalSign_allNegative`.

## Formalization Notes

None in Sections 2.1 and 3.1.
-/

@[expose] public section

open Finset Function Matrix SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Vertex-Edge Orientations, Incidence Matrix, and Line Signed Graphs -/

section OrientationsAndLineGraphs

variable {V : Type*}

/-- A vertex-edge *orientation* (biorientation) `η` of a signed graph `(G, σ)`, satisfying
Zaslavsky's axioms `(O1)–(O3)`:
* `(O1)` `η(v, e) = 0` when `v ∉ e`,
* `(O2)` `η(v, e) ∈ {1, -1}` when `v ∈ e`,
* `(O3)` `η(u, uv) * η(v, uv) = -σ(uv)` for every edge `uv`. -/
@[ext]
structure Orientation {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) where
  /-- Vertex-edge incidence value in `{-1, 0, 1}`. -/
  val : V → G.edgeSet → ℤ
  /-- `(O1)`: non-incident vertex-edge pairs have value `0`. -/
  eq_zero_of_notMem : ∀ (v : V) (e : G.edgeSet), v ∉ (e : Sym2 V) → val v e = 0
  /-- `(O2)`: incident vertex-edge pairs have value `1` or `-1`. -/
  eq_one_or_neg_one_of_mem : ∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) →
    val v e = 1 ∨ val v e = -1
  /-- `(O3)`: the product of the two endpoint values on an edge `uv` equals `-σ(uv)`. -/
  mul_eq_neg_sign : ∀ ⦃u v : V⦄ (h : G.Adj u v),
    val u ⟨s(u, v), h⟩ * val v ⟨s(u, v), h⟩ = -(σ.get u v h : ℤ)

/-- Extract the unit `η(v, e) ∈ ℤˣ` at an incident vertex `v ∈ e`. -/
def Orientation.incUnit {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) : ℤˣ :=
  ⟨η.val v e, η.val v e,
    by rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h],
    by rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h]⟩

@[simp, grind =]
theorem Orientation.coe_incUnit {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    (η.incUnit hv : ℤ) = η.val v e := rfl

/-- Rule `(O3)` in `ℤˣ`: the product of `Orientation.incUnit` at the two endpoints of `uv` is
`-σ.get u v h`. -/
theorem Orientation.incUnit_mul_incUnit {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {u v : V} (h : G.Adj u v) :
    η.incUnit (v := u) (e := ⟨s(u, v), h⟩) (Sym2.mem_mk_left u v) *
      η.incUnit (v := v) (e := ⟨s(u, v), h⟩) (Sym2.mem_mk_right u v) = -σ.get u v h := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Orientation.coe_incUnit]
  exact η.mul_eq_neg_sign h

/-- Square of an incident orientation entry is `1`. -/
theorem Orientation.val_mul_self_of_mem {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V)) :
    η.val v e * η.val v e = 1 := by
  rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h]

/-- Canonical choice of an orientation on any signed graph `(G, σ)`, assigning `+1` at `e.1.out.1`
and `-(σ e : ℤ)` at the other endpoint of `e`. -/
noncomputable def defaultOrientation {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    Orientation σ := by
  classical
  refine
    { val := fun v e ↦
        if v ∈ (e : Sym2 V) then
          if v = e.1.out.1 then 1 else -(σ e : ℤ)
        else 0
      eq_zero_of_notMem := fun v e hv ↦ by simp [hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ by
        simp only [hv, ↓reduceIte]
        split_ifs
        · exact Or.inl rfl
        · rcases Int.units_eq_one_or (σ e) with h | h <;> simp [h]
      mul_eq_neg_sign := fun u v h ↦ ?_ }
  set e : G.edgeSet := ⟨s(u, v), h⟩
  have hu : u ∈ (e : Sym2 V) := Sym2.mem_mk_left u v
  have hv : v ∈ (e : Sym2 V) := Sym2.mem_mk_right u v
  have hne : u ≠ v := G.ne_of_adj h
  have hout : e.1.out.1 = u ∨ e.1.out.1 = v := by
    simpa [e, Sym2.mem_iff] using Sym2.out_fst_mem (s(u, v))
  simp only [hu, hv, ↓reduceIte]
  rcases hout with hout_u | hout_v
  · simp [hout_u, hne.symm, EdgeLabeling.get_eq, e]
  · simp [hout_v, hne, EdgeLabeling.get_eq, e]

noncomputable instance instInhabitedOrientation {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    Inhabited (Orientation σ) := ⟨defaultOrientation σ⟩

/-- The all-`+1` orientation on `(G, -)`, assigning `+1` to every incident vertex-edge pair. -/
noncomputable def allPosOrientationOfNeg (G : SimpleGraph V) :
    Orientation (allNegativeSignature G) := by
  classical
  exact
    { val := fun v e ↦ if v ∈ (e : Sym2 V) then 1 else 0
      eq_zero_of_notMem := fun v e hv ↦ by simp [hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ Or.inl (by simp [hv])
      mul_eq_neg_sign := fun u v _ ↦ by
        simp }

@[simp, grind =]
theorem allPosOrientationOfNeg_incUnit (G : SimpleGraph V) {v : V} {e : G.edgeSet}
    (hv : v ∈ (e : Sym2 V)) : (allPosOrientationOfNeg G).incUnit hv = 1 := by
  classical
  apply Units.ext
  change (if v ∈ (e : Sym2 V) then (1 : ℤ) else 0) = 1
  simp [hv]

/-- The all-`-1` orientation on `(G, -)`, assigning `-1` to every incident vertex-edge pair. -/
noncomputable def allNegOrientationOfNeg (G : SimpleGraph V) :
    Orientation (allNegativeSignature G) := by
  classical
  exact
    { val := fun v e ↦ if v ∈ (e : Sym2 V) then -1 else 0
      eq_zero_of_notMem := fun v e hv ↦ by simp [hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ Or.inr (by simp [hv])
      mul_eq_neg_sign := fun u v _ ↦ by
        simp }

@[simp, grind =]
theorem allNegOrientationOfNeg_incUnit (G : SimpleGraph V) {v : V} {e : G.edgeSet}
    (hv : v ∈ (e : Sym2 V)) : (allNegOrientationOfNeg G).incUnit hv = -1 := by
  classical
  apply Units.ext
  change (if v ∈ (e : Sym2 V) then (-1 : ℤ) else 0) = -1
  simp [hv]

/-- Reorient an orientation `η` on a subset of edges `F ⊆ G.edgeSet` by negating columns in `F`. -/
noncomputable def Orientation.reorient {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Set G.edgeSet) : Orientation σ := by
  classical
  exact
    { val := fun v e ↦ if e ∈ F then -η.val v e else η.val v e
      eq_zero_of_notMem := fun v e hv ↦ by simp [η.eq_zero_of_notMem v e hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ by
        split_ifs
        · rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h]
        · exact η.eq_one_or_neg_one_of_mem v e hv
      mul_eq_neg_sign := fun u v h ↦ by
        split_ifs <;> simp [η.mul_eq_neg_sign h] }

theorem Orientation.reorient_val {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Set G.edgeSet) (v : V) (e : G.edgeSet) [Decidable (e ∈ F)] :
    (η.reorient F).val v e = if e ∈ F then -η.val v e else η.val v e := by
  classical
  dsimp only [Orientation.reorient]
  split_ifs <;> rfl

theorem Orientation.reorient_incUnit {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Set G.edgeSet) {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V))
    [Decidable (e ∈ F)] :
    (η.reorient F).incUnit hv = if e ∈ F then -η.incUnit hv else η.incUnit hv := by
  apply Units.ext
  rw [Orientation.coe_incUnit, Orientation.reorient_val]
  split_ifs <;> rfl

/-- Any two orientations `η` and `η'` of the same signed graph `(G, σ)` differ by reorientation on
`{e | η'.val e.1.out.1 e ≠ η.val e.1.out.1 e}`. -/
theorem Orientation.eq_reorient_diff {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) :
    η' = η.reorient {e : G.edgeSet | η'.val e.1.out.1 e ≠ η.val e.1.out.1 e} := by
  classical
  ext v e
  rw [Orientation.reorient_val]
  by_cases hv : v ∈ (e : Sym2 V)
  · rcases e with ⟨e₀, he₀⟩
    have hout_eq : s(e₀.out.1, e₀.out.2) = e₀ := Sym2.mk_fst_out_snd_out e₀
    have hadj : G.Adj e₀.out.1 e₀.out.2 := by rwa [← SimpleGraph.mem_edgeSet, hout_eq]
    have hv_cases : v = e₀.out.1 ∨ v = e₀.out.2 := by
      have hv' : v ∈ s(e₀.out.1, e₀.out.2) := by simpa [hout_eq] using hv
      exact Sym2.mem_iff.mp hv'
    have hm1 := η.mul_eq_neg_sign hadj
    have hm2 := η'.mul_eq_neg_sign hadj
    have he_mk : (⟨s(e₀.out.1, e₀.out.2), hadj⟩ : G.edgeSet) = ⟨e₀, he₀⟩ :=
      Subtype.ext hout_eq
    rw [he_mk] at hm1 hm2
    have hu1 := η.eq_one_or_neg_one_of_mem e₀.out.1 ⟨e₀, he₀⟩ (Sym2.out_fst_mem e₀)
    have hu2 := η'.eq_one_or_neg_one_of_mem e₀.out.1 ⟨e₀, he₀⟩ (Sym2.out_fst_mem e₀)
    have hw1 := η.eq_one_or_neg_one_of_mem e₀.out.2 ⟨e₀, he₀⟩ (Sym2.out_snd_mem e₀)
    have hw2 := η'.eq_one_or_neg_one_of_mem e₀.out.2 ⟨e₀, he₀⟩ (Sym2.out_snd_mem e₀)
    simp only [Set.mem_ofPred_eq]
    rcases hv_cases with rfl | rfl
    · rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> simp [h1, h2]
    · rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;>
        rcases hw1 with g1 | g1 <;> rcases hw2 with g2 | g2 <;>
        simp [h1, h2, g1, g2] at hm1 hm2 ⊢ <;> omega
  · simp [η.eq_zero_of_notMem v e hv, η'.eq_zero_of_notMem v e hv]

/-- Push an orientation `η` of `(G, σ)` along vertex-set switching at `U : Finset V` by negating
rows in `U`. -/
noncomputable def Orientation.switchSet {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) : Orientation (SimpleGraph.switchSet σ U) := by
  classical
  refine
    { val := fun v e ↦ if v ∈ U then -η.val v e else η.val v e
      eq_zero_of_notMem := fun v e hv ↦ by simp [η.eq_zero_of_notMem v e hv]
      eq_one_or_neg_one_of_mem := fun v e hv ↦ by
        split_ifs
        · rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h]
        · exact η.eq_one_or_neg_one_of_mem v e hv
      mul_eq_neg_sign := fun u v h ↦ ?_ }
  rw [SimpleGraph.switchSet_get]
  have hm := η.mul_eq_neg_sign h
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U <;> simp [hu, hv, hm]

theorem Orientation.switchSet_val {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) (v : V) (e : G.edgeSet) [Decidable (v ∈ U)] :
    (η.switchSet U).val v e = if v ∈ U then -η.val v e else η.val v e := by
  classical
  dsimp only [Orientation.switchSet]
  split_ifs <;> rfl

theorem Orientation.switchSet_incUnit {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) {v : V} {e : G.edgeSet} (hv : v ∈ (e : Sym2 V))
    [Decidable (v ∈ U)] :
    (η.switchSet U).incUnit hv = if v ∈ U then -η.incUnit hv else η.incUnit hv := by
  apply Units.ext
  rw [Orientation.coe_incUnit, Orientation.switchSet_val]
  split_ifs <;> rfl

/-- The vertex-edge *incidence matrix* $B_\eta$ of an orientation `η` over a ring `R`. -/
def Orientation.incMatrix (R : Type*) [Ring R] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : Matrix V G.edgeSet R :=
  Matrix.of fun v e ↦ (η.val v e : R)

/-- Definitional expansion of `Orientation.incMatrix`. -/
theorem Orientation.incMatrix_def (R : Type*) [Ring R] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) :
    η.incMatrix R = Matrix.of fun v e ↦ (η.val v e : R) := rfl

@[simp, grind =]
theorem Orientation.incMatrix_apply (R : Type*) [Ring R] {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (v : V) (e : G.edgeSet) :
    η.incMatrix R v e = (η.val v e : R) := rfl

/-- Reorienting `η` on `F` multiplies `η.incMatrix R` on the right by the diagonal switching matrix
of `F`. -/
theorem Orientation.incMatrix_reorient (R : Type*) [Ring R]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet] {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) :
    (η.reorient (F : Set G.edgeSet)).incMatrix R =
      η.incMatrix R * switchingMatrix R (switchSetSign F) := by
  ext v e
  rw [switchingMatrix_def, Matrix.mul_diagonal]
  simp only [Orientation.incMatrix_apply, switchSetSign_apply]
  rw [Orientation.reorient_val]
  by_cases he : e ∈ F <;> simp [he]

/-- Switching `η` at `U` multiplies `η.incMatrix R` on the left by the diagonal switching matrix of
`U`. -/
theorem Orientation.incMatrix_switchSet (R : Type*) [Ring R] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (U : Finset V) :
    (η.switchSet U).incMatrix R =
      switchingMatrix R (switchSetSign U) * η.incMatrix R := by
  ext v e
  rw [switchingMatrix_def, Matrix.diagonal_mul]
  simp only [Orientation.incMatrix_apply, switchSetSign_apply]
  rw [Orientation.switchSet_val]
  by_cases hv : v ∈ U <;> simp [hv]

/-- **Incidence factorization of the signed Laplacian**: for any orientation `η` of a finite signed
graph `(G, σ)`, $B_\eta B_\eta^{\mathsf{T}} = L_\Sigma$. -/
theorem Orientation.incMatrix_mul_transpose_eq_signedLapMatrix (R : Type*) [Ring R]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    η.incMatrix R * (η.incMatrix R)ᵀ = signedLapMatrix R σ := by
  ext u v
  rw [Matrix.mul_apply, signedLapMatrix_def, Matrix.sub_apply]
  simp only [Orientation.incMatrix_apply, Matrix.transpose_apply]
  by_cases huv : u = v
  · subst huv
    simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, signedAdjMatrix_apply,
      G.loopless.irrefl u, ↓reduceDIte, sub_zero]
    have hterm : ∀ e : G.edgeSet,
        (η.val u e : R) * (η.val u e : R) = if u ∈ (e : Sym2 V) then 1 else 0 := by
      intro e
      by_cases hu : u ∈ (e : Sym2 V)
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hu).elim), ← Int.cast_mul,
          η.val_mul_self_of_mem hu, Int.cast_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), η.eq_zero_of_notMem u e hu,
          Int.cast_zero, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    calc
      (Finset.univ.filter fun e : G.edgeSet ↦ u ∈ (e : Sym2 V)).card
        = (G.incidenceFinset u).card := by
          refine Finset.card_bij (fun e _ ↦ e.1)
            (fun e he ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
              exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, he⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun e he ↦ by
              obtain ⟨heG, hu_mem⟩ := SimpleGraph.mem_incidenceFinset.mp he
              exact ⟨⟨e, heG⟩, by simp [hu_mem], rfl⟩)
      _ = G.degree u := G.card_incidenceFinset_eq_degree u
  · simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub]
    have honly : ∀ e : G.edgeSet,
        (η.val u e : R) * (η.val v e : R) ≠ 0 → e.1 = s(u, v) := by
      intro e hnz
      have hu : u ∈ (e : Sym2 V) := by
        by_contra hu
        exact hnz (by rw [η.eq_zero_of_notMem u e hu, Int.cast_zero, zero_mul])
      have hv : v ∈ (e : Sym2 V) := by
        by_contra hv
        exact hnz (by rw [η.eq_zero_of_notMem v e hv, Int.cast_zero, mul_zero])
      rcases e with ⟨e₀, _⟩
      induction e₀ using Sym2.ind with | _ a b =>
      simp only [Sym2.mem_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (huv rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (huv rfl).elim
    by_cases hadj : G.Adj u v
    · set e₀ : G.edgeSet := ⟨s(u, v), hadj⟩
      rw [Finset.sum_eq_single e₀]
      · simp only [signedAdjMatrix_apply, hadj, ↓reduceDIte]
        rw [← Int.cast_mul, η.mul_eq_neg_sign hadj, Int.cast_neg]
      · intro e _ hne
        by_contra hnz
        exact hne (Subtype.ext (honly e hnz))
      · intro hnot; exact (hnot (Finset.mem_univ e₀)).elim
    · simp only [signedAdjMatrix_apply, hadj, ↓reduceDIte, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_contra hnz
      have heq := honly e hnz
      have : s(u, v) ∈ G.edgeSet := heq ▸ e.2
      exact hadj this

/-- In a simple graph `G`, two edges adjacent in `G.lineGraph` share a *unique* common vertex. -/
theorem lineGraph_existsUnique_common_vert {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hadj : G.lineGraph.Adj e₁ e₂) :
    ∃! v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) := by
  obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  refine ⟨v, ⟨hv₁, hv₂⟩, fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
  by_contra hvw
  have heq : ∀ e : Sym2 V, v ∈ e → w ∈ e → e = s(v, w) := by
    intro e hv hw
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact (hvw rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hvw rfl).elim
  exact hne (Subtype.ext ((heq e₁.1 hv₁ hw₁).trans (heq e₂.1 hv₂ hw₂).symm))

/-- Extract the unique common vertex of two adjacent edges in `G.lineGraph`. -/
noncomputable def lineGraphCommonVert {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hadj : G.lineGraph.Adj e₁ e₂) : V :=
  (lineGraph_existsUnique_common_vert hadj).choose

theorem lineGraphCommonVert_mem_left {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hadj : G.lineGraph.Adj e₁ e₂) : lineGraphCommonVert hadj ∈ (e₁ : Sym2 V) :=
  (lineGraph_existsUnique_common_vert hadj).choose_spec.1.1

theorem lineGraphCommonVert_mem_right {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hadj : G.lineGraph.Adj e₁ e₂) : lineGraphCommonVert hadj ∈ (e₂ : Sym2 V) :=
  (lineGraph_existsUnique_common_vert hadj).choose_spec.1.2

theorem lineGraphCommonVert_eq_of_mem {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (hadj : G.lineGraph.Adj e₁ e₂) {v : V} (hv₁ : v ∈ (e₁ : Sym2 V))
    (hv₂ : v ∈ (e₂ : Sym2 V)) : lineGraphCommonVert hadj = v :=
  ((lineGraph_existsUnique_common_vert hadj).choose_spec.2 v ⟨hv₁, hv₂⟩).symm

/-- The *combinatorial line signature* $\mathcal{L}_C(\Sigma_\eta)$ induced by an orientation `η`,
assigning $-\eta(v, e_1)\eta(v, e_2)$ to adjacent edges $e_1, e_2$ meeting at $v$. -/
noncomputable def combLineSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : G.lineGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun e₁ e₂ hadj ↦
      -(η.incUnit (lineGraphCommonVert_mem_left hadj) *
        η.incUnit (lineGraphCommonVert_mem_right hadj)))
    (fun e₁ e₂ hadj ↦ by
      have hcomm : lineGraphCommonVert hadj.symm = lineGraphCommonVert hadj :=
        lineGraphCommonVert_eq_of_mem hadj.symm (lineGraphCommonVert_mem_right hadj)
          (lineGraphCommonVert_mem_left hadj)
      apply Units.ext
      simp only [Units.val_neg, Units.val_mul, Orientation.coe_incUnit, hcomm]
      ring)

/-- Evaluation of `combLineSignOf` at any common vertex `v` of `e₁` and `e₂`. -/
theorem combLineSignOf_get_of_mem {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} (hadj : G.lineGraph.Adj e₁ e₂)
    {v : V} (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) :
    (combLineSignOf η).get e₁ e₂ hadj = -(η.incUnit hv₁ * η.incUnit hv₂) := by
  have hv : lineGraphCommonVert hadj = v := lineGraphCommonVert_eq_of_mem hadj hv₁ hv₂
  apply Units.ext
  change -((η.incUnit (lineGraphCommonVert_mem_left hadj) : ℤ) *
      (η.incUnit (lineGraphCommonVert_mem_right hadj) : ℤ)) =
    -((η.incUnit hv₁ : ℤ) * (η.incUnit hv₂ : ℤ))
  simp [hv]

/-- The *spectral line signature* $\mathcal{L}_S(\Sigma_\eta)$ induced by an orientation `η`,
assigning $+\eta(v, e_1)\eta(v, e_2)$ to adjacent edges $e_1, e_2$ meeting at $v$. -/
noncomputable def specLineSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : G.lineGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun e₁ e₂ hadj ↦
      η.incUnit (lineGraphCommonVert_mem_left hadj) *
        η.incUnit (lineGraphCommonVert_mem_right hadj))
    (fun e₁ e₂ hadj ↦ by
      have hcomm : lineGraphCommonVert hadj.symm = lineGraphCommonVert hadj :=
        lineGraphCommonVert_eq_of_mem hadj.symm (lineGraphCommonVert_mem_right hadj)
          (lineGraphCommonVert_mem_left hadj)
      apply Units.ext
      simp only [Units.val_mul, Orientation.coe_incUnit, hcomm]
      ring)

/-- Evaluation of `specLineSignOf` at any common vertex `v` of `e₁` and `e₂`. -/
theorem specLineSignOf_get_of_mem {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} (hadj : G.lineGraph.Adj e₁ e₂)
    {v : V} (hv₁ : v ∈ (e₁ : Sym2 V)) (hv₂ : v ∈ (e₂ : Sym2 V)) :
    (specLineSignOf η).get e₁ e₂ hadj = η.incUnit hv₁ * η.incUnit hv₂ := by
  have hv : lineGraphCommonVert hadj = v := lineGraphCommonVert_eq_of_mem hadj hv₁ hv₂
  apply Units.ext
  change (η.incUnit (lineGraphCommonVert_mem_left hadj) : ℤ) *
      (η.incUnit (lineGraphCommonVert_mem_right hadj) : ℤ) =
    (η.incUnit hv₁ : ℤ) * (η.incUnit hv₂ : ℤ)
  simp [hv]

/-- Canonical combinatorial line signature $\mathcal{L}_C(\Sigma)$ using `defaultOrientation σ`. -/
noncomputable def combLineSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    G.lineGraph.EdgeLabeling ℤˣ :=
  combLineSignOf (defaultOrientation σ)

/-- Definitional expansion of `combLineSign`. -/
theorem combLineSign_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    combLineSign σ = combLineSignOf (defaultOrientation σ) := rfl

/-- Canonical spectral line signature $\mathcal{L}_S(\Sigma)$ using `defaultOrientation σ`. -/
noncomputable def specLineSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    G.lineGraph.EdgeLabeling ℤˣ :=
  specLineSignOf (defaultOrientation σ)

/-- Definitional expansion of `specLineSign`. -/
theorem specLineSign_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    specLineSign σ = specLineSignOf (defaultOrientation σ) := rfl

/-- For every orientation `η`, $\mathcal{L}_C(\Sigma_\eta) = -\mathcal{L}_S(\Sigma_\eta)$. -/
theorem combLineSignOf_eq_negSignature_specLineSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : combLineSignOf η = negSignature (specLineSignOf η) := by
  refine EdgeLabeling.ext_get fun e₁ e₂ hadj ↦ ?_
  rw [negSignature_get,
    combLineSignOf_get_of_mem η hadj (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj),
    specLineSignOf_get_of_mem η hadj (lineGraphCommonVert_mem_left hadj)
      (lineGraphCommonVert_mem_right hadj)]

/-- For every orientation `η`, $\mathcal{L}_S(\Sigma_\eta) = -\mathcal{L}_C(\Sigma_\eta)$. -/
theorem specLineSignOf_eq_negSignature_combLineSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : specLineSignOf η = negSignature (combLineSignOf η) := by
  rw [combLineSignOf_eq_negSignature_specLineSignOf, negSignature_negSignature]

/-- Canonical line signatures satisfy $\mathcal{L}_C(\Sigma) = -\mathcal{L}_S(\Sigma)$. -/
theorem combLineSign_eq_negSignature_specLineSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    combLineSign σ = negSignature (specLineSign σ) :=
  combLineSignOf_eq_negSignature_specLineSignOf (defaultOrientation σ)

private lemma transpose_incMatrix_mul_incMatrix_apply (R : Type*) [Ring R]
    [Fintype V] {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (e₁ e₂ : G.edgeSet) :
    ((η.incMatrix R)ᵀ * η.incMatrix R) e₁ e₂ =
      by
        classical
        exact if e₁ = e₂ then (2 : R)
        else if h : G.lineGraph.Adj e₁ e₂ then
          (((specLineSignOf η).get e₁ e₂ h : ℤ) : R)
        else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Orientation.incMatrix_apply]
  by_cases heq : e₁ = e₂
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rcases e₁ with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with | _ a b =>
    have hne : a ≠ b := G.ne_of_adj he₀
    have hmem : ∀ v : V,
        (η.val v ⟨s(a, b), he₀⟩ : R) * (η.val v ⟨s(a, b), he₀⟩ : R) =
          if v = a ∨ v = b then 1 else 0 := by
      intro v
      by_cases hv : v ∈ (s(a, b) : Sym2 V)
      · have hvw : v = a ∨ v = b := Sym2.mem_iff.mp hv
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hvw).elim), ← Int.cast_mul,
          η.val_mul_self_of_mem hv, Int.cast_one]
      · have hvw : ¬ (v = a ∨ v = b) := fun h ↦ hv (Sym2.mem_iff.mpr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ (hvw h).elim), η.eq_zero_of_notMem v _ hv,
          Int.cast_zero, zero_mul]
    simp_rw [hmem]
    rw [Finset.sum_boole]
    have hpair : (Finset.univ.filter fun x : V ↦ x = a ∨ x = b) = {a, b} := by
      ext x; simp
    rw [hpair, Finset.card_pair hne, Nat.cast_two]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim)]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · simp only [hadj, ↓reduceDIte]
      set v₀ := lineGraphCommonVert hadj
      have hv₁ := lineGraphCommonVert_mem_left hadj
      have hv₂ := lineGraphCommonVert_mem_right hadj
      rw [Finset.sum_eq_single v₀]
      · rw [specLineSignOf_get_of_mem η hadj hv₁ hv₂, Units.val_mul, Orientation.coe_incUnit,
          Orientation.coe_incUnit, Int.cast_mul]
      · intro w _ hw
        by_contra hnz
        have hw₁ : w ∈ (e₁ : Sym2 V) := by
          by_contra h
          exact hnz (by rw [η.eq_zero_of_notMem w e₁ h, Int.cast_zero, zero_mul])
        have hw₂ : w ∈ (e₂ : Sym2 V) := by
          by_contra h
          exact hnz (by rw [η.eq_zero_of_notMem w e₂ h, Int.cast_zero, mul_zero])
        exact hw (lineGraphCommonVert_eq_of_mem hadj hw₁ hw₂).symm
      · intro hnot; exact (hnot (Finset.mem_univ v₀)).elim
    · simp only [hadj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_contra hnz
      have hw₁ : w ∈ (e₁ : Sym2 V) := by
        by_contra h
        exact hnz (by rw [η.eq_zero_of_notMem w e₁ h, Int.cast_zero, zero_mul])
      have hw₂ : w ∈ (e₂ : Sym2 V) := by
        by_contra h
        exact hnz (by rw [η.eq_zero_of_notMem w e₂ h, Int.cast_zero, mul_zero])
      exact hadj (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, w, hw₁, hw₂⟩)

/-- **Adjacency matrix of the spectral line signed graph**:
$A_{\mathcal{L}_S(\Sigma_\eta)} = B_\eta^{\mathsf{T}} B_\eta - 2I$. -/
theorem signedAdjMatrix_specLineSignOf (R : Type*) [Ring R] [Fintype V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    signedAdjMatrix R (specLineSignOf η) =
      (η.incMatrix R)ᵀ * η.incMatrix R - (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) := by
  classical
  ext e₁ e₂
  rw [Matrix.sub_apply, transpose_incMatrix_mul_incMatrix_apply, signedAdjMatrix_apply]
  by_cases heq : e₁ = e₂
  · subst heq; simp
  · simp only [heq, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply_ne heq, smul_zero, sub_zero]
    split_ifs <;> simp

/-- **Adjacency matrix of the combinatorial line signed graph**:
$A_{\mathcal{L}_C(\Sigma_\eta)} = 2I - B_\eta^{\mathsf{T}} B_\eta$. -/
theorem signedAdjMatrix_combLineSignOf (R : Type*) [Ring R] [Fintype V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] [DecidableRel G.lineGraph.Adj]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    signedAdjMatrix R (combLineSignOf η) =
      (2 : R) • (1 : Matrix G.edgeSet G.edgeSet R) - (η.incMatrix R)ᵀ * η.incMatrix R := by
  rw [combLineSignOf_eq_negSignature_specLineSignOf, signedAdjMatrix_negSignature,
    signedAdjMatrix_specLineSignOf, neg_sub]

/-- Under the all-`+1` orientation of `-G`, the combinatorial line graph equals the all-negative
line graph: $\mathcal{L}_C(-G) = -\mathcal{L}(G)$. -/
theorem combLineSignOf_allPosOrientationOfNeg (G : SimpleGraph V) :
    combLineSignOf (allPosOrientationOfNeg G) = allNegativeSignature G.lineGraph := by
  refine EdgeLabeling.ext_get fun e₁ e₂ hadj ↦ ?_
  rw [combLineSignOf_get_of_mem (allPosOrientationOfNeg G) hadj
    (lineGraphCommonVert_mem_left hadj) (lineGraphCommonVert_mem_right hadj)]
  simp

/-- Under the all-`+1` orientation of `-G`, the spectral line graph equals the all-positive line
graph: $\mathcal{L}_S(-G) = +\mathcal{L}(G)$. -/
theorem specLineSignOf_allPosOrientationOfNeg (G : SimpleGraph V) :
    specLineSignOf (allPosOrientationOfNeg G) = SimpleGraph.allPositiveSignature G.lineGraph := by
  rw [specLineSignOf_eq_negSignature_combLineSignOf, combLineSignOf_allPosOrientationOfNeg,
    negSignature_allNegative]

/-- Reorienting `η` on a finite edge set `F` switches `combLineSignOf η` at `F`. -/
theorem combLineSignOf_reorient {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) :
    combLineSignOf (η.reorient (F : Set G.edgeSet)) =
      SimpleGraph.switchSet (combLineSignOf η) F := by
  classical
  refine EdgeLabeling.ext_get fun e₁ e₂ hadj ↦ ?_
  have hv₁ := lineGraphCommonVert_mem_left hadj
  have hv₂ := lineGraphCommonVert_mem_right hadj
  rw [combLineSignOf_get_of_mem _ hadj hv₁ hv₂, SimpleGraph.switchSet_get,
    combLineSignOf_get_of_mem _ hadj hv₁ hv₂, Orientation.reorient_incUnit,
    Orientation.reorient_incUnit]
  by_cases h1 : e₁ ∈ F <;> by_cases h2 : e₂ ∈ F <;> simp [h1, h2]

/-- Reorienting `η` on a finite edge set `F` switches `specLineSignOf η` at `F`. -/
theorem specLineSignOf_reorient {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) :
    specLineSignOf (η.reorient (F : Set G.edgeSet)) =
      SimpleGraph.switchSet (specLineSignOf η) F := by
  rw [specLineSignOf_eq_negSignature_combLineSignOf, combLineSignOf_reorient,
    ← switchSet_negSignature, ← specLineSignOf_eq_negSignature_combLineSignOf]

private lemma exists_finset_reorient_eq {G : SimpleGraph V} [Finite G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ} (η η' : Orientation σ) :
    ∃ F : Finset G.edgeSet, η' = η.reorient (F : Set G.edgeSet) := by
  classical
  have _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let F : Finset G.edgeSet := Finset.univ.filter fun e ↦ η'.val e.1.out.1 e ≠ η.val e.1.out.1 e
  have hF : (F : Set G.edgeSet) = {e : G.edgeSet | η'.val e.1.out.1 e ≠ η.val e.1.out.1 e} := by
    ext e; simp [F]
  exact ⟨F, by rw [hF]; exact Orientation.eq_reorient_diff η η'⟩

/-- Choosing a different orientation of `(G, σ)` yields a switching-equivalent combinatorial line
graph. -/
theorem isSwitchingEquiv_combLineSignOf [Finite V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) :
    SimpleGraph.IsSwitchingEquiv (combLineSignOf η) (combLineSignOf η') := by
  obtain ⟨F, rfl⟩ := exists_finset_reorient_eq η η'
  rw [combLineSignOf_reorient]
  exact SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr ⟨F, rfl⟩

/-- Choosing a different orientation of `(G, σ)` yields a switching-equivalent spectral line
graph. -/
theorem isSwitchingEquiv_specLineSignOf [Finite V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) :
    SimpleGraph.IsSwitchingEquiv (specLineSignOf η) (specLineSignOf η') := by
  rw [specLineSignOf_eq_negSignature_combLineSignOf η,
    specLineSignOf_eq_negSignature_combLineSignOf η', isSwitchingEquiv_negSignature_iff]
  exact isSwitchingEquiv_combLineSignOf η η'

/-- Vertex-set switching of `η` at `U` leaves `combLineSignOf` literally unchanged. -/
@[simp, grind =]
theorem combLineSignOf_switchSet {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) :
    combLineSignOf (η.switchSet U) = combLineSignOf η := by
  classical
  refine EdgeLabeling.ext_get fun e₁ e₂ hadj ↦ ?_
  have hv₁ := lineGraphCommonVert_mem_left hadj
  have hv₂ := lineGraphCommonVert_mem_right hadj
  rw [combLineSignOf_get_of_mem _ hadj hv₁ hv₂, combLineSignOf_get_of_mem _ hadj hv₁ hv₂,
    Orientation.switchSet_incUnit, Orientation.switchSet_incUnit]
  by_cases hv : lineGraphCommonVert hadj ∈ U <;> simp [hv]

/-- Vertex-set switching of `η` at `U` leaves `specLineSignOf` literally unchanged. -/
@[simp, grind =]
theorem specLineSignOf_switchSet {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) :
    specLineSignOf (η.switchSet U) = specLineSignOf η := by
  rw [specLineSignOf_eq_negSignature_combLineSignOf, combLineSignOf_switchSet,
    ← specLineSignOf_eq_negSignature_combLineSignOf]

/-- Switching-equivalent root signed graphs have switching-equivalent combinatorial line graphs for
any chosen orientations. -/
theorem IsSwitchingEquiv.combLineSignOf [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') (η : Orientation σ) (η' : Orientation σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.combLineSignOf η)
      (Papers.arxiv_1908_02001.combLineSignOf η') := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
  rw [← combLineSignOf_switchSet η U]
  exact isSwitchingEquiv_combLineSignOf (η.switchSet U) η'

/-- Switching-equivalent root signed graphs have switching-equivalent spectral line graphs for any
chosen orientations. -/
theorem IsSwitchingEquiv.specLineSignOf [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') (η : Orientation σ) (η' : Orientation σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.specLineSignOf η)
      (Papers.arxiv_1908_02001.specLineSignOf η') := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
  rw [← specLineSignOf_switchSet η U]
  exact isSwitchingEquiv_specLineSignOf (η.switchSet U) η'

/-- Switching-equivalent root signed graphs have switching-equivalent canonical combinatorial line
graphs. -/
theorem IsSwitchingEquiv.combLineSign [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.combLineSign σ)
      (Papers.arxiv_1908_02001.combLineSign σ') :=
  IsSwitchingEquiv.combLineSignOf hsw (defaultOrientation σ) (defaultOrientation σ')

/-- Switching-equivalent root signed graphs have switching-equivalent canonical spectral line
graphs. -/
theorem IsSwitchingEquiv.specLineSign [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq G.edgeSet] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.specLineSign σ)
      (Papers.arxiv_1908_02001.specLineSign σ') :=
  IsSwitchingEquiv.specLineSignOf hsw (defaultOrientation σ) (defaultOrientation σ')

end OrientationsAndLineGraphs

/-! ### 2. Combinatorial and Spectral Total Signed Graphs and Switching Stability -/

section TotalSignedGraphs

variable {V : Type*}

/-- The *combinatorial total signature* $\mathcal{T}_C(\Sigma_\eta)$ on `G.totalGraph` induced by
an orientation `η` of `(G, σ)`:
* `σ(uv)` between root vertices `Sum.inl u` and `Sum.inl v`,
* `η(v, e)` between a root vertex `Sum.inl v` and an incident edge `Sum.inr e`,
* `(combLineSignOf η)(e₁, e₂)` between adjacent edges `Sum.inr e₁` and `Sum.inr e₂`. -/
noncomputable def combTotalSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : G.totalGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y hadj ↦
      match x, y, hadj with
      | Sum.inl u, Sum.inl v, h => σ.get u v h
      | Sum.inl _, Sum.inr _, h => η.incUnit h
      | Sum.inr _, Sum.inl _, h => η.incUnit h
      | Sum.inr e₁, Sum.inr e₂, h =>
          (combLineSignOf η).get e₁ e₂ (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h))
    (fun x y hadj ↦ by
      cases x <;> cases y
      · exact EdgeLabeling.get_comm _ _ _
      · rfl
      · rfl
      · exact EdgeLabeling.get_comm _ _ _)

@[simp, grind =]
theorem combTotalSignOf_get_inl_inl {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {u v : V} (h : G.Adj u v) :
    (combTotalSignOf η).get (Sum.inl u) (Sum.inl v) h = σ.get u v h := rfl

@[simp, grind =]
theorem combTotalSignOf_get_inl_inr {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)) :
    (combTotalSignOf η).get (Sum.inl v) (Sum.inr e) h = η.incUnit h := rfl

@[simp, grind =]
theorem combTotalSignOf_get_inr_inl {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e : G.edgeSet} {v : V} (h : v ∈ (e : Sym2 V)) :
    (combTotalSignOf η).get (Sum.inr e) (Sum.inl v) h = η.incUnit h := rfl

@[simp, grind =]
theorem combTotalSignOf_get_inr_inr {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)) :
    (combTotalSignOf η).get (Sum.inr e₁) (Sum.inr e₂) h =
      (combLineSignOf η).get e₁ e₂ (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h) := rfl

/-- The *spectral total signature* $\mathcal{T}_S(\Sigma_\eta)$ on `G.totalGraph` induced by an
orientation `η` of `(G, σ)`:
* `σ(uv)` between root vertices `Sum.inl u` and `Sum.inl v`,
* `η(v, e)` between a root vertex `Sum.inl v` and an incident edge `Sum.inr e`,
* `(specLineSignOf η)(e₁, e₂)` between adjacent edges `Sum.inr e₁` and `Sum.inr e₂`. -/
noncomputable def specTotalSignOf {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : G.totalGraph.EdgeLabeling ℤˣ :=
  EdgeLabeling.mk
    (fun x y hadj ↦
      match x, y, hadj with
      | Sum.inl u, Sum.inl v, h => σ.get u v h
      | Sum.inl _, Sum.inr _, h => η.incUnit h
      | Sum.inr _, Sum.inl _, h => η.incUnit h
      | Sum.inr e₁, Sum.inr e₂, h =>
          (specLineSignOf η).get e₁ e₂ (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h))
    (fun x y hadj ↦ by
      cases x <;> cases y
      · exact EdgeLabeling.get_comm _ _ _
      · rfl
      · rfl
      · exact EdgeLabeling.get_comm _ _ _)

@[simp, grind =]
theorem specTotalSignOf_get_inl_inl {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {u v : V} (h : G.Adj u v) :
    (specTotalSignOf η).get (Sum.inl u) (Sum.inl v) h = σ.get u v h := rfl

@[simp, grind =]
theorem specTotalSignOf_get_inl_inr {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)) :
    (specTotalSignOf η).get (Sum.inl v) (Sum.inr e) h = η.incUnit h := rfl

@[simp, grind =]
theorem specTotalSignOf_get_inr_inl {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e : G.edgeSet} {v : V} (h : v ∈ (e : Sym2 V)) :
    (specTotalSignOf η).get (Sum.inr e) (Sum.inl v) h = η.incUnit h := rfl

@[simp, grind =]
theorem specTotalSignOf_get_inr_inr {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) {e₁ e₂ : G.edgeSet} (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)) :
    (specTotalSignOf η).get (Sum.inr e₁) (Sum.inr e₂) h =
      (specLineSignOf η).get e₁ e₂ (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h) := rfl

/-- Canonical combinatorial total signature $\mathcal{T}_C(\Sigma)$ using `defaultOrientation σ`. -/
noncomputable def combTotalSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    G.totalGraph.EdgeLabeling ℤˣ :=
  combTotalSignOf (defaultOrientation σ)

/-- Definitional expansion of `combTotalSign`. -/
theorem combTotalSign_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    combTotalSign σ = combTotalSignOf (defaultOrientation σ) := rfl

/-- Canonical spectral total signature $\mathcal{T}_S(\Sigma)$ using `defaultOrientation σ`. -/
noncomputable def specTotalSign {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    G.totalGraph.EdgeLabeling ℤˣ :=
  specTotalSignOf (defaultOrientation σ)

/-- Definitional expansion of `specTotalSign`. -/
theorem specTotalSign_def {G : SimpleGraph V} (σ : G.EdgeLabeling ℤˣ) :
    specTotalSign σ = specTotalSignOf (defaultOrientation σ) := rfl

/-- **Block adjacency matrix of the combinatorial total signed graph**:
$$A_{\mathcal{T}_C(\Sigma_\eta)} = \begin{pmatrix} A_\Sigma & B_\eta \\ B_\eta^{\mathsf{T}} &
A_{\mathcal{L}_C(\Sigma_\eta)} \end{pmatrix}.$$ -/
theorem signedAdjMatrix_combTotalSignOf (R : Type*) [Ring R]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    signedAdjMatrix R (combTotalSignOf η) =
      Matrix.fromBlocks (signedAdjMatrix R σ) (η.incMatrix R)
        (η.incMatrix R)ᵀ (signedAdjMatrix R (combLineSignOf η)) := by
  ext (u | e₁) (v | e₂)
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₁₁]
    by_cases h : G.Adj u v
    · have ht : G.totalGraph.Adj (Sum.inl u) (Sum.inl v) :=
        SimpleGraph.totalGraph_adj_inl_inl.mpr h
      simp only [h, ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inl u) (Sum.inl v) :=
        fun h' ↦ h (SimpleGraph.totalGraph_adj_inl_inl.mp h')
      simp [h, ht]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₁₂, Orientation.incMatrix_apply]
    by_cases hv : u ∈ (e₂ : Sym2 V)
    · have ht : G.totalGraph.Adj (Sum.inl u) (Sum.inr e₂) :=
        SimpleGraph.totalGraph_adj_inl_inr.mpr hv
      simp only [ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inl u) (Sum.inr e₂) :=
        fun h' ↦ hv (SimpleGraph.totalGraph_adj_inl_inr.mp h')
      simp [ht, η.eq_zero_of_notMem u e₂ hv]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      Orientation.incMatrix_apply]
    by_cases hv : v ∈ (e₁ : Sym2 V)
    · have ht : G.totalGraph.Adj (Sum.inr e₁) (Sum.inl v) :=
        SimpleGraph.totalGraph_adj_inr_inl.mpr hv
      simp only [ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inr e₁) (Sum.inl v) :=
        fun h' ↦ hv (SimpleGraph.totalGraph_adj_inr_inl.mp h')
      simp [ht, η.eq_zero_of_notMem v e₁ hv]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₂₂]
    by_cases h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)
    · have hl : G.lineGraph.Adj e₁ e₂ := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
      simp [h, hl]
    · have hl : ¬ G.lineGraph.Adj e₁ e₂ := fun hl ↦
        h (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mpr hl)
      simp [h, hl]

/-- **Block adjacency matrix of the spectral total signed graph**:
$$A_{\mathcal{T}_S(\Sigma_\eta)} = \begin{pmatrix} A_\Sigma & B_\eta \\ B_\eta^{\mathsf{T}} &
A_{\mathcal{L}_S(\Sigma_\eta)} \end{pmatrix}.$$ -/
theorem signedAdjMatrix_specTotalSignOf (R : Type*) [Ring R]
    {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    signedAdjMatrix R (specTotalSignOf η) =
      Matrix.fromBlocks (signedAdjMatrix R σ) (η.incMatrix R)
        (η.incMatrix R)ᵀ (signedAdjMatrix R (specLineSignOf η)) := by
  ext (u | e₁) (v | e₂)
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₁₁]
    by_cases h : G.Adj u v
    · have ht : G.totalGraph.Adj (Sum.inl u) (Sum.inl v) :=
        SimpleGraph.totalGraph_adj_inl_inl.mpr h
      simp only [h, ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inl u) (Sum.inl v) :=
        fun h' ↦ h (SimpleGraph.totalGraph_adj_inl_inl.mp h')
      simp [h, ht]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₁₂, Orientation.incMatrix_apply]
    by_cases hv : u ∈ (e₂ : Sym2 V)
    · have ht : G.totalGraph.Adj (Sum.inl u) (Sum.inr e₂) :=
        SimpleGraph.totalGraph_adj_inl_inr.mpr hv
      simp only [ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inl u) (Sum.inr e₂) :=
        fun h' ↦ hv (SimpleGraph.totalGraph_adj_inl_inr.mp h')
      simp [ht, η.eq_zero_of_notMem u e₂ hv]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      Orientation.incMatrix_apply]
    by_cases hv : v ∈ (e₁ : Sym2 V)
    · have ht : G.totalGraph.Adj (Sum.inr e₁) (Sum.inl v) :=
        SimpleGraph.totalGraph_adj_inr_inl.mpr hv
      simp only [ht, ↓reduceDIte]
      rfl
    · have ht : ¬ G.totalGraph.Adj (Sum.inr e₁) (Sum.inl v) :=
        fun h' ↦ hv (SimpleGraph.totalGraph_adj_inr_inl.mp h')
      simp [ht, η.eq_zero_of_notMem v e₁ hv]
  · simp only [signedAdjMatrix_apply, Matrix.fromBlocks_apply₂₂]
    by_cases h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)
    · have hl : G.lineGraph.Adj e₁ e₂ := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
      simp [h, hl]
    · have hl : ¬ G.lineGraph.Adj e₁ e₂ := fun hl ↦
        h (SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mpr hl)
      simp [h, hl]

private lemma totalSignOf_reorient_aux {G : SimpleGraph V} [DecidableEq G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ}
    (f : Orientation σ → G.totalGraph.EdgeLabeling ℤˣ)
    (hf_inl : ∀ (η : Orientation σ) {u v : V} (h : G.Adj u v),
      (f η).get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (hf_inl_inr : ∀ (η : Orientation σ) {u : V} {e : G.edgeSet} (h : u ∈ (e : Sym2 V)),
      (f η).get (Sum.inl u) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    (hf_inr_inl : ∀ (η : Orientation σ) {e : G.edgeSet} {v : V} (h : v ∈ (e : Sym2 V)),
      (f η).get (Sum.inr e) (Sum.inl v) (SimpleGraph.totalGraph_adj_inr_inl.mpr h) = η.incUnit h)
    (hf_inr_inr : ∀ (η : Orientation σ) (F : Finset G.edgeSet) {e₁ e₂ : G.edgeSet}
      (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)),
      (f (η.reorient (F : Set G.edgeSet))).get (Sum.inr e₁) (Sum.inr e₂) h =
        if e₁ ∈ F ∧ e₂ ∉ F ∨ e₂ ∈ F ∧ e₁ ∉ F then -((f η).get (Sum.inr e₁) (Sum.inr e₂) h)
        else (f η).get (Sum.inr e₁) (Sum.inr e₂) h)
    (η : Orientation σ) (F : Finset G.edgeSet) :
    f (η.reorient (F : Set G.edgeSet)) =
      SimpleGraph.switchSet (f η) (F.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  classical
  refine EdgeLabeling.ext_get fun x y hadj ↦ ?_
  rw [SimpleGraph.switchSet_get]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have huv := SimpleGraph.totalGraph_adj_inl_inl.mp hadj
      rw [hf_inl _ huv, hf_inl _ huv]; simp [Finset.mem_map]
    | inr e =>
      have hv := SimpleGraph.totalGraph_adj_inl_inr.mp hadj
      rw [hf_inl_inr _ hv, Orientation.reorient_incUnit, hf_inl_inr _ hv]; simp [Finset.mem_map]
  | inr e₁ =>
    cases y with
    | inl v =>
      have hv := SimpleGraph.totalGraph_adj_inr_inl.mp hadj
      rw [hf_inr_inl _ hv, Orientation.reorient_incUnit, hf_inr_inl _ hv]; simp [Finset.mem_map]
    | inr e₂ =>
      rw [hf_inr_inr η F hadj]
      simp

private lemma totalSignOf_switchSet_aux {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (f : ∀ {τ : G.EdgeLabeling ℤˣ}, Orientation τ → G.totalGraph.EdgeLabeling ℤˣ)
    (hf_inl : ∀ {τ : G.EdgeLabeling ℤˣ} (η : Orientation τ) {u v : V} (h : G.Adj u v),
      (f η).get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = τ.get u v h)
    (hf_inl_inr : ∀ {τ : G.EdgeLabeling ℤˣ} (η : Orientation τ) {u : V} {e : G.edgeSet}
      (h : u ∈ (e : Sym2 V)),
      (f η).get (Sum.inl u) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    (hf_inr_inl : ∀ {τ : G.EdgeLabeling ℤˣ} (η : Orientation τ) {e : G.edgeSet} {v : V}
      (h : v ∈ (e : Sym2 V)),
      (f η).get (Sum.inr e) (Sum.inl v) (SimpleGraph.totalGraph_adj_inr_inl.mpr h) = η.incUnit h)
    (hf_inr_inr : ∀ (η : Orientation σ) (U : Finset V) {e₁ e₂ : G.edgeSet}
      (h : G.totalGraph.Adj (Sum.inr e₁) (Sum.inr e₂)),
      (f (η.switchSet U)).get (Sum.inr e₁) (Sum.inr e₂) h =
        (f η).get (Sum.inr e₁) (Sum.inr e₂) h)
    (η : Orientation σ) (U : Finset V) :
    f (η.switchSet U) =
      SimpleGraph.switchSet (f η) (U.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  classical
  refine EdgeLabeling.ext_get fun x y hadj ↦ ?_
  rw [SimpleGraph.switchSet_get]
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have huv := SimpleGraph.totalGraph_adj_inl_inl.mp hadj
      rw [hf_inl _ huv, SimpleGraph.switchSet_get, hf_inl _ huv]; simp
    | inr e =>
      have hv := SimpleGraph.totalGraph_adj_inl_inr.mp hadj
      rw [hf_inl_inr _ hv, Orientation.switchSet_incUnit, hf_inl_inr _ hv]; simp [Finset.mem_map]
  | inr e₁ =>
    cases y with
    | inl v =>
      have hv := SimpleGraph.totalGraph_adj_inr_inl.mp hadj
      rw [hf_inr_inl _ hv, Orientation.switchSet_incUnit, hf_inr_inl _ hv]; simp [Finset.mem_map]
    | inr e₂ =>
      rw [hf_inr_inr η U hadj]; simp [Finset.mem_map]

/-- Reorienting `η` on a finite edge set `F` switches `combTotalSignOf η` on `Sum.inr '' F`. -/
theorem combTotalSignOf_reorient {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) :
    combTotalSignOf (η.reorient (F : Set G.edgeSet)) =
      SimpleGraph.switchSet (combTotalSignOf η) (F.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  classical
  refine totalSignOf_reorient_aux combTotalSignOf
    (fun η _ _ h ↦ combTotalSignOf_get_inl_inl η h)
    (fun η _ _ h ↦ combTotalSignOf_get_inl_inr η h)
    (fun η _ _ h ↦ combTotalSignOf_get_inr_inl η h) ?_ η F
  intro η' F' e₁ e₂ h
  have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
  rw [combTotalSignOf_get_inr_inr, combTotalSignOf_get_inr_inr, combLineSignOf_reorient,
    SimpleGraph.switchSet_get (G := G.lineGraph) (h := hl)]

/-- Reorienting `η` on a finite edge set `F` switches `specTotalSignOf η` on `Sum.inr '' F`. -/
theorem specTotalSignOf_reorient {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (F : Finset G.edgeSet) :
    specTotalSignOf (η.reorient (F : Set G.edgeSet)) =
      SimpleGraph.switchSet (specTotalSignOf η) (F.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  classical
  refine totalSignOf_reorient_aux specTotalSignOf
    (fun η _ _ h ↦ specTotalSignOf_get_inl_inl η h)
    (fun η _ _ h ↦ specTotalSignOf_get_inl_inr η h)
    (fun η _ _ h ↦ specTotalSignOf_get_inr_inl η h) ?_ η F
  intro η' F' e₁ e₂ h
  have hl := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp h
  rw [specTotalSignOf_get_inr_inr, specTotalSignOf_get_inr_inr, specLineSignOf_reorient,
    SimpleGraph.switchSet_get (G := G.lineGraph) (h := hl)]

/-- Block switching-matrix conjugation identity for reorientation on `combTotalSignOf`:
$$A_{\mathcal{T}_C(\Sigma_{\eta'})} = \begin{pmatrix} I & 0 \\ 0 & S \end{pmatrix}
A_{\mathcal{T}_C(\Sigma_\eta)} \begin{pmatrix} I & 0 \\ 0 & S \end{pmatrix}.$$ -/
theorem signedAdjMatrix_combTotalSignOf_reorient (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableEq G.edgeSet] [Fintype G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (F : Finset G.edgeSet) :
    signedAdjMatrix R (combTotalSignOf (η.reorient (F : Set G.edgeSet))) =
      Matrix.fromBlocks (1 : Matrix V V R) 0 0 (switchingMatrix R (switchSetSign F)) *
        signedAdjMatrix R (combTotalSignOf η) *
        Matrix.fromBlocks (1 : Matrix V V R) 0 0 (switchingMatrix R (switchSetSign F)) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel G.lineGraph.Adj
  have hT : (η.incMatrix R * switchingMatrix R (switchSetSign F))ᵀ =
      switchingMatrix R (switchSetSign F) * (η.incMatrix R)ᵀ := by
    ext e v
    rw [Matrix.transpose_apply, switchingMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, mul_comm]
  rw [signedAdjMatrix_combTotalSignOf, signedAdjMatrix_combTotalSignOf,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Orientation.incMatrix_reorient,
    combLineSignOf_reorient, signedAdjMatrix_switchSet, hT]
  simp [Matrix.mul_assoc]

/-- **Reorientation Stability of the Combinatorial Total Signed Graph**: for any two orientations
`η` and `η'` of a finite signed graph `(G, σ)`, `combTotalSignOf η` and `combTotalSignOf η'` are
switching equivalent. -/
theorem isSwitchingEquiv_combTotalSignOf [Finite V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) :
    SimpleGraph.IsSwitchingEquiv (combTotalSignOf η) (combTotalSignOf η') := by
  obtain ⟨F, rfl⟩ := exists_finset_reorient_eq η η'
  rw [combTotalSignOf_reorient]
  exact SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr
    ⟨F.map ⟨Sum.inr, Sum.inr_injective⟩, rfl⟩

/-- **Reorientation Stability of the Spectral Total Signed Graph**: for any two orientations `η`
and `η'` of a finite signed graph `(G, σ)`, `specTotalSignOf η` and `specTotalSignOf η'` are
switching equivalent. -/
theorem isSwitchingEquiv_specTotalSignOf [Finite V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ : G.EdgeLabeling ℤˣ}
    (η η' : Orientation σ) :
    SimpleGraph.IsSwitchingEquiv (specTotalSignOf η) (specTotalSignOf η') := by
  obtain ⟨F, rfl⟩ := exists_finset_reorient_eq η η'
  rw [specTotalSignOf_reorient]
  exact SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr
    ⟨F.map ⟨Sum.inr, Sum.inr_injective⟩, rfl⟩

/-- Switching `η` at `U : Finset V` switches `combTotalSignOf η` on `Sum.inl '' U`. -/
theorem combTotalSignOf_switchSet {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) :
    combTotalSignOf (η.switchSet U) =
      SimpleGraph.switchSet (combTotalSignOf η) (U.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  refine totalSignOf_switchSet_aux (@combTotalSignOf V G)
    (fun η _ _ h ↦ combTotalSignOf_get_inl_inl η h)
    (fun η _ _ h ↦ combTotalSignOf_get_inl_inr η h)
    (fun η _ _ h ↦ combTotalSignOf_get_inr_inl η h) ?_ η U
  intro η' U' e₁ e₂ h
  simp [combLineSignOf_switchSet]

/-- Switching `η` at `U : Finset V` switches `specTotalSignOf η` on `Sum.inl '' U`. -/
theorem specTotalSignOf_switchSet {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (U : Finset V) :
    specTotalSignOf (η.switchSet U) =
      SimpleGraph.switchSet (specTotalSignOf η) (U.map ⟨Sum.inl, Sum.inl_injective⟩) := by
  refine totalSignOf_switchSet_aux (@specTotalSignOf V G)
    (fun η _ _ h ↦ specTotalSignOf_get_inl_inl η h)
    (fun η _ _ h ↦ specTotalSignOf_get_inl_inr η h)
    (fun η _ _ h ↦ specTotalSignOf_get_inr_inl η h) ?_ η U
  intro η' U' e₁ e₂ h
  simp [specLineSignOf_switchSet]

/-- Block switching-matrix conjugation identity for root switching on `combTotalSignOf`:
$$A_{\mathcal{T}_C(\Sigma_{\eta^U})} = \begin{pmatrix} S & 0 \\ 0 & I \end{pmatrix}
A_{\mathcal{T}_C(\Sigma_\eta)} \begin{pmatrix} S & 0 \\ 0 & I \end{pmatrix}.$$ -/
theorem signedAdjMatrix_combTotalSignOf_switchSet (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableEq G.edgeSet] [Fintype G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (U : Finset V) :
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    let _ : DecidableRel G.lineGraph.Adj := Classical.decRel G.lineGraph.Adj
    signedAdjMatrix R (combTotalSignOf (η.switchSet U)) =
      Matrix.fromBlocks (switchingMatrix R (switchSetSign U)) 0 0
          (1 : Matrix G.edgeSet G.edgeSet R) *
        signedAdjMatrix R (combTotalSignOf η) *
        Matrix.fromBlocks (switchingMatrix R (switchSetSign U)) 0 0
          (1 : Matrix G.edgeSet G.edgeSet R) := by
  classical
  have hT : (switchingMatrix R (switchSetSign U) * η.incMatrix R)ᵀ =
      (η.incMatrix R)ᵀ * switchingMatrix R (switchSetSign U) := by
    ext e v
    rw [Matrix.transpose_apply, switchingMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply, mul_comm]
  rw [signedAdjMatrix_combTotalSignOf, signedAdjMatrix_combTotalSignOf,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Orientation.incMatrix_switchSet,
    combLineSignOf_switchSet, signedAdjMatrix_switchSet, hT]
  simp [Matrix.mul_assoc]

/-- **Switching Stability of the Combinatorial Total Signed Graph**: if `σ` and `σ'` are switching
equivalent on a finite graph `G`, then `combTotalSignOf η` and `combTotalSignOf η'` are switching
equivalent for any orientations `η` of `σ` and `η'` of `σ'`. -/
theorem IsSwitchingEquiv.combTotalSignOf [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') (η : Orientation σ) (η' : Orientation σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.combTotalSignOf η)
      (Papers.arxiv_1908_02001.combTotalSignOf η') := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
  have h1 : SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.combTotalSignOf η)
      (Papers.arxiv_1908_02001.combTotalSignOf (η.switchSet U)) := by
    rw [combTotalSignOf_switchSet]
    exact SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr
      ⟨U.map ⟨Sum.inl, Sum.inl_injective⟩, rfl⟩
  exact h1.trans (isSwitchingEquiv_combTotalSignOf (η.switchSet U) η')

/-- **Switching Stability of the Spectral Total Signed Graph**: if `σ` and `σ'` are switching
equivalent on a finite graph `G`, then `specTotalSignOf η` and `specTotalSignOf η'` are switching
equivalent for any orientations `η` of `σ` and `η'` of `σ'`. -/
theorem IsSwitchingEquiv.specTotalSignOf [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') (η : Orientation σ) (η' : Orientation σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.specTotalSignOf η)
      (Papers.arxiv_1908_02001.specTotalSignOf η') := by
  obtain ⟨U, rfl⟩ := SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mp hsw
  have h1 : SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.specTotalSignOf η)
      (Papers.arxiv_1908_02001.specTotalSignOf (η.switchSet U)) := by
    rw [specTotalSignOf_switchSet]
    exact SimpleGraph.isSwitchingEquiv_iff_exists_switchSet.mpr
      ⟨U.map ⟨Sum.inl, Sum.inl_injective⟩, rfl⟩
  exact h1.trans (isSwitchingEquiv_specTotalSignOf (η.switchSet U) η')

/-- Switching-equivalent root signed graphs have switching-equivalent canonical combinatorial total
graphs. -/
theorem IsSwitchingEquiv.combTotalSign [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.combTotalSign σ)
      (Papers.arxiv_1908_02001.combTotalSign σ') :=
  IsSwitchingEquiv.combTotalSignOf hsw (defaultOrientation σ) (defaultOrientation σ')

/-- Switching-equivalent root signed graphs have switching-equivalent canonical spectral total
graphs. -/
theorem IsSwitchingEquiv.specTotalSign [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableEq (V ⊕ G.edgeSet)] {σ σ' : G.EdgeLabeling ℤˣ}
    (hsw : SimpleGraph.IsSwitchingEquiv σ σ') :
    SimpleGraph.IsSwitchingEquiv (Papers.arxiv_1908_02001.specTotalSign σ)
      (Papers.arxiv_1908_02001.specTotalSign σ') :=
  IsSwitchingEquiv.specTotalSignOf hsw (defaultOrientation σ) (defaultOrientation σ')

/-- **All-Negative Preservation of the Combinatorial Total Graph**: under the all-`-1` orientation
of `-G`, $\mathcal{T}_C(-G) = -\mathcal{T}(G)$ holds identically. -/
theorem combTotalSignOf_allNegOrientationOfNeg (G : SimpleGraph V) :
    combTotalSignOf (allNegOrientationOfNeg G) = allNegativeSignature G.totalGraph := by
  refine EdgeLabeling.ext_get fun x y hadj ↦ ?_
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have huv : G.Adj u v := SimpleGraph.totalGraph_adj_inl_inl.mp hadj
      change (combTotalSignOf (allNegOrientationOfNeg G)).get (Sum.inl u) (Sum.inl v) huv =
        (allNegativeSignature G.totalGraph).get (Sum.inl u) (Sum.inl v) hadj
      rw [combTotalSignOf_get_inl_inl, allNegativeSignature_get, allNegativeSignature_get]
    | inr e =>
      have hv : u ∈ (e : Sym2 V) := SimpleGraph.totalGraph_adj_inl_inr.mp hadj
      change (combTotalSignOf (allNegOrientationOfNeg G)).get (Sum.inl u) (Sum.inr e) hv =
        (allNegativeSignature G.totalGraph).get (Sum.inl u) (Sum.inr e) hadj
      simp
  | inr e₁ =>
    cases y with
    | inl v =>
      have hv : v ∈ (e₁ : Sym2 V) := SimpleGraph.totalGraph_adj_inr_inl.mp hadj
      change (combTotalSignOf (allNegOrientationOfNeg G)).get (Sum.inr e₁) (Sum.inl v) hv =
        (allNegativeSignature G.totalGraph).get (Sum.inr e₁) (Sum.inl v) hadj
      simp
    | inr e₂ =>
      have hl : G.lineGraph.Adj e₁ e₂ := SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.mp hadj
      rw [combTotalSignOf_get_inr_inr, allNegativeSignature_get,
        combLineSignOf_get_of_mem (allNegOrientationOfNeg G) hl
          (lineGraphCommonVert_mem_left hl) (lineGraphCommonVert_mem_right hl)]
      simp

/-- The canonical combinatorial total graph of `-G` is switching equivalent to $-\mathcal{T}(G)$. -/
theorem isSwitchingEquiv_combTotalSign_allNegative [Finite V]
    (G : SimpleGraph V) [DecidableEq (V ⊕ G.edgeSet)] :
    SimpleGraph.IsSwitchingEquiv (combTotalSign (allNegativeSignature G))
      (allNegativeSignature G.totalGraph) := by
  rw [← combTotalSignOf_allNegOrientationOfNeg G]
  exact isSwitchingEquiv_combTotalSignOf (defaultOrientation (allNegativeSignature G))
    (allNegOrientationOfNeg G)

end TotalSignedGraphs

end Papers.arxiv_1908_02001

