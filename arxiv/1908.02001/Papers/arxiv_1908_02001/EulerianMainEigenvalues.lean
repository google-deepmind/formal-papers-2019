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

public import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_1908_02001.SignedLineTotal

/-!
# Main Eigenvalues of Spectral Total Graphs of Eulerian Regular Digraphs

This module formalizes Section 4.3 of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Signed main eigenvalues**:
   - `IsSignedMainEigenvalue` and `signedMainEigenvalues`, extending `SimpleGraph.IsMainEigenvalue`
     and `SimpleGraph.mainEigenvalues` to arbitrary signed graphs `(H, τ)`.
   - Identification `isSignedMainEigenvalue_allPositive_iff` and
     `signedMainEigenvalues_allPositive` on all-positive signed graphs.
2. **Eulerian orientations of signed graphs**:
   - `Orientation.IsEulerian` requiring zero net incidence at every vertex, characterized via
     matrix-vector product `isEulerian_iff_incMatrix_mulVec_one` ($B_\eta \mathbf{j} = 0$) and
     balanced in- and out-degrees `isEulerian_iff_inDeg_eq_outDeg`.
   - For all-positive signatures (directed graphs), `incMatrix_transpose_mulVec_one_of_allPositive`
     shows $B_\eta^{\mathsf{T}} \mathbf{j} = 0$, and `Orientation.even_degree_of_isEulerian` shows
     every vertex degree is even.
3. **Equitable partition of $\mathcal{T}_S(\Sigma_\eta)$**:
   - 2-cell quotient matrix `eulerianTotalQuotient` ($\mathrm{diag}(r, -2)$) and cell projection
     `totalGraphCell`.
   - `isEquitablePartition_specTotalSignOf_eulerian` proving that vertex/edge bipartition is
     equitable for $A_{\mathcal{T}_S(\Sigma_\eta)}$, together with `eulerianTotalQuotient_charpoly`.
4. **Theorem 4.4**:
   - `isSignedMainEigenvalue_r`, `isSignedMainEigenvalue_neg_two`,
     `signedMainEigenvalues_specTotalSignOf_eulerian`, and
     `ncard_signedMainEigenvalues_specTotalSignOf_eulerian`: for a nonempty $r$-regular graph
     ($r \ge 1$) with all-positive signature and Eulerian orientation `η`,
     $\mathcal{T}_S(\Sigma_\eta)$ has exactly two main eigenvalues, `r` and `-2`.
5. **Non-vacuity witness**:
   - Explicit cyclic orientation `cycleThreeEulerianOrientation` on `SimpleGraph.cycleGraph 3`,
     proving `IsRegularOfDegree 2`, `IsEulerian`, and `signedMainEigenvalues = {2, -2}`.

## Main declarations

* `IsSignedMainEigenvalue`, `signedMainEigenvalues`, `isSignedMainEigenvalue_allPositive_iff`,
  `signedMainEigenvalues_allPositive`.
* `Orientation.IsEulerian`, `Orientation.isEulerian_iff_incMatrix_mulVec_one`,
  `Orientation.isEulerian_iff_inDeg_eq_outDeg`,
  `Orientation.incMatrix_transpose_mulVec_one_of_allPositive`,
  `Orientation.even_degree_of_isEulerian`.
* `eulerianTotalQuotient`, `totalGraphCell`, `eulerianTotalQuotient_charpoly`,
  `isEquitablePartition_specTotalSignOf_eulerian`.
* `isSignedMainEigenvalue_r`, `isSignedMainEigenvalue_neg_two`,
  `signedMainEigenvalues_specTotalSignOf_eulerian`,
  `ncard_signedMainEigenvalues_specTotalSignOf_eulerian`.
* `cycleThreeEulerianOrientation`, `exists_eulerian_cycleThree_witness`.

## Source correspondence

* **Section 4.3 (`main.tex` lines 714–730, )**: all declarations in this
  module formalize Section 4.3, with `[Nonempty V]` and `1 ≤ r` made explicit so both vertex and
  edge blocks are nonempty (when `V` is empty there are no main eigenvalues, and when `r = 0`
  there are no edges so `-2` is not an eigenvalue).

## Formalization Notes

None in Section 4.3.
-/

public section

open Finset Function Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Signed Main Eigenvalues -/

section SignedMainEigenvalues

variable {W : Type*} [Fintype W]

/-- A real number `μ` is a *main eigenvalue* of a finite signed graph `(H, τ)` if
`signedAdjMatrix ℝ τ` admits a nonzero real eigenvector `x` with eigenvalue `μ` whose coordinate
sum `∑ w, x w` is nonzero (i.e., `x` is not orthogonal to the all-ones vector). -/
def IsSignedMainEigenvalue {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) (μ : ℝ) : Prop :=
  ∃ x : W → ℝ, x ≠ 0 ∧ signedAdjMatrix ℝ τ *ᵥ x = μ • x ∧ ∑ w : W, x w ≠ 0

/-- Definitional expansion of `IsSignedMainEigenvalue`. -/
theorem isSignedMainEigenvalue_def {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) (μ : ℝ) :
    IsSignedMainEigenvalue τ μ ↔
      ∃ x : W → ℝ, x ≠ 0 ∧ signedAdjMatrix ℝ τ *ᵥ x = μ • x ∧ ∑ w : W, x w ≠ 0 := by rfl

/-- Simplified characterization of `IsSignedMainEigenvalue`, omitting `x ≠ 0` since it follows from
`∑ w, x w ≠ 0`. -/
@[simp, grind =]
theorem isSignedMainEigenvalue_iff {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) (μ : ℝ) :
    IsSignedMainEigenvalue τ μ ↔
      ∃ x : W → ℝ, signedAdjMatrix ℝ τ *ᵥ x = μ • x ∧ ∑ w : W, x w ≠ 0 :=
  ⟨fun ⟨x, _, hm, hs⟩ ↦ ⟨x, hm, hs⟩,
   fun ⟨x, hm, hs⟩ ↦ ⟨x, fun hx0 ↦ hs (by simp [hx0]), hm, hs⟩⟩

/-- The set of real main eigenvalues of a finite signed graph `(H, τ)`. -/
def signedMainEigenvalues {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) : Set ℝ :=
  {μ | IsSignedMainEigenvalue τ μ}

/-- Definitional expansion of `signedMainEigenvalues`. -/
theorem signedMainEigenvalues_def {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) :
    signedMainEigenvalues τ = {μ | IsSignedMainEigenvalue τ μ} := by rfl

/-- Membership characterization for `signedMainEigenvalues`. -/
@[simp, grind =]
theorem mem_signedMainEigenvalues_iff {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) (μ : ℝ) :
    μ ∈ signedMainEigenvalues τ ↔ IsSignedMainEigenvalue τ μ := by rfl

/-- On an all-positive signed graph, signed main eigenvalues coincide with `SimpleGraph` main
eigenvalues. -/
@[grind =]
theorem isSignedMainEigenvalue_allPositive_iff (H : SimpleGraph W) [DecidableRel H.Adj] (μ : ℝ) :
    IsSignedMainEigenvalue (SimpleGraph.allPositiveSignature H) μ ↔ H.IsMainEigenvalue μ := by
  simp only [isSignedMainEigenvalue_iff, SimpleGraph.isMainEigenvalue_iff,
    signedAdjMatrix_allPositive]

/-- The set of signed main eigenvalues of `(H, +)` equals `H.mainEigenvalues`. -/
@[simp, grind =]
theorem signedMainEigenvalues_allPositive (H : SimpleGraph W) [DecidableRel H.Adj] :
    signedMainEigenvalues (SimpleGraph.allPositiveSignature H) = H.mainEigenvalues := by
  ext μ
  rw [mem_signedMainEigenvalues_iff, SimpleGraph.mem_mainEigenvalues_iff]
  exact isSignedMainEigenvalue_allPositive_iff H μ

end SignedMainEigenvalues

/-! ### 2. Eulerian Orientations of Signed Graphs -/

section EulerianOrientation

variable {V : Type*} [Fintype V]

/-- An orientation `η` of a finite signed graph `(G, σ)` is *Eulerian* if at every vertex `v`,
the row sum of incidence entries `∑ e : G.edgeSet, η.val v e` equals `0` (equivalently, the
number of `+1` incidences equals the number of `-1` incidences at every vertex). -/
def Orientation.IsEulerian {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) : Prop :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  ∀ v : V, ∑ e : G.edgeSet, (η.val v e : ℤ) = 0

/-- Definitional expansion of `Orientation.IsEulerian`. -/
theorem Orientation.isEulerian_def {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) :
    η.IsEulerian ↔
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      ∀ v : V, ∑ e : G.edgeSet, (η.val v e : ℤ) = 0 := by rfl

/-- Characterization of `Orientation.IsEulerian` with an explicit `Fintype G.edgeSet` instance. -/
theorem Orientation.isEulerian_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    η.IsEulerian ↔ ∀ v : V, ∑ e : G.edgeSet, (η.val v e : ℤ) = 0 := by
  rw [Orientation.isEulerian_def]
  exact forall_congr' fun v ↦ by convert Iff.rfl

/-- An orientation `η` is Eulerian if and only if the all-ones vector lies in the kernel of its
real incidence matrix: `η.incMatrix ℝ *ᵥ (fun _ ↦ 1) = 0`. -/
theorem Orientation.isEulerian_iff_incMatrix_mulVec_one {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    η.IsEulerian ↔ η.incMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [η.isEulerian_iff, funext_iff]
  refine forall_congr' fun v ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Orientation.incMatrix_apply, mul_one, Pi.zero_apply]
  rw [← Int.cast_sum, Int.cast_eq_zero]

omit [Fintype V] in
private lemma orientation_val_eq_ite_sub {G : SimpleGraph V} {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (v : V) (e : G.edgeSet) :
    η.val v e = (if η.val v e = 1 then (1 : ℤ) else 0) -
      (if η.val v e = -1 then (1 : ℤ) else 0) := by
  by_cases hv : v ∈ (e : Sym2 V)
  · rcases η.eq_one_or_neg_one_of_mem v e hv with h | h <;> simp [h]
  · simp [η.eq_zero_of_notMem v e hv]

/-- An orientation `η` is Eulerian if and only if at every vertex `v`, the number of edges with
`η(v, e) = 1` equals the number of edges with `η(v, e) = -1`. -/
theorem Orientation.isEulerian_iff_inDeg_eq_outDeg {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    η.IsEulerian ↔
      ∀ v : V, (Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = 1).card =
        (Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = -1).card := by
  rw [η.isEulerian_iff]
  refine forall_congr' fun v ↦ ?_
  have hsum : ∑ e : G.edgeSet, η.val v e =
      ((Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = 1).card : ℤ) -
        ((Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = -1).card : ℤ) := by
    calc
      ∑ e : G.edgeSet, η.val v e
        = ∑ e : G.edgeSet, ((if η.val v e = 1 then (1 : ℤ) else 0) -
            (if η.val v e = -1 then (1 : ℤ) else 0)) :=
          Finset.sum_congr rfl fun e _ ↦ orientation_val_eq_ite_sub η v e
      _ = (∑ e : G.edgeSet, if η.val v e = 1 then (1 : ℤ) else 0) -
            (∑ e : G.edgeSet, if η.val v e = -1 then (1 : ℤ) else 0) := by
          rw [Finset.sum_sub_distrib]
      _ = ((Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = 1).card : ℤ) -
            ((Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = -1).card : ℤ) := by
          simp [Finset.sum_boole]
  rw [hsum, sub_eq_zero, Int.ofNat_inj]

/-- For an all-positive signed graph (a directed graph), every column of the incidence matrix sums
to zero: `(η.incMatrix ℝ)ᵀ *ᵥ (fun _ ↦ 1) = 0`. -/
theorem Orientation.incMatrix_transpose_mulVec_one_of_allPositive {G : SimpleGraph V}
    {σ : G.EdgeLabeling ℤˣ} (hσ : σ = SimpleGraph.allPositiveSignature G) (η : Orientation σ) :
    (η.incMatrix ℝ)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  classical
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Orientation.incMatrix_apply,
    mul_one, Pi.zero_apply]
  rw [← Int.cast_sum, Int.cast_eq_zero]
  rcases e with ⟨e₀, he₀⟩
  induction e₀ using Sym2.ind with | _ a b =>
  have hadj : G.Adj a b := he₀
  have hne : a ≠ b := G.ne_of_adj hadj
  have hsum_pair : ∑ v : V, η.val v ⟨s(a, b), he₀⟩ =
      η.val a ⟨s(a, b), he₀⟩ + η.val b ⟨s(a, b), he₀⟩ := by
    rw [← Finset.sum_subset (Finset.subset_univ {a, b})]
    · exact Finset.sum_pair hne
    · intro v _ hv
      have hv_not : v ∉ (s(a, b) : Sym2 V) := by simpa [Sym2.mem_iff] using hv
      exact η.eq_zero_of_notMem v ⟨s(a, b), he₀⟩ hv_not
  have ha := η.eq_one_or_neg_one_of_mem a ⟨s(a, b), he₀⟩ (Sym2.mem_mk_left a b)
  have hb := η.eq_one_or_neg_one_of_mem b ⟨s(a, b), he₀⟩ (Sym2.mem_mk_right a b)
  have hmul := η.mul_eq_neg_sign hadj
  have hget : σ.get a b hadj = 1 := by rw [hσ, SimpleGraph.allPositiveSignature_get]
  rw [hget, Units.val_one] at hmul
  rw [hsum_pair]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hmul ⊢

/-- Every vertex in a finite signed graph admitting an Eulerian orientation has even degree. -/
theorem Orientation.even_degree_of_isEulerian {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {η : Orientation σ} (hη : η.IsEulerian)
    (v : V) : Even (G.degree v) := by
  classical
  have hdeg_card : (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).card =
      G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, he⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ by
        obtain ⟨heG, hv_mem⟩ := SimpleGraph.mem_incidenceFinset.mp he
        exact ⟨⟨e, heG⟩, by simp [hv_mem], rfl⟩)
  let p1 := Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = 1
  let pm1 := Finset.univ.filter fun e : G.edgeSet ↦ η.val v e = -1
  have hdisj : Disjoint p1 pm1 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : p1 ∪ pm1 = Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, p1, pm1]
    constructor
    · rintro (h | h) <;> by_contra hv <;> have hz := η.eq_zero_of_notMem v e hv <;> omega
    · exact fun hv ↦ η.eq_one_or_neg_one_of_mem v e hv
  have hcard_eq : p1.card = pm1.card := (η.isEulerian_iff_inDeg_eq_outDeg.mp hη) v
  have htot : G.degree v = p1.card + p1.card := by
    rw [← hdeg_card, ← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨p1.card, htot⟩

/-- A nonempty `r`-regular graph with `1 ≤ r` admitting an Eulerian orientation satisfies
`2 ≤ r`. -/
theorem two_le_of_isRegularOfDegree_of_isEulerian [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} {η : Orientation σ} (hη : η.IsEulerian) : 2 ≤ r := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨k, hk⟩ := η.even_degree_of_isEulerian hη v₀
  rw [hreg v₀] at hk
  omega

end EulerianOrientation

/-! ### 3. Equitable Partition of the Spectral Total Signed Graph -/

section EquitablePartition

/-- The `2 × 2` equitable quotient matrix `diag(r, -2)` of `A_{𝒯_S(Σ_η)}` with respect to the
vertex/edge bipartition of an `r`-regular Eulerian directed graph. -/
def eulerianTotalQuotient (r : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(r : ℝ), 0; 0, -2]

/-- Definitional expansion of `eulerianTotalQuotient`. -/
theorem eulerianTotalQuotient_def (r : ℕ) :
    eulerianTotalQuotient r = !![(r : ℝ), 0; 0, -2] := by rfl

/-- Diagonal matrix representation of `eulerianTotalQuotient`. -/
theorem eulerianTotalQuotient_eq_diagonal (r : ℕ) :
    eulerianTotalQuotient r = Matrix.diagonal ![(r : ℝ), (-2 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eulerianTotalQuotient_def]

@[simp, grind =]
theorem eulerianTotalQuotient_apply_zero_zero (r : ℕ) :
    eulerianTotalQuotient r 0 0 = (r : ℝ) := by rfl

@[simp, grind =]
theorem eulerianTotalQuotient_apply_zero_one (r : ℕ) :
    eulerianTotalQuotient r 0 1 = 0 := by rfl

@[simp, grind =]
theorem eulerianTotalQuotient_apply_one_zero (r : ℕ) :
    eulerianTotalQuotient r 1 0 = 0 := by rfl

@[simp, grind =]
theorem eulerianTotalQuotient_apply_one_one (r : ℕ) :
    eulerianTotalQuotient r 1 1 = -2 := by rfl

/-- Characteristic polynomial of `eulerianTotalQuotient r`: `(X - r)(X + 2)`. -/
theorem eulerianTotalQuotient_charpoly (r : ℕ) :
    (eulerianTotalQuotient r).charpoly =
      (Polynomial.X - Polynomial.C (r : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) := by
  rw [eulerianTotalQuotient_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  simp

/-- The vertex/edge bipartition projection `V ⊕ G.edgeSet → Fin 2` mapping root vertices to `0`
and edge-vertices to `1`. -/
def totalGraphCell {V : Type*} {G : SimpleGraph V} : V ⊕ G.edgeSet → Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- Definitional expansion of `totalGraphCell`. -/
theorem totalGraphCell_def {V : Type*} {G : SimpleGraph V} :
    (totalGraphCell (G := G)) = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem totalGraphCell_inl {V : Type*} {G : SimpleGraph V} (v : V) :
    totalGraphCell (G := G) (Sum.inl v) = 0 := by rfl

@[simp, grind =]
theorem totalGraphCell_inr {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    totalGraphCell (G := G) (Sum.inr e) = 1 := by rfl

/-- When both `V` and `G.edgeSet` are nonempty, `totalGraphCell` is surjective onto `Fin 2`. -/
theorem totalGraphCell_surjective {V : Type*} [Nonempty V] {G : SimpleGraph V}
    [Nonempty G.edgeSet] : Function.Surjective (totalGraphCell (G := G)) := by
  intro b
  fin_cases b
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨Sum.inl v, rfl⟩
  · obtain ⟨e⟩ := ‹Nonempty G.edgeSet›
    exact ⟨Sum.inr e, rfl⟩

/-- **Equitable Partition of $\mathcal{T}_S(\Sigma_\eta)$**: for an `r`-regular simple graph `G`
with the all-positive signature and an Eulerian orientation `η`, the vertex/edge bipartition
`totalGraphCell` is an equitable partition of `signedAdjMatrix ℝ (specTotalSignOf η)` with
quotient matrix `eulerianTotalQuotient r`. -/
theorem isEquitablePartition_specTotalSignOf_eulerian {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian) :
    Matrix.IsEquitablePartition (totalGraphCell (G := G)) (eulerianTotalQuotient r)
      (signedAdjMatrix ℝ (specTotalSignOf η)) := by
  classical
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel G.lineGraph.Adj
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have hB : η.incMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    η.isEulerian_iff_incMatrix_mulVec_one.mp hη
  have hBT : (η.incMatrix ℝ)ᵀ *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    Orientation.incMatrix_transpose_mulVec_one_of_allPositive hσ η
  have hL : signedAdjMatrix ℝ (specLineSignOf η) *ᵥ (fun _ ↦ (1 : ℝ)) =
      (-2 : ℝ) • (fun _ ↦ (1 : ℝ)) := by
    rw [signedAdjMatrix_specLineSignOf, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hB,
      Matrix.mulVec_zero, zero_sub, Matrix.smul_mulVec, Matrix.one_mulVec, neg_smul]
  have hsig : signedAdjMatrix ℝ σ = G.adjMatrix ℝ := by
    rw [hσ, signedAdjMatrix_allPositive]
  have hmat := signedAdjMatrix_specTotalSignOf ℝ η
  rw [hsig] at hmat
  intro x b
  rw [hmat, Finset.sum_filter, Fintype.sum_sum_type]
  rcases x with u | e <;> rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [totalGraphCell_inl, totalGraphCell_inr, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, Finset.sum_const_zero, add_zero,
      Matrix.fromBlocks_apply₁₁, eulerianTotalQuotient_apply_zero_zero,
      SimpleGraph.adjMatrix_apply]
    have hdeg : (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
      rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      exact congrArg Finset.card (Finset.ext fun v ↦ by simp [SimpleGraph.mem_neighborFinset])
    rw [hdeg, hreg u]
  · simp only [totalGraphCell_inl, totalGraphCell_inr, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, Finset.sum_const_zero, zero_add,
      Matrix.fromBlocks_apply₁₂, eulerianTotalQuotient_apply_zero_one]
    simpa [Matrix.mulVec, dotProduct] using congrFun hB u
  · simp only [totalGraphCell_inl, totalGraphCell_inr, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, Finset.sum_const_zero, add_zero,
      Matrix.fromBlocks_apply₂₁, eulerianTotalQuotient_apply_one_zero]
    simpa [Matrix.mulVec, dotProduct] using congrFun hBT e
  · simp only [totalGraphCell_inl, totalGraphCell_inr, ↓reduceIte,
      show (0 : Fin 2) ≠ 1 by decide, Finset.sum_const_zero, zero_add,
      Matrix.fromBlocks_apply₂₂, eulerianTotalQuotient_apply_one_one]
    simpa [Matrix.mulVec, dotProduct] using congrFun hL e

end EquitablePartition

/-! ### 4. Theorem 4.4: Main Eigenvalues of $\mathcal{T}_S(\Sigma_\eta)$ -/

section Theorem44

private lemma nonempty_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 1 ≤ r) : Nonempty G.edgeSet := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 0 < (G.neighborFinset v₀).card := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]
    exact hr
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨s(v₀, w), (G.mem_neighborFinset v₀ w).mp hw⟩⟩

private lemma mulVec_dotProduct_eq_of_isSymm {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : A.IsSymm) (z x : α → ℝ) : (A *ᵥ z) ⬝ᵥ x = z ⬝ᵥ (A *ᵥ x) := by
  calc
    (A *ᵥ z) ⬝ᵥ x = (z ᵥ* Aᵀ) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
    _ = z ⬝ᵥ (Aᵀ *ᵥ x) := (Matrix.dotProduct_mulVec z Aᵀ x).symm
    _ = z ⬝ᵥ (A *ᵥ x) := by rw [hA.eq]

/-- Under the hypotheses of Theorem 4.4, `r` is a signed main eigenvalue of
`specTotalSignOf η`. -/
theorem isSignedMainEigenvalue_r {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian) :
    IsSignedMainEigenvalue (specTotalSignOf η) (r : ℝ) := by
  rw [isSignedMainEigenvalue_iff]
  let π := totalGraphCell (G := G)
  let v₀ : Fin 2 → ℝ := ![1, 0]
  refine ⟨v₀ ∘ π, ?_, ?_⟩
  · rw [(isEquitablePartition_specTotalSignOf_eulerian hreg hσ hη).mulVec_comp v₀]
    have hQv : eulerianTotalQuotient r *ᵥ v₀ = (r : ℝ) • v₀ := by
      ext i
      fin_cases i <;> simp [eulerianTotalQuotient_def, v₀, Matrix.mulVec, dotProduct]
    rw [hQv]
    rfl
  · rw [Fintype.sum_sum_type]
    have hsum : (∑ u : V, (v₀ ∘ π) (Sum.inl u)) + (∑ e : G.edgeSet, (v₀ ∘ π) (Sum.inr e)) =
        (Fintype.card V : ℝ) := by
      simp [v₀, π]
    rw [hsum]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Under the hypotheses of Theorem 4.4 (including `1 ≤ r` so `G.edgeSet` is nonempty), `-2` is a
signed main eigenvalue of `specTotalSignOf η`. -/
theorem isSignedMainEigenvalue_neg_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian) :
    IsSignedMainEigenvalue (specTotalSignOf η) (-2) := by
  have hne : Nonempty G.edgeSet := nonempty_edgeSet_of_isRegularOfDegree hreg hr
  rw [isSignedMainEigenvalue_iff]
  let π := totalGraphCell (G := G)
  let v₁ : Fin 2 → ℝ := ![0, 1]
  refine ⟨v₁ ∘ π, ?_, ?_⟩
  · rw [(isEquitablePartition_specTotalSignOf_eulerian hreg hσ hη).mulVec_comp v₁]
    have hQv : eulerianTotalQuotient r *ᵥ v₁ = (-2 : ℝ) • v₁ := by
      ext i
      fin_cases i <;> simp [eulerianTotalQuotient_def, v₁, Matrix.mulVec, dotProduct]
    rw [hQv]
    rfl
  · rw [Fintype.sum_sum_type]
    have hsum : (∑ u : V, (v₁ ∘ π) (Sum.inl u)) + (∑ e : G.edgeSet, (v₁ ∘ π) (Sum.inr e)) =
        (Fintype.card G.edgeSet : ℝ) := by
      simp [v₁, π]
    rw [hsum]
    exact Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ hne)

private lemma mem_pair_of_isSignedMainEigenvalue_specTotalSignOf_eulerian {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian)
    {μ : ℝ} (hμ : IsSignedMainEigenvalue (specTotalSignOf η) μ) :
    μ = (r : ℝ) ∨ μ = -2 := by
  rw [isSignedMainEigenvalue_iff] at hμ
  rcases hμ with ⟨x, hmul, hsum⟩
  let A := signedAdjMatrix ℝ (specTotalSignOf η)
  let π := totalGraphCell (G := G)
  let x₀ : V ⊕ G.edgeSet → ℝ := ![1, 0] ∘ π
  let x₁ : V ⊕ G.edgeSet → ℝ := ![0, 1] ∘ π
  have heq := isEquitablePartition_specTotalSignOf_eulerian hreg hσ hη
  have hx₀ : A *ᵥ x₀ = (r : ℝ) • x₀ := by
    rw [show A *ᵥ x₀ = (eulerianTotalQuotient r *ᵥ ![1, 0]) ∘ π from heq.mulVec_comp ![1, 0]]
    have hQv : eulerianTotalQuotient r *ᵥ ![1, 0] = (r : ℝ) • ![1, 0] := by
      ext i; fin_cases i <;> simp [eulerianTotalQuotient_def, Matrix.mulVec, dotProduct]
    rw [hQv]
    rfl
  have hx₁ : A *ᵥ x₁ = (-2 : ℝ) • x₁ := by
    rw [show A *ᵥ x₁ = (eulerianTotalQuotient r *ᵥ ![0, 1]) ∘ π from heq.mulVec_comp ![0, 1]]
    have hQv : eulerianTotalQuotient r *ᵥ ![0, 1] = (-2 : ℝ) • ![0, 1] := by
      ext i; fin_cases i <;> simp [eulerianTotalQuotient_def, Matrix.mulVec, dotProduct]
    rw [hQv]
    rfl
  have hsum_split : x₀ ⬝ᵥ x + x₁ ⬝ᵥ x = ∑ y : V ⊕ G.edgeSet, x y := by
    simp only [dotProduct, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases y with u | e <;> simp [x₀, x₁, π]
  have hAsymm : A.IsSymm := isSymm_signedAdjMatrix ℝ (specTotalSignOf η)
  have horth : ∀ {z : V ⊕ G.edgeSet → ℝ} {c : ℝ},
      A *ᵥ z = c • z → z ⬝ᵥ x ≠ 0 → μ = c := fun {z c} hz hzx ↦ by
    have h1 : c * (z ⬝ᵥ x) = (A *ᵥ z) ⬝ᵥ x := by rw [hz, smul_dotProduct, smul_eq_mul]
    have h2 : z ⬝ᵥ (A *ᵥ x) = μ * (z ⬝ᵥ x) := by rw [hmul, dotProduct_smul, smul_eq_mul]
    have heq_mul : c * (z ⬝ᵥ x) = μ * (z ⬝ᵥ x) := by
      rw [h1, mulVec_dotProduct_eq_of_isSymm hAsymm z x, h2]
    exact (mul_right_cancel₀ hzx heq_mul).symm
  by_cases h0 : x₀ ⬝ᵥ x = 0
  · have h1 : x₁ ⬝ᵥ x ≠ 0 := fun h1 ↦ hsum (by rw [← hsum_split, h0, h1, add_zero])
    exact Or.inr (horth hx₁ h1)
  · exact Or.inl (horth hx₀ h0)

/-- **Theorem 4.4**: if `(G, +)` is a nonempty `r`-regular directed graph with
`1 ≤ r` and an Eulerian orientation `η`, then the set of main eigenvalues of
`specTotalSignOf η` is `{(r : ℝ), -2}`. -/
theorem signedMainEigenvalues_specTotalSignOf_eulerian {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian) :
    signedMainEigenvalues (specTotalSignOf η) = {(r : ℝ), -2} := by
  ext μ
  rw [mem_signedMainEigenvalues_iff]
  refine ⟨mem_pair_of_isSignedMainEigenvalue_specTotalSignOf_eulerian hreg hσ hη, ?_⟩
  rintro (rfl | rfl)
  · exact isSignedMainEigenvalue_r hreg hσ hη
  · exact isSignedMainEigenvalue_neg_two hreg hr hσ hη

/-- Equivalence form of Theorem 4.4: `μ` is a signed main eigenvalue of `specTotalSignOf η` if and
only if `μ = r` or `μ = -2`. -/
theorem isSignedMainEigenvalue_specTotalSignOf_eulerian_iff {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian)
    (μ : ℝ) :
    IsSignedMainEigenvalue (specTotalSignOf η) μ ↔ μ = (r : ℝ) ∨ μ = -2 := by
  rw [← mem_signedMainEigenvalues_iff,
    signedMainEigenvalues_specTotalSignOf_eulerian hreg hr hσ hη]
  rfl

/-- Under the hypotheses of Theorem 4.4, `specTotalSignOf η` has exactly two main eigenvalues
(`r ≠ -2`). -/
theorem ncard_signedMainEigenvalues_specTotalSignOf_eulerian {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) {σ : G.EdgeLabeling ℤˣ}
    (hσ : σ = SimpleGraph.allPositiveSignature G) {η : Orientation σ} (hη : η.IsEulerian) :
    (signedMainEigenvalues (specTotalSignOf η)).ncard = 2 := by
  rw [signedMainEigenvalues_specTotalSignOf_eulerian hreg hr hσ hη]
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  exact Set.ncard_pair (by linarith)

end Theorem44

/-! ### 5. Non-Vacuity Witness on the Directed Triangle -/

section Witness

/-- Explicit cyclic Eulerian orientation `0 → 1 → 2 → 0` on the all-positive triangle
`(cycleGraph 3, +)`: `+1` on outgoing edges `(v, v + 1)` and `-1` on incoming edges `(v + 2, v)`.
-/
def cycleThreeEulerianOrientation :
    Orientation (SimpleGraph.allPositiveSignature (SimpleGraph.cycleGraph 3)) where
  val v e :=
    if (e : Sym2 (Fin 3)) = s(v, v + 1) then 1
    else if (e : Sym2 (Fin 3)) = s(v + 2, v) then -1
    else 0
  eq_zero_of_notMem := by
    intro v ⟨e₀, he₀⟩ hv
    induction e₀ using Sym2.ind with | _ a b =>
    have hdec : ∀ (v a b : Fin 3), (SimpleGraph.cycleGraph 3).Adj a b → v ∉ s(a, b) →
        (if s(a, b) = s(v, v + 1) then (1 : ℤ)
         else if s(a, b) = s(v + 2, v) then -1 else 0) = 0 := by decide
    exact hdec v a b he₀ hv
  eq_one_or_neg_one_of_mem := by
    intro v ⟨e₀, he₀⟩ hv
    induction e₀ using Sym2.ind with | _ a b =>
    have hdec : ∀ (v a b : Fin 3), (SimpleGraph.cycleGraph 3).Adj a b → v ∈ s(a, b) →
        (if s(a, b) = s(v, v + 1) then (1 : ℤ)
         else if s(a, b) = s(v + 2, v) then -1 else 0) = 1 ∨
        (if s(a, b) = s(v, v + 1) then (1 : ℤ)
         else if s(a, b) = s(v + 2, v) then -1 else 0) = -1 := by decide
    exact hdec v a b he₀ hv
  mul_eq_neg_sign := by
    intro u v hadj
    have hdec : ∀ (u v : Fin 3), (SimpleGraph.cycleGraph 3).Adj u v →
        (if s(u, v) = s(u, u + 1) then (1 : ℤ)
         else if s(u, v) = s(u + 2, u) then -1 else 0) *
        (if s(u, v) = s(v, v + 1) then (1 : ℤ)
         else if s(u, v) = s(v + 2, v) then -1 else 0) = -1 := by decide
    simpa [SimpleGraph.allPositiveSignature_get] using hdec u v hadj

/-- `SimpleGraph.cycleGraph 3` is `2`-regular. -/
theorem cycleThree_isRegularOfDegree_two :
    (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 := by
  intro v
  fin_cases v <;> decide

/-- `cycleThreeEulerianOrientation` is an Eulerian orientation of `(cycleGraph 3, +)`. -/
theorem cycleThreeEulerianOrientation_isEulerian :
    cycleThreeEulerianOrientation.IsEulerian := by
  rw [cycleThreeEulerianOrientation.isEulerian_iff]
  intro v
  fin_cases v <;> decide

private theorem signedMainEigenvalues_specTotalSignOf_cycleThree
    [DecidableRel (SimpleGraph.cycleGraph 3).totalGraph.Adj] :
    signedMainEigenvalues (specTotalSignOf cycleThreeEulerianOrientation) = {(2 : ℝ), -2} := by
  simpa using signedMainEigenvalues_specTotalSignOf_eulerian
    cycleThree_isRegularOfDegree_two (by decide : 1 ≤ 2) rfl
    cycleThreeEulerianOrientation_isEulerian

private theorem ncard_signedMainEigenvalues_specTotalSignOf_cycleThree
    [DecidableRel (SimpleGraph.cycleGraph 3).totalGraph.Adj] :
    (signedMainEigenvalues (specTotalSignOf cycleThreeEulerianOrientation)).ncard = 2 := by
  rw [signedMainEigenvalues_specTotalSignOf_cycleThree]
  exact Set.ncard_pair (by norm_num)

/-- Unconditional existence witness showing that all hypotheses of Theorem 4.4 hold simultaneously
on `(cycleGraph 3, +)` with `cycleThreeEulerianOrientation`. -/
theorem exists_eulerian_cycleThree_witness :
    ∃ (inst : DecidableRel (SimpleGraph.cycleGraph 3).totalGraph.Adj),
      let _ := inst
      (SimpleGraph.cycleGraph 3).IsRegularOfDegree 2 ∧
      cycleThreeEulerianOrientation.IsEulerian ∧
      signedMainEigenvalues (specTotalSignOf cycleThreeEulerianOrientation) = {(2 : ℝ), -2} ∧
      (signedMainEigenvalues (specTotalSignOf cycleThreeEulerianOrientation)).ncard = 2 := by
  let inst : DecidableRel (SimpleGraph.cycleGraph 3).totalGraph.Adj := Classical.decRel _
  exact ⟨inst, cycleThree_isRegularOfDegree_two, cycleThreeEulerianOrientation_isEulerian,
    @signedMainEigenvalues_specTotalSignOf_cycleThree inst,
    @ncard_signedMainEigenvalues_specTotalSignOf_cycleThree inst⟩

end Witness

end Papers.arxiv_1908_02001
