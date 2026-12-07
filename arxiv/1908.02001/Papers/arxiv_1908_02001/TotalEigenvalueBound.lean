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

public import Papers.arxiv_1908_02001.TotalTriangles
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Stanić's Signed Eigenvalue Bound and Theorem 3.8(vii) for Total Signed Graphs

This module formalizes Stanić's upper bound on the largest adjacency eigenvalue of a signed graph
(`[StaR]`) directly from first principles under standard Lean axioms, and applies it to prove
Theorem 3.8(vii) of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`).

## Main declarations

* `signedMaxEigenvalue`, `exists_eigenvector_signedMaxEigenvalue`,
  `signedMaxEigenvalue_pos_of_ne_bot`, `signedMaxEigenvalue_eq_sSup`.
* `avgNeighborDeg`, `negTriangleCountAt`, `stanicVertexBound`.
* `signedEigenvalue_sq_add_deg_mul_le_at_max`, `signedEigenvalue_le_stanicVertexBound_at_max`,
  `signedMaxEigenvalue_le_sup_stanicVertexBound`: Stanić's bound `[StaR]` in terms of vertex
  degrees, average neighbor degrees, and per-vertex negative triangle counts.
* `one_le_negTriangleCountAt_combTotalSignOf_of_degree_pos`,
  `one_le_negTriangleCountAt_specTotalSignOf_of_degree_pos`, `two_le_totalGraph_degree_of_pos`.
* `signedMaxEigenvalue_combTotalSignOf_le`, `signedMaxEigenvalue_specTotalSignOf_le`,
  `signedMaxEigenvalue_combTotalSign_le`, `signedMaxEigenvalue_specTotalSign_le`, and the
  `Finset.univ` variants (`*_le_univ`, `*_le_univ_of_forall_degree_pos`).
* `exists_isolated_vert_totalGraph_negTriangleCountAt_zero`: isolated-vertex sanity check on
  `K_2 ⊔ K_1`.

## Source correspondence

* **Section 3.2 (`main.tex` lines 523–526, 558–562, , `[StaR]`)**:
  `signedMaxEigenvalue_le_sup_stanicVertexBound`, `signedMaxEigenvalue_combTotalSignOf_le`,
  `signedMaxEigenvalue_specTotalSignOf_le`, `signedMaxEigenvalue_combTotalSign_le`,
  `signedMaxEigenvalue_specTotalSign_le`,
  and `exists_isolated_vert_totalGraph_negTriangleCountAt_zero`.

## Formalization Notes

None in Theorem 3.8(vii). (In the proof on `main.tex` line 559, `G` is tacitly assumed non-edgeless
and without isolated vertices where the average neighbor degree $m_i$ is undefined; as verified in
`exists_isolated_vert_totalGraph_negTriangleCountAt_zero` on $K_2 \sqcup K_1$, an isolated vertex
lies in `0` negative triangles, while every non-isolated vertex lies in a negative triangle and the
spectral upper bound holds for every `G ≠ ⊥`.)
-/

public section

namespace Papers.arxiv_1908_02001

open Finset Function Matrix SimpleGraph

/-! ### 1. Largest Signed Eigenvalue, Neighborhood Averages, and Stanić's Bound -/

section StanicBound

variable {W : Type*}

/-- Largest eigenvalue $\lambda_1(A_\tau)$ of the real signed adjacency matrix of `(H, τ)` on a
nonempty finite vertex type `W`. -/
noncomputable def signedMaxEigenvalue [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) : ℝ :=
  (isHermitian_signedAdjMatrix_real τ).eigenvalues₀ ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `signedMaxEigenvalue`. -/
theorem signedMaxEigenvalue_def [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) :
    signedMaxEigenvalue τ =
      (isHermitian_signedAdjMatrix_real τ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rfl

/-- Every indexed eigenvalue `eigenvalues₀ k` is at most `signedMaxEigenvalue τ`. -/
theorem eigenvalues₀_le_signedMaxEigenvalue [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ)
    (k : Fin (Fintype.card W)) :
    (isHermitian_signedAdjMatrix_real τ).eigenvalues₀ k ≤ signedMaxEigenvalue τ :=
  (isHermitian_signedAdjMatrix_real τ).eigenvalues₀_antitone (Fin.zero_le k)

/-- Every eigenvalue `eigenvalues j` is at most `signedMaxEigenvalue τ`. -/
theorem eigenvalues_le_signedMaxEigenvalue [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (j : W) :
    (isHermitian_signedAdjMatrix_real τ).eigenvalues j ≤ signedMaxEigenvalue τ :=
  eigenvalues₀_le_signedMaxEigenvalue τ _

/-- `signedMaxEigenvalue τ` equals the supremum of the real spectrum of `signedAdjMatrix ℝ τ`. -/
theorem signedMaxEigenvalue_eq_sSup [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) :
    signedMaxEigenvalue τ = sSup (spectrum ℝ (signedAdjMatrix ℝ τ)) := by
  let hA := isHermitian_signedAdjMatrix_real τ
  let j₀ : W := Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩
  have hj₀ : hA.eigenvalues j₀ = signedMaxEigenvalue τ := by
    simp [Matrix.IsHermitian.eigenvalues, j₀, signedMaxEigenvalue_def]
  rw [hA.spectrum_real_eq_range_eigenvalues]
  refine le_antisymm ?_ ?_
  · refine le_csSup ⟨signedMaxEigenvalue τ, ?_⟩ ⟨j₀, hj₀⟩
    rintro _ ⟨j, rfl⟩
    exact eigenvalues_le_signedMaxEigenvalue τ j
  · refine csSup_le ⟨signedMaxEigenvalue τ, j₀, hj₀⟩ ?_
    rintro _ ⟨j, rfl⟩
    exact eigenvalues_le_signedMaxEigenvalue τ j

/-- There exists a nonzero real eigenvector for `signedMaxEigenvalue τ`. -/
theorem exists_eigenvector_signedMaxEigenvalue [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) :
    ∃ x : W → ℝ, x ≠ 0 ∧ signedAdjMatrix ℝ τ *ᵥ x = signedMaxEigenvalue τ • x := by
  let hA := isHermitian_signedAdjMatrix_real τ
  let j₀ : W := Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩
  have hj₀ : hA.eigenvalues j₀ = signedMaxEigenvalue τ := by
    simp [Matrix.IsHermitian.eigenvalues, j₀, signedMaxEigenvalue_def]
  refine ⟨⇑(hA.eigenvectorBasis j₀), ?_, ?_⟩
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j₀)
  · rw [← hj₀]
    exact hA.mulVec_eigenvectorBasis j₀

/-- Average degree of the neighbors of vertex `i` in `H` (totalized to `0` at isolated vertices). -/
noncomputable def avgNeighborDeg [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (i : W) : ℝ :=
  (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) / (H.degree i : ℝ)

/-- Definitional expansion of `avgNeighborDeg`. -/
theorem avgNeighborDeg_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    avgNeighborDeg H =
      fun i ↦ (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) / (H.degree i : ℝ) := by
  rfl

@[simp]
theorem avgNeighborDeg_apply [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (i : W) :
    avgNeighborDeg H i =
      (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) / (H.degree i : ℝ) := by
  rfl

/-- Clearing the denominator in `avgNeighborDeg` holds unconditionally for all vertices `i`. -/
theorem mul_avgNeighborDeg [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (i : W) :
    (H.degree i : ℝ) * avgNeighborDeg H i = ∑ j ∈ H.neighborFinset i, (H.degree j : ℝ) := by
  rw [avgNeighborDeg_apply]
  by_cases hdeg : H.degree i = 0
  · have hempty : H.neighborFinset i = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    simp [hdeg, hempty]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hdeg)

/-- Number of negative triangles in `(H, τ)` passing through vertex `i`. -/
noncomputable def negTriangleCountAt [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i : W) : ℕ :=
  ((H.cliqueFinset 3).filter fun t ↦
    i ∈ t ∧ if ht : H.IsNClique 3 t then triangleSign τ ht = -1 else False).card

/-- Definitional expansion of `negTriangleCountAt`. -/
theorem negTriangleCountAt_def [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) :
    negTriangleCountAt τ = fun i ↦ ((H.cliqueFinset 3).filter fun t ↦
      i ∈ t ∧ if ht : H.IsNClique 3 t then triangleSign τ ht = -1 else False).card := by
  rfl

@[simp]
theorem negTriangleCountAt_apply [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i : W) :
    negTriangleCountAt τ i = ((H.cliqueFinset 3).filter fun t ↦
      i ∈ t ∧ if ht : H.IsNClique 3 t then triangleSign τ ht = -1 else False).card := by
  rfl

/-- Stanić's vertex-level eigenvalue upper bound at vertex `i` with triangle count lower bound
`t i`. -/
noncomputable def stanicVertexBound [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (t : W → ℕ) (i : W) : ℝ :=
  (-(H.degree i : ℝ) + Real.sqrt (5 * (H.degree i : ℝ) ^ 2 +
    4 * ((H.degree i : ℝ) * avgNeighborDeg H i - 4 * (t i : ℝ)))) / 2

/-- Definitional expansion of `stanicVertexBound`. -/
theorem stanicVertexBound_def [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (t : W → ℕ) :
    stanicVertexBound (H := H) t = fun i ↦
      (-(H.degree i : ℝ) + Real.sqrt (5 * (H.degree i : ℝ) ^ 2 +
        4 * ((H.degree i : ℝ) * avgNeighborDeg H i - 4 * (t i : ℝ)))) / 2 := by
  rfl

@[simp]
theorem stanicVertexBound_apply [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (t : W → ℕ) (i : W) :
    stanicVertexBound (H := H) t i =
      (-(H.degree i : ℝ) + Real.sqrt (5 * (H.degree i : ℝ) ^ 2 +
        4 * ((∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) - 4 * (t i : ℝ)))) / 2 := by
  unfold stanicVertexBound
  rw [mul_avgNeighborDeg]

/-- `stanicVertexBound` is antitone in the negative-triangle count function `t` at vertex `i`. -/
theorem stanicVertexBound_anti_count [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {t₁ t₂ : W → ℕ} {i : W} (hle : t₁ i ≤ t₂ i) :
    stanicVertexBound (H := H) t₂ i ≤ stanicVertexBound (H := H) t₁ i := by
  simp only [stanicVertexBound_apply]
  have hleR : (t₁ i : ℝ) ≤ (t₂ i : ℝ) := Nat.cast_le.mpr hle
  gcongr

private lemma signedAdjMatrix_real_abs_eq_one {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) {u v : W} (h : H.Adj u v) : |signedAdjMatrix ℝ τ u v| = 1 := by
  simp only [signedAdjMatrix_apply, h, ↓reduceDIte]
  rcases Int.units_eq_one_or (τ.get u v h) with hu | hu <;> simp [hu]

private lemma signedAdjMatrix_real_sq_eq_one {H : SimpleGraph W} [DecidableRel H.Adj]
    (τ : H.EdgeLabeling ℤˣ) {u v : W} (h : H.Adj u v) :
    signedAdjMatrix ℝ τ u v * signedAdjMatrix ℝ τ u v = 1 := by
  simp only [signedAdjMatrix_apply, h, ↓reduceDIte]
  rcases Int.units_eq_one_or (τ.get u v h) with hu | hu <;> simp [hu]

private lemma signedAdjMatrix_real_sq_diag [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i : W) :
    (signedAdjMatrix ℝ τ ^ 2) i i = (H.degree i : ℝ) := by
  rw [sq, Matrix.mul_apply, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hterm : ∀ j : W, signedAdjMatrix ℝ τ i j * signedAdjMatrix ℝ τ j i =
      if j ∈ H.neighborFinset i then 1 else 0 := fun j ↦ by
    by_cases hij : H.Adj i j
    · have hmem : j ∈ H.neighborFinset i := (SimpleGraph.mem_neighborFinset H i j).mpr hij
      split_ifs
      rw [← (isSymm_signedAdjMatrix ℝ τ).apply j i, signedAdjMatrix_real_sq_eq_one τ hij]
    · have hmem : j ∉ H.neighborFinset i :=
        fun h ↦ hij ((SimpleGraph.mem_neighborFinset H i j).mp h)
      have hji : ¬ H.Adj j i := fun h ↦ hij h.symm
      simp [signedAdjMatrix_apply, hij, hji, hmem]
  simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma signedAdjMatrix_real_sq_apply [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i k : W) :
    (signedAdjMatrix ℝ τ ^ 2) i k =
      ∑ j ∈ H.neighborFinset i ∩ H.neighborFinset k,
        signedAdjMatrix ℝ τ i j * signedAdjMatrix ℝ τ j k := by
  rw [sq, Matrix.mul_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
    not_and_or] at hj
  rcases hj with hij | hkj
  · simp [signedAdjMatrix_apply, hij]
  · simp [signedAdjMatrix_apply, show ¬ H.Adj j k from fun h ↦ hkj h.symm]

private lemma sum_commonNeighbors_card [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (i : W) :
    ∑ k : W, (H.neighborFinset i ∩ H.neighborFinset k).card =
      ∑ j ∈ H.neighborFinset i, H.degree j := by
  have hrow : ∀ k : W, (H.neighborFinset i ∩ H.neighborFinset k).card =
      ∑ j ∈ H.neighborFinset i, if H.Adj j k then 1 else 0 := fun k ↦ by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  simp_rw [hrow]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
  exact congrArg Finset.card (Finset.ext fun k ↦ by simp [SimpleGraph.mem_neighborFinset])

private lemma abs_row_adj_signedAdjMatrix_sq_add_deg [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) {i k : W}
    (hik : k ∈ H.neighborFinset i) :
    |(signedAdjMatrix ℝ τ ^ 2 + (H.degree i : ℝ) • signedAdjMatrix ℝ τ) i k| =
      (H.degree i : ℝ) + ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) -
        2 * (((H.neighborFinset i ∩ H.neighborFinset k).filter fun j ↦
          signedAdjMatrix ℝ τ i k * signedAdjMatrix ℝ τ i j *
            signedAdjMatrix ℝ τ j k = -1).card : ℝ) := by
  have hadj_ik : H.Adj i k := (SimpleGraph.mem_neighborFinset H i k).mp hik
  set A := signedAdjMatrix ℝ τ
  set N := H.neighborFinset i ∩ H.neighborFinset k
  set Neg := N.filter fun j ↦ A i k * A i j * A j k = -1
  have hsub : N ⊆ (H.neighborFinset i).erase k := fun j hj ↦ by
    rw [Finset.mem_inter] at hj
    exact Finset.mem_erase.mpr
      ⟨fun hjk ↦ H.loopless.irrefl k (hjk ▸ (SimpleGraph.mem_neighborFinset H k j).mp hj.2), hj.1⟩
  have hcard_lt : N.card < H.degree i := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hik, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hpos : 0 < H.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨k, hik⟩
    omega
  have hterm : ∀ j ∈ N, A i k * A i j * A j k = if j ∈ Neg then (-1 : ℝ) else 1 := fun j hj ↦ by
    have hij : H.Adj i j := (SimpleGraph.mem_neighborFinset H i j).mp (Finset.mem_inter.mp hj).1
    have hjk : H.Adj j k :=
      ((SimpleGraph.mem_neighborFinset H k j).mp (Finset.mem_inter.mp hj).2).symm
    have hcases : A i k * A i j * A j k = 1 ∨ A i k * A i j * A j k = -1 := by
      simp only [A, signedAdjMatrix_apply, hadj_ik, hij, hjk, ↓reduceDIte]
      rcases Int.units_eq_one_or (τ.get i k hadj_ik) with h1 | h1 <;>
        rcases Int.units_eq_one_or (τ.get i j hij) with h2 | h2 <;>
        rcases Int.units_eq_one_or (τ.get j k hjk) with h3 | h3 <;> simp [h1, h2, h3]
    split_ifs with hmem
    · exact (Finset.mem_filter.mp hmem).2
    · exact hcases.resolve_right fun h ↦ hmem (Finset.mem_filter.mpr ⟨hj, h⟩)
  have hsum_eq : ∑ j ∈ N, A i k * A i j * A j k = (N.card : ℝ) - 2 * (Neg.card : ℝ) := by
    calc ∑ j ∈ N, A i k * A i j * A j k
        = ∑ j ∈ N, ((1 : ℝ) - if j ∈ Neg then 2 else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hterm j hj]; split_ifs <;> norm_num
      _ = (N.card : ℝ) - 2 * (Neg.card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
            Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hprod_eq : A i k * (A ^ 2 + (H.degree i : ℝ) • A) i k =
      (H.degree i : ℝ) + ∑ j ∈ N, A i k * A i j * A j k := by
    have hsq1 : A i k * A i k = 1 := signedAdjMatrix_real_sq_eq_one τ hadj_ik
    have hA2 : (A ^ 2) i k = ∑ j ∈ N, A i j * A j k := signedAdjMatrix_real_sq_apply τ i k
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA2, mul_add, Finset.mul_sum]
    have hmid : A i k * ((H.degree i : ℝ) * A i k) = (H.degree i : ℝ) := by
      calc A i k * ((H.degree i : ℝ) * A i k)
          = (H.degree i : ℝ) * (A i k * A i k) := by ring
        _ = (H.degree i : ℝ) := by rw [hsq1, mul_one]
    rw [hmid, add_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hge_neg : -(N.card : ℝ) ≤ ∑ j ∈ N, A i k * A i j * A j k := by
    calc -(N.card : ℝ) = ∑ _j ∈ N, (-1 : ℝ) := by simp
      _ ≤ ∑ j ∈ N, A i k * A i j * A j k := Finset.sum_le_sum fun j hj ↦ by
          rw [hterm j hj]; split_ifs <;> norm_num
  have hnonneg : 0 ≤ A i k * (A ^ 2 + (H.degree i : ℝ) • A) i k := by
    have hltR : (N.card : ℝ) < (H.degree i : ℝ) := Nat.cast_lt.mpr hcard_lt
    linarith
  calc |(A ^ 2 + (H.degree i : ℝ) • A) i k|
      = |A i k| * |(A ^ 2 + (H.degree i : ℝ) • A) i k| := by
        rw [signedAdjMatrix_real_abs_eq_one τ hadj_ik, one_mul]
    _ = A i k * (A ^ 2 + (H.degree i : ℝ) • A) i k := by rw [← abs_mul, abs_of_nonneg hnonneg]
    _ = (H.degree i : ℝ) + (N.card : ℝ) - 2 * (Neg.card : ℝ) := by rw [hprod_eq, hsum_eq]; ring

private lemma sum_negCommonNeighbors_card [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i : W) :
    ∑ k ∈ H.neighborFinset i, ((H.neighborFinset i ∩ H.neighborFinset k).filter fun j ↦
      signedAdjMatrix ℝ τ i k * signedAdjMatrix ℝ τ i j *
        signedAdjMatrix ℝ τ j k = -1).card = 2 * negTriangleCountAt τ i := by
  set A := signedAdjMatrix ℝ τ
  let S : Finset (W × W) :=
    ((H.neighborFinset i).sigma fun k ↦ (H.neighborFinset i ∩ H.neighborFinset k).filter
      fun j ↦ A i k * A i j * A j k = -1).map
      ⟨fun p ↦ (p.1, p.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; rw [h.1, h.2]⟩
  let NegTri : Finset (Finset W) := (H.cliqueFinset 3).filter fun t ↦
    i ∈ t ∧ if ht : H.IsNClique 3 t then triangleSign τ ht = -1 else False
  have hmem_S : ∀ k j : W, (k, j) ∈ S ↔
      k ∈ H.neighborFinset i ∧ j ∈ H.neighborFinset i ∧ H.Adj k j ∧
        A i k * A i j * A j k = -1 := fun k j ↦ by
    simp only [S, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Sigma.exists]
    constructor
    · rintro ⟨a, b, ⟨ha, ⟨hb, hba⟩, hprod⟩, heq⟩
      have hab_eq := Prod.mk.inj heq
      rw [← hab_eq.1, ← hab_eq.2]
      exact ⟨ha, hb, hba, hprod⟩
    · rintro ⟨hk, hj, hkj, hprod⟩
      exact ⟨k, j, ⟨hk, ⟨hj, hkj⟩, hprod⟩, rfl⟩
  have hf_mem : ∀ p ∈ S, ({i, p.1, p.2} : Finset W) ∈ NegTri := by
    rintro ⟨k, j⟩ hp; rw [hmem_S] at hp
    rcases hp with ⟨hk, hj, hkj, hprod⟩
    have hik : H.Adj i k := (SimpleGraph.mem_neighborFinset H i k).mp hk
    have hij : H.Adj i j := (SimpleGraph.mem_neighborFinset H i j).mp hj
    have ht : H.IsNClique 3 {i, k, j} := (SimpleGraph.is3Clique_triple_iff).mpr ⟨hik, hij, hkj⟩
    have hsign : triangleSign τ ht = -1 := by
      rw [triangleSign_eq_mul_of_mem τ ht hij hkj.symm hik.symm (by simp) (by simp) (by simp)]
      have hkic : τ.get k i hik.symm = τ.get i k hik := EdgeLabeling.get_comm i k hik.symm
      have hjkc : τ.get j k hkj.symm = τ.get k j hkj := EdgeLabeling.get_comm k j hkj.symm
      have hA : A i k * A i j * A j k =
          ((τ.get i j hij * τ.get j k hkj.symm * τ.get k i hik.symm : ℤˣ) : ℝ) := by
        simp only [A, signedAdjMatrix_apply, hik, hij, hkj.symm, ↓reduceDIte, hkic, hjkc]
        simp only [Units.val_mul, Int.cast_mul]
        ring
      exact Units.ext (Int.cast_injective (α := ℝ) (by simpa using hA.symm.trans hprod))
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    dsimp only
    exact ⟨ht, by simp, by split_ifs; exact hsign⟩
  have hfiber : ∀ t ∈ NegTri, (S.filter fun p ↦ ({i, p.1, p.2} : Finset W) = t).card = 2 := by
    intro t ht_mem
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht_mem
    rcases ht_mem with ⟨ht, hi_t, hsign_t⟩
    have hsign : triangleSign τ ht = -1 := by simpa [ht] using hsign_t
    obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hi_t, ht.card_eq] : (t.erase i).card = 2)
    have ha_t : a ∈ t := Finset.mem_of_mem_erase (by rw [herase]; simp)
    have hb_t : b ∈ t := Finset.mem_of_mem_erase (by rw [herase]; simp)
    have hia : i ≠ a := (Finset.mem_erase.mp (by rw [herase]; simp : a ∈ t.erase i)).1.symm
    have hib : i ≠ b := (Finset.mem_erase.mp (by rw [herase]; simp : b ∈ t.erase i)).1.symm
    have hadj_ia : H.Adj i a := ht.1 hi_t ha_t hia
    have hadj_ib : H.Adj i b := ht.1 hi_t hb_t hib
    have hadj_ab : H.Adj a b := ht.1 ha_t hb_t hab
    have hprod_ab : A i a * A i b * A b a = -1 := by
      have hts := triangleSign_eq_mul_of_mem τ ht hadj_ib hadj_ab.symm hadj_ia.symm hi_t hb_t ha_t
      rw [hsign] at hts
      have hs : A i a * A i b * A b a =
          ((τ.get i b hadj_ib * τ.get b a hadj_ab.symm * τ.get a i hadj_ia.symm : ℤˣ) : ℝ) := by
        have h1 : A i a = ((τ.get a i hadj_ia.symm : ℤ) : ℝ) := by
          simp [A, signedAdjMatrix_apply, hadj_ia, EdgeLabeling.get_comm i a hadj_ia.symm]
        have h2 : A i b = ((τ.get i b hadj_ib : ℤ) : ℝ) := by
          simp [A, signedAdjMatrix_apply, hadj_ib]
        have h3 : A b a = ((τ.get b a hadj_ab.symm : ℤ) : ℝ) := by
          simp [A, signedAdjMatrix_apply, hadj_ab.symm]
        rw [h1, h2, h3]
        simp only [Units.val_mul, Int.cast_mul]
        ring
      rw [hs, ← hts]; norm_num
    have hprod_ba : A i b * A i a * A a b = -1 := by
      have hba : A a b = A b a := (isSymm_signedAdjMatrix ℝ τ).apply b a
      rw [hba]; linarith [hprod_ab]
    have hflt : S.filter (fun p ↦ ({i, p.1, p.2} : Finset W) = t) = {(a, b), (b, a)} := by
      ext ⟨k, j⟩
      simp only [Finset.mem_filter, hmem_S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hk, hj, hkj, _⟩, hkt⟩
        have hk_er : k ∈ t.erase i := Finset.mem_erase.mpr
          ⟨((SimpleGraph.mem_neighborFinset H i k).mp hk).ne.symm, hkt ▸ by simp⟩
        have hj_er : j ∈ t.erase i := Finset.mem_erase.mpr
          ⟨((SimpleGraph.mem_neighborFinset H i j).mp hj).ne.symm, hkt ▸ by simp⟩
        rw [herase, Finset.mem_insert, Finset.mem_singleton] at hk_er hj_er
        rcases hk_er with rfl | rfl <;> rcases hj_er with rfl | rfl
        · exact absurd hkj (H.loopless.irrefl _)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hkj (H.loopless.irrefl _)
      · rintro (⟨hk_eq, hj_eq⟩ | ⟨hk_eq, hj_eq⟩)
        · rw [hk_eq, hj_eq]
          refine ⟨⟨(SimpleGraph.mem_neighborFinset H i a).mpr hadj_ia,
            (SimpleGraph.mem_neighborFinset H i b).mpr hadj_ib, hadj_ab, hprod_ab⟩, ?_⟩
          ext x
          by_cases hx : x = i
          · subst hx; simp [hi_t]
          · simp only [Finset.mem_insert, Finset.mem_singleton, hx, false_or]
            have hx_er : x ∈ t.erase i ↔ x ∈ t := Finset.mem_erase.trans (and_iff_right hx)
            rw [← hx_er, herase, Finset.mem_insert, Finset.mem_singleton]
        · rw [hk_eq, hj_eq]
          refine ⟨⟨(SimpleGraph.mem_neighborFinset H i b).mpr hadj_ib,
            (SimpleGraph.mem_neighborFinset H i a).mpr hadj_ia, hadj_ab.symm, hprod_ba⟩, ?_⟩
          ext x
          by_cases hx : x = i
          · subst hx; simp [hi_t]
          · simp only [Finset.mem_insert, Finset.mem_singleton, hx, false_or]
            have hx_er : x ∈ t.erase i ↔ x ∈ t := Finset.mem_erase.trans (and_iff_right hx)
            rw [← hx_er, herase, Finset.mem_insert, Finset.mem_singleton, or_comm]
    rw [hflt, Finset.card_pair (fun h ↦ hab (Prod.mk.inj h).1)]
  have hScard : S.card = ∑ k ∈ H.neighborFinset i, ((H.neighborFinset i ∩ H.neighborFinset k).filter
      fun j ↦ A i k * A i j * A j k = -1).card := by
    simp [S]
  rw [← hScard, Finset.card_eq_sum_card_fiberwise hf_mem, Finset.sum_congr rfl hfiber,
    Finset.sum_const, smul_eq_mul, mul_comm, negTriangleCountAt_apply]

private lemma sum_abs_row_signedAdjMatrix_sq_add_deg [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (i : W) :
    ∑ k : W, |(signedAdjMatrix ℝ τ ^ 2 + (H.degree i : ℝ) • signedAdjMatrix ℝ τ) i k| ≤
      (H.degree i : ℝ) ^ 2 + (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) -
        4 * (negTriangleCountAt τ i : ℝ) := by
  set A := signedAdjMatrix ℝ τ
  set M := A ^ 2 + (H.degree i : ℝ) • A
  have hdiag : |M i i| = (H.degree i : ℝ) := by
    have hMii : M i i = (H.degree i : ℝ) := by
      dsimp only [M, A]
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, signedAdjMatrix_real_sq_diag τ i]
      simp [signedAdjMatrix_apply]
    rw [hMii, abs_of_nonneg (Nat.cast_nonneg _)]
  have hnonadj : ∀ k ∈ (Finset.univ.erase i) \ H.neighborFinset i,
      |M i k| ≤ ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) := fun k hk ↦ by
    have hadj : ¬ H.Adj i k := fun h ↦
      (Finset.mem_sdiff.mp hk).2 ((SimpleGraph.mem_neighborFinset H i k).mpr h)
    have hMik : M i k = ∑ j ∈ H.neighborFinset i ∩ H.neighborFinset k, A i j * A j k := by
      dsimp only [M, A]
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, signedAdjMatrix_real_sq_apply τ i k]
      simp [signedAdjMatrix_apply, hadj]
    rw [hMik]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    calc ∑ j ∈ H.neighborFinset i ∩ H.neighborFinset k, |A i j * A j k|
        = ∑ _j ∈ H.neighborFinset i ∩ H.neighborFinset k, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
              SimpleGraph.mem_neighborFinset] at hj
            rw [abs_mul, signedAdjMatrix_real_abs_eq_one τ hj.1,
              signedAdjMatrix_real_abs_eq_one τ hj.2.symm, mul_one]
      _ = ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) := by simp
  have hnb_sub : H.neighborFinset i ⊆ Finset.univ.erase i := fun k hk ↦
    Finset.mem_erase.mpr ⟨fun hki ↦
      H.loopless.irrefl i (hki ▸ (SimpleGraph.mem_neighborFinset H i k).mp hk), Finset.mem_univ k⟩
  have hsum_erase : ∑ k ∈ Finset.univ.erase i, |M i k| ≤
      (∑ k ∈ H.neighborFinset i, ((H.degree i : ℝ) - 2 * (((H.neighborFinset i ∩
        H.neighborFinset k).filter fun j ↦ A i k * A i j * A j k = -1).card : ℝ))) +
      ∑ k ∈ Finset.univ.erase i, ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) := by
    rw [← Finset.sum_sdiff hnb_sub,
      ← Finset.sum_sdiff hnb_sub (f := fun k ↦ ((H.neighborFinset i ∩
        H.neighborFinset k).card : ℝ))]
    have h1 : ∑ k ∈ H.neighborFinset i, |M i k| =
        (∑ k ∈ H.neighborFinset i, ((H.degree i : ℝ) - 2 * (((H.neighborFinset i ∩
          H.neighborFinset k).filter fun j ↦ A i k * A i j * A j k = -1).card : ℝ))) +
        ∑ k ∈ H.neighborFinset i, ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [abs_row_adj_signedAdjMatrix_sq_add_deg τ hk]; ring
    linarith [Finset.sum_le_sum hnonadj]
  have hid1 : (H.degree i : ℝ) +
      ∑ k ∈ Finset.univ.erase i, ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) =
      ∑ j ∈ H.neighborFinset i, (H.degree j : ℝ) := by
    have hii : (H.neighborFinset i ∩ H.neighborFinset i).card = H.degree i := by
      rw [Finset.inter_self, SimpleGraph.card_neighborFinset_eq_degree]
    have hnat : H.degree i + ∑ k ∈ Finset.univ.erase i,
        (H.neighborFinset i ∩ H.neighborFinset k).card =
        ∑ k : W, (H.neighborFinset i ∩ H.neighborFinset k).card := by
      conv_lhs => rw [← hii]
      exact Finset.add_sum_erase Finset.univ
        (fun k ↦ (H.neighborFinset i ∩ H.neighborFinset k).card) (Finset.mem_univ i)
    have hreal : (H.degree i : ℝ) +
        ∑ k ∈ Finset.univ.erase i, ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) =
        ∑ k : W, ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ) := by exact_mod_cast hnat
    rw [hreal]; exact_mod_cast sum_commonNeighbors_card H i
  have hid2 : ∑ k ∈ H.neighborFinset i, (((H.neighborFinset i ∩ H.neighborFinset k).filter
      fun j ↦ A i k * A i j * A j k = -1).card : ℝ) = 2 * (negTriangleCountAt τ i : ℝ) := by
    exact_mod_cast sum_negCommonNeighbors_card τ i
  have hdeg_sum : ∑ k ∈ H.neighborFinset i, (H.degree i : ℝ) = (H.degree i : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, sq]
  rw [Finset.sum_sub_distrib, hdeg_sum, ← Finset.mul_sum] at hsum_erase
  calc ∑ k : W, |M i k|
      = |M i i| + ∑ k ∈ Finset.univ.erase i, |M i k| :=
        (Finset.add_sum_erase Finset.univ (fun k ↦ |M i k|) (Finset.mem_univ i)).symm
    _ ≤ (H.degree i : ℝ) ^ 2 + ((H.degree i : ℝ) + ∑ k ∈ Finset.univ.erase i,
          ((H.neighborFinset i ∩ H.neighborFinset k).card : ℝ)) -
          2 * ∑ k ∈ H.neighborFinset i, (((H.neighborFinset i ∩ H.neighborFinset k).filter
            fun j ↦ A i k * A i j * A j k = -1).card : ℝ) := by linarith [hdiag, hsum_erase]
    _ = (H.degree i : ℝ) ^ 2 + (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) -
          4 * (negTriangleCountAt τ i : ℝ) := by rw [hid1, hid2]; ring

/-- Quadratic vertex form of Stanić's bound `[StaR]` at an eigenvector entry maximizing `|x|`. -/
theorem signedEigenvalue_sq_add_deg_mul_le_at_max [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ)
    {μ : ℝ} {x : W → ℝ} (hx : x ≠ 0) (heig : signedAdjMatrix ℝ τ *ᵥ x = μ • x)
    {i : W} (hmax : ∀ j : W, |x j| ≤ |x i|) :
    μ ^ 2 + (H.degree i : ℝ) * μ ≤
      (H.degree i : ℝ) ^ 2 + (∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) -
        4 * (negTriangleCountAt τ i : ℝ) := by
  let A := signedAdjMatrix ℝ τ
  let M := A ^ 2 + (H.degree i : ℝ) • A
  have hx_pos : 0 < |x i| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (abs_pos.mpr hj) (hmax j)
  have hMeig : M *ᵥ x = (μ ^ 2 + (H.degree i : ℝ) * μ) • x := by
    have hA2 : (A ^ 2) *ᵥ x = (μ ^ 2) • x := by
      rw [sq, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hA2, heig, smul_smul, add_smul]
  have hEntry : (M *ᵥ x) i = (μ ^ 2 + (H.degree i : ℝ) * μ) * x i := by
    rw [hMeig, Pi.smul_apply, smul_eq_mul]
  have hle_abs : |μ ^ 2 + (H.degree i : ℝ) * μ| * |x i| ≤ (∑ k : W, |M i k|) * |x i| := by
    calc |μ ^ 2 + (H.degree i : ℝ) * μ| * |x i|
        = |(M *ᵥ x) i| := by rw [hEntry, abs_mul]
      _ = |∑ k : W, M i k * x k| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ k : W, |M i k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : W, |M i k| * |x k| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : W, |M i k| * |x i| :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmax k) (abs_nonneg _)
      _ = (∑ k : W, |M i k|) * |x i| := (Finset.sum_mul _ _ _).symm
  exact ((le_abs_self _).trans (le_of_mul_le_mul_right hle_abs hx_pos)).trans
    (sum_abs_row_signedAdjMatrix_sq_add_deg τ i)

/-- **Stanić's Signed Eigenvalue Bound (`[StaR]`) at a Maximum-Modulus Eigenvector Entry**:
if `x ≠ 0` satisfies `signedAdjMatrix ℝ τ *ᵥ x = μ • x` and `|x j| ≤ |x i|` for all `j`, then
`μ ≤ stanicVertexBound (negTriangleCountAt τ) i`. -/
theorem signedEigenvalue_le_stanicVertexBound_at_max [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ)
    {μ : ℝ} {x : W → ℝ} (hx : x ≠ 0) (heig : signedAdjMatrix ℝ τ *ᵥ x = μ • x)
    {i : W} (hmax : ∀ j : W, |x j| ≤ |x i|) :
    μ ≤ stanicVertexBound (H := H) (negTriangleCountAt τ) i := by
  have hq := signedEigenvalue_sq_add_deg_mul_le_at_max τ hx heig hmax
  have hsqrt := Real.le_sqrt_of_sq_le (by linarith : (2 * μ + (H.degree i : ℝ)) ^ 2 ≤
    5 * (H.degree i : ℝ) ^ 2 + 4 * ((∑ j ∈ H.neighborFinset i, (H.degree j : ℝ)) -
      4 * (negTriangleCountAt τ i : ℝ)))
  rw [stanicVertexBound_apply]
  linarith

/-- For every non-edgeless finite signed graph `(H, τ)`, `0 < signedMaxEigenvalue τ`. -/
theorem signedMaxEigenvalue_pos_of_ne_bot [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (hH : H ≠ ⊥) :
    0 < signedMaxEigenvalue τ := by
  let A := signedAdjMatrix ℝ τ
  let hA := isHermitian_signedAdjMatrix_real τ
  have htr : ∑ j : W, hA.eigenvalues j = 0 := by
    have htr' := hA.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, signedAdjMatrix_apply, H.loopless.irrefl, ↓reduceDIte,
      Finset.sum_const_zero] at htr'
    exact htr'.symm
  by_contra hle
  push Not at hle
  have hnonpos : ∀ j : W, hA.eigenvalues j ≤ 0 :=
    fun j ↦ (eigenvalues_le_signedMaxEigenvalue τ j).trans hle
  have hzero : hA.eigenvalues = 0 := by
    funext j
    have hneg : ∑ k : W, (-hA.eigenvalues k) = 0 := by simp [htr]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ neg_nonneg.mpr (hnonpos k)).mp hneg
      j (Finset.mem_univ j)
    have hjle := hnonpos j
    simp only [Pi.zero_apply]
    linarith
  have hA0 : A = 0 := hA.eigenvalues_eq_zero_iff.mp hzero
  have hex : ∃ u v : W, H.Adj u v := by
    by_contra hnone; push Not at hnone; apply hH; ext u v; simp [hnone u v]
  obtain ⟨u, v, huv⟩ := hex
  have huv_entry := congr_fun (congr_fun hA0 u) v
  simp only [A, signedAdjMatrix_apply, huv, ↓reduceDIte, Matrix.zero_apply] at huv_entry
  rcases Int.units_eq_one_or (τ.get u v huv) with hu | hu <;> simp [hu] at huv_entry

/-- Any non-edgeless finite graph has at least one vertex of positive degree. -/
theorem filter_degree_pos_nonempty [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H ≠ ⊥) : (Finset.univ.filter fun i : W ↦ 0 < H.degree i).Nonempty := by
  have hex : ∃ u v : W, H.Adj u v := by
    by_contra hnone; push Not at hnone; apply hH; ext u v; simp [hnone u v]
  obtain ⟨u, v, huv⟩ := hex
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset H u v).mpr huv⟩

/-- **Stanić's Signed Eigenvalue Bound (`[StaR]`)**: for any non-edgeless finite signed graph
`(H, τ)`, `signedMaxEigenvalue τ` is bounded above by the supremum of `stanicVertexBound` over all
non-isolated vertices. -/
theorem signedMaxEigenvalue_le_sup_stanicVertexBound [Fintype W] [Nonempty W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (τ : H.EdgeLabeling ℤˣ) (hH : H ≠ ⊥) :
    signedMaxEigenvalue τ ≤
      (Finset.univ.filter fun i : W ↦ 0 < H.degree i).sup'
        (filter_degree_pos_nonempty hH) (stanicVertexBound (H := H) (negTriangleCountAt τ)) := by
  obtain ⟨x, hx, heig⟩ := exists_eigenvector_signedMaxEigenvalue τ
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |x j|) Finset.univ_nonempty
  have hpos : 0 < signedMaxEigenvalue τ := signedMaxEigenvalue_pos_of_ne_bot τ hH
  have hxi_ne : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hj) (hmax j (Finset.mem_univ j)))
  have hdeg_pos : 0 < H.degree i := by
    by_contra hdeg0
    have hd : H.degree i = 0 := Nat.eq_zero_of_not_pos hdeg0
    have hnb : H.neighborFinset i = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, hd]
    have hmul0 : signedMaxEigenvalue τ * x i = 0 := by
      have hi := congr_fun heig i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
      rw [← hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hij : ¬ H.Adj i j := fun h ↦ by
        have hm := (SimpleGraph.mem_neighborFinset H i j).mpr h
        rw [hnb] at hm; exact Finset.notMem_empty j hm
      simp [signedAdjMatrix_apply, hij]
    exact mul_ne_zero hpos.ne' hxi_ne hmul0
  exact (signedEigenvalue_le_stanicVertexBound_at_max τ hx heig
    (fun j ↦ hmax j (Finset.mem_univ j))).trans
    (Finset.le_sup' (stanicVertexBound (H := H) (negTriangleCountAt τ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdeg_pos⟩))

end StanicBound

/-! ### 2. Theorem 3.8(vii): Upper Bound on Largest Eigenvalue of Total Signed Graphs -/

section TotalEigenvalueBound

variable {V : Type*}

/-- Every root vertex `Sum.inl v` has degree `2 * G.degree v` in `G.totalGraph`. -/
theorem totalGraph_degree_inl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj] (v : V) :
    G.totalGraph.degree (Sum.inl v) = 2 * G.degree v := by
  classical
  let s₁ : Finset (V ⊕ G.edgeSet) := (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩
  let s₂ : Finset (V ⊕ G.edgeSet) :=
    (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩
    exact Sum.inr_ne_inl h
  have hunion : G.totalGraph.neighborFinset (Sum.inl v) = s₁ ∪ s₂ := by
    ext x; rw [Finset.mem_union, SimpleGraph.mem_neighborFinset]
    cases x <;> simp [s₁, s₂, SimpleGraph.mem_neighborFinset]
  have hs₂_card : s₂.card = G.degree v := by
    rw [Finset.card_map, ← G.card_incidenceFinset_eq_degree v]
    refine Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ SimpleGraph.mem_incidenceFinset.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (SimpleGraph.mem_incidenceFinset.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.mem_incidenceFinset.mp he).2⟩, rfl⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, hs₂_card, two_mul]

/-- Every edge-vertex `Sum.inr e` has degree at least `2` in `G.totalGraph`. -/
theorem two_le_totalGraph_degree_inr [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj] (e : G.edgeSet) :
    2 ≤ G.totalGraph.degree (Sum.inr e) := by
  classical
  let a := e.1.out.1
  let b := e.1.out.2
  have hadj : G.Adj a b := by
    have hm := e.2; rwa [← Sym2.mk_fst_out_snd_out e.1] at hm
  have hsub : ({Sum.inl a, Sum.inl b} : Finset (V ⊕ G.edgeSet)) ⊆
      G.totalGraph.neighborFinset (Sum.inr e) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.totalGraph_adj_inr_inl]
      exact Sym2.out_fst_mem e.1
    · rw [Finset.mem_singleton.mp hx', SimpleGraph.mem_neighborFinset,
        SimpleGraph.totalGraph_adj_inr_inl]
      exact Sym2.out_snd_mem e.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair (Sum.inl_injective.ne hadj.ne)).symm.trans_le (Finset.card_le_card hsub)

/-- If `G ≠ ⊥`, then `G.totalGraph ≠ ⊥`. -/
theorem totalGraph_ne_bot {G : SimpleGraph V} (hG : G ≠ ⊥) : G.totalGraph ≠ ⊥ := fun hbot ↦ by
  apply hG; ext u v
  simpa using congrFun (congrFun (SimpleGraph.ext_iff.mp hbot) (Sum.inl u)) (Sum.inl v)

/-- Every non-isolated vertex `x` of `G.totalGraph` has degree at least `2` and satisfies
`0 < 5 * d_x^2 + 4 * (d_x * avgNeighborDeg G.totalGraph x - 4)`. -/
theorem two_le_totalGraph_degree_of_pos [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.totalGraph.Adj]
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    2 ≤ G.totalGraph.degree x ∧
      0 < 5 * (G.totalGraph.degree x : ℝ) ^ 2 +
        4 * ((G.totalGraph.degree x : ℝ) * avgNeighborDeg G.totalGraph x - 4) := by
  classical
  have h2 : 2 ≤ G.totalGraph.degree x := by
    cases x with
    | inl v => rw [totalGraph_degree_inl] at hx ⊢; omega
    | inr e => exact two_le_totalGraph_degree_inr G e
  refine ⟨h2, ?_⟩
  rw [mul_avgNeighborDeg]
  have hsum_nonneg : 0 ≤ ∑ y ∈ G.totalGraph.neighborFinset x, (G.totalGraph.degree y : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h2R : (2 : ℝ) ≤ (G.totalGraph.degree x : ℝ) := Nat.cast_le.mpr h2
  nlinarith

private lemma type_b_triangle_sign {G : SimpleGraph V} [DecidableEq V] [DecidableEq G.edgeSet]
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {u v : V} (hadj : G.Adj u v) :
    let e : G.edgeSet := ⟨s(u, v), hadj⟩
    ∃ hT : G.totalGraph.IsNClique 3 ({Sum.inl u, Sum.inl v, Sum.inr e} : Finset (V ⊕ G.edgeSet)),
      triangleSign τ hT = -1 := by
  let e : G.edgeSet := ⟨s(u, v), hadj⟩
  have hue : u ∈ (e : Sym2 V) := Sym2.mem_mk_left u v
  have hve : v ∈ (e : Sym2 V) := Sym2.mem_mk_right u v
  have hT : G.totalGraph.IsNClique 3
      ({Sum.inl u, Sum.inl v, Sum.inr e} : Finset (V ⊕ G.edgeSet)) :=
    (SimpleGraph.is3Clique_triple_iff).mpr ⟨hadj, hue, hve⟩
  refine ⟨hT, ?_⟩
  rw [triangleSign_eq_mul_of_mem τ hT
    (SimpleGraph.totalGraph_adj_inl_inl.mpr hadj)
    (SimpleGraph.totalGraph_adj_inl_inr.mpr hve)
    (SimpleGraph.totalGraph_adj_inl_inr.mpr hue).symm (by simp) (by simp) (by simp),
    h_inl hadj, h_inc hve, SimpleGraph.EdgeLabeling.get_comm (Sum.inl u) (Sum.inr e), h_inc hue]
  apply Units.ext
  have hmul : η.val u e * η.val v e = -(σ.get u v hadj : ℤ) := η.mul_eq_neg_sign hadj
  have hsq : (σ.get u v hadj : ℤ) * (σ.get u v hadj : ℤ) = 1 := by
    rcases Int.units_eq_one_or (σ.get u v hadj) with h | h <;> simp [h]
  calc ((σ.get u v hadj * η.incUnit hve * η.incUnit hue : ℤˣ) : ℤ)
      = (σ.get u v hadj : ℤ) * (η.val u e * η.val v e) := by
        simp only [Units.val_mul, Orientation.coe_incUnit]; ring
    _ = -((σ.get u v hadj : ℤ) * (σ.get u v hadj : ℤ)) := by rw [hmul]; ring
    _ = -1 := by rw [hsq]

private lemma one_le_negTriangleCountAt_total_of_degree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    (τ : G.totalGraph.EdgeLabeling ℤˣ)
    (h_inl : ∀ {u v : V} (h : G.Adj u v),
      τ.get (Sum.inl u) (Sum.inl v) (SimpleGraph.totalGraph_adj_inl_inl.mpr h) = σ.get u v h)
    (h_inc : ∀ {v : V} {e : G.edgeSet} (h : v ∈ (e : Sym2 V)),
      τ.get (Sum.inl v) (Sum.inr e) (SimpleGraph.totalGraph_adj_inl_inr.mpr h) = η.incUnit h)
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    1 ≤ negTriangleCountAt τ x := by
  classical
  rw [negTriangleCountAt_apply, Finset.one_le_card]
  cases x with
  | inl v =>
    rw [totalGraph_degree_inl] at hx
    have hdeg : 0 < G.degree v := by omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
    obtain ⟨w, hw⟩ := hdeg
    have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
    obtain ⟨hT, hsign⟩ := type_b_triangle_sign η τ h_inl h_inc hadj
    refine ⟨{Sum.inl v, Sum.inl w, Sum.inr ⟨s(v, w), hadj⟩}, ?_⟩
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨hT, by simp, by split_ifs; exact hsign⟩
  | inr e =>
    let u := e.1.out.1
    let v := e.1.out.2
    have hout : s(u, v) = (e : Sym2 V) := Sym2.mk_fst_out_snd_out e.1
    have hadj : G.Adj u v := by have hm := e.2; rwa [← hout] at hm
    obtain ⟨hT, hsign⟩ := type_b_triangle_sign η τ h_inl h_inc hadj
    have he_eq : (⟨s(u, v), hadj⟩ : G.edgeSet) = e := Subtype.ext hout
    refine ⟨{Sum.inl u, Sum.inl v, Sum.inr ⟨s(u, v), hadj⟩}, ?_⟩
    rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨hT, by simp [he_eq], by split_ifs; exact hsign⟩

/-- Every non-isolated vertex of `combTotalSignOf η` belongs to at least one negative triangle
(of type (b/d)). -/
theorem one_le_negTriangleCountAt_combTotalSignOf_of_degree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    1 ≤ negTriangleCountAt (combTotalSignOf η) x :=
  one_le_negTriangleCountAt_total_of_degree_pos η (combTotalSignOf η)
    (fun h ↦ combTotalSignOf_get_inl_inl η h) (fun h ↦ combTotalSignOf_get_inl_inr η h) hx

/-- Every non-isolated vertex of `specTotalSignOf η` belongs to at least one negative triangle
(of type (b/d)). -/
theorem one_le_negTriangleCountAt_specTotalSignOf_of_degree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ)
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    1 ≤ negTriangleCountAt (specTotalSignOf η) x :=
  one_le_negTriangleCountAt_total_of_degree_pos η (specTotalSignOf η)
    (fun h ↦ specTotalSignOf_get_inl_inl η h) (fun h ↦ specTotalSignOf_get_inl_inr η h) hx

/-- Every non-isolated vertex of `combTotalSign σ` belongs to at least one negative triangle. -/
theorem one_le_negTriangleCountAt_combTotalSign_of_degree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ)
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    1 ≤ negTriangleCountAt (combTotalSign σ) x :=
  one_le_negTriangleCountAt_combTotalSignOf_of_degree_pos (defaultOrientation σ) hx

/-- Every non-isolated vertex of `specTotalSign σ` belongs to at least one negative triangle. -/
theorem one_le_negTriangleCountAt_specTotalSign_of_degree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ)
    {x : V ⊕ G.edgeSet} (hx : 0 < G.totalGraph.degree x) :
    1 ≤ negTriangleCountAt (specTotalSign σ) x :=
  one_le_negTriangleCountAt_specTotalSignOf_of_degree_pos (defaultOrientation σ) hx

private lemma signedMaxEigenvalue_total_le_aux [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (τ : G.totalGraph.EdgeLabeling ℤˣ) (hG : G ≠ ⊥)
    (h1 : ∀ i : V ⊕ G.edgeSet, 0 < G.totalGraph.degree i → 1 ≤ negTriangleCountAt τ i) :
    signedMaxEigenvalue τ ≤
      ((Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ 0 < G.totalGraph.degree i).image
        (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        ((filter_degree_pos_nonempty (totalGraph_ne_bot hG)).image _) := by
  have hst := signedMaxEigenvalue_le_sup_stanicVertexBound τ (totalGraph_ne_bot hG)
  refine hst.trans (Finset.sup'_le _ _ fun i hi ↦ ?_)
  exact (stanicVertexBound_anti_count (h1 i (Finset.mem_filter.mp hi).2)).trans
    (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hi))

/-- **Theorem 3.8(vii)** for $\mathcal{T}_C(\Sigma_\eta)$ (non-isolated vertex maximum). -/
theorem signedMaxEigenvalue_combTotalSignOf_le [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (combTotalSignOf η) ≤
      ((Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ 0 < G.totalGraph.degree i).image
        (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        ((filter_degree_pos_nonempty (totalGraph_ne_bot hG)).image _) :=
  signedMaxEigenvalue_total_le_aux (combTotalSignOf η) hG
    (fun _ hx ↦ one_le_negTriangleCountAt_combTotalSignOf_of_degree_pos η hx)

/-- **Theorem 3.8(vii)** for $\mathcal{T}_S(\Sigma_\eta)$ (non-isolated vertex maximum). -/
theorem signedMaxEigenvalue_specTotalSignOf_le [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (specTotalSignOf η) ≤
      ((Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ 0 < G.totalGraph.degree i).image
        (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        ((filter_degree_pos_nonempty (totalGraph_ne_bot hG)).image _) :=
  signedMaxEigenvalue_total_le_aux (specTotalSignOf η) hG
    (fun _ hx ↦ one_le_negTriangleCountAt_specTotalSignOf_of_degree_pos η hx)

/-- **Theorem 3.8(vii)** for `combTotalSign σ` (non-isolated vertex maximum). -/
theorem signedMaxEigenvalue_combTotalSign_le [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (combTotalSign σ) ≤
      ((Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ 0 < G.totalGraph.degree i).image
        (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        ((filter_degree_pos_nonempty (totalGraph_ne_bot hG)).image _) :=
  signedMaxEigenvalue_combTotalSignOf_le (defaultOrientation σ) hG

/-- **Theorem 3.8(vii)** for `specTotalSign σ` (non-isolated vertex maximum). -/
theorem signedMaxEigenvalue_specTotalSign_le [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (specTotalSign σ) ≤
      ((Finset.univ.filter fun i : V ⊕ G.edgeSet ↦ 0 < G.totalGraph.degree i).image
        (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        ((filter_degree_pos_nonempty (totalGraph_ne_bot hG)).image _) :=
  signedMaxEigenvalue_specTotalSignOf_le (defaultOrientation σ) hG

/-- **Theorem 3.8(vii)** (`Finset.univ` maximum for every `G ≠ ⊥`) for `combTotalSignOf η`. -/
theorem signedMaxEigenvalue_combTotalSignOf_le_univ [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (combTotalSignOf η) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  (signedMaxEigenvalue_combTotalSignOf_le η hG).trans (Finset.max'_le _ _ _ fun _ hy ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    Finset.le_max' _ _ (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- **Theorem 3.8(vii)** (`Finset.univ` maximum for every `G ≠ ⊥`) for `specTotalSignOf η`. -/
theorem signedMaxEigenvalue_specTotalSignOf_le_univ [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (specTotalSignOf η) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  (signedMaxEigenvalue_specTotalSignOf_le η hG).trans (Finset.max'_le _ _ _ fun _ hy ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hy
    Finset.le_max' _ _ (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- **Theorem 3.8(vii)** (`Finset.univ` maximum for every `G ≠ ⊥`) for `combTotalSign σ`. -/
theorem signedMaxEigenvalue_combTotalSign_le_univ [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (combTotalSign σ) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_combTotalSignOf_le_univ (defaultOrientation σ) hG

/-- **Theorem 3.8(vii)** (`Finset.univ` maximum for every `G ≠ ⊥`) for `specTotalSign σ`. -/
theorem signedMaxEigenvalue_specTotalSign_le_univ [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ) (hG : G ≠ ⊥) :
    signedMaxEigenvalue (specTotalSign σ) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_specTotalSignOf_le_univ (defaultOrientation σ) hG

private lemma ne_bot_of_forall_degree_pos [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) : G ≠ ⊥ := fun hbot ↦ by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := hdeg v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hv
  obtain ⟨w, hw⟩ := hv
  have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
  rw [hbot] at hadj
  exact hadj

/-- **Theorem 3.8(vii)** when `G` has no isolated vertices (`∀ v, 0 < G.degree v`) for
`combTotalSignOf η`. -/
theorem signedMaxEigenvalue_combTotalSignOf_le_univ_of_forall_degree_pos [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (hdeg : ∀ v : V, 0 < G.degree v) :
    signedMaxEigenvalue (combTotalSignOf η) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_combTotalSignOf_le_univ η (ne_bot_of_forall_degree_pos hdeg)

/-- **Theorem 3.8(vii)** when `G` has no isolated vertices (`∀ v, 0 < G.degree v`) for
`specTotalSignOf η`. -/
theorem signedMaxEigenvalue_specTotalSignOf_le_univ_of_forall_degree_pos [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj] {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (hdeg : ∀ v : V, 0 < G.degree v) :
    signedMaxEigenvalue (specTotalSignOf η) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_specTotalSignOf_le_univ η (ne_bot_of_forall_degree_pos hdeg)

/-- **Theorem 3.8(vii)** when `G` has no isolated vertices (`∀ v, 0 < G.degree v`) for
`combTotalSign σ`. -/
theorem signedMaxEigenvalue_combTotalSign_le_univ_of_forall_degree_pos [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ)
    (hdeg : ∀ v : V, 0 < G.degree v) :
    signedMaxEigenvalue (combTotalSign σ) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_combTotalSignOf_le_univ_of_forall_degree_pos (defaultOrientation σ) hdeg

/-- **Theorem 3.8(vii)** when `G` has no isolated vertices (`∀ v, 0 < G.degree v`) for
`specTotalSign σ`. -/
theorem signedMaxEigenvalue_specTotalSign_le_univ_of_forall_degree_pos [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj] (σ : G.EdgeLabeling ℤˣ)
    (hdeg : ∀ v : V, 0 < G.degree v) :
    signedMaxEigenvalue (specTotalSign σ) ≤
      (Finset.univ.image (stanicVertexBound (H := G.totalGraph) (fun _ ↦ 1))).max'
        (Finset.univ_nonempty.image _) :=
  signedMaxEigenvalue_specTotalSignOf_le_univ_of_forall_degree_pos (defaultOrientation σ) hdeg

/-- Sanity check clarifying `main.tex:559` on $K_2 \sqcup K_1$: although $G \neq \perp$, its
isolated vertex `Sum.inl 2` has degree `0` in `G.totalGraph`, lies in `0` negative triangles, and
yields radical `-16 < 0` when `t = 1` is plugged into Stanić's bound. -/
theorem exists_isolated_vert_totalGraph_negTriangleCountAt_zero :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj)
      (_ : Fintype G.edgeSet) (_ : DecidableEq G.edgeSet)
      (_ : DecidableRel G.totalGraph.Adj) (σ : G.EdgeLabeling ℤˣ),
      G ≠ ⊥ ∧
      G.totalGraph.degree (Sum.inl 2) = 0 ∧
      negTriangleCountAt (combTotalSign σ) (Sum.inl 2) = 0 ∧
      5 * (G.totalGraph.degree (Sum.inl 2) : ℝ) ^ 2 +
        4 * ((G.totalGraph.degree (Sum.inl 2) : ℝ) *
          avgNeighborDeg G.totalGraph (Sum.inl 2) - 4) = -16 := by
  classical
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
  have hG : G ≠ ⊥ := fun hbot ↦ by
    have hadj : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    rw [hbot] at hadj; exact hadj
  have hdeg2 : G.degree 2 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have htot0 : G.totalGraph.degree (Sum.inl 2) = 0 := by rw [totalGraph_degree_inl, hdeg2, mul_zero]
  have htri0 : negTriangleCountAt (combTotalSign (SimpleGraph.allPositiveSignature G))
      (Sum.inl 2) = 0 := by
    rw [negTriangleCountAt_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht; rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨hcliq, hmem, _⟩ := ht
    obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_mem_ne (by rw [hcliq.card_eq]; decide : 1 < t.card)
      (Sum.inl 2)
    have hm_nb : y ∈ G.totalGraph.neighborFinset (Sum.inl 2) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hcliq.1 hmem hy_mem hy_ne.symm)
    have hnb_empty : G.totalGraph.neighborFinset (Sum.inl 2) = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree, htot0]
    rw [hnb_empty] at hm_nb; exact Finset.notMem_empty y hm_nb
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    SimpleGraph.allPositiveSignature G, hG, htot0, htri0, ?_⟩
  rw [htot0]; norm_num

end TotalEigenvalueBound

end Papers.arxiv_1908_02001
