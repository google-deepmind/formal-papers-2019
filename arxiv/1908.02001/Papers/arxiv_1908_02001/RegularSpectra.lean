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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_1908_02001.SignedLineTotal

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectra of Total Signed Graphs of Regular Signed Graphs

This module formalizes Section 4.1 of *"Total graph of a signed graph"* by Francesco Belardo,
Zoran Stanić, and Thomas Zaslavsky (`arXiv:1908.02001`) in Lean with standard axioms:

1. **Eigenvalue formulas and basic spectral bounds for regular signed graphs**:
   - Closed-form eigenvalue maps `combTotalEigPlus`, `combTotalEigMinus`, `specTotalEigPlus`,
     and `specTotalEigMinus`.
   - Perron–Frobenius-type spectral bound `abs_mem_spectrum_le_of_isRegularOfDegree` ($|\mu| \le r$)
     and nontrivial extremal bounds `min_eigenvalue_le_neg_one_and_one_le_max_eigenvalue`
     ($\lambda_n \le -1$ and $1 \le \lambda_1$ for $r \ge 1$).
2. **Theorem 4.1**:
   - Exact polynomial factorizations `charpoly_combTotalSignOf_eq` and
     `charpoly_specTotalSignOf_eq` over `ℝ[X]` via division-free block-matrix identities on
     $A_{\mathcal{T}_*(\Sigma_\eta)}$, together with root multiset and spectrum descriptions.
3. **Corollary 4.2 — Refutation of printed (i), sharp repair (i), and (ii)**:
   - `printed_cor42_combTotalSign_disproof`: explicit counterexample `-K_5` ($r = 4$) showing that
     the printed bounds in Corollary 4.2(i) fail at both endpoints (`-8 < -6` and `3 / 2 < 2`).
   - `spectrum_combTotalSignOf_subset_Icc`: sharp repaired Corollary 4.2(i) using $2\lambda_n$ and
     $2\lambda_1$, valid for all $r \ge 3$ (and hence $r \ge 4$).
   - `spectrum_specTotalSignOf_subset_Icc`: Corollary 4.2(ii) for all $r \ge 2$.

## Main declarations

* `combTotalEigPlus`, `combTotalEigMinus`, `specTotalEigPlus`, `specTotalEigMinus`.
* `abs_mem_spectrum_le_of_isRegularOfDegree`, `abs_eigenvalue_le_of_isRegularOfDegree`,
  `min_eigenvalue_le_neg_one_and_one_le_max_eigenvalue`.
* `charpoly_combTotalSignOf_eq`, `charpoly_specTotalSignOf_eq`,
  `roots_charpoly_combTotalSignOf`, `roots_charpoly_specTotalSignOf`,
  `mem_spectrum_combTotalSignOf_iff`, `mem_spectrum_specTotalSignOf_iff`.
* `printed_cor42_combTotalSign_disproof`, `not_printed_cor42_combTotalSign`,
  `spectrum_combTotalSignOf_subset_Icc`, `spectrum_specTotalSignOf_subset_Icc`.

## Source correspondence

* **Section 4.1 (`main.tex` lines 605–672, , )**: all
  declarations in this module formalize Section 4.1.

## Formalization Notes

* **Corollary 4.2(i) (`main.tex` lines 658–659, 666)**: the printed interval omits the factor of
  `2` on $\lambda_n$ and $\lambda_1$; refuted by `printed_cor42_combTotalSign_disproof` on `-K_5`
  and sharply repaired in `spectrum_combTotalSignOf_subset_Icc` (for all $r \ge 3$).
-/

public section

open Finset Function Matrix Polynomial SimpleGraph

namespace Papers.arxiv_1908_02001

/-! ### 1. Eigenvalue Formulas and Regular Signed-Graph Spectral Bounds -/

section EigenvalueFormulasAndBounds

/-- Upper eigenvalue branch for the combinatorial total signed graph of an `r`-regular signed
graph at root eigenvalue `lam`:
$\frac{1}{2}(2 + 2\lambda - r + \sqrt{r^2 - 4\lambda + 4})$. -/
noncomputable def combTotalEigPlus (r : ℕ) (lam : ℝ) : ℝ :=
  (2 + 2 * lam - (r : ℝ) + Real.sqrt ((r : ℝ) ^ 2 - 4 * lam + 4)) / 2

/-- Definitional expansion of `combTotalEigPlus`. -/
theorem combTotalEigPlus_def (r : ℕ) (lam : ℝ) :
    combTotalEigPlus r lam =
      (2 + 2 * lam - (r : ℝ) + Real.sqrt ((r : ℝ) ^ 2 - 4 * lam + 4)) / 2 := by rfl

/-- Lower eigenvalue branch for the combinatorial total signed graph of an `r`-regular signed
graph at root eigenvalue `lam`:
$\frac{1}{2}(2 + 2\lambda - r - \sqrt{r^2 - 4\lambda + 4})$. -/
noncomputable def combTotalEigMinus (r : ℕ) (lam : ℝ) : ℝ :=
  (2 + 2 * lam - (r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 - 4 * lam + 4)) / 2

/-- Definitional expansion of `combTotalEigMinus`. -/
theorem combTotalEigMinus_def (r : ℕ) (lam : ℝ) :
    combTotalEigMinus r lam =
      (2 + 2 * lam - (r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 - 4 * lam + 4)) / 2 := by rfl

/-- Upper eigenvalue branch for the spectral total signed graph of an `r`-regular signed graph at
root eigenvalue `lam`:
$\frac{1}{2}(r - 2 + \sqrt{(r - 2\lambda)^2 + 4(\lambda + 1)})$. -/
noncomputable def specTotalEigPlus (r : ℕ) (lam : ℝ) : ℝ :=
  ((r : ℝ) - 2 + Real.sqrt (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))) / 2

/-- Definitional expansion of `specTotalEigPlus`. -/
theorem specTotalEigPlus_def (r : ℕ) (lam : ℝ) :
    specTotalEigPlus r lam =
      ((r : ℝ) - 2 + Real.sqrt (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))) / 2 := by rfl

/-- Lower eigenvalue branch for the spectral total signed graph of an `r`-regular signed graph at
root eigenvalue `lam`:
$\frac{1}{2}(r - 2 - \sqrt{(r - 2\lambda)^2 + 4(\lambda + 1)})$. -/
noncomputable def specTotalEigMinus (r : ℕ) (lam : ℝ) : ℝ :=
  ((r : ℝ) - 2 - Real.sqrt (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))) / 2

/-- Definitional expansion of `specTotalEigMinus`. -/
theorem specTotalEigMinus_def (r : ℕ) (lam : ℝ) :
    specTotalEigMinus r lam =
      ((r : ℝ) - 2 - Real.sqrt (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))) / 2 := by rfl

private lemma abs_signedAdjMatrix_entry_le {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (u v : V) :
    |signedAdjMatrix ℝ σ u v| = if G.Adj u v then (1 : ℝ) else 0 := by
  rw [signedAdjMatrix_apply]
  split_ifs with h
  · rcases Int.units_eq_one_or (σ.get u v h) with hu | hu <;> simp [hu]
  · simp

private lemma abs_eigenvalue_le_of_mulVec {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (σ : G.EdgeLabeling ℤˣ) {x : V → ℝ} (hx : x ≠ 0) {μ : ℝ}
    (hmul : signedAdjMatrix ℝ σ *ᵥ x = μ • x) : |μ| ≤ (r : ℝ) := by
  have hne : (Finset.univ : Finset V).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hempty
    exact hx (funext fun v ↦ hempty.elim v)
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ |x v|) hne
  have hxi_pos : 0 < |x i| := by
    rw [abs_pos]
    intro hzero
    exact hx (funext fun v ↦ abs_nonpos_iff.mp ((himax v (Finset.mem_univ v)).trans_eq
      (by simp [hzero])))
  have hi_eq : μ * x i = ∑ j : V, signedAdjMatrix ℝ σ i j * x j := by
    simpa [Matrix.mulVec, dotProduct] using (congr_fun hmul i).symm
  have hcnt : (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) = (r : ℝ) := by
    rw [Finset.sum_boole, ← hreg i, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    exact congrArg Finset.card (Finset.ext fun j ↦ by simp [SimpleGraph.mem_neighborFinset])
  have hbound : |μ| * |x i| ≤ (r : ℝ) * |x i| := by
    calc
      |μ| * |x i| = |μ * x i| := (abs_mul μ (x i)).symm
      _ = |∑ j : V, signedAdjMatrix ℝ σ i j * x j| := by rw [hi_eq]
      _ ≤ ∑ j : V, |signedAdjMatrix ℝ σ i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * |x j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_signedAdjMatrix_entry_le]
      _ ≤ ∑ j : V, (if G.Adj i j then (1 : ℝ) else 0) * |x i| :=
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · simpa using himax j (Finset.mem_univ j)
          · simp
      _ = (∑ j : V, if G.Adj i j then (1 : ℝ) else 0) * |x i| := (Finset.sum_mul _ _ _).symm
      _ = (r : ℝ) * |x i| := by rw [hcnt]
  exact le_of_mul_le_mul_right hbound hxi_pos

/-- Every real eigenvalue `μ` in the spectrum of an `r`-regular signed graph `(G, σ)` satisfies
`|μ| ≤ r`. -/
theorem abs_mem_spectrum_le_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (σ : G.EdgeLabeling ℤˣ) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (signedAdjMatrix ℝ σ)) :
    |μ| ≤ (r : ℝ) := by
  let hA := isHermitian_signedAdjMatrix_real σ
  rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨v, rfl⟩ := hμ
  have hv_ne : (⇑(hA.eigenvectorBasis v) : V → ℝ) ≠ 0 := by
    intro h0
    have hnorm : ‖(hA.eigenvectorBasis v : EuclideanSpace ℝ V)‖ = 1 :=
      hA.eigenvectorBasis.orthonormal.1 v
    have hvec : (hA.eigenvectorBasis v : EuclideanSpace ℝ V) = 0 := by ext i; exact congr_fun h0 i
    rw [hvec, norm_zero] at hnorm
    norm_num at hnorm
  exact abs_eigenvalue_le_of_mulVec hreg σ hv_ne (hA.mulVec_eigenvectorBasis v)

/-- Every ordered eigenvalue `hA.eigenvalues₀ i` of an `r`-regular signed graph `(G, σ)`
satisfies `|hA.eigenvalues₀ i| ≤ r`. -/
theorem abs_eigenvalue_le_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (σ : G.EdgeLabeling ℤˣ) (i : Fin (Fintype.card V)) :
    |(isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i| ≤ (r : ℝ) := by
  let hA := isHermitian_signedAdjMatrix_real σ
  let v := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  have hv : hA.eigenvalues₀ i = hA.eigenvalues v := by simp [Matrix.IsHermitian.eigenvalues, v]
  rw [hv]
  exact abs_mem_spectrum_le_of_isRegularOfDegree hreg σ (hA.eigenvalues_mem_spectrum_real v)

private lemma rayleigh_sandwich_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (y : V → ℝ) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * (y ⬝ᵥ y) ≤
      y ⬝ᵥ (A *ᵥ y) ∧
    y ⬝ᵥ (A *ᵥ y) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * (y ⬝ᵥ y) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let z : V → ℝ := Uᵀ *ᵥ y
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hzz : z ⬝ᵥ z = y ⬝ᵥ y := by
    calc
      z ⬝ᵥ z = (y ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ y) := by simp [z, Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ y)) := (Matrix.dotProduct_mulVec y U _).symm
      _ = y ⬝ᵥ ((U * Uᵀ) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ y := by rw [hU, Matrix.one_mulVec]
  have hyAy : y ⬝ᵥ (A *ᵥ y) = ∑ i : V, hA.eigenvalues i * (z i) ^ 2 := by
    calc
      y ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ y) := by
        conv_lhs => rw [hspec]
      _ = (y ᵥ* U) ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ z) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = z ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ z) := by rw [← Matrix.mulVec_transpose]
      _ = ∑ i : V, hA.eigenvalues i * (z i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  let lmin := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let lmax := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hbounds : ∀ i : V, lmin ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ lmax := fun i ↦ by
    let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm i
    exact ⟨hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt k.2),
      hA.eigenvalues₀_antitone (Nat.zero_le k.1)⟩
  rw [hyAy, ← hzz, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (hbounds i).1 (sq_nonneg (z i)),
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (hbounds i).2 (sq_nonneg (z i))⟩

/-- In any nonempty `r`-regular signed graph with `r ≥ 1`, the least eigenvalue satisfies
$\lambda_n \le -1$ and the greatest eigenvalue satisfies $1 \le \lambda_1$. -/
theorem min_eigenvalue_le_neg_one_and_one_le_max_eigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 1 ≤ r) (σ : G.EdgeLabeling ℤˣ) :
    (isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ -1 ∧
      1 ≤ (isHermitian_signedAdjMatrix_real σ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hA := isHermitian_signedAdjMatrix_real σ
  let A := signedAdjMatrix ℝ σ
  let u : V := Classical.arbitrary V
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (by rw [SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := u), hreg u]; exact hr)
  have huv : G.Adj u v := (SimpleGraph.mem_neighborFinset G u v).mp hv
  have hne : u ≠ v := G.ne_of_adj huv
  let s : ℝ := ((σ.get u v huv : ℤ) : ℝ)
  have hs_sq : s * s = 1 := by
    rcases Int.units_eq_one_or (σ.get u v huv) with h | h <;> simp [s, h]
  have hAu : A u u = 0 := by simp [A, signedAdjMatrix_apply]
  have hAv : A v v = 0 := by simp [A, signedAdjMatrix_apply]
  have hAuv : A u v = s := by simp [A, signedAdjMatrix_apply, huv, s]
  have hAvu : A v u = s := ((isSymm_signedAdjMatrix ℝ σ).apply u v).trans hAuv
  let xp : V → ℝ := Pi.single u (1 : ℝ) + Pi.single v s
  let xm : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v s
  have hxp_at_u : xp u = 1 := by simp [xp, hne.symm]
  have hxp_at_v : xp v = s := by simp [xp, hne]
  have hxp_other : ∀ w : V, w ≠ u → w ≠ v → xp w = 0 := fun w hwu hwv ↦ by
    simp [xp, hwu, hwv]
  have hxm_at_u : xm u = 1 := by simp [xm, hne.symm]
  have hxm_at_v : xm v = -s := by simp [xm, hne]
  have hxm_other : ∀ w : V, w ≠ u → w ≠ v → xm w = 0 := fun w hwu hwv ↦ by
    simp [xm, hwu, hwv]
  have hsum_two : ∀ f : V → ℝ, (∀ w, w ≠ u → w ≠ v → f w = 0) →
      ∑ w : V, f w = f u + f v := fun f hf ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)]
    have hz : ∑ w ∈ (Finset.univ.erase u).erase v, f w = 0 := Finset.sum_eq_zero fun w hw ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hw
      exact hf w hw.2.1 hw.1
    rw [hz, add_zero]
  have hxp_norm : xp ⬝ᵥ xp = 2 := by
    rw [dotProduct, hsum_two _ fun w h1 h2 ↦ by simp [hxp_other w h1 h2], hxp_at_u, hxp_at_v,
      mul_one, hs_sq]; norm_num
  have hxm_norm : xm ⬝ᵥ xm = 2 := by
    rw [dotProduct, hsum_two _ fun w h1 h2 ↦ by simp [hxm_other w h1 h2], hxm_at_u, hxm_at_v,
      mul_one, neg_mul_neg, hs_sq]; norm_num
  have hxp_quad : xp ⬝ᵥ (A *ᵥ xp) = 2 := by
    have hmul : ∀ w : V, (A *ᵥ xp) w = A w u + s * A w v := fun w ↦ by
      rw [Matrix.mulVec, dotProduct, hsum_two _ fun z h1 h2 ↦ by simp [hxp_other z h1 h2],
        hxp_at_u, hxp_at_v, mul_one, mul_comm (A w v) s]
    rw [dotProduct, hsum_two _ fun w h1 h2 ↦ by simp [hxp_other w h1 h2], hxp_at_u, hxp_at_v,
      hmul u, hmul v, hAu, hAuv, hAvu, hAv]
    linarith [hs_sq]
  have hxm_quad : xm ⬝ᵥ (A *ᵥ xm) = -2 := by
    have hmul : ∀ w : V, (A *ᵥ xm) w = A w u - s * A w v := fun w ↦ by
      rw [Matrix.mulVec, dotProduct, hsum_two _ fun z h1 h2 ↦ by simp [hxm_other z h1 h2],
        hxm_at_u, hxm_at_v, mul_one]
      ring
    rw [dotProduct, hsum_two _ fun w h1 h2 ↦ by simp [hxm_other w h1 h2], hxm_at_u, hxm_at_v,
      hmul u, hmul v, hAu, hAuv, hAvu, hAv]
    linarith [hs_sq]
  have hp := rayleigh_sandwich_of_isHermitian hA xp
  have hm := rayleigh_sandwich_of_isHermitian hA xm
  rw [hxp_norm, hxp_quad] at hp
  rw [hxm_norm, hxm_quad] at hm
  exact ⟨by linarith [hm.1], by linarith [hp.2]⟩

/-- Handshaking inequality for `r`-regular graphs with `r ≥ 2`: `#V ≤ #E(G)`. -/
theorem card_vertices_le_card_edges_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (hr : 2 ≤ r) : Fintype.card V ≤ G.edgeFinset.card := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ _ : V, r = 2 * G.edgeFinset.card := by simpa [hreg _] using hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hdeg
  nlinarith

/-- Real multiplicity identity `(m - n : ℝ) = (r / 2 - 1) * n` for `r`-regular graphs with
`r ≥ 2`. -/
theorem card_edges_sub_card_vertices_cast {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    ((G.edgeFinset.card - Fintype.card V : ℕ) : ℝ) = ((r : ℝ) / 2 - 1) * Fintype.card V := by
  have hle := card_vertices_le_card_edges_of_isRegularOfDegree hreg hr
  have hdeg : Fintype.card V * r = 2 * G.edgeFinset.card := by
    simpa [hreg _, Finset.sum_const, smul_eq_mul] using G.sum_degrees_eq_twice_card_edges
  have hdeg_r : (Fintype.card V : ℝ) * (r : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hdeg
  rw [Nat.cast_sub hle]
  linarith

end EigenvalueFormulasAndBounds

/-! ### 2. Characteristic Polynomials and Spectra of Total Signed Graphs -/

section Theorem41

private lemma card_edgeSet_eq_card_edgeFinset {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] :
    Fintype.card G.edgeSet = G.edgeFinset.card := by
  classical
  have h1 : Fintype.card G.edgeSet = Fintype.card (G.edgeSet : Set (Sym2 V)) :=
    Fintype.card_congr (Equiv.refl G.edgeSet)
  rw [h1, ← Set.toFinset_card (G.edgeSet : Set (Sym2 V))]
  exact congrArg Finset.card (Finset.ext fun e ↦ by simp)

private lemma incMatrix_mul_transpose_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    η.incMatrix ℝ * (η.incMatrix ℝ)ᵀ =
      (r : ℝ) • (1 : Matrix V V ℝ) - signedAdjMatrix ℝ σ := by
  rw [η.incMatrix_mul_transpose_eq_signedLapMatrix ℝ, signedLapMatrix_def]
  have hdeg : G.degMatrix ℝ = (r : ℝ) • (1 : Matrix V V ℝ) := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.degMatrix, hreg u]
    · simp [SimpleGraph.degMatrix, huv]
  rw [hdeg]

private lemma scalar_eq_smul_one {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R] (c : R) :
    Matrix.scalar α c = c • (1 : Matrix α α R) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

private lemma poly_factor_comb {r : ℕ} {lam : ℝ} (hdisc : 0 ≤ (r : ℝ) ^ 2 - 4 * lam + 4) :
    Polynomial.C lam ^ 2 + (Polynomial.C 3 - 2 * Polynomial.X - Polynomial.C (r : ℝ)) *
      Polynomial.C lam + (Polynomial.X ^ 2 + Polynomial.C ((r : ℝ) - 2) * Polynomial.X -
      Polynomial.C (r : ℝ)) =
      (Polynomial.X - Polynomial.C (combTotalEigPlus r lam)) *
        (Polynomial.X - Polynomial.C (combTotalEigMinus r lam)) := by
  rw [combTotalEigPlus_def, combTotalEigMinus_def]
  set s := Real.sqrt ((r : ℝ) ^ 2 - 4 * lam + 4)
  have hs2 : s * s = (r : ℝ) ^ 2 - 4 * lam + 4 := Real.mul_self_sqrt hdisc
  have hlin : (2 + 2 * lam - (r : ℝ) + s) / 2 + (2 + 2 * lam - (r : ℝ) - s) / 2 =
      2 + 2 * lam - (r : ℝ) := by ring
  have hconst : ((2 + 2 * lam - (r : ℝ) + s) / 2) * ((2 + 2 * lam - (r : ℝ) - s) / 2) =
      lam ^ 2 + (3 - (r : ℝ)) * lam - (r : ℝ) := by
    calc
      ((2 + 2 * lam - (r : ℝ) + s) / 2) * ((2 + 2 * lam - (r : ℝ) - s) / 2)
        = ((2 + 2 * lam - (r : ℝ)) ^ 2 - s * s) / 4 := by ring
      _ = ((2 + 2 * lam - (r : ℝ)) ^ 2 - ((r : ℝ) ^ 2 - 4 * lam + 4)) / 4 := by rw [hs2]
      _ = lam ^ 2 + (3 - (r : ℝ)) * lam - (r : ℝ) := by ring
  have hprod :
      (Polynomial.X - Polynomial.C ((2 + 2 * lam - (r : ℝ) + s) / 2)) *
          (Polynomial.X - Polynomial.C ((2 + 2 * lam - (r : ℝ) - s) / 2)) =
        Polynomial.X ^ 2 - Polynomial.C (2 + 2 * lam - (r : ℝ)) * Polynomial.X +
          Polynomial.C (lam ^ 2 + (3 - (r : ℝ)) * lam - (r : ℝ)) := by
    rw [← hlin, ← hconst, map_add, map_mul]; ring
  rw [hprod]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma poly_factor_spec {r : ℕ} (lam : ℝ) :
    -(Polynomial.C lam) ^ 2 + Polynomial.C ((r : ℝ) - 1) * Polynomial.C lam +
      (Polynomial.X ^ 2 + Polynomial.C (2 - (r : ℝ)) * Polynomial.X - Polynomial.C (r : ℝ)) =
      (Polynomial.X - Polynomial.C (specTotalEigPlus r lam)) *
        (Polynomial.X - Polynomial.C (specTotalEigMinus r lam)) := by
  rw [specTotalEigPlus_def, specTotalEigMinus_def]
  have hdisc : 0 ≤ ((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1) := by
    have hid : ((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1) =
        (2 * lam - ((r : ℝ) - 1)) ^ 2 + (2 * (r : ℝ) + 3) := by ring
    rw [hid]; positivity
  set s := Real.sqrt (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))
  have hs2 : s * s = ((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1) := Real.mul_self_sqrt hdisc
  have hlin : ((r : ℝ) - 2 + s) / 2 + ((r : ℝ) - 2 - s) / 2 = (r : ℝ) - 2 := by ring
  have hconst : (((r : ℝ) - 2 + s) / 2) * (((r : ℝ) - 2 - s) / 2) =
      -(lam ^ 2) + ((r : ℝ) - 1) * lam - (r : ℝ) := by
    calc
      (((r : ℝ) - 2 + s) / 2) * (((r : ℝ) - 2 - s) / 2)
        = (((r : ℝ) - 2) ^ 2 - s * s) / 4 := by ring
      _ = (((r : ℝ) - 2) ^ 2 - (((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1))) / 4 := by rw [hs2]
      _ = -(lam ^ 2) + ((r : ℝ) - 1) * lam - (r : ℝ) := by ring
  have hprod :
      (Polynomial.X - Polynomial.C (((r : ℝ) - 2 + s) / 2)) *
          (Polynomial.X - Polynomial.C (((r : ℝ) - 2 - s) / 2)) =
        Polynomial.X ^ 2 - Polynomial.C ((r : ℝ) - 2) * Polynomial.X +
          Polynomial.C (-(lam ^ 2) + ((r : ℝ) - 1) * lam - (r : ℝ)) := by
    rw [← hlin, ← hconst, map_add, map_mul]; ring
  rw [hprod]
  simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma det_poly_quad_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (a p q : ℝ[X]) :
    (a • (A.map Polynomial.C) ^ 2 + p • (A.map Polynomial.C) +
        q • (1 : Matrix V V ℝ[X])).det =
      ∏ i : Fin (Fintype.card V),
        (a * Polynomial.C (hA.eigenvalues₀ i) ^ 2 + p * Polynomial.C (hA.eigenvalues₀ i) + q) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUT : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  let Uc : Matrix V V ℝ[X] := U.map Polynomial.C
  let UcT : Matrix V V ℝ[X] := Uᵀ.map Polynomial.C
  let D : Matrix V V ℝ[X] := Matrix.diagonal (fun v ↦ Polynomial.C (hA.eigenvalues v))
  have hUcT : UcT * Uc = 1 := by
    rw [← Matrix.map_mul, hUT, Matrix.map_one (Polynomial.C : ℝ →+* ℝ[X]) (map_zero _) (map_one _)]
  have hUc_mul : Uc * UcT = 1 := by
    rw [← Matrix.map_mul, hU, Matrix.map_one (Polynomial.C : ℝ →+* ℝ[X]) (map_zero _) (map_one _)]
  have hAc : A.map Polynomial.C = Uc * D * UcT := by
    rw [hspec, Matrix.map_mul, Matrix.map_mul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hAc_sq : (A.map Polynomial.C) ^ 2 = Uc * D ^ 2 * UcT := by
    rw [pow_two, hAc, pow_two]
    calc
      (Uc * D * UcT) * (Uc * D * UcT) = Uc * D * (UcT * Uc) * D * UcT := by
        simp only [Matrix.mul_assoc]
      _ = Uc * (D * D) * UcT := by rw [hUcT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  let Dm : Matrix V V ℝ[X] :=
    Matrix.diagonal fun v ↦
      a * Polynomial.C (hA.eigenvalues v) ^ 2 + p * Polynomial.C (hA.eigenvalues v) + q
  have hdiag_eq : a • D ^ 2 + p • D + q • (1 : Matrix V V ℝ[X]) = Dm := by
    rw [pow_two, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dm, pow_two]
    · simp [D, Dm, hij]
  have hconj : a • (A.map Polynomial.C) ^ 2 + p • (A.map Polynomial.C) +
      q • (1 : Matrix V V ℝ[X]) = Uc * Dm * UcT := by
    calc
      a • (A.map Polynomial.C) ^ 2 + p • (A.map Polynomial.C) + q • (1 : Matrix V V ℝ[X])
        = a • (Uc * D ^ 2 * UcT) + p • (Uc * D * UcT) +
            q • (Uc * (1 : Matrix V V ℝ[X]) * UcT) := by rw [hAc_sq, hAc, Matrix.mul_one, hUc_mul]
      _ = Uc * (a • D ^ 2 + p • D + q • (1 : Matrix V V ℝ[X])) * UcT := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = Uc * Dm * UcT := by rw [hdiag_eq]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  calc
    Uc.det * Dm.det * UcT.det = Dm.det * (Uc * UcT).det := by rw [Matrix.det_mul]; ring
    _ = Dm.det := by rw [hUc_mul, Matrix.det_one, mul_one]
    _ = ∏ v : V, (a * Polynomial.C (hA.eigenvalues v) ^ 2 +
          p * Polynomial.C (hA.eigenvalues v) + q) := by simp [Dm, Matrix.det_diagonal]
    _ = ∏ i : Fin (Fintype.card V), (a * Polynomial.C (hA.eigenvalues₀ i) ^ 2 +
          p * Polynomial.C (hA.eigenvalues₀ i) + q) := by
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      exact (Fintype.prod_equiv e _ _ fun i ↦ by simp [Matrix.IsHermitian.eigenvalues, e]).symm

private lemma charpoly_fromBlocks_inc_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) {σ : G.EdgeLabeling ℤˣ}
    (η : Orientation σ) (s : ℝ) (hs : s * s = 1) (M : Matrix G.edgeSet G.edgeSet ℝ)
    (hM : M = (2 * s : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
      s • ((η.incMatrix ℝ)ᵀ * η.incMatrix ℝ)) :
    (Matrix.fromBlocks (signedAdjMatrix ℝ σ) (η.incMatrix ℝ) (η.incMatrix ℝ)ᵀ M).charpoly =
      (Polynomial.X - Polynomial.C (2 * s)) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.C s * Polynomial.C ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) ^ 2 +
            (Polynomial.C (2 * s + 1 - s * (r : ℝ)) - Polynomial.C (1 + s) * Polynomial.X) *
              Polynomial.C ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) +
            (Polynomial.X ^ 2 + Polynomial.C (s * ((r : ℝ) - 2)) * Polynomial.X -
              Polynomial.C (r : ℝ))) := by
  let A := signedAdjMatrix ℝ σ
  let B := η.incMatrix ℝ
  let Ac : Matrix V V ℝ[X] := A.map Polynomial.C
  let Bc : Matrix V G.edgeSet ℝ[X] := B.map Polynomial.C
  let BcT : Matrix G.edgeSet V ℝ[X] := Bcᵀ
  have hBBT_real : B * Bᵀ = (r : ℝ) • (1 : Matrix V V ℝ) - A := by
    convert incMatrix_mul_transpose_of_isRegularOfDegree hreg η
  have hBBT : Bc * BcT = Polynomial.C (r : ℝ) • (1 : Matrix V V ℝ[X]) - Ac := by
    refine Matrix.ext fun u v ↦ ?_
    have huv := congrArg Polynomial.C (congrFun (congrFun hBBT_real u) v)
    simpa [Bc, BcT, Ac, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, map_sub, map_mul, map_sum, apply_ite Polynomial.C] using huv
  have hMmap : M.map (Polynomial.C : ℝ →+* ℝ[X]) =
      Polynomial.C (2 * s) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) -
        Polynomial.C s • (BcT * Bc) := by
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrArg Polynomial.C (congrFun (congrFun hM i) j)
    simpa [Bc, BcT, B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.one_apply, map_sub, map_mul, map_sum, apply_ite Polynomial.C] using hij
  have hMC : (Matrix.fromBlocks A B Bᵀ M).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - Ac) (-Bc) (-BcT)
        ((Polynomial.X - Polynomial.C (2 * s)) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X]) +
          Polynomial.C s • (BcT * Bc)) := by
    rw [Matrix.charmatrix_fromBlocks]
    congr 1
    · rw [Matrix.charmatrix, scalar_eq_smul_one]; rfl
    · change Matrix.scalar G.edgeSet Polynomial.X -
          (Polynomial.C : ℝ →+* ℝ[X]).mapMatrix M = _
      rw [scalar_eq_smul_one, RingHom.mapMatrix_apply, hMmap, sub_smul]
      abel
  have hss : Polynomial.C s * Polynomial.C s = 1 := by rw [← map_mul, hs, map_one]
  let L : Matrix (V ⊕ G.edgeSet) (V ⊕ G.edgeSet) ℝ[X] :=
    Matrix.fromBlocks 1 0 (Polynomial.C s • BcT) 1
  let Q : Matrix G.edgeSet V ℝ[X] :=
    BcT * ((Polynomial.X - Polynomial.C s) • (1 : Matrix V V ℝ[X]) - Ac)
  let R : Matrix (V ⊕ G.edgeSet) (V ⊕ G.edgeSet) ℝ[X] :=
    Matrix.fromBlocks ((Polynomial.X - Polynomial.C (2 * s)) • (1 : Matrix V V ℝ[X])) 0
      (-(Polynomial.C s • Q)) 1
  let P : Matrix V V ℝ[X] :=
    Polynomial.C s • Ac ^ 2 +
      (Polynomial.C (2 * s + 1 - s * (r : ℝ)) - Polynomial.C (1 + s) * Polynomial.X) • Ac +
      (Polynomial.X ^ 2 + Polynomial.C (s * ((r : ℝ) - 2)) * Polynomial.X -
        Polynomial.C (r : ℝ)) • 1
  have hLM : L * (Matrix.fromBlocks A B Bᵀ M).charmatrix =
      Matrix.fromBlocks ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - Ac) (-Bc)
        (Polynomial.C s • Q)
        ((Polynomial.X - Polynomial.C (2 * s)) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X])) := by
    rw [hMC]
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero]
    congr 1
    · rw [Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      calc
        Polynomial.C s • ((Polynomial.X : ℝ[X]) • BcT - BcT * Ac) + -BcT
          = Polynomial.C s • ((Polynomial.X : ℝ[X]) • BcT - BcT * Ac) -
              (Polynomial.C s * Polynomial.C s) • BcT := by rw [hss, one_smul]; abel
        _ = Polynomial.C s • ((Polynomial.X : ℝ[X]) • BcT - BcT * Ac - Polynomial.C s • BcT) := by
            rw [mul_smul, ← smul_sub]
        _ = Polynomial.C s • Q := by
            simp only [Q, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_smul]
            congr 1; abel
    · simp [Matrix.smul_mul, Matrix.mul_neg]
  have hLMR : L * (Matrix.fromBlocks A B Bᵀ M).charmatrix * R =
      Matrix.fromBlocks P (-Bc) 0
        ((Polynomial.X - Polynomial.C (2 * s)) • (1 : Matrix G.edgeSet G.edgeSet ℝ[X])) := by
    rw [hLM]
    simp only [R, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one]
      dsimp only [Q]
      rw [← Matrix.mul_assoc, hBBT]
      have hterm1 : (Polynomial.X - Polynomial.C (2 * s)) •
          ((Polynomial.X : ℝ[X]) • (1 : Matrix V V ℝ[X]) - Ac) =
          (Polynomial.X * (Polynomial.X - Polynomial.C (2 * s))) • (1 : Matrix V V ℝ[X]) -
            (Polynomial.X - Polynomial.C (2 * s)) • Ac := by
        rw [smul_sub, smul_smul, mul_comm]
      have hterm2 : (Polynomial.C (r : ℝ) • (1 : Matrix V V ℝ[X]) - Ac) *
          ((Polynomial.X - Polynomial.C s) • (1 : Matrix V V ℝ[X]) - Ac) =
          Ac ^ 2 - (Polynomial.C (r : ℝ) + (Polynomial.X - Polynomial.C s)) • Ac +
            (Polynomial.C (r : ℝ) * (Polynomial.X - Polynomial.C s)) •
              (1 : Matrix V V ℝ[X]) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, pow_two, add_smul]
        rw [mul_comm (Polynomial.X - Polynomial.C s) (Polynomial.C (r : ℝ))]
        simp only [sub_eq_add_neg]
        abel
      rw [hterm1, hterm2, smul_add, smul_sub, ← smul_assoc, ← smul_assoc]
      have hc2 : Polynomial.C s * -(Polynomial.C (r : ℝ) + (Polynomial.X - Polynomial.C s)) -
          (Polynomial.X - Polynomial.C (2 * s)) =
          Polynomial.C (2 * s + 1 - s * (r : ℝ)) - Polynomial.C (1 + s) * Polynomial.X := by
        have h1 : Polynomial.C s * Polynomial.C s = 1 := hss
        simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
        linear_combination h1
      have hc0 : Polynomial.X * (Polynomial.X - Polynomial.C (2 * s)) +
          Polynomial.C s * (Polynomial.C (r : ℝ) * (Polynomial.X - Polynomial.C s)) =
          Polynomial.X ^ 2 + Polynomial.C (s * ((r : ℝ) - 2)) * Polynomial.X -
            Polynomial.C (r : ℝ) := by
        have h1 : Polynomial.C s * Polynomial.C s = 1 := hss
        simp only [map_sub, map_mul, map_ofNat]
        linear_combination -Polynomial.C (r : ℝ) * h1
      calc
        (Polynomial.X * (Polynomial.X - Polynomial.C (2 * s))) • (1 : Matrix V V ℝ[X]) -
            (Polynomial.X - Polynomial.C (2 * s)) • Ac +
            (Polynomial.C s • Ac ^ 2 -
              (Polynomial.C s * (Polynomial.C (r : ℝ) + (Polynomial.X - Polynomial.C s))) • Ac +
              (Polynomial.C s * (Polynomial.C (r : ℝ) * (Polynomial.X - Polynomial.C s))) •
                (1 : Matrix V V ℝ[X]))
          = Polynomial.C s • Ac ^ 2 +
              ((Polynomial.C s * -(Polynomial.C (r : ℝ) + (Polynomial.X - Polynomial.C s)) -
                (Polynomial.X - Polynomial.C (2 * s))) • Ac) +
              ((Polynomial.X * (Polynomial.X - Polynomial.C (2 * s)) +
                Polynomial.C s * (Polynomial.C (r : ℝ) * (Polynomial.X - Polynomial.C s))) •
                (1 : Matrix V V ℝ[X])) := by
            simp only [sub_eq_add_neg, add_smul, neg_smul, mul_neg]
            abel
        _ = P := by rw [hc2, hc0]
    · simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      rw [smul_comm (Polynomial.C s) (Polynomial.X - Polynomial.C (2 * s)) Q, add_neg_cancel]
  have hdet_L : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hdet_R : R.det = (Polynomial.X - Polynomial.C (2 * s)) ^ Fintype.card V := by
    simp [R]
  have hdet_eq : (Polynomial.X - Polynomial.C (2 * s)) ^ Fintype.card V *
      (Matrix.fromBlocks A B Bᵀ M).charpoly =
      P.det * (Polynomial.X - Polynomial.C (2 * s)) ^ G.edgeFinset.card := by
    have h := congrArg Matrix.det hLMR
    rw [Matrix.det_mul, Matrix.det_mul, hdet_L, hdet_R, one_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      card_edgeSet_eq_card_edgeFinset] at h
    simpa [Matrix.charpoly, mul_comm] using h
  have hle : Fintype.card V ≤ G.edgeFinset.card := by
    convert card_vertices_le_card_edges_of_isRegularOfDegree hreg hr
  have hpow : (Polynomial.X - Polynomial.C (2 * s)) ^ G.edgeFinset.card =
      (Polynomial.X - Polynomial.C (2 * s)) ^ Fintype.card V *
        (Polynomial.X - Polynomial.C (2 * s)) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow] at hdet_eq
  have hnz : (Polynomial.X - Polynomial.C (2 * s)) ^ Fintype.card V ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hchar : (Matrix.fromBlocks A B Bᵀ M).charpoly =
      (Polynomial.X - Polynomial.C (2 * s)) ^ (G.edgeFinset.card - Fintype.card V) * P.det := by
    apply mul_left_cancel₀ hnz
    rw [hdet_eq]
    ring
  rw [hchar]
  congr 1
  exact det_poly_quad_of_isHermitian (isHermitian_signedAdjMatrix_real σ) (Polynomial.C s)
    (Polynomial.C (2 * s + 1 - s * (r : ℝ)) - Polynomial.C (1 + s) * Polynomial.X)
    (Polynomial.X ^ 2 + Polynomial.C (s * ((r : ℝ) - 2)) * Polynomial.X - Polynomial.C (r : ℝ))

/-- Characteristic polynomial of the combinatorial total signed graph $\mathcal{T}_C(\Sigma_\eta)$
for an `r`-regular signed graph ($r \ge 2$). -/
theorem charpoly_combTotalSignOf_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (combTotalSignOf η)).charpoly =
      (Polynomial.X - Polynomial.C 2) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X - Polynomial.C
              (combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i))) *
            (Polynomial.X - Polynomial.C
              (combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) := by
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel _
  rw [signedAdjMatrix_combTotalSignOf]
  have hM : signedAdjMatrix ℝ (combLineSignOf η) =
      (2 * 1 : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
        (1 : ℝ) • ((η.incMatrix ℝ)ᵀ * η.incMatrix ℝ) := by
    rw [signedAdjMatrix_combLineSignOf, mul_one, one_smul]
  have hbase := charpoly_fromBlocks_inc_eq hreg hr η 1 (mul_one 1) _ hM
  simp only [mul_one, one_mul, map_one, map_ofNat] at hbase
  rw [hbase]
  refine congr_arg₂ (· * ·) (by simp only [map_ofNat]) (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hle_r : (isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i ≤ (r : ℝ) :=
    (abs_le.mp (abs_eigenvalue_le_of_isRegularOfDegree hreg σ i)).2
  have hdisc : 0 ≤ (r : ℝ) ^ 2 -
      4 * (isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i + 4 := by
    nlinarith [sq_nonneg ((r : ℝ) - 2)]
  rw [← poly_factor_comb hdisc]
  simp only [map_sub, map_add, map_one, map_ofNat, map_natCast]
  ring

/-- Characteristic polynomial of the spectral total signed graph $\mathcal{T}_S(\Sigma_\eta)$ for
an `r`-regular signed graph ($r \ge 2$). -/
theorem charpoly_specTotalSignOf_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalSignOf η)).charpoly =
      (Polynomial.X + Polynomial.C 2) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X - Polynomial.C
              (specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i))) *
            (Polynomial.X - Polynomial.C
              (specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) := by
  let _ : DecidableRel G.lineGraph.Adj := Classical.decRel _
  rw [signedAdjMatrix_specTotalSignOf]
  have hM : signedAdjMatrix ℝ (specLineSignOf η) =
      (2 * (-1) : ℝ) • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
        (-1 : ℝ) • ((η.incMatrix ℝ)ᵀ * η.incMatrix ℝ) := by
    rw [signedAdjMatrix_specLineSignOf, neg_one_smul, sub_neg_eq_add]
    ext i j; simp [sub_eq_add_neg]; ring
  have hbase := charpoly_fromBlocks_inc_eq hreg hr η (-1) (by norm_num) _ hM
  rw [hbase]
  refine congr_arg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ ↦ ?_)
  · simp [show (2 : ℝ) * -1 = -2 by norm_num, map_neg, sub_neg_eq_add]
  · rw [← poly_factor_spec (r := r) ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)]
    simp only [map_neg, map_sub, map_add, map_mul, map_one, map_ofNat, map_natCast]
    ring

private lemma roots_prod_X_sub_C_fin {n : ℕ} (f : Fin n → ℝ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Finset.prod_eq_multiset_prod,
    show (Finset.univ.val.map fun i ↦ Polynomial.X - Polynomial.C (f i)) =
      (Finset.univ.val.map f).map (fun r : ℝ ↦ Polynomial.X - Polynomial.C r) from by
        simp [Function.comp_def],
    Polynomial.roots_multiset_prod_X_sub_C]

/-- Multiset of characteristic roots of $\mathcal{T}_C(\Sigma_\eta)$ for an `r`-regular signed
graph ($r \ge 2$). -/
theorem roots_charpoly_combTotalSignOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (combTotalSignOf η)).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (2 : ℝ) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) := by
  rw [charpoly_combTotalSignOf_eq hreg hr η, Finset.prod_mul_distrib]
  have h1 : (Polynomial.X - Polynomial.C (2 : ℝ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 2)
  have h2 : (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C
      (combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have h3 : (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C
      (combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero h2 h3)),
    Polynomial.roots_mul (mul_ne_zero h2 h3),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod_X_sub_C_fin, roots_prod_X_sub_C_fin, add_assoc]

/-- Multiset of characteristic roots of $\mathcal{T}_S(\Sigma_\eta)$ for an `r`-regular signed
graph ($r \ge 2$). -/
theorem roots_charpoly_specTotalSignOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) :
    (signedAdjMatrix ℝ (specTotalSignOf η)).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-2 : ℝ) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) := by
  rw [charpoly_specTotalSignOf_eq hreg hr η, Finset.prod_mul_distrib]
  have hadd : Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [sub_neg_eq_add]
  rw [hadd]
  have h1 : (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (-2))
  have h2 : (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C
      (specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have h3 : (∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C
      (specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero h1 (mul_ne_zero h2 h3)),
    Polynomial.roots_mul (mul_ne_zero h2 h3),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod_X_sub_C_fin, roots_prod_X_sub_C_fin, add_assoc]

private lemma card_vertices_lt_card_edges_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    0 < G.edgeFinset.card - Fintype.card V ↔ 2 < r ∧ Nonempty V := by
  have hcard_eq : G.edgeFinset.card = Fintype.card G.edgeSet :=
    card_edgeSet_eq_card_edgeFinset.symm
  have hcard_eq' :
      (@SimpleGraph.edgeFinset V G G.fintypeEdgeSet).card = Fintype.card G.edgeSet := by
    convert (@card_edgeSet_eq_card_edgeFinset V G G.fintypeEdgeSet).symm
  have hdeg : Fintype.card V * r = 2 * G.edgeFinset.card := by
    rw [hcard_eq, ← hcard_eq']
    simpa [hreg _, Finset.sum_const, smul_eq_mul] using G.sum_degrees_eq_twice_card_edges
  constructor
  · intro hpos
    have hlt : Fintype.card V < G.edgeFinset.card := Nat.sub_pos_iff_lt.mp hpos
    have hne : 0 < Fintype.card V := by
      by_contra hz
      have h0 : Fintype.card V = 0 := by omega
      rw [h0, zero_mul] at hdeg
      omega
    have hr2 : 2 < r := by
      by_contra hle
      have hr_eq : r = 2 := by omega
      rw [hr_eq] at hdeg
      omega
    exact ⟨hr2, Fintype.card_pos_iff.mp hne⟩
  · rintro ⟨hr2, hne⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hlt : Fintype.card V < G.edgeFinset.card := by nlinarith
    omega

/-- Spectrum membership characterization for $\mathcal{T}_C(\Sigma_\eta)$ on an `r`-regular
signed graph ($r \ge 2$). -/
theorem mem_spectrum_combTotalSignOf_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (μ : ℝ) :
    μ ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSignOf η)) ↔
      (2 < r ∧ Nonempty V ∧ μ = 2) ∨
        ∃ i : Fin (Fintype.card V),
          μ = combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) ∨
            μ = combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    roots_charpoly_combTotalSignOf hreg hr η]
  have hne0 : (G.edgeFinset.card - Fintype.card V ≠ 0) ↔ 2 < r ∧ Nonempty V :=
    Nat.pos_iff_ne_zero.symm.trans (card_vertices_lt_card_edges_iff hreg hr)
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map,
    Finset.mem_val, Finset.mem_univ, true_and, hne0, or_assoc]
  constructor
  · rintro (⟨⟨hr2, hne⟩, rfl⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨hr2, hne, rfl⟩
    · exact Or.inr ⟨i, Or.inl hi.symm⟩
    · exact Or.inr ⟨i, Or.inr hi.symm⟩
  · rintro (⟨hr2, hne, rfl⟩ | ⟨i, hi | hi⟩)
    · exact Or.inl ⟨⟨hr2, hne⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inr (Or.inr ⟨i, hi.symm⟩)

/-- Spectrum membership characterization for $\mathcal{T}_S(\Sigma_\eta)$ on an `r`-regular
signed graph ($r \ge 2$). -/
theorem mem_spectrum_specTotalSignOf_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) (μ : ℝ) :
    μ ∈ spectrum ℝ (signedAdjMatrix ℝ (specTotalSignOf η)) ↔
      (2 < r ∧ Nonempty V ∧ μ = -2) ∨
        ∃ i : Fin (Fintype.card V),
          μ = specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) ∨
            μ = specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    roots_charpoly_specTotalSignOf hreg hr η]
  have hne0 : (G.edgeFinset.card - Fintype.card V ≠ 0) ↔ 2 < r ∧ Nonempty V :=
    Nat.pos_iff_ne_zero.symm.trans (card_vertices_lt_card_edges_iff hreg hr)
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map,
    Finset.mem_val, Finset.mem_univ, true_and, hne0, or_assoc]
  constructor
  · rintro (⟨⟨hr2, hne⟩, rfl⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨hr2, hne, rfl⟩
    · exact Or.inr ⟨i, Or.inl hi.symm⟩
    · exact Or.inr ⟨i, Or.inr hi.symm⟩
  · rintro (⟨hr2, hne, rfl⟩ | ⟨i, hi | hi⟩)
    · exact Or.inl ⟨⟨hr2, hne⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi.symm⟩)
    · exact Or.inr (Or.inr ⟨i, hi.symm⟩)

/-- Canonical-signature characteristic polynomial of $\mathcal{T}_C(\Sigma)$ (`r ≥ 2`). -/
theorem charpoly_combTotalSign_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (combTotalSign σ)).charpoly =
      (Polynomial.X - Polynomial.C 2) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X - Polynomial.C
              (combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i))) *
            (Polynomial.X - Polynomial.C
              (combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) :=
  charpoly_combTotalSignOf_eq hreg hr (defaultOrientation σ)

/-- Canonical-signature characteristic polynomial of $\mathcal{T}_S(\Sigma)$ (`r ≥ 2`). -/
theorem charpoly_specTotalSign_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (specTotalSign σ)).charpoly =
      (Polynomial.X + Polynomial.C 2) ^ (G.edgeFinset.card - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          ((Polynomial.X - Polynomial.C
              (specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i))) *
            (Polynomial.X - Polynomial.C
              (specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)))) :=
  charpoly_specTotalSignOf_eq hreg hr (defaultOrientation σ)

/-- Canonical-signature multiset of characteristic roots of $\mathcal{T}_C(\Sigma)$ (`r ≥ 2`). -/
theorem roots_charpoly_combTotalSign {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (combTotalSign σ)).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (2 : ℝ) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) :=
  roots_charpoly_combTotalSignOf hreg hr (defaultOrientation σ)

/-- Canonical-signature multiset of characteristic roots of $\mathcal{T}_S(\Sigma)$ (`r ≥ 2`). -/
theorem roots_charpoly_specTotalSign {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r) (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix ℝ (specTotalSign σ)).charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (-2 : ℝ) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) +
        Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦
          specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i)) :=
  roots_charpoly_specTotalSignOf hreg hr (defaultOrientation σ)

/-- Canonical-signature spectrum membership characterization for $\mathcal{T}_C(\Sigma)$
(`r ≥ 2`). -/
theorem mem_spectrum_combTotalSign_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (σ : G.EdgeLabeling ℤˣ) (μ : ℝ) :
    μ ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSign σ)) ↔
      (2 < r ∧ Nonempty V ∧ μ = 2) ∨
        ∃ i : Fin (Fintype.card V),
          μ = combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) ∨
            μ = combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) :=
  mem_spectrum_combTotalSignOf_iff hreg hr (defaultOrientation σ) μ

/-- Canonical-signature spectrum membership characterization for $\mathcal{T}_S(\Sigma)$
(`r ≥ 2`). -/
theorem mem_spectrum_specTotalSign_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (σ : G.EdgeLabeling ℤˣ) (μ : ℝ) :
    μ ∈ spectrum ℝ (signedAdjMatrix ℝ (specTotalSign σ)) ↔
      (2 < r ∧ Nonempty V ∧ μ = -2) ∨
        ∃ i : Fin (Fintype.card V),
          μ = specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) ∨
            μ = specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀ i) :=
  mem_spectrum_specTotalSignOf_iff hreg hr (defaultOrientation σ) μ

end Theorem41

/-! ### 3. Spectral Bounds and Refutation of Printed Lower/Upper Bounds -/

section Corollary42

private lemma combTotalEigPlus_mono {r : ℕ} (hr : 3 ≤ r) {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (hupper : lam₂ ≤ (r : ℝ)) :
    combTotalEigPlus r lam₁ ≤ combTotalEigPlus r lam₂ := by
  rw [combTotalEigPlus_def, combTotalEigPlus_def]
  have hr2 : (1 : ℝ) ≤ (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hd₂ : (1 : ℝ) ≤ (r : ℝ) ^ 2 - 4 * lam₂ + 4 := by nlinarith [sq_nonneg ((r : ℝ) - 2)]
  have hd₁ : (1 : ℝ) ≤ (r : ℝ) ^ 2 - 4 * lam₁ + 4 := by linarith
  set s₁ := Real.sqrt ((r : ℝ) ^ 2 - 4 * lam₁ + 4)
  set s₂ := Real.sqrt ((r : ℝ) ^ 2 - 4 * lam₂ + 4)
  have hs₁ : 1 ≤ s₁ := by simpa [s₁] using Real.sqrt_le_sqrt hd₁
  have hs₂ : 1 ≤ s₂ := by simpa [s₂] using Real.sqrt_le_sqrt hd₂
  have hs_diff : (s₁ - s₂) * (s₁ + s₂) = 4 * (lam₂ - lam₁) := by
    calc
      (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 := by ring
      _ = ((r : ℝ) ^ 2 - 4 * lam₁ + 4) - ((r : ℝ) ^ 2 - 4 * lam₂ + 4) := by
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ = 4 * (lam₂ - lam₁) := by ring
  have hs_le : s₁ - s₂ ≤ 2 * (lam₂ - lam₁) :=
    le_of_mul_le_mul_right (by rw [hs_diff]; nlinarith [hle]) (by linarith : 0 < s₁ + s₂)
  linarith

private lemma combTotalEigMinus_mono {r : ℕ} {lam₁ lam₂ : ℝ}
    (hle : lam₁ ≤ lam₂) (_hdisc : 0 ≤ (r : ℝ) ^ 2 - 4 * lam₂ + 4) :
    combTotalEigMinus r lam₁ ≤ combTotalEigMinus r lam₂ := by
  rw [combTotalEigMinus_def, combTotalEigMinus_def]
  have hsqrt : Real.sqrt ((r : ℝ) ^ 2 - 4 * lam₂ + 4) ≤
      Real.sqrt ((r : ℝ) ^ 2 - 4 * lam₁ + 4) := Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma combTotalEigPlus_one (r : ℕ) : combTotalEigPlus r 1 = 2 := by
  rw [combTotalEigPlus_def, show (r : ℝ) ^ 2 - 4 * 1 + 4 = (r : ℝ) ^ 2 by ring,
    Real.sqrt_sq (Nat.cast_nonneg r)]
  ring

private lemma combTotalEigMinus_neg_one_lt_two (r : ℕ) : combTotalEigMinus r (-1) < 2 := by
  rw [combTotalEigMinus_def]
  have hnonpos : (2 + 2 * (-1 : ℝ) - (r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 - 4 * (-1 : ℝ) + 4)) / 2 ≤
      0 := by
    have hnum : 2 + 2 * (-1 : ℝ) - (r : ℝ) - Real.sqrt ((r : ℝ) ^ 2 - 4 * (-1 : ℝ) + 4) ≤ 0 := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hsq : 0 ≤ Real.sqrt ((r : ℝ) ^ 2 - 4 * (-1 : ℝ) + 4) := Real.sqrt_nonneg _
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by norm_num)
  linarith

/-- Sharp spectral interval for the combinatorial total signed graph of a nonempty `r`-regular
signed graph with `r ≥ 3` (in particular for `r ≥ 4`): every eigenvalue lies in
`[combTotalEigMinus r λ_n, combTotalEigPlus r λ_1]`. -/
theorem spectrum_combTotalSignOf_subset_Icc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 3 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSignOf η))) :
    combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ μ ∧
      μ ≤ combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  let hA := isHermitian_signedAdjMatrix_real σ
  let iMin : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let iMax : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hExt := min_eigenvalue_le_neg_one_and_one_le_max_eigenvalue hreg (by omega) σ
  have hmax_le_r : hA.eigenvalues₀ iMax ≤ (r : ℝ) :=
    (abs_le.mp (abs_eigenvalue_le_of_isRegularOfDegree hreg σ iMax)).2
  have hlo2 : combTotalEigMinus r (hA.eigenvalues₀ iMin) ≤ 2 := by
    have hdisc_neg1 : 0 ≤ (r : ℝ) ^ 2 - 4 * (-1 : ℝ) + 4 := by
      have : (r : ℝ) ^ 2 - 4 * (-1 : ℝ) + 4 = (r : ℝ) ^ 2 + 8 := by ring
      rw [this]; positivity
    have h1 := combTotalEigMinus_mono hExt.1 hdisc_neg1
    linarith [combTotalEigMinus_neg_one_lt_two r]
  have hhi2 : 2 ≤ combTotalEigPlus r (hA.eigenvalues₀ iMax) := by
    rw [← combTotalEigPlus_one r]
    exact combTotalEigPlus_mono hr hExt.2 hmax_le_r
  have hbranch : ∀ i : Fin (Fintype.card V),
      combTotalEigMinus r (hA.eigenvalues₀ iMin) ≤ combTotalEigMinus r (hA.eigenvalues₀ i) ∧
        combTotalEigMinus r (hA.eigenvalues₀ i) ≤ combTotalEigPlus r (hA.eigenvalues₀ i) ∧
        combTotalEigPlus r (hA.eigenvalues₀ i) ≤ combTotalEigPlus r (hA.eigenvalues₀ iMax) := by
    intro i
    have hi_le_r : hA.eigenvalues₀ i ≤ (r : ℝ) :=
      (abs_le.mp (abs_eigenvalue_le_of_isRegularOfDegree hreg σ i)).2
    have hdisc_i : 0 ≤ (r : ℝ) ^ 2 - 4 * hA.eigenvalues₀ i + 4 := by
      nlinarith [sq_nonneg ((r : ℝ) - 2)]
    have hplus_ge :
        combTotalEigMinus r (hA.eigenvalues₀ i) ≤ combTotalEigPlus r (hA.eigenvalues₀ i) := by
      rw [combTotalEigMinus_def, combTotalEigPlus_def]
      linarith [Real.sqrt_nonneg ((r : ℝ) ^ 2 - 4 * hA.eigenvalues₀ i + 4)]
    exact ⟨combTotalEigMinus_mono (hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.2)) hdisc_i,
      hplus_ge, combTotalEigPlus_mono hr (hA.eigenvalues₀_antitone (Nat.zero_le i.1)) hmax_le_r⟩
  rw [mem_spectrum_combTotalSignOf_iff hreg (by omega) η] at hμ
  rcases hμ with ⟨_, _, rfl⟩ | ⟨i, rfl | rfl⟩
  · exact ⟨hlo2, hhi2⟩
  · exact ⟨(hbranch i).1.trans (hbranch i).2.1, (hbranch i).2.2⟩
  · exact ⟨(hbranch i).1, (hbranch i).2.1.trans (hbranch i).2.2⟩

/-- Spectral interval for the spectral total signed graph of a nonempty `r`-regular signed graph
with `r ≥ 2`: every eigenvalue lies in `[specTotalEigMinus r λ_n, specTotalEigPlus r λ_n]`. -/
theorem spectrum_specTotalSignOf_subset_Icc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    {σ : G.EdgeLabeling ℤˣ} (η : Orientation σ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (signedAdjMatrix ℝ (specTotalSignOf η))) :
    specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ μ ∧
      μ ≤ specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let hA := isHermitian_signedAdjMatrix_real σ
  let iMin : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hExt := min_eigenvalue_le_neg_one_and_one_le_max_eigenvalue hreg (by omega) σ
  have hf3_rad : ∀ lam : ℝ,
      ((r : ℝ) - 2 * lam) ^ 2 + 4 * (lam + 1) =
        (2 * lam - ((r : ℝ) - 1)) ^ 2 + (2 * (r : ℝ) + 3) := fun lam ↦ by ring
  have hf3_min_ge : (r : ℝ) + 2 ≤
      Real.sqrt (((r : ℝ) - 2 * hA.eigenvalues₀ iMin) ^ 2 + 4 * (hA.eigenvalues₀ iMin + 1)) := by
    have hsq : ((r : ℝ) + 2) ^ 2 ≤
        ((r : ℝ) - 2 * hA.eigenvalues₀ iMin) ^ 2 + 4 * (hA.eigenvalues₀ iMin + 1) := by
      rw [hf3_rad]
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [hExt.1, hr2]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ (r : ℝ) + 2)] using Real.sqrt_le_sqrt hsq
  have hlo2 : specTotalEigMinus r (hA.eigenvalues₀ iMin) ≤ -2 := by
    rw [specTotalEigMinus_def]; linarith
  have hhi2 : -2 ≤ specTotalEigPlus r (hA.eigenvalues₀ iMin) := by
    rw [specTotalEigPlus_def]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith [Real.sqrt_nonneg (((r : ℝ) - 2 * hA.eigenvalues₀ iMin) ^ 2 +
      4 * (hA.eigenvalues₀ iMin + 1))]
  have hf3_le : ∀ i : Fin (Fintype.card V),
      Real.sqrt (((r : ℝ) - 2 * hA.eigenvalues₀ i) ^ 2 + 4 * (hA.eigenvalues₀ i + 1)) ≤
        Real.sqrt (((r : ℝ) - 2 * hA.eigenvalues₀ iMin) ^ 2 +
          4 * (hA.eigenvalues₀ iMin + 1)) := by
    intro i
    apply Real.sqrt_le_sqrt
    rw [hf3_rad, hf3_rad]
    have hmin_le_i : hA.eigenvalues₀ iMin ≤ hA.eigenvalues₀ i :=
      hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.2)
    have hi_le_r : hA.eigenvalues₀ i ≤ (r : ℝ) :=
      (abs_le.mp (abs_eigenvalue_le_of_isRegularOfDegree hreg σ i)).2
    have hrad : (2 * hA.eigenvalues₀ i - ((r : ℝ) - 1)) ^ 2 ≤
        (2 * hA.eigenvalues₀ iMin - ((r : ℝ) - 1)) ^ 2 := by
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hneg : 2 * hA.eigenvalues₀ iMin - ((r : ℝ) - 1) ≤ 0 := by linarith [hExt.1, hr2]
      rw [sq_le_sq, abs_of_nonpos hneg, abs_le]
      exact ⟨by linarith [hExt.1], by linarith [hExt.1]⟩
    linarith
  have hbranch : ∀ i : Fin (Fintype.card V),
      specTotalEigMinus r (hA.eigenvalues₀ iMin) ≤ specTotalEigMinus r (hA.eigenvalues₀ i) ∧
        specTotalEigMinus r (hA.eigenvalues₀ i) ≤ specTotalEigPlus r (hA.eigenvalues₀ i) ∧
        specTotalEigPlus r (hA.eigenvalues₀ i) ≤ specTotalEigPlus r (hA.eigenvalues₀ iMin) := by
    intro i
    have hsqrt := hf3_le i
    have hnonneg : 0 ≤ Real.sqrt (((r : ℝ) - 2 * hA.eigenvalues₀ i) ^ 2 +
        4 * (hA.eigenvalues₀ i + 1)) := Real.sqrt_nonneg _
    rw [specTotalEigMinus_def, specTotalEigPlus_def, specTotalEigMinus_def, specTotalEigPlus_def]
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [mem_spectrum_specTotalSignOf_iff hreg hr η] at hμ
  rcases hμ with ⟨_, _, rfl⟩ | ⟨i, rfl | rfl⟩
  · exact ⟨hlo2, hhi2⟩
  · exact ⟨(hbranch i).1.trans (hbranch i).2.1, (hbranch i).2.2⟩
  · exact ⟨(hbranch i).1, (hbranch i).2.1.trans (hbranch i).2.2⟩

/-- Canonical-signature sharp spectral interval for $\mathcal{T}_C(\Sigma)$ (`r ≥ 3`). -/
theorem spectrum_combTotalSign_subset_Icc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 3 ≤ r)
    (σ : G.EdgeLabeling ℤˣ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSign σ))) :
    combTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ μ ∧
      μ ≤ combTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨0, Fintype.card_pos⟩) :=
  spectrum_combTotalSignOf_subset_Icc hreg hr (defaultOrientation σ) hμ

/-- Canonical-signature spectral interval for $\mathcal{T}_S(\Sigma)$ (`r ≥ 2`). -/
theorem spectrum_specTotalSign_subset_Icc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    [DecidableRel G.totalGraph.Adj]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (σ : G.EdgeLabeling ℤˣ) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (signedAdjMatrix ℝ (specTotalSign σ))) :
    specTotalEigMinus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ≤ μ ∧
      μ ≤ specTotalEigPlus r ((isHermitian_signedAdjMatrix_real σ).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  spectrum_specTotalSignOf_subset_Icc hreg hr (defaultOrientation σ) hμ

private lemma mem_spectrum_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {x : V → ℝ} (hx : x ≠ 0) {μ : ℝ} (hAx : A *ᵥ x = μ • x) :
    μ ∈ spectrum ℝ A := by
  have hker : (Matrix.scalar V μ - A) *ᵥ x = 0 := by
    ext i
    have hi := congr_fun hAx i
    simp only [Matrix.sub_mulVec, scalar_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hi, Pi.zero_apply, sub_self]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly]
  by_contra hdet
  have hne : ∃ v : V → ℝ, v ≠ 0 ∧ (Matrix.scalar V μ - A) *ᵥ v = 0 := ⟨x, hx, hker⟩
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp hne)

/-- Computable decidability of adjacency on the total graph of `K_5`. -/
@[instance_reducible]
def k5TotalAdjDec : DecidableRel (⊤ : SimpleGraph (Fin 5)).totalGraph.Adj := fun x y ↦
  match x, y with
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 5)).Adj u v))
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (v ∈ (e : Sym2 (Fin 5))))
  | Sum.inr e, Sum.inl v => inferInstanceAs (Decidable (v ∈ (e : Sym2 (Fin 5))))
  | Sum.inr e₁, Sum.inr e₂ =>
      decidable_of_iff'
        (e₁ ≠ e₂ ∧ ∃ v : Fin 5, v ∈ (e₁ : Sym2 (Fin 5)) ∧ v ∈ (e₂ : Sym2 (Fin 5)))
        (SimpleGraph.lineGraph_adj_iff_exists.symm.trans
          SimpleGraph.totalGraph_adj_inr_inr_iff_lineGraph.symm)

/-- Explicit counterexample on `-K_5` (`r = 4 ≥ 4`) refuting the printed bounds of the
combinatorial total graph spectral interval: the root eigenvalues are `1` (maximum) and `-4`
(minimum), while the combinatorial total graph has eigenvalues `-8` and `2`, strictly outside
the printed bounds `-6` and `3 / 2` where the factor of `2` on the root eigenvalues was omitted. -/
theorem printed_cor42_combTotalSign_disproof :
    let G : SimpleGraph (Fin 5) := ⊤
    let σ := allNegativeSignature G
    let A := signedAdjMatrix ℝ σ
    let hA := isHermitian_signedAdjMatrix_real σ
    let lmax := hA.eigenvalues₀ ⟨0, by decide⟩
    let lmin := hA.eigenvalues₀ ⟨4, by decide⟩
    let TC := @signedAdjMatrix _ ℝ _ G.totalGraph k5TotalAdjDec (combTotalSign σ)
    G.IsRegularOfDegree 4 ∧ 4 ≤ 4 ∧
      lmax = 1 ∧ lmin = -4 ∧
      (1 : ℝ) ∈ spectrum ℝ A ∧ (-4 : ℝ) ∈ spectrum ℝ A ∧
      (∀ μ ∈ spectrum ℝ A, (-4 : ℝ) ≤ μ ∧ μ ≤ 1) ∧
      (-8 : ℝ) ∈ spectrum ℝ TC ∧ (2 : ℝ) ∈ spectrum ℝ TC ∧
      (-8 : ℝ) < (2 + lmin - 4 - Real.sqrt ((4 : ℝ) ^ 2 - 4 * lmin + 4)) / 2 ∧
      (2 + lmax - 4 + Real.sqrt ((4 : ℝ) ^ 2 - 4 * lmax + 4)) / 2 < (2 : ℝ) := by
  dsimp only
  classical
  let G : SimpleGraph (Fin 5) := ⊤
  let _ : DecidableRel G.totalGraph.Adj := k5TotalAdjDec
  let σ := allNegativeSignature G
  let A := signedAdjMatrix ℝ σ
  let hA := isHermitian_signedAdjMatrix_real σ
  have hreg : G.IsRegularOfDegree 4 := fun v ↦ by simp [G]
  have hA_mulVec : ∀ (x : Fin 5 → ℝ) (i : Fin 5), (A *ᵥ x) i = x i - ∑ j : Fin 5, x j := by
    intro x i
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ j : Fin 5, x j) = x i + ∑ j ∈ Finset.univ.erase i, x j :=
      (Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)).symm
    have hA_entry : ∀ j : Fin 5, A i j * x j = if j = i then 0 else -x j := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp [A, signedAdjMatrix_apply, G]
      · have hadj : G.Adj i j := by simpa [G] using Ne.symm hij
        simp [A, σ, hadj, hij]
    simp_rw [hA_entry]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
      show Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i) = Finset.univ.erase i from by ext j; simp,
      Finset.sum_neg_distrib, hsum]
    ring
  have h1_mem : (1 : ℝ) ∈ spectrum ℝ A := by
    let w : Fin 5 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
    have hw_ne : w ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [w] at h
    refine mem_spectrum_of_mulVec_eq A hw_ne ?_
    ext i
    have hw_sum : ∑ j : Fin 5, w j = 0 := by simp [w, Fin.sum_univ_five]
    simp [hA_mulVec w i, hw_sum]
  have hm4_mem : (-4 : ℝ) ∈ spectrum ℝ A := by
    let v : Fin 5 → ℝ := fun _ ↦ 1
    have hv_ne : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [v] at h
    refine mem_spectrum_of_mulVec_eq A hv_ne ?_
    ext i
    have hv_sum : ∑ j : Fin 5, v j = 5 := by simp [v]
    simp [hA_mulVec v i, hv_sum, v]; norm_num
  have hspec_bound : ∀ μ ∈ spectrum ℝ A, (-4 : ℝ) ≤ μ ∧ μ ≤ 1 := by
    intro μ hμ
    rw [hA.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨v₀, rfl⟩ := hμ
    let x : Fin 5 → ℝ := ⇑(hA.eigenvectorBasis v₀)
    have hx_norm : x ⬝ᵥ x = 1 := by
      have h2 := congrArg (fun t : ℝ ↦ t ^ 2) (hA.eigenvectorBasis.orthonormal.1 v₀)
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [x, dotProduct, sq] using h2
    have hquad : x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x - (∑ i : Fin 5, x i) ^ 2 := by
      calc
        x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin 5, (x i * x i - x i * ∑ j : Fin 5, x j) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hA_mulVec x i]; ring
        _ = x ⬝ᵥ x - (∑ i : Fin 5, x i) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← sq]; rfl
    have hdot_mul : x ⬝ᵥ (A *ᵥ x) = hA.eigenvalues v₀ := by
      rw [hA.mulVec_eigenvectorBasis v₀, dotProduct_smul, smul_eq_mul, hx_norm, mul_one]
    have hcs : (∑ i : Fin 5, x i) ^ 2 ≤ 5 * (x ⬝ᵥ x) := by
      simpa [dotProduct, sq] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5))) (f := x)
    rw [hdot_mul, hx_norm] at hquad
    rw [hx_norm] at hcs
    constructor <;> linarith [sq_nonneg (∑ i : Fin 5, x i)]
  let eqv5 := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 5)))
  have heig_eq : ∀ k : Fin (Fintype.card (Fin 5)), hA.eigenvalues₀ k = hA.eigenvalues (eqv5 k) :=
    fun k ↦ by simp [Matrix.IsHermitian.eigenvalues, eqv5]
  have hlmax_eq : hA.eigenvalues₀ ⟨0, by decide⟩ = 1 := by
    have hle1 : hA.eigenvalues₀ ⟨0, by decide⟩ ≤ 1 := by
      rw [heig_eq ⟨0, by decide⟩]
      exact (hspec_bound _ (hA.eigenvalues_mem_spectrum_real (eqv5 ⟨0, by decide⟩))).2
    obtain ⟨v₀, hv₀⟩ := (hA.spectrum_real_eq_range_eigenvalues).subset h1_mem
    let k : Fin (Fintype.card (Fin 5)) := eqv5.symm v₀
    have hk : hA.eigenvalues₀ k = 1 := by
      rw [heig_eq k]; simpa [k] using hv₀
    exact le_antisymm hle1 (hk ▸ hA.eigenvalues₀_antitone (Nat.zero_le k.1))
  have hlmin_eq : hA.eigenvalues₀ ⟨4, by decide⟩ = -4 := by
    have hge4 : -4 ≤ hA.eigenvalues₀ ⟨4, by decide⟩ := by
      rw [heig_eq ⟨4, by decide⟩]
      exact (hspec_bound _ (hA.eigenvalues_mem_spectrum_real (eqv5 ⟨4, by decide⟩))).1
    obtain ⟨v₀, hv₀⟩ := (hA.spectrum_real_eq_range_eigenvalues).subset hm4_mem
    let k : Fin (Fintype.card (Fin 5)) := eqv5.symm v₀
    have hk : hA.eigenvalues₀ k = -4 := by
      rw [heig_eq k]; simpa [k] using hv₀
    have hle4 : k.1 ≤ 4 := by
      have hk_lt : k.1 < 5 := by simpa using k.2
      omega
    exact le_antisymm (hk ▸ hA.eigenvalues₀_antitone hle4) hge4
  have hTC_2 : (2 : ℝ) ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSign σ)) := by
    rw [combTotalSign_def]
    exact (mem_spectrum_combTotalSignOf_iff hreg (by decide) (defaultOrientation σ) 2).mpr
      (Or.inl ⟨by decide, inferInstance, rfl⟩)
  have hsqrt_m4 : Real.sqrt ((4 : ℝ) ^ 2 - 4 * (-4 : ℝ) + 4) = 6 := by
    rw [show (4 : ℝ) ^ 2 - 4 * (-4 : ℝ) + 4 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_1 : Real.sqrt ((4 : ℝ) ^ 2 - 4 * (1 : ℝ) + 4) = 4 := by
    rw [show (4 : ℝ) ^ 2 - 4 * (1 : ℝ) + 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hTC_neg8 : (-8 : ℝ) ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSign σ)) := by
    rw [combTotalSign_def, mem_spectrum_combTotalSignOf_iff hreg (by decide) (defaultOrientation σ)]
    refine Or.inr ⟨⟨4, by decide⟩, Or.inr ?_⟩
    rw [hlmin_eq, combTotalEigMinus_def]
    norm_num
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hreg, le_rfl, hlmax_eq, hlmin_eq, h1_mem, hm4_mem, hspec_bound, hTC_neg8, hTC_2, ?_, ?_⟩
  · rw [hlmin_eq, hsqrt_m4]; norm_num
  · rw [hlmax_eq, hsqrt_1]; norm_num

/-- Negated universal form of the printed Corollary 4.2(i) interval: it is not the case that for
every nonempty connected `r`-regular signed graph `(G, σ)` with `4 ≤ r`, every eigenvalue of
`combTotalSign σ` lies in the printed interval omitting the factor of `2` on `λ_n` and `λ_1`. -/
theorem not_printed_cor42_combTotalSign :
    ¬ (∀ (n r : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        [Fintype G.edgeSet] [DecidableEq G.edgeSet] [DecidableRel G.totalGraph.Adj]
        (σ : G.EdgeLabeling ℤˣ),
        G.Connected → G.IsRegularOfDegree r → 4 ≤ r →
        ∀ μ ∈ spectrum ℝ (signedAdjMatrix ℝ (combTotalSign σ)),
          (2 + (isHermitian_signedAdjMatrix_real σ).eigenvalues₀
              ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ - (r : ℝ) -
            Real.sqrt ((r : ℝ) ^ 2 - 4 * (isHermitian_signedAdjMatrix_real σ).eigenvalues₀
              ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ + 4)) / 2 ≤ μ ∧
          μ ≤ (2 + (isHermitian_signedAdjMatrix_real σ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
              (r : ℝ) +
            Real.sqrt ((r : ℝ) ^ 2 - 4 * (isHermitian_signedAdjMatrix_real σ).eigenvalues₀
              ⟨0, Fintype.card_pos⟩ + 4)) / 2) := by
  classical
  intro hall
  let G : SimpleGraph (Fin 5) := ⊤
  let _ : DecidableRel G.totalGraph.Adj := k5TotalAdjDec
  have hconn : G.Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable huv⟩
  obtain ⟨hreg, hr4, _, _, _, _, _, hTC_neg8, _, hlt_lo, _⟩ :=
    printed_cor42_combTotalSign_disproof
  have hmem := hall 5 4 G (allNegativeSignature G) hconn hreg hr4 (-8) hTC_neg8
  have hlo : (2 + (isHermitian_signedAdjMatrix_real (allNegativeSignature G)).eigenvalues₀
      ⟨4, by decide⟩ - (4 : ℝ) - Real.sqrt ((4 : ℝ) ^ 2 -
      4 * (isHermitian_signedAdjMatrix_real (allNegativeSignature G)).eigenvalues₀
      ⟨4, by decide⟩ + 4)) / 2 ≤ -8 := by
    simpa using hmem.1
  linarith

end Corollary42

end Papers.arxiv_1908_02001
