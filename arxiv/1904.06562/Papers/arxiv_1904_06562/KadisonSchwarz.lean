module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Cao, Jianfeng Lu, "Tensorization of the
   strong data processing inequality for quantum chi-square divergences", arXiv:1904.06562 (v2),
   https://arxiv.org/abs/1904.06562v2, DOI: https://doi.org/10.22331/q-2019-10-28-199. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_06562.Operators

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Adjoint Complete Positivity, Kadison–Schwarz, and `omegaOp` Covariance

Supporting channel-contraction results for Yu Cao and Jianfeng Lu, *Tensorization of the strong
data processing inequality for quantum chi-square divergences* (`arXiv:1904.06562v2`, §2.4):

- `isCompletelyPositiveMap_adjointMap`: the Hilbert–Schmidt adjoint `Matrix.adjointMap Φ` of a
  completely positive map `Φ` is completely positive.
- `kadison_schwarz_of_isCompletelyPositiveMap`: matrix Kadison–Schwarz inequality
  `(Φ Z)ᴴ * Φ Z ≤ Φ (Zᴴ * Z)` for completely positive subunital maps `Φ 1 ≤ 1`.
- `omegaOp_conj_of_conjTranspose_mul_self` & `omegaOp_submatrix_equiv`: isometric covariance and
  permutation equivariance of `omegaOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### 1. Adjoint Complete Positivity and Matrix Kadison–Schwarz -/

section AdjointAndKadisonSchwarz

private lemma idTensorMap_adjointMap_eq {k m n : Type*} [Fintype k] [DecidableEq k]
    [Finite m] [DecidableEq m] [Fintype n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix.idTensorMap k (Matrix.adjointMap Φ) =
      Matrix.adjointMap (Matrix.idTensorMap k Φ) := by
  have := Fintype.ofFinite m
  ext X ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, Matrix.adjointMap_apply]
  have hsingle : Matrix.idTensorMap k Φ (Matrix.single (b, j) (a, i) (1 : ℂ)) =
      Matrix.of fun (p : k × n) (q : k × n) ↦
        if p.1 = b ∧ q.1 = a then Φ (Matrix.single j i (1 : ℂ)) p.2 q.2 else 0 := by
    ext ⟨c, r⟩ ⟨d, s⟩
    simp only [Matrix.idTensorMap_apply, Matrix.of_apply]
    by_cases hcb : c = b <;> by_cases hda : d = a
    · subst hcb hda
      have hsub : (Matrix.single (c, j) (d, i) (1 : ℂ)).submatrix (c, ·) (d, ·) =
          Matrix.single j i (1 : ℂ) := by
        ext x y; simp [Matrix.single_apply, Prod.ext_iff]
      simp [hsub]
    · have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (c, ·) (d, ·) = 0 := by
        ext x y; simp [Prod.ext_iff, Ne.symm hda]
      simp [hsub, hda]
    · have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (c, ·) (d, ·) = 0 := by
        ext x y; simp [Prod.ext_iff, Ne.symm hcb]
      simp [hsub, hcb]
    · have hsub : (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (c, ·) (d, ·) = 0 := by
        ext x y; simp [Prod.ext_iff, Ne.symm hcb]
      simp [hsub, hcb]
  rw [hsingle]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; exact Finset.sum_eq_zero fun s _ ↦ by simp [hcb]
    · simp
  · intro d _ hda
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦
      Finset.sum_eq_zero fun s _ ↦ by simp [hda]
  · simp

/-- The Hilbert–Schmidt adjoint `Matrix.adjointMap Φ` of a completely positive map `Φ` is
completely positive. -/
theorem isCompletelyPositiveMap_adjointMap {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Matrix.adjointMap Φ) := by
  intro k
  rw [idTensorMap_adjointMap_eq]
  exact (hΦ k).adjointMap

private lemma block2_quad_expand {p : Type*} [Fintype p]
    (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix p p ℂ) (u v : p → ℂ) :
    let M : Matrix (Fin 2 × p) (Fin 2 × p) ℂ := Matrix.of fun a b ↦
      if a.1 = 0 then (if b.1 = 0 then A₀₀ a.2 b.2 else A₀₁ a.2 b.2)
      else (if b.1 = 0 then A₁₀ a.2 b.2 else A₁₁ a.2 b.2)
    let w : Fin 2 × p → ℂ := fun a ↦ if a.1 = 0 then u a.2 else v a.2
    star w ⬝ᵥ M *ᵥ w =
      star u ⬝ᵥ A₀₀ *ᵥ u + star u ⬝ᵥ A₀₁ *ᵥ v +
        star v ⬝ᵥ A₁₀ *ᵥ u + star v ⬝ᵥ A₁₁ *ᵥ v := by
  intro M w
  have hM00 (i j : p) : M (0, i) (0, j) = A₀₀ i j := rfl
  have hM01 (i j : p) : M (0, i) (1, j) = A₀₁ i j := rfl
  have hM10 (i j : p) : M (1, i) (0, j) = A₁₀ i j := rfl
  have hM11 (i j : p) : M (1, i) (1, j) = A₁₁ i j := rfl
  have hw0 (i : p) : w (0, i) = u i := rfl
  have hw1 (i : p) : w (1, i) = v i := rfl
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Pi.star_apply, hw0, hw1, hM00, hM01, hM10, hM11, mul_add]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  ring

private lemma idTensorMap_block2_eq {p q : Type*}
    (Φ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ)
    (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix p p ℂ) :
    let M : Matrix (Fin 2 × p) (Fin 2 × p) ℂ := Matrix.of fun a b ↦
      if a.1 = 0 then (if b.1 = 0 then A₀₀ a.2 b.2 else A₀₁ a.2 b.2)
      else (if b.1 = 0 then A₁₀ a.2 b.2 else A₁₁ a.2 b.2)
    Matrix.idTensorMap (Fin 2) Φ M = Matrix.of fun a b ↦
      if a.1 = 0 then (if b.1 = 0 then Φ A₀₀ a.2 b.2 else Φ A₀₁ a.2 b.2)
      else (if b.1 = 0 then Φ A₁₀ a.2 b.2 else Φ A₁₁ a.2 b.2) := by
  intro M
  ext ⟨a, i⟩ ⟨b, j⟩
  fin_cases a <;> fin_cases b
  · have hsub : M.submatrix ((0 : Fin 2), ·) (0, ·) = A₀₀ := by ext r s; simp [M]
    simp [Matrix.idTensorMap_apply, hsub]
  · have hsub : M.submatrix ((0 : Fin 2), ·) (1, ·) = A₀₁ := by ext r s; simp [M]
    simp [Matrix.idTensorMap_apply, hsub]
  · have hsub : M.submatrix ((1 : Fin 2), ·) (0, ·) = A₁₀ := by ext r s; simp [M]
    simp [Matrix.idTensorMap_apply, hsub]
  · have hsub : M.submatrix ((1 : Fin 2), ·) (1, ·) = A₁₁ := by ext r s; simp [M]
    simp [Matrix.idTensorMap_apply, hsub]

private lemma star_dotProduct_mulVec_conj {p : Type*} [Fintype p]
    (Z : Matrix p p ℂ) (u v : p → ℂ) :
    star u ⬝ᵥ Z *ᵥ v = star (Zᴴ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma star_self_dotProduct_nonneg {p : Type*} [Fintype p] (u : p → ℂ) :
    0 ≤ star u ⬝ᵥ u := by
  have hsum : star u ⬝ᵥ u = ∑ i : p, ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_sum]
  exact Complex.zero_le_real.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- **Matrix Kadison–Schwarz inequality**: for any completely positive map `Φ` with `Φ 1 ≤ 1`,
`(Φ Z)ᴴ * Φ Z ≤ Φ (Zᴴ * Z)` for every matrix `Z`. -/
theorem kadison_schwarz_of_isCompletelyPositiveMap {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΦ : Matrix.IsCompletelyPositiveMap Φ) (hΦ1 : Φ 1 ≤ 1) (Z : Matrix m m ℂ) :
    (Φ Z)ᴴ * Φ Z ≤ Φ (Zᴴ * Z) := by
  let M : Matrix (Fin 2 × m) (Fin 2 × m) ℂ := Matrix.of fun a b ↦
    if a.1 = 0 then (if b.1 = 0 then (1 : Matrix m m ℂ) a.2 b.2 else Z a.2 b.2)
    else (if b.1 = 0 then Zᴴ a.2 b.2 else (Zᴴ * Z) a.2 b.2)
  have hM_herm : M.IsHermitian := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b
    · simp [M, Matrix.one_apply, eq_comm]
    · simp [M, Matrix.conjTranspose_apply]
    · simp [M, Matrix.conjTranspose_apply]
    · simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact (Matrix.posSemidef_conjTranspose_mul_self Z).isHermitian.apply i j
  have hM_psd : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun w ↦ ?_⟩
    let w₀ : m → ℂ := fun i ↦ w (0, i)
    let w₁ : m → ℂ := fun i ↦ w (1, i)
    let u : m → ℂ := w₀ + Z *ᵥ w₁
    have hw : w = fun a ↦ if a.1 = 0 then w₀ a.2 else w₁ a.2 := by
      ext ⟨a, i⟩; fin_cases a <;> rfl
    have hquad : star w ⬝ᵥ M *ᵥ w = star u ⬝ᵥ u := by
      conv_lhs => rw [hw]
      rw [block2_quad_expand 1 Z Zᴴ (Zᴴ * Z) w₀ w₁]
      have h00 : star w₀ ⬝ᵥ (1 : Matrix m m ℂ) *ᵥ w₀ = star w₀ ⬝ᵥ w₀ := by
        rw [Matrix.one_mulVec]
      have h10 : star w₁ ⬝ᵥ Zᴴ *ᵥ w₀ = star (Z *ᵥ w₁) ⬝ᵥ w₀ := by
        rw [star_dotProduct_mulVec_conj Zᴴ w₁ w₀, Matrix.conjTranspose_conjTranspose]
      have h11 : star w₁ ⬝ᵥ (Zᴴ * Z) *ᵥ w₁ = star (Z *ᵥ w₁) ⬝ᵥ (Z *ᵥ w₁) := by
        rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec_conj Zᴴ w₁ (Z *ᵥ w₁),
          Matrix.conjTranspose_conjTranspose]
      rw [h00, h10, h11]
      simp only [u, dotProduct, Pi.add_apply, Pi.star_apply, star_add, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    rw [hquad]
    exact star_self_dotProduct_nonneg u
  have hY_psd : (Matrix.idTensorMap (Fin 2) Φ M).PosSemidef := hΦ 2 hM_psd
  have hΦ_star : Matrix.IsStarPreservingMap Φ := hΦ.isPositiveMap.isStarPreservingMap
  have hdiff_herm : (Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z).IsHermitian :=
    (hΦ.isPositiveMap.isHermitian (Matrix.posSemidef_conjTranspose_mul_self Z).isHermitian).sub
      (Matrix.posSemidef_conjTranspose_mul_self (Φ Z)).isHermitian
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hdiff_herm, fun v ↦ ?_⟩
  let u : n → ℂ := -(Φ Z *ᵥ v)
  let w : Fin 2 × n → ℂ := fun p ↦ if p.1 = 0 then u p.2 else v p.2
  have hquad : 0 ≤ star w ⬝ᵥ (Matrix.idTensorMap (Fin 2) Φ M) *ᵥ w :=
    hY_psd.dotProduct_mulVec_nonneg w
  have hΦ1_quad : star u ⬝ᵥ (Φ 1) *ᵥ u ≤ star u ⬝ᵥ u := by
    have hle := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hΦ1)).2 u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg] at hle
    exact hle
  have hquad_eq :
      star w ⬝ᵥ (Matrix.idTensorMap (Fin 2) Φ M) *ᵥ w =
        (star u ⬝ᵥ (Φ 1) *ᵥ u - star u ⬝ᵥ u) +
          star v ⬝ᵥ (Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z) *ᵥ v := by
    rw [idTensorMap_block2_eq Φ 1 Z Zᴴ (Zᴴ * Z)]
    dsimp only [w]
    rw [block2_quad_expand (Φ 1) (Φ Z) (Φ Zᴴ) (Φ (Zᴴ * Z)) u v, hΦ_star Z]
    have hneg : Φ Z *ᵥ v = -u := by simp [u]
    have h01 : star u ⬝ᵥ (Φ Z) *ᵥ v = -(star u ⬝ᵥ u) := by
      rw [hneg, dotProduct_neg]
    have h10 : star v ⬝ᵥ (Φ Z)ᴴ *ᵥ u = -(star u ⬝ᵥ u) := by
      rw [star_dotProduct_mulVec_conj (Φ Z)ᴴ v u, Matrix.conjTranspose_conjTranspose, hneg,
        star_neg, neg_dotProduct]
    have h11 : star v ⬝ᵥ ((Φ Z)ᴴ * Φ Z) *ᵥ v = star u ⬝ᵥ u := by
      rw [← Matrix.mulVec_mulVec, star_dotProduct_mulVec_conj (Φ Z)ᴴ v (Φ Z *ᵥ v),
        Matrix.conjTranspose_conjTranspose, hneg, star_neg, neg_dotProduct, dotProduct_neg,
        neg_neg]
    rw [h01, h10, Matrix.sub_mulVec, dotProduct_sub, h11]
    ring
  rw [hquad_eq] at hquad
  have hnonneg_sub : star u ⬝ᵥ Φ 1 *ᵥ u - star u ⬝ᵥ u ≤ 0 := sub_nonpos.mpr hΦ1_quad
  have hre : 0 ≤ RCLike.re (star v ⬝ᵥ (Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z) *ᵥ v) := by
    have h1 : 0 ≤ RCLike.re ((star u ⬝ᵥ Φ 1 *ᵥ u - star u ⬝ᵥ u) +
        star v ⬝ᵥ (Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z) *ᵥ v) := (RCLike.nonneg_iff.mp hquad).1
    have h2 : RCLike.re (star u ⬝ᵥ Φ 1 *ᵥ u - star u ⬝ᵥ u) ≤ 0 := by
      have hn : 0 ≤ -(star u ⬝ᵥ Φ 1 *ᵥ u - star u ⬝ᵥ u) := neg_nonneg.mpr hnonneg_sub
      have hre' := (RCLike.nonneg_iff.mp hn).1
      rw [map_neg, neg_nonneg] at hre'
      exact hre'
    rw [map_add] at h1
    linarith
  have him : (star v ⬝ᵥ (Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z) *ᵥ v).im = 0 := by
    let D := Φ (Zᴴ * Z) - (Φ Z)ᴴ * Φ Z
    have hconj : star (star v ⬝ᵥ D *ᵥ v) = star v ⬝ᵥ D *ᵥ v := by
      have hs : star (star v ⬝ᵥ D *ᵥ v) = star (D *ᵥ v) ⬝ᵥ v := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hs, ← Matrix.conjTranspose_conjTranspose D, ← star_dotProduct_mulVec_conj Dᴴ v v,
        Matrix.conjTranspose_conjTranspose, hdiff_herm.eq]
    exact Complex.conj_eq_iff_im.mp hconj
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

end AdjointAndKadisonSchwarz

/-! ### 2. Isometric Covariance of `omegaOp` -/

section OmegaOpCovariance

private lemma mem_spectrum_iff_spectralProj_ne_zero' {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {r : ℝ} :
    r ∈ spectrum ℝ A ↔ spectralProj A r ≠ 0 := by
  constructor
  · intro hr h0
    obtain ⟨i, hi⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hr
    have hact := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul
      (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) (hA.toEuclideanLin_eigenvectorBasis i)
    rw [← spectralProj_def, h0, map_zero, LinearMap.zero_apply, hi] at hact
    simp at hact
    exact hA.eigenvectorBasis.orthonormal.ne_zero i hact.symm
  · intro hne
    by_contra hnot
    apply hne
    rw [spectralProj_def, ← cfc_zero ℝ A]
    exact cfc_congr fun t ht ↦ by simp [show t ≠ r from fun h ↦ hnot (h ▸ ht)]

/-- Covariance of `omegaOp` under isometric conjugation `σ ↦ W * σ * Wᴴ` (`Wᴴ * W = 1`) for
every positive semidefinite `σ`. -/
theorem omegaOp_conj_of_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {W : Matrix n m ℂ} (hW : Wᴴ * W = 1)
    {σ : Matrix m m ℂ} (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    omegaOp κ (W * σ * Wᴴ) X = W * omegaOp κ σ (Wᴴ * X * W) * Wᴴ := by
  have hWσ : (W * σ * Wᴴ).PosSemidef :=
    (Matrix.posSemidef_conj_iff_of_conjTranspose_mul_self hW).mpr hσ
  have hproj {r : ℝ} (hr : 0 < r) :
      spectralProj (W * σ * Wᴴ) r = W * spectralProj σ r * Wᴴ := by
    rw [spectralProj_def, spectralProj_def]
    exact Matrix.cfc_conj_of_conjTranspose_mul_self hW (by simp [hr.ne]) σ
  have hposSpec : posSpectrumFinset (W * σ * Wᴴ) = posSpectrumFinset σ := by
    ext r
    simp only [mem_posSpectrumFinset]
    refine and_congr_right fun hr ↦ ?_
    rw [mem_spectrum_iff_spectralProj_ne_zero' hWσ.isHermitian,
      mem_spectrum_iff_spectralProj_ne_zero' hσ.isHermitian, hproj hr]
    refine ⟨fun hne h0 ↦ hne (by simp [h0]), fun hne h0 ↦ hne ?_⟩
    calc
      spectralProj σ r = (Wᴴ * W) * spectralProj σ r * (Wᴴ * W) := by
        rw [hW, Matrix.one_mul, Matrix.mul_one]
      _ = Wᴴ * (W * spectralProj σ r * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [h0]
  rw [omegaOp_apply κ hWσ, omegaOp_apply κ hσ, hposSpec, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hproj (mem_posSpectrumFinset.mp hr).1, hproj (mem_posSpectrumFinset.mp hs).1,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Equivariance of `omegaOp` under simultaneous row/column index equivalence `e : n ≃ m`. -/
theorem omegaOp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) (e : n ≃ m) {σ : Matrix m m ℂ}
    (hσ : σ.PosSemidef) (X : Matrix m m ℂ) :
    omegaOp κ (σ.submatrix e e) (X.submatrix e e) = (omegaOp κ σ X).submatrix e e := by
  let W : Matrix m n ℂ := Matrix.of fun i j ↦ if i = e j then 1 else 0
  have hW : Wᴴ * W = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · simp [e.injective.eq_iff]
    · intro i _ hia; simp [hia]
    · simp
  have hW_conj (A : Matrix m m ℂ) : Wᴴ * A * W = A.submatrix e e := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e b)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro i _ hia; simp [hia]
      · simp
    · intro j _ hjb; simp [hjb]
    · simp
  have hWW : W * Wᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm b)]
    · simp [e.apply_symm_apply]
    · intro j _ hjb
      have hne : b ≠ e j := fun h ↦ hjb (e.symm_apply_eq.mpr h).symm
      simp [hne]
    · simp
  have hσ_sub : Wᴴ * σ * W = σ.submatrix e e := hW_conj σ
  have hσ_back : σ = W * (σ.submatrix e e) * Wᴴ := by
    rw [← hσ_sub]
    calc
      σ = (W * Wᴴ) * σ * (W * Wᴴ) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = W * (Wᴴ * σ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
  have hcov := omegaOp_conj_of_conjTranspose_mul_self κ hW (hσ.submatrix e) X
  rw [← hσ_back, hW_conj X] at hcov
  rw [← hW_conj (omegaOp κ σ X), hcov]
  simp only [← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [Matrix.mul_assoc, hW, Matrix.mul_one]

end OmegaOpCovariance

end Papers.arxiv_1904_06562
