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

public import Papers.arxiv_1904_06562.Purification
public import Papers.arxiv_1904_06562.SDPISingularValue

import Mathlib.Data.Matrix.Mul
import Papers.arxiv_1904_06562.KappaBounds
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Maximal Correlation Characterization of SDPI (`arXiv:1904.06562`)

Equivalence between the square root of the quantum $\chi^2_{\kappa_{1/2}}$ strong data processing
inequality (SDPI) constant $\sqrt{\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}, \sigma)}$ and the
quantum maximal correlation $\mu_{\kappa_{1/2}}((\mathbb{I}_n \otimes \mathcal{E})(|\psi\rangle
\langle\psi|))$ for any purification $|\psi\rangle$ of $\sigma$, from Yu Cao and Jianfeng Lu,
*Tensorization of the strong data processing inequality for quantum chi-square divergences*
(`arXiv:1904.06562v2`, §4 lines 1183–1267):

## Main declarations

- `idTensorMap_kronLeftConj`: equivariance of `Matrix.idTensorMap n₁ E` under left local
  conjugation by `U ⊗ₖ 1`.
- `eigenTranspose`, `eigenTranspose_def`, `eigenTranspose_apply`, `eigenTranspose_inner`,
  `eigenTranspose_involutive`, `trace_mul_eigenTranspose`, `opInner_mhoOp_one_eigenTranspose`,
  `opInner_mhoOp_eq_sum_eigenvectorBasis`, `opInner_mhoOp_eigenTranspose`: transposition with
  respect to the eigenbasis of a Hermitian matrix `σ`, its involutivity, and preservation of the
  $\mho_{\sigma}^{\kappa}$-trace and $\mho_{\sigma}^{\kappa}$-norm.
- `canonicalPurification_channel_partialTraceRight`,
  `canonicalPurification_channel_partialTraceLeft`, `gammaOp_eq_sum_eigenvectorBasis`,
  `canonicalPurification_trace_mul_kron`, `opInner_mhoOp_half_kopOp_eq`,
  `sdpi_max_corr_canonical`: Step (i) of Theorem `thm::sdpi_max_corr`, identifying the marginals
  and bipartite correlation of $(\mathbb{I}_n \otimes \mathcal{E})(|\psi_c\rangle\langle\psi_c|)$
  with `svdCorrSet kappaHalf E σ`.
- `sdpi_max_corr`: main theorem (`thm::sdpi_max_corr`), extending Step (i) to any purification
  `ψ : n × n → ℂ` of `σ` via `purification_unitary_equiv` and `max_corr_isometry_of_posSemidef`.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`):
-  (lines 1200–1204):
  `canonicalPurification_channel_partialTraceRight`,
  `canonicalPurification_channel_partialTraceLeft`.
-  (lines 1183–1267): `eigenTranspose`, `trace_mul_eigenTranspose`,
  `opInner_mhoOp_eigenTranspose`, `canonicalPurification_trace_mul_kron`,
  `opInner_mhoOp_half_kopOp_eq`, `sdpi_max_corr_canonical`, `idTensorMap_kronLeftConj`,
  `sdpi_max_corr`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_1904_06562

/-! ### 1. Left Conjugation Equivariance of `Matrix.idTensorMap` -/

section IdTensorMapEquivariance

private lemma kronLeftConj_apply {m₁ n₁ k : Type*} [Fintype m₁] [Fintype k] [DecidableEq k]
    (U : Matrix n₁ m₁ ℂ) (Y : Matrix (m₁ × k) (m₁ × k) ℂ) (a₁ b₁ : n₁) (a₂ b₂ : k) :
    ((U ⊗ₖ (1 : Matrix k k ℂ)) * Y * (U ⊗ₖ (1 : Matrix k k ℂ))ᴴ) (a₁, a₂) (b₁, b₂) =
      ∑ c₁ : m₁, ∑ d₁ : m₁, (U a₁ c₁ * star (U b₁ d₁)) * Y (c₁, a₂) (d₁, b₂) := by
  have hleft (d₁ : m₁) (d₂ : k) :
      ((U ⊗ₖ (1 : Matrix k k ℂ)) * Y) (a₁, a₂) (d₁, d₂) =
        ∑ c₁ : m₁, U a₁ c₁ * Y (c₁, a₂) (d₁, d₂) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [Finset.sum_eq_single a₂]
    · simp
    · intro c₂ _ hc₂; simp [hc₂.symm]
    · simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, conjTranspose_apply, kronecker_apply,
    Matrix.one_apply, star_mul']
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b₂]
  · simp only [↓reduceIte, star_one, mul_one, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun d₁ _ ↦ ?_
    ring
  · intro d₂ _ hd₂
    exact Finset.sum_eq_zero fun d₁ _ ↦ by simp [hd₂.symm]
  · simp

/-- `Matrix.idTensorMap` is equivariant under local left conjugation by `U ⊗ₖ 1`. -/
theorem idTensorMap_kronLeftConj {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (U : Matrix n₁ m₁ ℂ) (E : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (X : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    Matrix.idTensorMap n₁ E
        ((U ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * X * (U ⊗ₖ (1 : Matrix m₂ m₂ ℂ))ᴴ) =
      (U ⊗ₖ (1 : Matrix n₂ n₂ ℂ)) * Matrix.idTensorMap m₁ E X *
        (U ⊗ₖ (1 : Matrix n₂ n₂ ℂ))ᴴ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  have hsub :
      (((U ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * X * (U ⊗ₖ (1 : Matrix m₂ m₂ ℂ))ᴴ).submatrix
          (a₁, ·) (b₁, ·)) =
        ∑ c₁ : m₁, ∑ d₁ : m₁, (U a₁ c₁ * star (U b₁ d₁)) • X.submatrix (c₁, ·) (d₁, ·) := by
    ext c₂ d₂
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact kronLeftConj_apply U X a₁ b₁ c₂ d₂
  rw [Matrix.idTensorMap_apply, hsub, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [kronLeftConj_apply U (Matrix.idTensorMap m₁ E X) a₁ b₁ a₂ b₂]
  rfl

end IdTensorMapEquivariance

/-! ### 2. Eigenbasis Transpose with Respect to $\sigma$ -/

section EigenTranspose

private lemma toEuclideanLin_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (u w x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec (⇑u) (star ⇑w)) x = ⟪w, x⟫_ℂ • u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma vecMulVec_mul_mul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (u w : EuclideanSpace ℂ n) (X : Matrix n n ℂ) :
    Matrix.vecMulVec (⇑u) (star ⇑u) * X * Matrix.vecMulVec (⇑w) (star ⇑w) =
      ⟪u, Matrix.toEuclideanLin X w⟫_ℂ • Matrix.vecMulVec (⇑u) (star ⇑w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hsInner_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u w : EuclideanSpace ℂ n) :
    hsInner A (Matrix.vecMulVec (⇑u) (star ⇑w)) = star ⟪u, Matrix.toEuclideanLin A w⟫_ℂ := by
  rw [hsInner_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Finset.sum_mul, star_sum,
    star_mul', RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma trace_vecMulVec_mul {n : Type*} [Fintype n] [DecidableEq n]
    (u w : EuclideanSpace ℂ n) (X : Matrix n n ℂ) :
    (Matrix.vecMulVec (⇑u) (star ⇑w) * X).trace = ⟪w, Matrix.toEuclideanLin X u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma isHermitian_eq_sum_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.IsHermitian) :
    ∑ j : n, (hσ.eigenvalues j : ℂ) •
      Matrix.vecMulVec (⇑(hσ.eigenvectorBasis j)) (star ⇑(hσ.eigenvectorBasis j)) = σ := by
  apply Matrix.toEuclideanLin.injective
  apply hσ.eigenvectorBasis.toBasis.ext
  intro k
  have hon := orthonormal_iff_ite.mp hσ.eigenvectorBasis.orthonormal
  simp only [OrthonormalBasis.coe_toBasis, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, toEuclideanLin_vecMulVec, hon, hσ.toEuclideanLin_eigenvectorBasis]
  simp

/-- Transposition of a matrix `F` with respect to the orthonormal eigenbasis
`hσ.eigenvectorBasis` of a Hermitian matrix `σ` (`arXiv:1904.06562`, §4 `main.tex:1227`). -/
def eigenTranspose {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun F :=
    ∑ j : n, ∑ k : n,
      ⟪hσ.eigenvectorBasis k, Matrix.toEuclideanLin F (hσ.eigenvectorBasis j)⟫_ℂ •
        Matrix.vecMulVec (⇑(hσ.eigenvectorBasis j)) (star ⇑(hσ.eigenvectorBasis k))
  map_add' F G := by
    simp only [map_add, LinearMap.add_apply, inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [map_smul, LinearMap.smul_apply, inner_smul_right, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Definitional expansion of `eigenTranspose`. -/
theorem eigenTranspose_def {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) :
    eigenTranspose hσ =
      { toFun := fun F ↦
          ∑ j : n, ∑ k : n,
            ⟪hσ.eigenvectorBasis k, Matrix.toEuclideanLin F (hσ.eigenvectorBasis j)⟫_ℂ •
              Matrix.vecMulVec (⇑(hσ.eigenvectorBasis j)) (star ⇑(hσ.eigenvectorBasis k))
        map_add' := fun F G ↦ by
          simp only [map_add, LinearMap.add_apply, inner_add_right, add_smul,
            Finset.sum_add_distrib]
        map_smul' := fun c F ↦ by
          simp only [map_smul, LinearMap.smul_apply, inner_smul_right, mul_smul, Finset.smul_sum,
            RingHom.id_apply] } := by
  rfl

/-- Application formula for `eigenTranspose`. -/
theorem eigenTranspose_apply {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (F : Matrix n n ℂ) :
    eigenTranspose hσ F =
      ∑ j : n, ∑ k : n,
        ⟪hσ.eigenvectorBasis k, Matrix.toEuclideanLin F (hσ.eigenvectorBasis j)⟫_ℂ •
          Matrix.vecMulVec (⇑(hσ.eigenvectorBasis j)) (star ⇑(hσ.eigenvectorBasis k)) := by
  rfl

/-- Eigenbasis matrix-element swap property of `eigenTranspose`:
`⟪v j, toEuclideanLin (eigenTranspose hσ F) (v k)⟫_ℂ = ⟪v k, toEuclideanLin F (v j)⟫_ℂ`. -/
@[simp]
theorem eigenTranspose_inner {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (F : Matrix n n ℂ) (j k : n) :
    ⟪hσ.eigenvectorBasis j,
        Matrix.toEuclideanLin (eigenTranspose hσ F) (hσ.eigenvectorBasis k)⟫_ℂ =
      ⟪hσ.eigenvectorBasis k, Matrix.toEuclideanLin F (hσ.eigenvectorBasis j)⟫_ℂ := by
  rw [eigenTranspose_apply, map_sum]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
    toEuclideanLin_vecMulVec, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · simp
  · intro a _ haj
    exact Finset.sum_eq_zero fun b _ ↦ by simp [haj.symm]
  · simp

/-- `eigenTranspose hσ` is an involution (`eigenTranspose hσ (eigenTranspose hσ F) = F`). -/
@[simp]
theorem eigenTranspose_involutive {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (F : Matrix n n ℂ) :
    eigenTranspose hσ (eigenTranspose hσ F) = F := by
  let v := hσ.eigenvectorBasis
  apply Matrix.toEuclideanLin.injective
  apply v.toBasis.ext
  intro k
  rw [OrthonormalBasis.coe_toBasis,
    ← v.sum_repr' (Matrix.toEuclideanLin (eigenTranspose hσ (eigenTranspose hσ F)) (v k)),
    ← v.sum_repr' (Matrix.toEuclideanLin F (v k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [v, eigenTranspose_inner]

/-- Trace invariance `(σ * eigenTranspose hσ F).trace = (σ * F).trace`
(`arXiv:1904.06562`, §4 `main.tex:1234–1236`). -/
theorem trace_mul_eigenTranspose {n : Type*} [Fintype n] [DecidableEq n] {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (F : Matrix n n ℂ) :
    (σ * eigenTranspose hσ F).trace = (σ * F).trace := by
  have htr (X : Matrix n n ℂ) :
      (σ * X).trace =
        ∑ j : n, (hσ.eigenvalues j : ℂ) *
          ⟪hσ.eigenvectorBasis j, Matrix.toEuclideanLin X (hσ.eigenvectorBasis j)⟫_ℂ := by
    conv_lhs => rw [← isHermitian_eq_sum_vecMulVec hσ]
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      trace_vecMulVec_mul]
  rw [htr (eigenTranspose hσ F), htr F]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eigenTranspose_inner]

/-- Preservation of the $\mho_{\sigma}^{\kappa}$-pairing with `1` under `eigenTranspose`
(`arXiv:1904.06562`, §4 `main.tex:1233–1236`). -/
theorem opInner_mhoOp_one_eigenTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (F : Matrix n n ℂ) :
    opInner (mhoOp κ σ) 1 (eigenTranspose hσ.isHermitian F) = opInner (mhoOp κ σ) 1 F := by
  rw [hsInner_one_mhoOp_eq_trace hκ hσ, hsInner_one_mhoOp_eq_trace hκ hσ,
    trace_mul_eigenTranspose]

/-- Eigenbasis expansion of `opInner (mhoOp κ σ) F F` for positive definite `σ`. -/
theorem opInner_mhoOp_eq_sum_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) (F : Matrix n n ℂ) :
    opInner (mhoOp κ σ) F F =
      ∑ j : n, ∑ k : n,
        ((hσ.isHermitian.eigenvalues j *
            κ (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues k) *
            ‖⟪hσ.isHermitian.eigenvectorBasis j,
                Matrix.toEuclideanLin F (hσ.isHermitian.eigenvectorBasis k)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  let v := hσ.isHermitian.eigenvectorBasis
  rw [opInner_apply, mhoOp_eq_sum_eigenvectorBasis κ hσ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, vecMulVec_mul_mul_vecMulVec,
    hsInner_apply, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have htr :
      (Fᴴ * Matrix.vecMulVec (⇑(v j)) (star ⇑(v k))).trace =
        star ⟪v j, Matrix.toEuclideanLin F (v k)⟫_ℂ := by
    simpa [hsInner_apply] using hsInner_vecMulVec F (v j) (v k)
  rw [htr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    mul_assoc]

/-- Invariance of the $\mho_{\sigma}^{\kappa}$-norm under `eigenTranspose`
(`arXiv:1904.06562`, §4 `main.tex:1238–1245`). -/
theorem opInner_mhoOp_eigenTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (F : Matrix n n ℂ) :
    opInner (mhoOp κ σ) (eigenTranspose hσ.isHermitian F)
        (eigenTranspose hσ.isHermitian F) =
      opInner (mhoOp κ σ) F F := by
  rw [opInner_mhoOp_eq_sum_eigenvectorBasis κ hσ, opInner_mhoOp_eq_sum_eigenvectorBasis κ hσ,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eigenTranspose_inner]
  have hj : 0 < hσ.isHermitian.eigenvalues j := hσ.eigenvalues_pos j
  have hk : 0 < hσ.isHermitian.eigenvalues k := hσ.eigenvalues_pos k
  have hsym := (isOperatorKappa_iff.mp hκ).2.2.2 _ (div_pos hk hj)
  rw [inv_div] at hsym
  have hcoef :
      hσ.isHermitian.eigenvalues k *
          κ (hσ.isHermitian.eigenvalues k / hσ.isHermitian.eigenvalues j) =
        hσ.isHermitian.eigenvalues j *
          κ (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues k) := by
    calc
      hσ.isHermitian.eigenvalues k *
          κ (hσ.isHermitian.eigenvalues k / hσ.isHermitian.eigenvalues j)
          = hσ.isHermitian.eigenvalues j *
              ((hσ.isHermitian.eigenvalues k / hσ.isHermitian.eigenvalues j) *
                κ (hσ.isHermitian.eigenvalues k / hσ.isHermitian.eigenvalues j)) := by
            field_simp [hj.ne']
      _ = hσ.isHermitian.eigenvalues j *
            κ (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues k) := by
          rw [hsym]
  rw [hcoef]

end EigenTranspose

/-! ### 3. Canonical Purification Marginals, Trace Identity, and Step (i) -/

section CanonicalPurificationStep

private lemma idTensorMap_kronecker {k m₂ n₂ : Type*}
    (E : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (A : Matrix k k ℂ) (B : Matrix m₂ m₂ ℂ) :
    Matrix.idTensorMap k E (A ⊗ₖ B) = A ⊗ₖ E B := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hsub : (A ⊗ₖ B).submatrix (p₁, ·) (q₁, ·) = A p₁ q₁ • B := by
    ext r s; simp [Matrix.submatrix_apply]
  simp only [Matrix.idTensorMap_apply, hsub, map_smul, Matrix.smul_apply, smul_eq_mul,
    kronecker_apply]

private lemma partialTraceRight_idTensorMap {k m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂]
    {E : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ} (hE : Matrix.IsTracePreservingMap E)
    (X : Matrix (k × m₂) (k × m₂) ℂ) :
    (Matrix.idTensorMap k E X).partialTraceRight = X.partialTraceRight := by
  ext i j
  simp only [Matrix.partialTraceRight_apply]
  have htr : (∑ r : n₂, Matrix.idTensorMap k E X (i, r) (j, r)) =
      (E (X.submatrix (i, ·) (j, ·))).trace := rfl
  rw [htr, hE]
  rfl

private lemma partialTraceLeft_idTensorMap {k m₂ n₂ : Type*} [Fintype k]
    (E : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ) (X : Matrix (k × m₂) (k × m₂) ℂ) :
    (Matrix.idTensorMap k E X).partialTraceLeft = E X.partialTraceLeft := by
  ext a b
  have hpt : X.partialTraceLeft = ∑ i : k, X.submatrix (i, ·) (i, ·) := by
    ext r s; simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]
  rw [hpt, map_sum]
  simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply, Matrix.idTensorMap_apply]

/-- Right partial trace of `(id ⊗ E)(|ψ_c⟩⟨ψ_c|)` equals `σ` for any quantum channel `E` and
positive semidefinite `σ`. -/
theorem canonicalPurification_channel_partialTraceRight {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ))).partialTraceRight =
      σ := by
  rw [partialTraceRight_idTensorMap hE.isTracePreservingMap,
    partialTraceRight_pureVecDensity_canonicalPurification hσ]

/-- Left partial trace of `(id ⊗ E)(|ψ_c⟩⟨ψ_c|)` equals `E σ` for any linear map `E` and
positive semidefinite `σ`. -/
theorem canonicalPurification_channel_partialTraceLeft {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ))).partialTraceLeft =
      E σ := by
  rw [partialTraceLeft_idTensorMap,
    partialTraceLeft_pureVecDensity_canonicalPurification hσ]

private lemma cfc_sqrt_eq_sum_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    CFC.sqrt σ =
      ∑ j : n, ((Real.sqrt (hσ.isHermitian.eigenvalues j) : ℝ) : ℂ) •
        Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
          (star ⇑(hσ.isHermitian.eigenvectorBasis j)) := by
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hσ.isHermitian.eigenvalues
  let S : Matrix n n ℂ :=
    ∑ j : n, ((Real.sqrt (lam j) : ℝ) : ℂ) • Matrix.vecMulVec (⇑(v j)) (star ⇑(v j))
  have hS_psd : S.PosSemidef := by
    refine Matrix.posSemidef_sum _ fun j _ ↦ ?_
    simpa [RCLike.real_smul_eq_coe_smul] using
      (Matrix.posSemidef_vecMulVec_self_star (⇑(v j))).smul (Real.sqrt_nonneg (lam j))
  have hmul_proj (j k : n) :
      Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) * Matrix.vecMulVec (⇑(v k)) (star ⇑(v k)) =
        if j = k then Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) else 0 := by
    have hon : ∑ x : n, (v k).ofLp x * star ((v j).ofLp x) = if j = k then 1 else 0 := by
      have h := orthonormal_iff_ite.mp v.orthonormal j k
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [dotProduct] using h
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hfact :
        (∑ x : n, (v j).ofLp a * star ((v j).ofLp x) * ((v k).ofLp x * star ((v k).ofLp b))) =
          (∑ x : n, (v k).ofLp x * star ((v j).ofLp x)) *
            ((v j).ofLp a * star ((v k).ofLp b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hfact, hon]
    by_cases hjk : j = k <;> simp [hjk, Matrix.vecMulVec_apply]
  have hS_sq : S * S = σ := by
    dsimp only [S]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      hmul_proj]
    have hdiag :
        (∑ j : n, ∑ k : n,
            ((Real.sqrt (lam j) * Real.sqrt (lam k) : ℝ) : ℂ) •
              if j = k then Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) else 0) =
          ∑ j : n, (lam j : ℂ) • Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        rw [Real.mul_self_sqrt (hσ.eigenvalues_nonneg j)]
      · intro k _ hkj; simp [hkj.symm]
      · simp
    rw [hdiag]
    exact isHermitian_eq_sum_vecMulVec hσ.isHermitian
  exact CFC.sqrt_eq_iff σ S hσ.nonneg hS_psd.nonneg |>.mpr hS_sq

/-- Eigenbasis expansion of `gammaOp σ F` for positive semidefinite `σ`
(`arXiv:1904.06562`, §4 `main.tex:1219`). -/
theorem gammaOp_eq_sum_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) (F : Matrix n n ℂ) :
    gammaOp σ F =
      ∑ j : n, ∑ k : n,
        ((Real.sqrt (hσ.isHermitian.eigenvalues j) *
            Real.sqrt (hσ.isHermitian.eigenvalues k) : ℝ) : ℂ) •
          ⟪hσ.isHermitian.eigenvectorBasis j,
              Matrix.toEuclideanLin F (hσ.isHermitian.eigenvectorBasis k)⟫_ℂ •
            Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis k)) := by
  rw [gammaOp_apply, cfc_sqrt_eq_sum_vecMulVec hσ, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    vecMulVec_mul_mul_vecMulVec]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, ← Complex.ofReal_mul]

/-- Key bipartite trace identity for the canonical purification (`arXiv:1904.06562`,
§4 `main.tex:1222–1226`):
`Tr((id ⊗ E)(|ψ_c⟩⟨ψ_c|) * (eigenTranspose hσ F ⊗ Gᴴ)) = hsInner G (E (gammaOp σ F))`. -/
theorem canonicalPurification_trace_mul_kron {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) {σ : Matrix n n ℂ} (hσ : σ.PosSemidef)
    (F G : Matrix n n ℂ) :
    (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ)) *
        (eigenTranspose hσ.isHermitian F ⊗ₖ Gᴴ)).trace =
      hsInner G (E (gammaOp σ F)) := by
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hσ.isHermitian.eigenvalues
  let P (j k : n) : Matrix n n ℂ := Matrix.vecMulVec (⇑(v j)) (star ⇑(v k))
  let Ftilde : Matrix n n ℂ := eigenTranspose hσ.isHermitian F
  have hleft :
      (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ)) *
          (Ftilde ⊗ₖ Gᴴ)).trace =
        ∑ j : n, ∑ k : n,
          ((Real.sqrt (lam j) * Real.sqrt (lam k) : ℝ) : ℂ) *
            (P j k * Ftilde).trace * (E (P j k) * Gᴴ).trace := by
    rw [canonicalPurification_pureVecDensity_eq_sum hσ]
    simp only [map_sum, map_smul, idTensorMap_kronecker, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]
  have hright :
      hsInner G (E (gammaOp σ F)) =
        ∑ j : n, ∑ k : n,
          ((Real.sqrt (lam j) * Real.sqrt (lam k) : ℝ) : ℂ) *
            ⟪v j, Matrix.toEuclideanLin F (v k)⟫_ℂ * hsInner G (E (P j k)) := by
    rw [gammaOp_eq_sum_eigenvectorBasis hσ F]
    simp only [map_sum, map_smul, hsInner_apply, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]
  rw [hleft, hright]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hP : (P j k * Ftilde).trace = ⟪v j, Matrix.toEuclideanLin F (v k)⟫_ℂ := by
    rw [show P j k = Matrix.vecMulVec (⇑(v j)) (star ⇑(v k)) from rfl,
      trace_vecMulVec_mul, show Ftilde = eigenTranspose hσ.isHermitian F from rfl,
      eigenTranspose_inner]
  have hE : (E (P j k) * Gᴴ).trace = hsInner G (E (P j k)) := by
    rw [Matrix.trace_mul_comm, hsInner_apply]
  rw [hP, hE]

/-- Hilbert–Schmidt reduction of `opInner (mhoOp kappaHalf (E σ)) (kopOp E σ F) G`
(`arXiv:1904.06562`, §4 `main.tex:1214, 1260`). -/
theorem opInner_mhoOp_half_kopOp_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    {σ : Matrix m m ℂ} (hEσ : (E σ).PosDef) (F : Matrix m m ℂ) (G : Matrix n n ℂ) :
    opInner (mhoOp kappaHalf (E σ)) (kopOp E σ F) G = hsInner (E (gammaOp σ F)) G := by
  rw [opInner_apply, mhoOp_half_eq_gammaOp hEσ.posSemidef, kopOp_apply,
    ← hsInner_omegaOp_self_symm,
    show omegaOp kappaHalf (E σ) (gammaOp (E σ) G) = G from
      LinearMap.congr_fun (omegaOp_half_comp_gammaOp hEσ) G]

private lemma star_hsInner {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    star (hsInner A B) = hsInner B A := by
  rw [hsInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- Step (i) of `thm::sdpi_max_corr`: `Real.sqrt (sdpiConst kappaHalf E σ)` equals
`kappaMaxCorr kappaHalf` evaluated on the channel output of the canonical purification
`canonicalPurification σ`. -/
theorem sdpi_max_corr_canonical {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef)
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    (hEσ : (E σ).PosDef) :
    Real.sqrt (sdpiConst kappaHalf E σ) =
      kappaMaxCorr kappaHalf
        (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ))) := by
  rw [sdpi_svd isOperatorKappa_kappaHalf hE hσ_dm hσ hEσ, kappaMaxCorr_def]
  congr 1
  ext r
  simp only [mem_svdCorrSet, Set.mem_ofPred_eq]
  rw [canonicalPurification_channel_partialTraceRight hE hσ.posSemidef,
    canonicalPurification_channel_partialTraceLeft E hσ.posSemidef]
  constructor
  · rintro ⟨F, G, hF1, hG1, hFn, hGn, rfl⟩
    refine ⟨eigenTranspose hσ.isHermitian F, G, ?_, hG1, ?_, hGn, ?_⟩
    · rw [opInner_mhoOp_one_eigenTranspose isOperatorKappa_kappaHalf hσ.posSemidef, hF1]
    · rw [opInner_mhoOp_eigenTranspose isOperatorKappa_kappaHalf hσ, hFn]
    · rw [canonicalPurification_trace_mul_kron E hσ.posSemidef, ← star_hsInner, norm_star,
        ← opInner_mhoOp_half_kopOp_eq E hEσ]
  · rintro ⟨F', G, hF1, hG1, hFn, hGn, rfl⟩
    refine ⟨eigenTranspose hσ.isHermitian F', G, ?_, hG1, ?_, hGn, ?_⟩
    · rw [opInner_mhoOp_one_eigenTranspose isOperatorKappa_kappaHalf hσ.posSemidef, hF1]
    · rw [opInner_mhoOp_eigenTranspose isOperatorKappa_kappaHalf hσ, hFn]
    · rw [opInner_mhoOp_half_kopOp_eq E hEσ, ← star_hsInner, norm_star,
        ← canonicalPurification_trace_mul_kron E hσ.posSemidef, eigenTranspose_involutive]

end CanonicalPurificationStep

/-! ### 4. Main Theorem (`thm::sdpi_max_corr`) -/

section MainTheorem

/-- **Theorem `thm::sdpi_max_corr`** (`arXiv:1904.06562`, §4 `main.tex:1183–1198`): for any
positive definite density matrix $\sigma$ and quantum channel $\mathcal{E}$ with
$\mathcal{E}(\sigma) > 0$, and for any purification $|\psi\rangle$ of $\sigma$ on $n \times n$
($\mathrm{Tr}_1(|\psi\rangle\langle\psi|) = \sigma$),
$\sqrt{\eta_{\chi^2_{\kappa_{1/2}}}(\mathcal{E}, \sigma)} =
\mu_{\kappa_{1/2}}\!\bigl((\mathbb{I}_n \otimes \mathcal{E})(|\psi\rangle\langle\psi|)\bigr)$.
-/
theorem sdpi_max_corr {n : Type*} [Fintype n] [DecidableEq n]
    {σ : Matrix n n ℂ} (hσ_dm : σ.IsDensityMatrix) (hσ : σ.PosDef)
    {E : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    (hEσ : (E σ).PosDef) {ψ : n × n → ℂ}
    (hψ : (Matrix.pureVecDensity ψ).partialTraceLeft = σ) :
    Real.sqrt (sdpiConst kappaHalf E σ) =
      kappaMaxCorr kappaHalf (Matrix.idTensorMap n E (Matrix.pureVecDensity ψ)) := by
  obtain ⟨U, hU, -, hψ_eq⟩ := purification_unitary_equiv hσ hψ
  have hmap :
      Matrix.idTensorMap n E (Matrix.pureVecDensity ψ) =
        (U ⊗ₖ (1 : Matrix n n ℂ)) *
          Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ)) *
          (U ⊗ₖ (1 : Matrix n n ℂ))ᴴ := by
    rw [hψ_eq, idTensorMap_kronLeftConj]
  have h1 : (1 : Matrix n n ℂ)ᴴ * 1 = 1 := by simp
  have hρc_psd :
      (Matrix.idTensorMap n E (Matrix.pureVecDensity (canonicalPurification σ))).PosSemidef :=
    hE.isCompletelyPositiveMap.isPositiveMap_idTensorMap n
      (Matrix.pureVecDensity_posSemidef _)
  rw [hmap, max_corr_isometry_of_posSemidef isOperatorKappa_kappaHalf hU h1 hρc_psd,
    sdpi_max_corr_canonical hσ_dm hσ hE hEσ]

end MainTheorem

end Papers.arxiv_1904_06562
