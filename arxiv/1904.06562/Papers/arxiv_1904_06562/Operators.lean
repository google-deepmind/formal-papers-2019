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

public import Papers.arxiv_1904_06562.Defs

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Metric and Weight Operators for Quantum Chi-Square Divergences

Properties of the spectral projectors `spectralProj`, Petz/Temme metric operator `omegaOp`,
weight operator `gammaOp`, and dual weight operator `mhoOp` from Yu Cao and Jianfeng Lu,
*Tensorization of the strong data processing inequality for quantum chi-square divergences*
(`arXiv:1904.06562v2`, §2.1 lines 499–525, 539 and §2.3 lines 577–676):

- Spectral projectors and eigenbasis expansions (`eqn::Omega_decomp`, `eqn::mho_decomp`,
  `main.tex:501-503`).
- Complete positivity of `gammaOp`, `omegaOp kappaHalf`, and uniqueness of `kappaHalf`.
- `lem::prop_Omega_op` (`eqn::AA_omega_kappa`, `eqn::inner_omega_unit`): positivity, symmetry,
  Hermitian preservation, invertibility, and trace/unity identities for `omegaOp`.
- `lem::prop_Omega_op_composite` (`eqn::Omega_op_composite`, `eqn::omega_op_tensorize`):
  marginal action on Kronecker products and tensorization uniqueness of `kappaHalf`.
- `lem::mho_op`: positivity, symmetry, Hermitian preservation, `mhoOp κ σ 1 = σ`,
  invertibility, and isometric covariance of `mhoOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1904_06562

private lemma kappa_pos {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {x : ℝ} (hx : 0 < x) :
    0 < κ x :=
  (isOperatorKappa_iff.mp hκ).1 x hx

private lemma kappa_one {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) : κ 1 = 1 :=
  (isOperatorKappa_iff.mp hκ).2.2.1

private lemma kappa_sym {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {x : ℝ} (hx : 0 < x) :
    x * κ x = κ x⁻¹ :=
  (isOperatorKappa_iff.mp hκ).2.2.2 x hx

/-! ### 1. Spectral Projectors and Eigenbasis Expansions -/

section SpectralProjectors

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every spectral projector `spectralProj σ r` is Hermitian. -/
theorem spectralProj_isHermitian (σ : Matrix n n ℂ) (r : ℝ) :
    (spectralProj σ r).IsHermitian := by
  classical
  rw [spectralProj_def]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)

/-- Every spectral projector `spectralProj σ r` is idempotent. -/
theorem spectralProj_mul_self (σ : Matrix n n ℂ) (r : ℝ) :
    spectralProj σ r * spectralProj σ r = spectralProj σ r := by
  classical
  rw [spectralProj_def, ← cfc_mul _ _ σ (σ.finite_real_spectrum.continuousOn _)
    (σ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun t _ ↦ ?_
  split_ifs <;> simp

/-- Distinct spectral projectors `spectralProj σ r` and `spectralProj σ s` are orthogonal. -/
theorem spectralProj_mul_of_ne (σ : Matrix n n ℂ) {r s : ℝ} (hrs : r ≠ s) :
    spectralProj σ r * spectralProj σ s = 0 := by
  classical
  rw [spectralProj_def, spectralProj_def, ← cfc_mul _ _ σ
    (σ.finite_real_spectrum.continuousOn _) (σ.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ σ]
  refine cfc_congr fun t _ ↦ ?_
  by_cases htr : t = r
  · subst htr; simp [hrs]
  · simp [htr]

/-- For positive definite `σ`, the spectral projectors over `posSpectrumFinset σ` sum to `1`. -/
theorem sum_spectralProj_posSpectrum_eq_one {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    ∑ r ∈ posSpectrumFinset σ, spectralProj σ r = 1 := by
  classical
  simp_rw [spectralProj_def]
  rw [← cfc_sum _ σ _ (fun r _ ↦ σ.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ σ hσ.isHermitian.isSelfAdjoint]
  refine cfc_congr fun t ht ↦ ?_
  have ht_pos : 0 < t := by
    obtain ⟨i, rfl⟩ := hσ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
    exact hσ.eigenvalues_pos i
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro r _ hrt; simp [hrt.symm]
  · intro hnt; exact False.elim (hnt (mem_posSpectrumFinset.mpr ⟨ht_pos, ht⟩))

/-- Multiplying a spectral projector `spectralProj σ r` by `σ` scales it by `r`. -/
theorem spectralProj_mul_eq_smul (σ : Matrix n n ℂ) (r : ℝ) :
    spectralProj σ r * σ = (r : ℂ) • spectralProj σ r := by
  classical
  by_cases hσ : σ.IsHermitian
  · rw [spectralProj_def, hσ.cfc_mul, Complex.coe_smul,
      ← cfc_smul r (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) σ
        (σ.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases htr : t = r <;> simp [htr]
  · have hsa : ¬IsSelfAdjoint σ := mt isHermitian_iff_isSelfAdjoint.mpr hσ
    rw [spectralProj_def, cfc_apply_of_not_predicate σ hsa, zero_mul, smul_zero]

/-- Spectral projector expansion of `cfc f σ` over any finite set `s` covering `spectrum ℝ σ`. -/
theorem cfc_eq_sum_spectralProj (σ : Matrix n n ℂ) {s : Finset ℝ}
    (hs : spectrum ℝ σ ⊆ s) (f : ℝ → ℝ) :
    cfc f σ = ∑ r ∈ s, (f r : ℂ) • spectralProj σ r := by
  classical
  by_cases hσ : σ.IsHermitian
  · have hterm (r : ℝ) : (f r : ℂ) • spectralProj σ r =
        cfc (fun t : ℝ ↦ f r • (if t = r then (1 : ℝ) else 0)) σ := by
      rw [spectralProj_def, Complex.coe_smul,
        ← cfc_smul (f r) (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) σ
          (σ.finite_real_spectrum.continuousOn _)]
    simp_rw [hterm]
    rw [← cfc_sum _ σ s (fun r _ ↦ σ.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun t ht ↦ ?_
    simp only [Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t]
    · simp
    · intro r _ hrt; simp [hrt.symm]
    · intro hnt; exact False.elim (hnt (hs ht))
  · have hsa : ¬IsSelfAdjoint σ := mt isHermitian_iff_isSelfAdjoint.mpr hσ
    simp [spectralProj_def, cfc_apply_of_not_predicate σ hsa]

private lemma cfc_eq_sum_posSpectrumFinset_of_map_zero {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f σ = ∑ r ∈ posSpectrumFinset σ, (f r : ℂ) • spectralProj σ r := by
  classical
  have hs : spectrum ℝ σ ⊆ ↑(insert (0 : ℝ) (posSpectrumFinset σ)) := by
    intro t ht
    obtain ⟨i, rfl⟩ := hσ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
    refine Finset.mem_coe.mpr ?_
    rcases (hσ.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact Finset.mem_insert_of_mem (mem_posSpectrumFinset.mpr ⟨hpos, ht⟩)
  rw [cfc_eq_sum_spectralProj σ hs f]
  by_cases h0 : (0 : ℝ) ∈ posSpectrumFinset σ
  · rw [Finset.insert_eq_of_mem h0]
  · rw [Finset.sum_insert h0, hf0, Complex.ofReal_zero, zero_smul, zero_add]

/-- Every positive semidefinite matrix `σ` equals the sum of its positive eigenvalues times
their spectral projectors. -/
theorem eq_sum_posSpectrumFinset_smul_spectralProj {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    σ = ∑ r ∈ posSpectrumFinset σ, (r : ℂ) • spectralProj σ r := by
  simpa using (cfc_id' ℝ σ hσ.isHermitian.isSelfAdjoint).symm.trans
    (cfc_eq_sum_posSpectrumFinset_of_map_zero hσ (f := id) rfl)

private lemma mem_spectrum_iff_spectralProj_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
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

private lemma toEuclideanLin_vecMulVec (u w x : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec (⇑u) (star ⇑w)) x = ⟪w, x⟫_ℂ • u := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

private lemma vecMulVec_mul_mul_vecMulVec (u w : EuclideanSpace ℂ n) (X : Matrix n n ℂ) :
    Matrix.vecMulVec (⇑u) (star ⇑u) * X * Matrix.vecMulVec (⇑w) (star ⇑w) =
      ⟪u, Matrix.toEuclideanLin X w⟫_ℂ • Matrix.vecMulVec (⇑u) (star ⇑w) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma pos_of_eigenbasis_mulVec {m : Type*} [Fintype m] {σ : Matrix m m ℂ} (hσ : σ.PosDef)
    (v : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (lam : m → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) (j : m) :
    0 < lam j := by
  classical
  have hvne : (⇑(v j) : m → ℂ) ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (v.orthonormal.ne_zero j)
  have hpos : 0 < RCLike.re (star ⇑(v j) ⬝ᵥ σ *ᵥ ⇑(v j)) := hσ.re_dotProduct_pos hvne
  rw [hv j, dotProduct_smul, smul_eq_mul, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, orthonormal_iff_ite.mp v.orthonormal j j] at hpos
  simpa using hpos

private lemma mem_posSpectrumFinset_of_eigenbasis {σ : Matrix n n ℂ}
    (hσ : σ.IsHermitian) (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) {j : n} (hj : 0 < lam j) :
    lam j ∈ posSpectrumFinset σ := by
  refine mem_posSpectrumFinset.mpr ⟨hj, (mem_spectrum_iff_spectralProj_ne_zero hσ).mpr fun h0 ↦ ?_⟩
  have heig : Matrix.toEuclideanLin σ (v j) = (lam j : ℂ) • v j := by
    ext i; simp [Matrix.toLpLin_apply, hv j]
  have hact := hσ.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun t : ℝ ↦ if t = lam j then (1 : ℝ) else 0) heig
  rw [← spectralProj_def, h0, map_zero, LinearMap.zero_apply] at hact
  simp at hact
  exact v.orthonormal.ne_zero j hact.symm

private lemma spectralProj_eq_sum_eigenbasis {σ : Matrix n n ℂ} (hσ : σ.IsHermitian)
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) (r : ℝ) :
    spectralProj σ r =
      ∑ j ∈ Finset.univ.filter (fun j ↦ lam j = r),
        Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) := by
  classical
  apply Matrix.toEuclideanLin.injective
  apply v.toBasis.ext
  intro k
  have heig : Matrix.toEuclideanLin σ (v k) = (lam k : ℂ) • v k := by
    ext i; simp [Matrix.toLpLin_apply, hv k]
  have hact := hσ.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun t : ℝ ↦ if t = r then (1 : ℝ) else 0) heig
  rw [← spectralProj_def] at hact
  have hon := orthonormal_iff_ite.mp v.orthonormal
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hact, map_sum]
  simp_rw [LinearMap.sum_apply, toEuclideanLin_vecMulVec, hon]
  by_cases hkr : lam k = r <;> simp [hkr]

private lemma sum_vecMulVec_eigenbasis_eq_one (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    ∑ j : n, Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) = 1 := by
  classical
  apply Matrix.toEuclideanLin.injective
  apply v.toBasis.ext
  intro k
  have hon := orthonormal_iff_ite.mp v.orthonormal
  simp only [OrthonormalBasis.coe_toBasis, map_sum, LinearMap.sum_apply,
    toEuclideanLin_vecMulVec, hon]
  simp

private lemma sum_posSpectrum_proj_eq_eigenbasis {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) (c : ℝ → ℝ → ℝ) (X : Matrix n n ℂ) :
    ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((c r s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) =
      ∑ j : n, ∑ m : n, ((c (lam j) (lam m) : ℝ) : ℂ) •
        (Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) * X *
          Matrix.vecMulVec (⇑(v m)) (star ⇑(v m))) := by
  classical
  have hmaps : ∀ j ∈ (Finset.univ : Finset n), lam j ∈ posSpectrumFinset σ := fun j _ ↦
    mem_posSpectrumFinset_of_eigenbasis hσ.isHermitian v lam hv
      (pos_of_eigenbasis_mulVec hσ v lam hv j)
  have hstep :
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((c r s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) =
      ∑ r ∈ posSpectrumFinset σ, ∑ j ∈ Finset.univ with lam j = r,
        ∑ s ∈ posSpectrumFinset σ, ∑ m ∈ Finset.univ with lam m = s,
          ((c (lam j) (lam m) : ℝ) : ℂ) •
            (Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)) * X *
              Matrix.vecMulVec (⇑(v m)) (star ⇑(v m))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [spectralProj_eq_sum_eigenbasis hσ.isHermitian v lam hv r,
      spectralProj_eq_sum_eigenbasis hσ.isHermitian v lam hv s,
      Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hm).2]
  rw [hstep, Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_fiberwise_of_maps_to hmaps _

/-- Eigenbasis expansion of `omegaOp κ σ` for positive definite `σ` and any orthonormal
eigenbasis `(v, lam)`. -/
theorem omegaOp_eq_sum_eigenbasis (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) :
    omegaOp κ σ =
      ∑ j : n, ∑ m : n, ((κ (lam j / lam m) / lam m : ℝ) : ℂ) •
        lrMul (Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)))
          (Matrix.vecMulVec (⇑(v m)) (star ⇑(v m))) := by
  ext1 X
  rw [omegaOp_apply κ hσ.posSemidef]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply]
  exact sum_posSpectrum_proj_eq_eigenbasis hσ v lam hv (fun r s ↦ κ (r / s) / s) X

/-- Eigenbasis expansion of `omegaOp κ σ` in the canonical eigenbasis
`hσ.isHermitian.eigenvectorBasis`. -/
theorem omegaOp_eq_sum_eigenvectorBasis (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    omegaOp κ σ =
      ∑ j : n, ∑ m : n,
        ((κ (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues m) /
          hσ.isHermitian.eigenvalues m : ℝ) : ℂ) •
          lrMul (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis j)))
            (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis m))
              (star ⇑(hσ.isHermitian.eigenvectorBasis m))) :=
  omegaOp_eq_sum_eigenbasis κ hσ hσ.isHermitian.eigenvectorBasis hσ.isHermitian.eigenvalues
    fun j ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hσ.isHermitian.mulVec_eigenvectorBasis j

/-- Eigenbasis expansion of `mhoOp κ σ` for positive definite `σ` and any orthonormal eigenbasis
`(v, lam)`. -/
theorem mhoOp_eq_sum_eigenbasis (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) :
    mhoOp κ σ =
      ∑ j : n, ∑ m : n, ((lam j * κ (lam j / lam m) : ℝ) : ℂ) •
        lrMul (Matrix.vecMulVec (⇑(v j)) (star ⇑(v j)))
          (Matrix.vecMulVec (⇑(v m)) (star ⇑(v m))) := by
  ext1 X
  rw [mhoOp_apply κ hσ.posSemidef]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply]
  exact sum_posSpectrum_proj_eq_eigenbasis hσ v lam hv (fun r s ↦ r * κ (r / s)) X

/-- Eigenbasis expansion of `mhoOp κ σ` in the canonical eigenbasis
`hσ.isHermitian.eigenvectorBasis`. -/
theorem mhoOp_eq_sum_eigenvectorBasis (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    mhoOp κ σ =
      ∑ j : n, ∑ m : n,
        ((hσ.isHermitian.eigenvalues j *
          κ (hσ.isHermitian.eigenvalues j / hσ.isHermitian.eigenvalues m) : ℝ) : ℂ) •
          lrMul (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis j))
              (star ⇑(hσ.isHermitian.eigenvectorBasis j)))
            (Matrix.vecMulVec (⇑(hσ.isHermitian.eigenvectorBasis m))
              (star ⇑(hσ.isHermitian.eigenvectorBasis m))) :=
  mhoOp_eq_sum_eigenbasis κ hσ hσ.isHermitian.eigenvectorBasis hσ.isHermitian.eigenvalues
    fun j ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hσ.isHermitian.mulVec_eigenvectorBasis j

/-- Equivalence between the right-inversion and left-inversion forms of `omegaOp κ σ`,
corresponding to $R_{\sigma}^{-1} \kappa(L_{\sigma} R_{\sigma}^{-1}) = L_{\sigma}^{-1}
\kappa(R_{\sigma} L_{\sigma}^{-1})$ via $x \kappa(x) = \kappa(x^{-1})$. -/
theorem omegaOp_left_eq_right {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (X : Matrix n n ℂ) :
    omegaOp κ σ X =
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((r⁻¹ * κ (s / r) : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
  rw [omegaOp_apply κ hσ]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
  have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
  have hsym := kappa_sym hκ (div_pos hr_pos hs_pos)
  rw [inv_div] at hsym
  rw [show κ (r / s) / s = r⁻¹ * κ (s / r) by rw [← hsym]; field_simp [hr_pos.ne', hs_pos.ne']]

end SpectralProjectors

/-! ### 2. Weight Operator `gammaOp`, `mhoOp`, and `kappaHalf` Complete Positivity -/

section GammaAndKappaHalf

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma idTensorMap_lrMul_conjTranspose {k m p : Type*} [Fintype k] [DecidableEq k]
    [Fintype p] (K : Matrix m p ℂ) (X : Matrix (k × p) (k × p) ℂ) :
    Matrix.idTensorMap k (lrMul K Kᴴ) X =
      ((1 : Matrix k k ℂ) ⊗ₖ K) * X * ((1 : Matrix k k ℂ) ⊗ₖ K)ᴴ := by
  have hleft (a : k) (i : m) (d : k) (q : p) :
      (((1 : Matrix k k ℂ) ⊗ₖ K) * X) (a, i) (d, q) = ∑ r : p, K i r * X (a, r) (d, q) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · simp
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, lrMul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    hleft, conjTranspose_apply, kronecker_apply, Matrix.one_apply, submatrix_apply]
  rw [Finset.sum_eq_single b]
  · simp [Finset.sum_mul, mul_assoc]
  · intro d _ hdb; simp [hdb.symm]
  · simp

private lemma lrMul_conjTranspose_isCompletelyPositiveMap {m p : Type*} [Finite m] [Fintype p]
    (K : Matrix m p ℂ) : Matrix.IsCompletelyPositiveMap (lrMul K Kᴴ) := by
  intro k X hX
  rw [idTensorMap_lrMul_conjTranspose]
  exact hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ K)

private lemma cfc_sqrt_eq_cfc_real {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    CFC.sqrt σ = cfc Real.sqrt σ := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ σ hσ.nonneg]
  refine cfc_congr fun x _ ↦ ?_
  rw [Real.coe_sqrt, Real.coe_toNNReal']
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [(not_le.mp hx).le, Real.sqrt_eq_zero_of_nonpos (not_le.mp hx).le]

private lemma cfc_sqrt_eq_sum_posSpectrumFinset {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    CFC.sqrt σ = ∑ t ∈ posSpectrumFinset σ, ((Real.sqrt t : ℝ) : ℂ) • spectralProj σ t :=
  (cfc_sqrt_eq_cfc_real hσ).trans (cfc_eq_sum_posSpectrumFinset_of_map_zero hσ Real.sqrt_zero)

/-- The weight operator `gammaOp σ` is completely positive for every matrix `σ`. -/
theorem gammaOp_isCompletelyPositiveMap (σ : Matrix n n ℂ) :
    Matrix.IsCompletelyPositiveMap (gammaOp σ) := by
  have hEq : gammaOp σ = lrMul (CFC.sqrt σ) (CFC.sqrt σ)ᴴ := by
    rw [gammaOp_def, (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq]
  rw [hEq]
  exact lrMul_conjTranspose_isCompletelyPositiveMap (CFC.sqrt σ)

/-- For positive definite `σ`, `omegaOp kappaHalf σ` equals left-right multiplication by
`(CFC.sqrt σ)⁻¹`. -/
theorem omegaOp_half_eq_lrMul_inv_sqrt {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    omegaOp kappaHalf σ = lrMul (CFC.sqrt σ)⁻¹ (CFC.sqrt σ)⁻¹ := by
  have hinv_eq : (CFC.sqrt σ)⁻¹ = cfc (fun t : ℝ ↦ (Real.sqrt t)⁻¹) σ := by
    rw [cfc_sqrt_eq_cfc_real hσ.posSemidef, nonsing_inv_eq_ringInverse, ← cfc_inv Real.sqrt σ]
    intro t ht
    obtain ⟨i, rfl⟩ := hσ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
    exact (Real.sqrt_pos.mpr (hσ.eigenvalues_pos i)).ne'
  have hsum_inv :
      (CFC.sqrt σ)⁻¹ =
        ∑ r ∈ posSpectrumFinset σ, ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • spectralProj σ r := by
    rw [hinv_eq, cfc_eq_sum_spectralProj σ (s := posSpectrumFinset σ)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mem_posSpectrumFinset.mp hr).1.le]
    · intro t ht
      obtain ⟨i, rfl⟩ := hσ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ ht
      exact mem_posSpectrumFinset.mpr ⟨hσ.eigenvalues_pos i, ht⟩
  ext1 X
  rw [omegaOp_apply kappaHalf hσ.posSemidef, lrMul_apply]
  conv_rhs => rw [hsum_inv, Finset.sum_mul, Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
  have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
  rw [smul_smul, ← Complex.ofReal_mul, kappaHalf_apply]
  have hcoef : (r / s) ^ (-(1 / 2 : ℝ)) / s = r ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) := by
    rw [Real.div_rpow hr_pos.le hs_pos.le, Real.rpow_neg hr_pos.le, Real.rpow_neg hs_pos.le]
    have hmul : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s := by
      rw [← Real.rpow_add hs_pos]; norm_num
    field_simp [(Real.rpow_pos_of_pos hr_pos (1 / 2 : ℝ)).ne',
      (Real.rpow_pos_of_pos hs_pos (1 / 2 : ℝ)).ne']
    rw [sq, hmul]
  rw [hcoef, mul_comm]

/-- Left composition of `omegaOp kappaHalf σ` with `gammaOp σ` is the identity for positive
definite `σ`. -/
theorem omegaOp_half_comp_gammaOp {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    omegaOp kappaHalf σ ∘ₗ gammaOp σ = LinearMap.id := by
  have hdet : IsUnit (CFC.sqrt σ).det := (isUnit_iff_isUnit_det _).mp
    (isUnit_of_mul_isUnit_left
      (by rw [CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]; exact hσ.isUnit))
  ext1 X
  simp only [LinearMap.comp_apply, omegaOp_half_eq_lrMul_inv_sqrt hσ, lrMul_apply, gammaOp_apply,
    LinearMap.id_apply, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Right composition of `gammaOp σ` with `omegaOp kappaHalf σ` is the identity for positive
definite `σ`. -/
theorem gammaOp_comp_omegaOp_half {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    gammaOp σ ∘ₗ omegaOp kappaHalf σ = LinearMap.id := by
  have hdet : IsUnit (CFC.sqrt σ).det := (isUnit_iff_isUnit_det _).mp
    (isUnit_of_mul_isUnit_left
      (by rw [CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg]; exact hσ.isUnit))
  ext1 X
  simp only [LinearMap.comp_apply, omegaOp_half_eq_lrMul_inv_sqrt hσ, lrMul_apply, gammaOp_apply,
    LinearMap.id_apply, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- For positive semidefinite `σ`, `mhoOp κ σ = gammaOp σ ∘ₗ omegaOp κ σ ∘ₗ gammaOp σ`. -/
theorem mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp (κ : ℝ → ℝ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) :
    mhoOp κ σ = gammaOp σ ∘ₗ omegaOp κ σ ∘ₗ gammaOp σ := by
  have hsqrt := cfc_sqrt_eq_sum_posSpectrumFinset hσ
  have hsqrt_mul (r : ℝ) (hr : r ∈ posSpectrumFinset σ) :
      CFC.sqrt σ * spectralProj σ r = ((Real.sqrt r : ℝ) : ℂ) • spectralProj σ r := by
    rw [hsqrt, Finset.sum_mul, Finset.sum_eq_single r]
    · rw [smul_mul_assoc, spectralProj_mul_self]
    · intro t _ htr; rw [smul_mul_assoc, spectralProj_mul_of_ne σ htr, smul_zero]
    · exact fun hnr ↦ False.elim (hnr hr)
  have mul_hsqrt (s : ℝ) (hs : s ∈ posSpectrumFinset σ) :
      spectralProj σ s * CFC.sqrt σ = ((Real.sqrt s : ℝ) : ℂ) • spectralProj σ s := by
    rw [hsqrt, Finset.mul_sum, Finset.sum_eq_single s]
    · rw [mul_smul_comm, spectralProj_mul_self]
    · intro t _ hts; rw [mul_smul_comm, spectralProj_mul_of_ne σ hts.symm, smul_zero]
    · exact fun hns ↦ False.elim (hns hs)
  ext1 X
  simp only [LinearMap.comp_apply, mhoOp_apply κ hσ, gammaOp_apply, omegaOp_apply κ hσ,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
  have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
  rw [Matrix.mul_smul, Matrix.smul_mul]
  have hP :
      CFC.sqrt σ * (spectralProj σ r * (CFC.sqrt σ * X * CFC.sqrt σ) * spectralProj σ s) *
          CFC.sqrt σ =
        ((r * s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
    have h1 : CFC.sqrt σ * spectralProj σ r * CFC.sqrt σ = (r : ℂ) • spectralProj σ r := by
      rw [hsqrt_mul r hr, smul_mul_assoc, mul_hsqrt r hr, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hr_pos.le]
    have h2 : CFC.sqrt σ * spectralProj σ s * CFC.sqrt σ = (s : ℂ) • spectralProj σ s := by
      rw [hsqrt_mul s hs, smul_mul_assoc, mul_hsqrt s hs, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hs_pos.le]
    calc
      CFC.sqrt σ * (spectralProj σ r * (CFC.sqrt σ * X * CFC.sqrt σ) * spectralProj σ s) *
          CFC.sqrt σ
          = (CFC.sqrt σ * spectralProj σ r * CFC.sqrt σ) * X *
              (CFC.sqrt σ * spectralProj σ s * CFC.sqrt σ) := by simp only [Matrix.mul_assoc]
      _ = ((r * s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
          rw [h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
            ← Complex.ofReal_mul]
  rw [hP, smul_smul, ← Complex.ofReal_mul,
    show κ (r / s) / s * (r * s) = r * κ (r / s) by field_simp [hs_pos.ne']]

/-- For positive semidefinite `σ`, `mhoOp kappaHalf σ = gammaOp σ`. -/
theorem mhoOp_half_eq_gammaOp {σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    mhoOp kappaHalf σ = gammaOp σ := by
  ext1 X
  rw [mhoOp_apply kappaHalf hσ, gammaOp_apply]
  conv_rhs =>
    rw [cfc_sqrt_eq_sum_posSpectrumFinset hσ, Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
  have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
  rw [smul_smul, ← Complex.ofReal_mul, kappaHalf_apply]
  have hcoef : r * (r / s) ^ (-(1 / 2 : ℝ)) = Real.sqrt r * Real.sqrt s := by
    rw [Real.div_rpow hr_pos.le hs_pos.le, Real.rpow_neg hr_pos.le, Real.rpow_neg hs_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    field_simp [(Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr hs_pos).ne']
    nlinarith [Real.sq_sqrt hr_pos.le]
  rw [hcoef, mul_comm]

/-- For positive definite `σ`, `omegaOp kappaHalf σ` is completely positive. -/
theorem omegaOp_half_isCompletelyPositiveMap {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    Matrix.IsCompletelyPositiveMap (omegaOp kappaHalf σ) := by
  have hEq : omegaOp kappaHalf σ = lrMul (CFC.sqrt σ)⁻¹ ((CFC.sqrt σ)⁻¹)ᴴ := by
    rw [omegaOp_half_eq_lrMul_inv_sqrt hσ, (CFC.sqrt_nonneg σ).posSemidef.isHermitian.inv.eq]
  rw [hEq]
  exact lrMul_conjTranspose_isCompletelyPositiveMap (CFC.sqrt σ)⁻¹

/-- For positive definite `σ`, `Ring.inverse (omegaOp kappaHalf σ)` is completely positive. -/
theorem omegaOp_half_inv_isCompletelyPositiveMap {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    Matrix.IsCompletelyPositiveMap (Ring.inverse (omegaOp kappaHalf σ)) := by
  let u : (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)ˣ :=
    ⟨omegaOp kappaHalf σ, gammaOp σ, omegaOp_half_comp_gammaOp hσ, gammaOp_comp_omegaOp_half hσ⟩
  rw [show Ring.inverse (omegaOp kappaHalf σ) = gammaOp σ from by
    simpa [u] using Ring.inverse_unit u]
  exact gammaOp_isCompletelyPositiveMap σ

private lemma twoState_isDensityMatrix_posDef {x : ℝ} (hx : 0 < x) :
    let σ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun i : Fin 2 ↦
        ((if i = 0 then x / (1 + x) else 1 / (1 + x) : ℝ) : ℂ)
    σ.IsDensityMatrix ∧ σ.PosDef := by
  intro σ
  have h1x : 0 < 1 + x := by positivity
  have hpd : σ.PosDef := Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr (by
    fin_cases i <;> positivity)
  have htr : σ.trace = 1 := by
    simp only [σ, Matrix.trace_diagonal, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [← Complex.ofReal_add, ← add_div, add_comm x 1, div_self h1x.ne', Complex.ofReal_one]
  exact ⟨Matrix.isDensityMatrix_iff.mpr ⟨hpd.posSemidef, htr⟩, hpd⟩

private lemma omegaOp_diagonal_entry {m : Type*} [Fintype m] [DecidableEq m] (κ : ℝ → ℝ)
    {lam : m → ℝ} (hlam : ∀ j, 0 < lam j) (X : Matrix m m ℂ) (j k : m) :
    omegaOp κ (Matrix.diagonal fun i ↦ (lam i : ℂ)) X j k =
      ((κ (lam j / lam k) / lam k : ℝ) : ℂ) * X j k := by
  let σ : Matrix m m ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have hσ : σ.PosDef := Matrix.PosDef.diagonal fun i ↦ Complex.zero_lt_real.mpr (hlam i)
  let v : OrthonormalBasis m ℂ (EuclideanSpace ℂ m) := EuclideanSpace.basisFun m ℂ
  have hv : ∀ i, σ *ᵥ ⇑(v i) = (lam i : ℂ) • ⇑(v i) := fun i ↦ by
    ext q; simp [σ, v, Matrix.mulVec_diagonal]; by_cases hqi : q = i <;> simp [hqi]
  rw [omegaOp_eq_sum_eigenbasis κ hσ v lam hv]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hbasis (a b : m) :
      (Matrix.vecMulVec (⇑(v a)) (star ⇑(v a)) * X *
          Matrix.vecMulVec (⇑(v b)) (star ⇑(v b))) j k =
        if a = j ∧ b = k then X j k else 0 := by
    simp only [v, EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · by_cases haj : a = j <;> by_cases hbk : b = k <;> simp [haj, hbk]
      · intro r _ hra; simp [hra]
      · simp
    · intro r _ hrb; simp [hrb]
    · simp
  simp_rw [hbasis]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro a _ haj; exact Finset.sum_eq_zero fun b _ ↦ by simp [haj]
  · simp

private lemma fin2_bell_cp_quad {T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hT : Matrix.IsCompletelyPositiveMap T) (c : Fin 2 → Fin 2 → ℝ)
    (hc : ∀ i j : Fin 2, T (Matrix.single i j (1 : ℂ)) i j = (c i j : ℂ)) (a b : ℝ) :
    0 ≤ a ^ 2 * c 0 0 + a * b * (c 0 1 + c 1 0) + b ^ 2 * c 1 1 := by
  let e : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.vecMulVec e (star e)
  have hM : (Matrix.idTensorMap (Fin 2) T bell).PosSemidef :=
    hT 2 (Matrix.posSemidef_vecMulVec_self_star e)
  have hbell_sub (i j : Fin 2) : bell.submatrix (i, ·) (j, ·) = Matrix.single i j (1 : ℂ) := by
    ext r s
    simp only [bell, Matrix.submatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, e,
      Matrix.single_apply]
    by_cases hr : i = r <;> by_cases hs : j = s <;> simp [hr, hs]
  let w : Fin 2 × Fin 2 → ℂ := fun p ↦
    if p = (0, 0) then (a : ℂ) else if p = (1, 1) then (b : ℂ) else 0
  have hq := hM.re_dotProduct_nonneg w
  have hval :
      RCLike.re (star w ⬝ᵥ (Matrix.idTensorMap (Fin 2) T bell) *ᵥ w) =
        a ^ 2 * c 0 0 + a * b * (c 0 1 + c 1 0) + b ^ 2 * c 1 1 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.idTensorMap_apply, hbell_sub, hc, w, Pi.star_apply, ↓reduceIte, Complex.star_def,
      map_zero, Complex.conj_ofReal, Fin.isValue, Prod.mk.injEq, one_ne_zero, zero_ne_one,
      and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add]
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  linarith

/-- Uniqueness of `kappaHalf` among operator weights whose metric operator and its inverse are
both completely positive on `2 × 2` full-rank states. -/
theorem omegaOp_half_unique_cp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (hcp : ∀ σ : Matrix (Fin 2) (Fin 2) ℂ, σ.IsDensityMatrix → σ.PosDef →
      Matrix.IsCompletelyPositiveMap (omegaOp κ σ) ∧
        Matrix.IsCompletelyPositiveMap (Ring.inverse (omegaOp κ σ))) :
    ∀ x ∈ Set.Ioi (0 : ℝ), κ x = kappaHalf x := by
  intro x hx
  rw [Set.mem_Ioi] at hx
  have h1x : 0 < 1 + x := by positivity
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then x / (1 + x) else 1 / (1 + x)
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> positivity
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  obtain ⟨hdm, hpd⟩ := twoState_isDensityMatrix_posDef hx
  have hc_pos : ∀ j m : Fin 2, 0 < κ (lam j / lam m) / lam m := fun j m ↦
    div_pos (kappa_pos hκ (div_pos (hlam j) (hlam m))) (hlam m)
  let invOmega : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X ↦ Matrix.of fun j m ↦ (((κ (lam j / lam m) / lam m)⁻¹ : ℝ) : ℂ) * X j m
      map_add' := fun X Y ↦ by ext j m; simp [mul_add]
      map_smul' := fun c X ↦ by ext j m; simp; ring }
  have hleft : invOmega * omegaOp κ σ = 1 := by
    ext1 X; ext j m
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, invOmega, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      σ, omegaOp_diagonal_entry κ hlam, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (hc_pos j m).ne', Complex.ofReal_one, one_mul]
  have hright : omegaOp κ σ * invOmega = 1 := by
    ext1 X; ext j m
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, σ, omegaOp_diagonal_entry κ hlam, invOmega, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (hc_pos j m).ne', Complex.ofReal_one, one_mul]
  have hinv_eq : Ring.inverse (omegaOp κ σ) = invOmega := by
    let u : (Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
      ⟨omegaOp κ σ, invOmega, hright, hleft⟩
    simpa [u] using Ring.inverse_unit u
  have hlam01 : lam 0 / lam 1 = x := by
    simp only [lam, ↓reduceIte, Fin.isValue, one_ne_zero]; field_simp [h1x.ne']
  have hlam10 : lam 1 / lam 0 = x⁻¹ := by
    simp only [lam, ↓reduceIte, Fin.isValue, one_ne_zero]; field_simp [hx.ne', h1x.ne']
  let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ κ (lam i / lam j) / lam j
  have hc00 : c 0 0 = (lam 0)⁻¹ := by simp [c, div_self (hlam 0).ne', kappa_one hκ]
  have hc11 : c 1 1 = (lam 1)⁻¹ := by simp [c, div_self (hlam 1).ne', kappa_one hκ]
  have hc01 : c 0 1 = κ x / lam 1 := by simp [c, hlam01]
  have hc10 : c 1 0 = κ x / lam 1 := by
    rw [show c 1 0 = κ x⁻¹ / lam 0 by simp [c, hlam10], ← kappa_sym hκ hx]
    simp only [lam, ↓reduceIte, Fin.isValue, one_ne_zero]
    field_simp [hx.ne', h1x.ne']
  have hq1 := fin2_bell_cp_quad (hcp σ hdm hpd).1 c
    (fun i j ↦ by rw [omegaOp_diagonal_entry κ hlam]; simp [c]) (-(κ x / lam 1)) (lam 0)⁻¹
  rw [hc00, hc11, hc01, hc10] at hq1
  have h_upper : (κ x) ^ 2 ≤ x⁻¹ := by
    have hsub : (κ x / lam 1) ^ 2 ≤ (lam 0)⁻¹ * (lam 1)⁻¹ := by
      have hre : 0 ≤ (lam 0)⁻¹ * ((lam 0)⁻¹ * (lam 1)⁻¹ - (κ x / lam 1) ^ 2) := by linarith
      nlinarith [inv_pos.mpr (hlam 0)]
    have hmul := mul_le_mul_of_nonneg_right hsub (sq_nonneg (lam 1))
    rw [show (κ x / lam 1) ^ 2 * (lam 1) ^ 2 = (κ x) ^ 2 by field_simp [(hlam 1).ne'],
      show (lam 0)⁻¹ * (lam 1)⁻¹ * (lam 1) ^ 2 = x⁻¹ by
        rw [← hlam10]; field_simp [(hlam 0).ne', (hlam 1).ne']] at hmul
    exact hmul
  have hq2 := fin2_bell_cp_quad (hinv_eq ▸ (hcp σ hdm hpd).2) (fun i j ↦ (c i j)⁻¹)
    (fun i j ↦ by simp [invOmega, c]) (-(lam 1 / κ x)) (lam 0)
  rw [hc00, hc11, hc01, hc10, inv_inv, inv_inv, inv_div] at hq2
  have hκx : 0 < κ x := kappa_pos hκ hx
  have h_lower : x⁻¹ ≤ (κ x) ^ 2 := by
    have hsub : (lam 1 / κ x) ^ 2 ≤ lam 0 * lam 1 := by
      have hre : 0 ≤ lam 0 * (lam 0 * lam 1 - (lam 1 / κ x) ^ 2) := by linarith
      nlinarith [hlam 0]
    have hmul := mul_le_mul_of_nonneg_right hsub (sq_nonneg (κ x))
    rw [show (lam 1 / κ x) ^ 2 * (κ x) ^ 2 = (lam 1) ^ 2 by field_simp [hκx.ne']] at hmul
    have hdiv : (lam 1) ^ 2 / (lam 0 * lam 1) ≤ (κ x) ^ 2 :=
      (div_le_iff₀ (mul_pos (hlam 0) (hlam 1))).mpr (by linarith)
    rwa [show (lam 1) ^ 2 / (lam 0 * lam 1) = x⁻¹ by
      rw [← hlam10]; field_simp [(hlam 0).ne', (hlam 1).ne']] at hdiv
  have hsq : (κ x) ^ 2 = x⁻¹ := le_antisymm h_upper h_lower
  have hhalf_sq : (kappaHalf x) ^ 2 = x⁻¹ := by
    rw [kappaHalf_apply, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]
  have hhalf_pos : 0 < kappaHalf x := by rw [kappaHalf_apply]; exact Real.rpow_pos_of_pos hx _
  nlinarith [sq_nonneg (κ x - kappaHalf x), hsq, hhalf_sq]

end GammaAndKappaHalf

/-! ### 3. Basic Properties of $\Omega_{\sigma}^{\kappa}$ (`lem::prop_Omega_op`) -/

section OmegaOpProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hsInner_vecMulVec (A : Matrix n n ℂ) (u w : EuclideanSpace ℂ n) :
    hsInner A (Matrix.vecMulVec (⇑u) (star ⇑w)) = star ⟪u, Matrix.toEuclideanLin A w⟫_ℂ := by
  rw [hsInner_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Finset.sum_mul, star_sum,
    star_mul', RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Eigenbasis expansion of the $\Omega_{\sigma}^{\kappa}$-inner product
$\langle A, \Omega_{\sigma}^{\kappa}(A) \rangle_{\mathrm{HS}}$ for positive definite `σ`. -/
theorem hsInner_omegaOp_eq_sum_eigenbasis (κ : ℝ → ℝ) {σ : Matrix n n ℂ} (hσ : σ.PosDef)
    (v : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (lam : n → ℝ)
    (hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j)) (A : Matrix n n ℂ) :
    hsInner A (omegaOp κ σ A) =
      ∑ j : n, ∑ m : n,
        ((κ (lam j / lam m) / lam m * ‖⟪v j, Matrix.toEuclideanLin A (v m)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [omegaOp_eq_sum_eigenbasis κ hσ v lam hv]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, vecMulVec_mul_mul_vecMulVec,
    hsInner_apply, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have htr : (Aᴴ * Matrix.vecMulVec (⇑(v j)) (star ⇑(v m))).trace =
      star ⟪v j, Matrix.toEuclideanLin A (v m)⟫_ℂ := by
    simpa [hsInner_apply] using hsInner_vecMulVec A (v j) (v m)
  rw [htr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]

private lemma re_trace_conjTranspose_mul_proj {m : Type*} [Fintype m]
    (P Q A : Matrix m m ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (Aᴴ * (P * A * Q)).trace = ((RCLike.re (Aᴴ * (P * A * Q)).trace : ℝ) : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  change star (Aᴴ * (P * A * Q)).trace = (Aᴴ * (P * A * Q)).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP.eq, hQ.eq]
  calc
    (Q * (Aᴴ * P) * A).trace = (A * (Q * (Aᴴ * P))).trace := Matrix.trace_mul_comm _ A
    _ = ((A * Q) * Aᴴ * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P * ((A * Q) * Aᴴ)).trace := Matrix.trace_mul_comm _ P
    _ = ((P * A * Q) * Aᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᴴ * (P * A * Q)).trace := Matrix.trace_mul_comm _ Aᴴ

/-- For `IsOperatorKappa κ` and positive semidefinite `σ`, `hsInner A (omegaOp κ σ A)` has
nonnegative real part for every matrix `A`. -/
theorem hsInner_omegaOp_nonneg {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (A : Matrix n n ℂ) :
    0 ≤ RCLike.re (hsInner A (omegaOp κ σ A)) := by
  rw [hsInner_apply, omegaOp_apply κ hσ, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_nonneg fun s hs ↦ ?_
  have hcoef : 0 < κ (r / s) / s :=
    div_pos (kappa_pos hκ (div_pos (mem_posSpectrumFinset.mp hr).1
      (mem_posSpectrumFinset.mp hs).1)) (mem_posSpectrumFinset.mp hs).1
  have hterm : 0 ≤ RCLike.re (Aᴴ * (spectralProj σ r * A * spectralProj σ s)).trace := by
    let P := spectralProj σ r
    let Q := spectralProj σ s
    have hP_eq : Pᴴ = P := (spectralProj_isHermitian σ r).eq
    have hQ_eq : Qᴴ = Q := (spectralProj_isHermitian σ s).eq
    have hcyc : (Aᴴ * (P * A * Q)).trace = ((P * A * Q) * (P * A * Q)ᴴ).trace := by
      symm
      calc
        ((P * A * Q) * (P * A * Q)ᴴ).trace
            = (((P * A) * (Q * Q)) * Aᴴ * P).trace := by
          simp only [Matrix.conjTranspose_mul, hP_eq, hQ_eq, Matrix.mul_assoc]
        _ = (P * ((P * A * Q) * Aᴴ)).trace := by
          rw [show Q * Q = Q from spectralProj_mul_self σ s]; exact Matrix.trace_mul_comm _ P
        _ = ((P * A * Q) * Aᴴ).trace := by
          simp only [← Matrix.mul_assoc]; rw [show P * P = P from spectralProj_mul_self σ r]
        _ = (Aᴴ * (P * A * Q)).trace := Matrix.trace_mul_comm _ Aᴴ
    rw [hcyc]
    exact (RCLike.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg).1
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact mul_nonneg hcoef.le hterm

/-- For `IsOperatorKappa κ`, positive definite `σ`, and nonzero `A`,
`0 < RCLike.re (hsInner A (omegaOp κ σ A))`. -/
theorem hsInner_omegaOp_pos {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) {A : Matrix n n ℂ} (hA : A ≠ 0) :
    0 < RCLike.re (hsInner A (omegaOp κ σ A)) := by
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hσ.isHermitian.eigenvalues
  have hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j) := fun j ↦ by
    simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hσ.isHermitian.mulVec_eigenvectorBasis j
  rw [hsInner_omegaOp_eq_sum_eigenbasis κ hσ v lam hv]
  simp only [map_sum]
  have hterm_nonneg : ∀ j m : n,
      0 ≤ κ (lam j / lam m) / lam m * ‖⟪v j, Matrix.toEuclideanLin A (v m)⟫_ℂ‖ ^ 2 :=
    fun j m ↦ mul_nonneg
      (div_pos (kappa_pos hκ (div_pos (hσ.eigenvalues_pos j) (hσ.eigenvalues_pos m)))
        (hσ.eigenvalues_pos m)).le (sq_nonneg _)
  have hex : ∃ j m : n, ⟪v j, Matrix.toEuclideanLin A (v m)⟫_ℂ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hA
    apply Matrix.toEuclideanLin.injective
    apply v.toBasis.ext
    intro m
    simp only [OrthonormalBasis.coe_toBasis, map_zero, LinearMap.zero_apply]
    rw [← v.sum_repr' (Matrix.toEuclideanLin A (v m))]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j m]
  obtain ⟨j₀, m₀, hj₀m₀⟩ := hex
  have hpos_term :
      0 < κ (lam j₀ / lam m₀) / lam m₀ * ‖⟪v j₀, Matrix.toEuclideanLin A (v m₀)⟫_ℂ‖ ^ 2 :=
    mul_pos
      (div_pos (kappa_pos hκ (div_pos (hσ.eigenvalues_pos j₀) (hσ.eigenvalues_pos m₀)))
        (hσ.eigenvalues_pos m₀)) (sq_pos_of_pos (norm_pos_iff.mpr hj₀m₀))
  exact hpos_term.trans_le
    ((Finset.single_le_sum (fun m _ ↦ hterm_nonneg j₀ m) (Finset.mem_univ m₀)).trans
      (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ hterm_nonneg j m)
        (Finset.mem_univ j₀)))

/-- For any `κ`, `σ`, and `A`, the imaginary part of `hsInner A (omegaOp κ σ A)` is zero. -/
theorem hsInner_omegaOp_im_eq_zero (κ : ℝ → ℝ) (σ A : Matrix n n ℂ) :
    (hsInner A (omegaOp κ σ A)).im = 0 := by
  by_cases hσ : σ.PosSemidef
  · rw [hsInner_apply, omegaOp_apply κ hσ, Matrix.mul_sum, Matrix.trace_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      re_trace_conjTranspose_mul_proj _ _ A (spectralProj_isHermitian σ r)
        (spectralProj_isHermitian σ s),
      ← Complex.ofReal_mul, Complex.ofReal_im]
  · simp [hsInner_apply, omegaOp_of_not_posSemidef κ hσ]

/-- Symmetry of `omegaOp κ σ` with respect to the Hilbert–Schmidt inner product. -/
theorem hsInner_omegaOp_self_symm (κ : ℝ → ℝ) (σ A B : Matrix n n ℂ) :
    hsInner A (omegaOp κ σ B) = hsInner (omegaOp κ σ A) B := by
  by_cases hσ : σ.PosSemidef
  · rw [hsInner_apply, hsInner_apply, omegaOp_apply κ hσ, omegaOp_apply κ hσ]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.conjTranspose_sum, Matrix.sum_mul,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    simp only [Matrix.conjTranspose_mul, (spectralProj_isHermitian σ r).eq,
      (spectralProj_isHermitian σ s).eq, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ (spectralProj σ s)]
    simp only [Matrix.mul_assoc]
  · simp [hsInner_apply, omegaOp_of_not_posSemidef κ hσ]

/-- For `IsOperatorKappa κ`, `omegaOp κ σ` is star-preserving (Hermitian-preserving). -/
theorem omegaOp_isStarPreservingMap {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (σ : Matrix n n ℂ) :
    Matrix.IsStarPreservingMap (omegaOp κ σ) := by
  intro A
  by_cases hσ : σ.PosSemidef
  · rw [omegaOp_apply κ hσ, omegaOp_apply κ hσ, Matrix.conjTranspose_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
    have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
    have hsym := kappa_sym hκ (div_pos hs_pos hr_pos)
    rw [inv_div] at hsym
    have hcoef : κ (s / r) / r = κ (r / s) / s := by
      rw [← hsym]; field_simp [hr_pos.ne', hs_pos.ne']
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (spectralProj_isHermitian σ r).eq,
      (spectralProj_isHermitian σ s).eq, Matrix.mul_assoc, hcoef]
  · simp [omegaOp_of_not_posSemidef κ hσ]

/-- For `IsOperatorKappa κ`, `omegaOp κ σ` maps Hermitian matrices to Hermitian matrices. -/
theorem IsHermitian.omegaOp {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (σ : Matrix n n ℂ)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : (omegaOp κ σ A).IsHermitian :=
  (omegaOp_isStarPreservingMap hκ σ).isHermitian hA

/-- For `IsOperatorKappa κ` and positive definite `σ`, `omegaOp κ σ` is invertible (`IsUnit`). -/
theorem omegaOp_isUnit_of_posDef {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) : IsUnit (omegaOp κ σ) := by
  let invOmega : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun X ↦ ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((s / κ (r / s) : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s)
      map_add' := fun X Y ↦ by
        simp [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by simp [smul_comm c, Finset.smul_sum] }
  have hcollapse (f g : ℝ → ℝ → ℝ)
      (hfg : ∀ r ∈ posSpectrumFinset σ, ∀ s ∈ posSpectrumFinset σ, f r s * g r s = 1)
      (X : Matrix n n ℂ) :
      (∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((f r s : ℝ) : ℂ) • (spectralProj σ r *
          (∑ r' ∈ posSpectrumFinset σ, ∑ s' ∈ posSpectrumFinset σ,
            ((g r' s' : ℝ) : ℂ) • (spectralProj σ r' * X * spectralProj σ s')) *
          spectralProj σ s)) = X := by
    have hterm r (hr : r ∈ posSpectrumFinset σ) s (hs : s ∈ posSpectrumFinset σ) :
        spectralProj σ r * (∑ r' ∈ posSpectrumFinset σ, ∑ s' ∈ posSpectrumFinset σ,
            ((g r' s' : ℝ) : ℂ) • (spectralProj σ r' * X * spectralProj σ s')) *
          spectralProj σ s = ((g r s : ℝ) : ℂ) • (spectralProj σ r * X * spectralProj σ s) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (spectralProj σ r), spectralProj_mul_self, spectralProj_mul_self]
        · intro s' _ hs's
          simp only [Matrix.mul_assoc, spectralProj_mul_of_ne σ hs's, Matrix.mul_zero, smul_zero]
        · exact fun hns ↦ False.elim (hns hs)
      · intro r' _ hr'r
        exact Finset.sum_eq_zero fun s' _ ↦ by
          simp only [← Matrix.mul_assoc, spectralProj_mul_of_ne σ hr'r.symm,
            Matrix.zero_mul, smul_zero]
      · exact fun hnr ↦ False.elim (hnr hr)
    calc
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
          ((f r s : ℝ) : ℂ) • (spectralProj σ r *
            (∑ r' ∈ posSpectrumFinset σ, ∑ s' ∈ posSpectrumFinset σ,
              ((g r' s' : ℝ) : ℂ) • (spectralProj σ r' * X * spectralProj σ s')) *
            spectralProj σ s)
          = ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
              spectralProj σ r * X * spectralProj σ s := by
            refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
            rw [hterm r hr s hs, smul_smul, ← Complex.ofReal_mul, hfg r hr s hs,
              Complex.ofReal_one, one_smul]
      _ = (∑ r ∈ posSpectrumFinset σ, spectralProj σ r) * X *
            ∑ s ∈ posSpectrumFinset σ, spectralProj σ s := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = X := by rw [sum_spectralProj_posSpectrum_eq_one hσ, Matrix.one_mul, Matrix.mul_one]
  have hcancel : ∀ r ∈ posSpectrumFinset σ, ∀ s ∈ posSpectrumFinset σ,
      (s / κ (r / s)) * (κ (r / s) / s) = 1 := fun r hr s hs ↦ by
    have hs_pos : 0 < s := (mem_posSpectrumFinset.mp hs).1
    have hκ_pos : 0 < κ (r / s) := kappa_pos hκ (div_pos (mem_posSpectrumFinset.mp hr).1 hs_pos)
    field_simp [hs_pos.ne', hκ_pos.ne']
  have hleft : invOmega * omegaOp κ σ = 1 := by
    ext1 X
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, invOmega, LinearMap.coe_mk, AddHom.coe_mk,
      omegaOp_apply κ hσ.posSemidef]
    exact hcollapse _ _ hcancel X
  have hright : omegaOp κ σ * invOmega = 1 := by
    ext1 X
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.one_eq_id,
      LinearMap.id_apply, omegaOp_apply κ hσ.posSemidef, invOmega, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact hcollapse _ _ (fun r hr s hs ↦ by rw [mul_comm]; exact hcancel r hr s hs) X
  exact ⟨⟨omegaOp κ σ, invOmega, hright, hleft⟩, rfl⟩

/-- For `IsOperatorKappa κ` and positive definite `σ`, `Ring.inverse (omegaOp κ σ)` is
star-preserving. -/
theorem omegaOp_inv_isStarPreservingMap {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    Matrix.IsStarPreservingMap (Ring.inverse (omegaOp κ σ)) := by
  intro A
  have hu : IsUnit (omegaOp κ σ) := omegaOp_isUnit_of_posDef hκ hσ
  let T := omegaOp κ σ
  let Tinv := Ring.inverse T
  have hT (X : Matrix n n ℂ) : T (Tinv X) = X := by
    simpa [T, Tinv, Module.End.mul_eq_comp] using
      LinearMap.congr_fun (Ring.mul_inverse_cancel T hu) X
  have hTinv (X : Matrix n n ℂ) : Tinv (T X) = X := by
    simpa [T, Tinv, Module.End.mul_eq_comp] using
      LinearMap.congr_fun (Ring.inverse_mul_cancel T hu) X
  have hstar : T (Tinv Aᴴ) = T (Tinv A)ᴴ := by
    rw [hT Aᴴ, omegaOp_isStarPreservingMap hκ σ, hT A]
  simpa [hTinv] using congrArg Tinv hstar

/-- For `IsOperatorKappa κ`, positive definite `σ`, and nonzero `A`,
`0 < RCLike.re (hsInner A (Ring.inverse (omegaOp κ σ) A))`. -/
theorem omegaOp_inv_pos_hsInner {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) {A : Matrix n n ℂ} (hA : A ≠ 0) :
    0 < RCLike.re (hsInner A (Ring.inverse (omegaOp κ σ) A)) := by
  have hu : IsUnit (omegaOp κ σ) := omegaOp_isUnit_of_posDef hκ hσ
  let B : Matrix n n ℂ := Ring.inverse (omegaOp κ σ) A
  have hωB : omegaOp κ σ B = A := by
    simpa [B, Module.End.mul_eq_comp] using
      LinearMap.congr_fun (Ring.mul_inverse_cancel (omegaOp κ σ) hu) A
  have hB : B ≠ 0 := fun hB0 ↦ hA (by rw [← hωB, hB0, map_zero])
  change 0 < RCLike.re (hsInner A B)
  rw [← hωB, ← hsInner_omegaOp_self_symm κ σ B B]
  exact hsInner_omegaOp_pos hκ hσ hB

/-- For `IsOperatorKappa κ` and positive definite `σ`, `omegaOp κ σ σ = 1`. -/
theorem omegaOp_self {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ} (hσ : σ.PosDef) :
    omegaOp κ σ σ = 1 := by
  rw [omegaOp_apply κ hσ.posSemidef]
  have hdiag :
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((κ (r / s) / s : ℝ) : ℂ) • (spectralProj σ r * σ * spectralProj σ s) =
      ∑ r ∈ posSpectrumFinset σ, spectralProj σ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_eq_single r]
    · have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
      rw [spectralProj_mul_eq_smul, smul_mul_assoc, spectralProj_mul_self, smul_smul,
        ← Complex.ofReal_mul, div_self hr_pos.ne', kappa_one hκ, one_div,
        inv_mul_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul]
    · intro s _ hsr
      rw [spectralProj_mul_eq_smul, smul_mul_assoc, spectralProj_mul_of_ne σ hsr.symm,
        smul_zero, smul_zero]
    · exact fun hnr ↦ False.elim (hnr hr)
  rw [hdiag, sum_spectralProj_posSpectrum_eq_one hσ]

/-- Right unity pairing: `hsInner A (omegaOp κ σ σ) = (Aᴴ).trace`. -/
theorem hsInner_omegaOp_unit_right {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) (A : Matrix n n ℂ) :
    hsInner A (omegaOp κ σ σ) = (Aᴴ).trace := by
  rw [omegaOp_self hκ hσ, hsInner_apply, Matrix.mul_one]

/-- Left unity pairing: `hsInner σ (omegaOp κ σ A) = A.trace`. -/
theorem hsInner_omegaOp_unit_left {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) (A : Matrix n n ℂ) :
    hsInner σ (omegaOp κ σ A) = A.trace := by
  rw [hsInner_omegaOp_self_symm, omegaOp_self hκ hσ, hsInner_apply, conjTranspose_one,
    Matrix.one_mul]

/-- For any density matrix `ρ`, `hsInner ρ (omegaOp κ σ σ) = 1` and `hsInner σ (omegaOp κ σ ρ) = 1`.
-/
theorem hsInner_omegaOp_density {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ ρ : Matrix n n ℂ}
    (hσ : σ.PosDef) (hρ : ρ.IsDensityMatrix) :
    hsInner ρ (omegaOp κ σ σ) = 1 ∧ hsInner σ (omegaOp κ σ ρ) = 1 :=
  ⟨by rw [hsInner_omegaOp_unit_right hκ hσ ρ, hρ.isHermitian.eq, hρ.trace],
   by rw [hsInner_omegaOp_unit_left hκ hσ ρ, hρ.trace]⟩

end OmegaOpProperties

/-! ### 4. Composite Systems and Tensorization (`lem::prop_Omega_op_composite`) -/

section CompositeSystems

private lemma kronecker_sum_right {l m n p ι : Type*} (s : Finset ι) (A : Matrix l m ℂ)
    (B : ι → Matrix n p ℂ) :
    A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, (A ⊗ₖ B i) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_kronecker_left {l m n p ι : Type*} (s : Finset ι) (A : ι → Matrix l m ℂ)
    (B : Matrix n p ℂ) :
    (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, (A i ⊗ₖ B) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private noncomputable def kronBasis {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    OrthonormalBasis (m × n) ℂ (EuclideanSpace ℂ (m × n)) := by
  classical
  let f : m × n → EuclideanSpace ℂ (m × n) := fun p ↦
    WithLp.toLp 2 fun q : m × n ↦ (u p.1).ofLp q.1 * (w p.2).ofLp q.2
  have hon : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (f q).ofLp ⬝ᵥ star (f p).ofLp = if p = q then 1 else 0
    simp only [f, dotProduct, Pi.star_apply, star_mul']
    rw [Fintype.sum_prod_type]
    dsimp only
    have hfact :
        (∑ a : m, ∑ b : n,
            (u q.1).ofLp a * (w q.2).ofLp b *
              (star ((u p.1).ofLp a) * star ((w p.2).ofLp b))) =
          (∑ a : m, (u q.1).ofLp a * star ((u p.1).ofLp a)) *
            (∑ b : n, (w q.2).ofLp b * star ((w p.2).ofLp b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfact]
    have hu : (∑ a : m, (u q.1).ofLp a * star ((u p.1).ofLp a)) = ⟪u p.1, u q.1⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hw : (∑ b : n, (w q.2).ofLp b * star ((w p.2).ofLp b)) = ⟪w p.2, w q.2⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    rw [hu, hw, orthonormal_iff_ite.mp u.orthonormal, orthonormal_iff_ite.mp w.orthonormal]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2, Prod.ext_iff]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    rcases isEmpty_or_nonempty (m × n) with _ | _
    · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by rw [finrank_euclideanSpace])]
  exact OrthonormalBasis.mk hon hsp

private lemma kronBasis_apply {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (p q : m × n) :
    (kronBasis u w p).ofLp q = (u p.1).ofLp q.1 * (w p.2).ofLp q.2 := by
  rw [kronBasis]; simp [OrthonormalBasis.coe_mk]

private lemma vecMulVec_kronBasis {m n : Type*} [Fintype m] [Fintype n]
    (u : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (w : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (j : m) (p : n) :
    Matrix.vecMulVec (⇑(kronBasis u w (j, p))) (star ⇑(kronBasis u w (j, p))) =
      Matrix.vecMulVec (⇑(u j)) (star ⇑(u j)) ⊗ₖ Matrix.vecMulVec (⇑(w p)) (star ⇑(w p)) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, kronBasis_apply, kronecker_apply, star_mul']
  ring

private lemma kronBasis_eigenvector_mulVec {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {σ₁ : Matrix m m ℂ} {σ₂ : Matrix n n ℂ}
    (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian) (jp : m × n) :
    (σ₁ ⊗ₖ σ₂) *ᵥ ⇑(kronBasis hσ₁.eigenvectorBasis hσ₂.eigenvectorBasis jp) =
      ((hσ₁.eigenvalues jp.1 * hσ₂.eigenvalues jp.2 : ℝ) : ℂ) •
        ⇑(kronBasis hσ₁.eigenvectorBasis hσ₂.eigenvectorBasis jp) := by
  have hu : σ₁ *ᵥ ⇑(hσ₁.eigenvectorBasis jp.1) =
      (hσ₁.eigenvalues jp.1 : ℂ) • ⇑(hσ₁.eigenvectorBasis jp.1) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hσ₁.mulVec_eigenvectorBasis jp.1
  have hw : σ₂ *ᵥ ⇑(hσ₂.eigenvectorBasis jp.2) =
      (hσ₂.eigenvalues jp.2 : ℂ) • ⇑(hσ₂.eigenvectorBasis jp.2) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hσ₂.mulVec_eigenvectorBasis jp.2
  ext ⟨a, b⟩
  have hmul := Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul hu hw
  have hfun : (fun ij : m × n ↦
      (hσ₁.eigenvectorBasis jp.1).ofLp ij.1 * (hσ₂.eigenvectorBasis jp.2).ofLp ij.2) =
      ⇑(kronBasis hσ₁.eigenvectorBasis hσ₂.eigenvectorBasis jp) := by
    ext ⟨x, y⟩; exact (kronBasis_apply _ _ jp (x, y)).symm
  rw [hfun] at hmul
  simpa [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul] using congrFun hmul (a, b)

private lemma vecMulVec_mul_eigenvector_proj {m : Type*} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} (hσ : σ.IsHermitian) (p₁ p₂ : m) :
    Matrix.vecMulVec (⇑(hσ.eigenvectorBasis p₁)) (star ⇑(hσ.eigenvectorBasis p₁)) * σ *
        Matrix.vecMulVec (⇑(hσ.eigenvectorBasis p₂)) (star ⇑(hσ.eigenvectorBasis p₂)) =
      if p₁ = p₂ then
        (hσ.eigenvalues p₁ : ℂ) •
          Matrix.vecMulVec (⇑(hσ.eigenvectorBasis p₁)) (star ⇑(hσ.eigenvectorBasis p₁))
      else 0 := by
  classical
  rw [vecMulVec_mul_mul_vecMulVec, hσ.toEuclideanLin_eigenvectorBasis p₂, inner_smul_right,
    orthonormal_iff_ite.mp hσ.eigenvectorBasis.orthonormal]
  by_cases hp : p₁ = p₂ <;> simp [hp]

/-- Action of `omegaOp κ (σ₁ ⊗ₖ σ₂)` on `A ⊗ₖ σ₂` reduces to `omegaOp κ σ₁ A ⊗ₖ 1`. -/
theorem omegaOp_kronecker_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {σ₁ : Matrix m m ℂ} {σ₂ : Matrix n n ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (A : Matrix m m ℂ) :
    omegaOp κ (σ₁ ⊗ₖ σ₂) (A ⊗ₖ σ₂) = omegaOp κ σ₁ A ⊗ₖ 1 := by
  let u := hσ₁.isHermitian.eigenvectorBasis
  let lam := hσ₁.isHermitian.eigenvalues
  let w := hσ₂.isHermitian.eigenvectorBasis
  let mu := hσ₂.isHermitian.eigenvalues
  let uw := kronBasis u w
  rw [omegaOp_eq_sum_eigenbasis κ (hσ₁.kronecker hσ₂) uw (fun jp ↦ lam jp.1 * mu jp.2)
    (kronBasis_eigenvector_mulVec hσ₁.isHermitian hσ₂.isHermitian),
    omegaOp_eq_sum_eigenvectorBasis κ hσ₁]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, Fintype.sum_prod_type]
  calc
    ∑ j₁ : m, ∑ p₁ : n, ∑ j₂ : m, ∑ p₂ : n,
        ((κ ((lam j₁ * mu p₁) / (lam j₂ * mu p₂)) / (lam j₂ * mu p₂) : ℝ) : ℂ) •
          (Matrix.vecMulVec (⇑(uw (j₁, p₁))) (star ⇑(uw (j₁, p₁))) * (A ⊗ₖ σ₂) *
            Matrix.vecMulVec (⇑(uw (j₂, p₂))) (star ⇑(uw (j₂, p₂))))
        = ∑ j₁ : m, ∑ j₂ : m, ∑ p₁ : n,
            ((κ (lam j₁ / lam j₂) / lam j₂ : ℝ) : ℂ) •
              ((Matrix.vecMulVec (⇑(u j₁)) (star ⇑(u j₁)) * A *
                  Matrix.vecMulVec (⇑(u j₂)) (star ⇑(u j₂))) ⊗ₖ
                Matrix.vecMulVec (⇑(w p₁)) (star ⇑(w p₁))) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_eq_single p₁]
          · rw [vecMulVec_kronBasis, vecMulVec_kronBasis, ← mul_kronecker_mul,
              ← mul_kronecker_mul, vecMulVec_mul_eigenvector_proj hσ₂.isHermitian p₁ p₁]
            simp only [↓reduceIte, Matrix.kronecker_smul, smul_smul, ← Complex.ofReal_mul]
            have hμ : 0 < mu p₁ := hσ₂.eigenvalues_pos p₁
            rw [show (lam j₁ * mu p₁) / (lam j₂ * mu p₁) = lam j₁ / lam j₂ by
                field_simp [hμ.ne'],
              show κ (lam j₁ / lam j₂) / (lam j₂ * mu p₁) * mu p₁ =
                κ (lam j₁ / lam j₂) / lam j₂ by field_simp [hμ.ne']]
          · intro p₂ _ hp₂
            rw [vecMulVec_kronBasis, vecMulVec_kronBasis, ← mul_kronecker_mul,
              ← mul_kronecker_mul, vecMulVec_mul_eigenvector_proj hσ₂.isHermitian p₁ p₂]
            simp [hp₂.symm]
          · simp
    _ = (∑ j₁ : m, ∑ j₂ : m,
          ((κ (lam j₁ / lam j₂) / lam j₂ : ℝ) : ℂ) •
            (Matrix.vecMulVec (⇑(u j₁)) (star ⇑(u j₁)) * A *
              Matrix.vecMulVec (⇑(u j₂)) (star ⇑(u j₂)))) ⊗ₖ 1 := by
          simp_rw [← Finset.smul_sum, ← kronecker_sum_right, sum_vecMulVec_eigenbasis_eq_one w,
            ← Matrix.smul_kronecker, ← sum_kronecker_left]

/-- Action of `omegaOp κ (σ₁ ⊗ₖ σ₂)` on `σ₁ ⊗ₖ B` reduces to `1 ⊗ₖ omegaOp κ σ₂ B`. -/
theorem omegaOp_kronecker_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (κ : ℝ → ℝ) {σ₁ : Matrix m m ℂ} {σ₂ : Matrix n n ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) (B : Matrix n n ℂ) :
    omegaOp κ (σ₁ ⊗ₖ σ₂) (σ₁ ⊗ₖ B) = 1 ⊗ₖ omegaOp κ σ₂ B := by
  let u := hσ₁.isHermitian.eigenvectorBasis
  let lam := hσ₁.isHermitian.eigenvalues
  let w := hσ₂.isHermitian.eigenvectorBasis
  let mu := hσ₂.isHermitian.eigenvalues
  let uw := kronBasis u w
  rw [omegaOp_eq_sum_eigenbasis κ (hσ₁.kronecker hσ₂) uw (fun jp ↦ lam jp.1 * mu jp.2)
      (kronBasis_eigenvector_mulVec hσ₁.isHermitian hσ₂.isHermitian),
    omegaOp_eq_sum_eigenbasis κ hσ₂ w mu fun p ↦ by
      simpa [RCLike.real_smul_eq_coe_smul] using hσ₂.isHermitian.mulVec_eigenvectorBasis p]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, lrMul_apply, Fintype.sum_prod_type]
  calc
    ∑ j₁ : m, ∑ p₁ : n, ∑ j₂ : m, ∑ p₂ : n,
        ((κ ((lam j₁ * mu p₁) / (lam j₂ * mu p₂)) / (lam j₂ * mu p₂) : ℝ) : ℂ) •
          (Matrix.vecMulVec (⇑(uw (j₁, p₁))) (star ⇑(uw (j₁, p₁))) * (σ₁ ⊗ₖ B) *
            Matrix.vecMulVec (⇑(uw (j₂, p₂))) (star ⇑(uw (j₂, p₂))))
        = ∑ j₁ : m, ∑ p₁ : n, ∑ p₂ : n,
            ((κ (mu p₁ / mu p₂) / mu p₂ : ℝ) : ℂ) •
              (Matrix.vecMulVec (⇑(u j₁)) (star ⇑(u j₁)) ⊗ₖ
                (Matrix.vecMulVec (⇑(w p₁)) (star ⇑(w p₁)) * B *
                  Matrix.vecMulVec (⇑(w p₂)) (star ⇑(w p₂)))) := by
          refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.sum_eq_single j₁]
          · refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
            rw [vecMulVec_kronBasis, vecMulVec_kronBasis, ← mul_kronecker_mul,
              ← mul_kronecker_mul, vecMulVec_mul_eigenvector_proj hσ₁.isHermitian j₁ j₁]
            simp only [↓reduceIte, Matrix.smul_kronecker, smul_smul, ← Complex.ofReal_mul]
            have hlam : 0 < lam j₁ := hσ₁.eigenvalues_pos j₁
            rw [show (lam j₁ * mu p₁) / (lam j₁ * mu p₂) = mu p₁ / mu p₂ by
                field_simp [hlam.ne'],
              show κ (mu p₁ / mu p₂) / (lam j₁ * mu p₂) * lam j₁ =
                κ (mu p₁ / mu p₂) / mu p₂ by field_simp [hlam.ne']]
          · intro j₂ _ hj₂
            refine Finset.sum_eq_zero fun p₂ _ ↦ ?_
            rw [vecMulVec_kronBasis, vecMulVec_kronBasis, ← mul_kronecker_mul,
              ← mul_kronecker_mul, vecMulVec_mul_eigenvector_proj hσ₁.isHermitian j₁ j₂]
            simp [hj₂.symm]
          · simp
    _ = 1 ⊗ₖ ∑ p₁ : n, ∑ p₂ : n,
          ((κ (mu p₁ / mu p₂) / mu p₂ : ℝ) : ℂ) •
            (Matrix.vecMulVec (⇑(w p₁)) (star ⇑(w p₁)) * B *
              Matrix.vecMulVec (⇑(w p₂)) (star ⇑(w p₂))) := by
          simp_rw [← Matrix.kronecker_smul, ← kronecker_sum_right]
          rw [← sum_kronecker_left, sum_vecMulVec_eigenbasis_eq_one u]

private lemma tensorMap_kronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    (T₁ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix n₁ n₁ ℂ) (T₂ : Matrix m₂ m₂ ℂ →ₗ[ℂ] Matrix n₂ n₂ ℂ)
    (A₁ : Matrix m₁ m₁ ℂ) (A₂ : Matrix m₂ m₂ ℂ) :
    tensorMap T₁ T₂ (A₁ ⊗ₖ A₂) = T₁ A₁ ⊗ₖ T₂ A₂ := by
  have hsub (a b : m₁) : (A₁ ⊗ₖ A₂).submatrix (a, ·) (b, ·) = A₁ a b • A₂ := by
    ext r s; simp [Matrix.submatrix_apply]
  rw [tensorMap_apply]
  simp_rw [hsub, map_smul, Matrix.kronecker_smul, ← Matrix.smul_kronecker, ← sum_kronecker_left,
    ← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one, ← matrix_eq_sum_single A₁]

private lemma tensorMap_lrMul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A₁ B₁ : Matrix m m ℂ) (A₂ B₂ : Matrix n n ℂ) :
    tensorMap (lrMul A₁ B₁) (lrMul A₂ B₂) = lrMul (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) := by
  classical
  ext1 X
  have hX : X = ∑ p : m × n, ∑ q : m × n,
      X p q • (Matrix.single p.1 q.1 (1 : ℂ) ⊗ₖ Matrix.single p.2 q.2 (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply]
    by_cases h1 : p.1 = a₁ <;> by_cases h2 : p.2 = a₂ <;>
      by_cases h3 : q.1 = b₁ <;> by_cases h4 : q.2 = b₂ <;> simp [h1, h2, h3, h4, Prod.ext_iff]
  conv_lhs => rw [hX]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, tensorMap_kronecker, lrMul_apply, ← mul_kronecker_mul]

/-- For positive definite `σ₁` and `σ₂`, `omegaOp kappaHalf` tensorizes:
`omegaOp kappaHalf (σ₁ ⊗ₖ σ₂) = tensorMap (omegaOp kappaHalf σ₁) (omegaOp kappaHalf σ₂)`. -/
theorem omegaOp_kronecker_half {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {σ₁ : Matrix m m ℂ} {σ₂ : Matrix n n ℂ}
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef) :
    omegaOp kappaHalf (σ₁ ⊗ₖ σ₂) = tensorMap (omegaOp kappaHalf σ₁) (omegaOp kappaHalf σ₂) := by
  have hsqrt : CFC.sqrt (σ₁ ⊗ₖ σ₂) = CFC.sqrt σ₁ ⊗ₖ CFC.sqrt σ₂ := by
    rw [CFC.sqrt_eq_iff (σ₁ ⊗ₖ σ₂) (CFC.sqrt σ₁ ⊗ₖ CFC.sqrt σ₂)
      (hσ₁.kronecker hσ₂).posSemidef.nonneg
      ((CFC.sqrt_nonneg σ₁).posSemidef.kronecker (CFC.sqrt_nonneg σ₂).posSemidef).nonneg,
      ← mul_kronecker_mul, CFC.sqrt_mul_sqrt_self σ₁ hσ₁.posSemidef.nonneg,
      CFC.sqrt_mul_sqrt_self σ₂ hσ₂.posSemidef.nonneg]
  rw [omegaOp_half_eq_lrMul_inv_sqrt (hσ₁.kronecker hσ₂),
    omegaOp_half_eq_lrMul_inv_sqrt hσ₁, omegaOp_half_eq_lrMul_inv_sqrt hσ₂,
    tensorMap_lrMul, hsqrt, ← Matrix.inv_kronecker]

/-- `kappaHalf` is the unique operator weight in `IsOperatorKappa` whose `omegaOp` tensorizes
across all `2 × 2` full-rank density matrices. -/
theorem kappaHalf_unique_of_omegaOp_tensorize {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    (htens : ∀ σ₁ σ₂ : Matrix (Fin 2) (Fin 2) ℂ,
      σ₁.IsDensityMatrix → σ₁.PosDef → σ₂.IsDensityMatrix → σ₂.PosDef →
      omegaOp κ (σ₁ ⊗ₖ σ₂) = tensorMap (omegaOp κ σ₁) (omegaOp κ σ₂)) :
    ∀ x ∈ Set.Ioi (0 : ℝ), κ x = kappaHalf x := by
  have hmult : ∀ x y : ℝ, 0 < x → 0 < y → κ (x * y) = κ x * κ y := by
    intro x y hx hy
    have h1x : 0 < 1 + x := by positivity
    have h1y : 0 < 1 + y := by positivity
    let lam₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then x / (1 + x) else 1 / (1 + x)
    let lam₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then y / (1 + y) else 1 / (1 + y)
    have hlam₁ : ∀ i, 0 < lam₁ i := fun i ↦ by fin_cases i <;> dsimp [lam₁] <;> positivity
    have hlam₂ : ∀ i, 0 < lam₂ i := fun i ↦ by fin_cases i <;> dsimp [lam₂] <;> positivity
    let σ₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lam₁ i : ℂ)
    let σ₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lam₂ i : ℂ)
    obtain ⟨hdm₁, hpd₁⟩ := twoState_isDensityMatrix_posDef hx
    obtain ⟨hdm₂, hpd₂⟩ := twoState_isDensityMatrix_posDef hy
    let e01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) 1 (1 : ℂ)
    have heq := congrArg (fun T ↦ T (e01 ⊗ₖ e01) (0, 0) (1, 1))
      (htens σ₁ σ₂ hdm₁ hpd₁ hdm₂ hpd₂)
    have hσ₁₂_diag : σ₁ ⊗ₖ σ₂ = Matrix.diagonal fun p : Fin 2 × Fin 2 ↦
        ((lam₁ p.1 * lam₂ p.2 : ℝ) : ℂ) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [σ₁, σ₂, kronecker_apply, Matrix.diagonal_apply]
      by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;>
        simp [h1, h2, Prod.ext_iff, Complex.ofReal_mul]
    have hlam₁₂ : ∀ p : Fin 2 × Fin 2, 0 < lam₁ p.1 * lam₂ p.2 :=
      fun p ↦ mul_pos (hlam₁ p.1) (hlam₂ p.2)
    have hx_rat : lam₁ 0 / lam₁ 1 = x := by
      simp only [lam₁, ↓reduceIte, Fin.isValue, one_ne_zero]; field_simp [h1x.ne']
    have hy_rat : lam₂ 0 / lam₂ 1 = y := by
      simp only [lam₂, ↓reduceIte, Fin.isValue, one_ne_zero]; field_simp [h1y.ne']
    have hlhs : omegaOp κ (σ₁ ⊗ₖ σ₂) (e01 ⊗ₖ e01) (0, 0) (1, 1) =
        ((κ (x * y) / (lam₁ 1 * lam₂ 1) : ℝ) : ℂ) := by
      rw [hσ₁₂_diag, omegaOp_diagonal_entry κ hlam₁₂]
      simp [e01, show (lam₁ 0 * lam₂ 0) / (lam₁ 1 * lam₂ 1) = x * y by
        rw [← hx_rat, ← hy_rat]; ring]
    have hrhs : tensorMap (omegaOp κ σ₁) (omegaOp κ σ₂) (e01 ⊗ₖ e01) (0, 0) (1, 1) =
        (((κ x * κ y) / (lam₁ 1 * lam₂ 1) : ℝ) : ℂ) := by
      rw [tensorMap_kronecker]
      simp [e01, σ₁, σ₂, omegaOp_diagonal_entry κ hlam₁, omegaOp_diagonal_entry κ hlam₂,
        hx_rat, hy_rat]
      ring
    rw [hlhs, hrhs] at heq
    exact (div_left_inj₀ (mul_pos (hlam₁ 1) (hlam₂ 1)).ne').mp (Complex.ofReal_inj.mp heq)
  intro x hx
  have h1 : κ 1 = κ x * κ x⁻¹ := by
    simpa [mul_inv_cancel₀ hx.ne'] using hmult x x⁻¹ hx (inv_pos.mpr hx)
  rw [kappa_one hκ, ← kappa_sym hκ hx] at h1
  have hsq : (κ x) ^ 2 = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  have hhalf_sq : (kappaHalf x) ^ 2 = x⁻¹ := by
    rw [kappaHalf_apply, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]
  have hκ_pos : 0 < κ x := kappa_pos hκ hx
  have hhalf_pos : 0 < kappaHalf x := by rw [kappaHalf_apply]; exact Real.rpow_pos_of_pos hx _
  nlinarith [sq_nonneg (κ x - kappaHalf x), hsq, hhalf_sq]

end CompositeSystems

/-! ### 5. Properties of $\mho_{\sigma}^{\kappa}$ (`lem::mho_op`) -/

section MhoOpProperties

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma hsInner_gammaOp_symm (σ A B : Matrix n n ℂ) :
    hsInner A (gammaOp σ B) = hsInner (gammaOp σ A) B := by
  simp only [hsInner_apply, gammaOp_apply, Matrix.conjTranspose_mul,
    (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (CFC.sqrt σ)]
  simp only [Matrix.mul_assoc]

/-- For `IsOperatorKappa κ` and positive semidefinite `σ`, `hsInner A (mhoOp κ σ A)` has
nonnegative real part for every matrix `A`. -/
theorem hsInner_mhoOp_nonneg {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (A : Matrix n n ℂ) :
    0 ≤ RCLike.re (hsInner A (mhoOp κ σ A)) := by
  rw [mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ, LinearMap.comp_apply,
    LinearMap.comp_apply, hsInner_gammaOp_symm]
  exact hsInner_omegaOp_nonneg hκ hσ (gammaOp σ A)

/-- For `IsOperatorKappa κ`, positive definite `σ`, and nonzero `A`,
`0 < RCLike.re (hsInner A (mhoOp κ σ A))`. -/
theorem hsInner_mhoOp_pos {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) {A : Matrix n n ℂ} (hA : A ≠ 0) :
    0 < RCLike.re (hsInner A (mhoOp κ σ A)) := by
  rw [mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ.posSemidef, LinearMap.comp_apply,
    LinearMap.comp_apply, hsInner_gammaOp_symm]
  have hgA : gammaOp σ A ≠ 0 := by
    intro hg0
    apply hA
    have hcomp := congrArg (fun f : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ ↦ f A)
      (omegaOp_half_comp_gammaOp hσ)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    rw [← hcomp, hg0, map_zero]
  exact hsInner_omegaOp_pos hκ hσ hgA

/-- Symmetry of `mhoOp κ σ` with respect to the Hilbert–Schmidt inner product. -/
theorem hsInner_mhoOp_self_symm (κ : ℝ → ℝ) (σ A B : Matrix n n ℂ) :
    hsInner A (mhoOp κ σ B) = hsInner (mhoOp κ σ A) B := by
  by_cases hσ : σ.PosSemidef
  · simp only [mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ, LinearMap.comp_apply]
    rw [hsInner_gammaOp_symm, hsInner_omegaOp_self_symm, ← hsInner_gammaOp_symm]
  · simp [hsInner_apply, mhoOp_of_not_posSemidef κ hσ]

/-- For `IsOperatorKappa κ`, `mhoOp κ σ` is star-preserving (Hermitian-preserving). -/
theorem mhoOp_isStarPreservingMap {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (σ : Matrix n n ℂ) :
    Matrix.IsStarPreservingMap (mhoOp κ σ) := by
  intro A
  by_cases hσ : σ.PosSemidef
  · rw [mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ]
    simp only [LinearMap.comp_apply, gammaOp_apply]
    have h1 : (CFC.sqrt σ * A * CFC.sqrt σ)ᴴ = CFC.sqrt σ * Aᴴ * CFC.sqrt σ := by
      simp only [Matrix.conjTranspose_mul, (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq,
        Matrix.mul_assoc]
    rw [← h1, omegaOp_isStarPreservingMap hκ σ, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, (CFC.sqrt_nonneg σ).posSemidef.isHermitian.eq,
      Matrix.mul_assoc]
  · simp [mhoOp_of_not_posSemidef κ hσ]

/-- For `IsOperatorKappa κ` and any positive semidefinite `σ`, `mhoOp κ σ 1 = σ`. -/
theorem mhoOp_one {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) : mhoOp κ σ 1 = σ := by
  rw [mhoOp_apply κ hσ]
  have hdiag :
      ∑ r ∈ posSpectrumFinset σ, ∑ s ∈ posSpectrumFinset σ,
        ((r * κ (r / s) : ℝ) : ℂ) • (spectralProj σ r * 1 * spectralProj σ s) =
      ∑ r ∈ posSpectrumFinset σ, (r : ℂ) • spectralProj σ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.sum_eq_single r]
    · have hr_pos : 0 < r := (mem_posSpectrumFinset.mp hr).1
      rw [Matrix.mul_one, spectralProj_mul_self, div_self hr_pos.ne', kappa_one hκ, mul_one]
    · intro s _ hsr; rw [Matrix.mul_one, spectralProj_mul_of_ne σ hsr.symm, smul_zero]
    · exact fun hnr ↦ False.elim (hnr hr)
  rw [hdiag, ← eq_sum_posSpectrumFinset_smul_spectralProj hσ]

/-- `opInner (mhoOp κ σ) 1 F = (σ * F).trace` for `IsOperatorKappa κ` and positive semidefinite
`σ`. -/
theorem hsInner_one_mhoOp_eq_trace {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosSemidef) (F : Matrix n n ℂ) :
    opInner (mhoOp κ σ) 1 F = (σ * F).trace := by
  rw [opInner_apply, hsInner_mhoOp_self_symm, mhoOp_one hκ hσ, hsInner_apply, hσ.isHermitian.eq]

/-- For `IsOperatorKappa κ` and positive definite `σ`, `mhoOp κ σ` is invertible (`IsUnit`). -/
theorem mhoOp_isUnit_of_posDef {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) {σ : Matrix n n ℂ}
    (hσ : σ.PosDef) : IsUnit (mhoOp κ σ) := by
  rw [mhoOp_eq_gammaOp_comp_omegaOp_comp_gammaOp κ hσ.posSemidef, ← Module.End.mul_eq_comp,
    ← Module.End.mul_eq_comp]
  have hγ : IsUnit (gammaOp σ) :=
    ⟨⟨gammaOp σ, omegaOp kappaHalf σ, gammaOp_comp_omegaOp_half hσ, omegaOp_half_comp_gammaOp hσ⟩,
      rfl⟩
  exact (hγ.mul (omegaOp_isUnit_of_posDef hκ hσ)).mul hγ

/-- Covariance of `mhoOp` under isometric conjugation `σ ↦ W * σ * Wᴴ` (`Wᴴ * W = 1`) for
every positive semidefinite `σ`. -/
theorem mhoOp_conj_of_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    (κ : ℝ → ℝ) {W : Matrix n m ℂ} (hW : Wᴴ * W = 1) {σ : Matrix m m ℂ} (hσ : σ.PosSemidef)
    (X : Matrix n n ℂ) :
    mhoOp κ (W * σ * Wᴴ) X = W * mhoOp κ σ (Wᴴ * X * W) * Wᴴ := by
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
    rw [mem_spectrum_iff_spectralProj_ne_zero hWσ.isHermitian,
      mem_spectrum_iff_spectralProj_ne_zero hσ.isHermitian, hproj hr]
    refine ⟨fun hne h0 ↦ hne (by simp [h0]), fun hne h0 ↦ hne ?_⟩
    calc
      spectralProj σ r = (Wᴴ * W) * spectralProj σ r * (Wᴴ * W) := by
        rw [hW, Matrix.one_mul, Matrix.mul_one]
      _ = Wᴴ * (W * spectralProj σ r * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [h0]
  rw [mhoOp_apply κ hWσ, mhoOp_apply κ hσ, hposSpec, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hproj (mem_posSpectrumFinset.mp hr).1, hproj (mem_posSpectrumFinset.mp hs).1,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end MhoOpProperties

end Papers.arxiv_1904_06562
