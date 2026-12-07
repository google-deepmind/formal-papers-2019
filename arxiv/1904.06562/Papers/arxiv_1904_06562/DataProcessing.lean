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

public import Papers.arxiv_1904_06562.ChannelContraction

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Data Processing Inequality for Quantum Chi-Square Divergences (`arXiv:1904.06562`)

Proof of the data processing inequality (DPI) for quantum $\chi^2_{\kappa}$ divergences from Yu
Cao and Jianfeng Lu, *Tensorization of the strong data processing inequality for quantum chi-square
divergences* (`arXiv:1904.06562v2`, Eq. `eqn::spi`):

- `chiSquareDiv_map_le_of_posDef`: DPI for positive definite reference states $\sigma$ and
  $\mathcal{E}(\sigma)$.
- `chiSquareDiv_map_le`: full support-compressed DPI (`eqn::spi`) for arbitrary density matrices
  $\rho, \sigma \in \mathfrak{D}$.

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`):
-  (lines 256–265, 725): `chiSquareDiv_map_le_of_posDef`, `chiSquareDiv_map_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1904_06562

private lemma posSemidef_re_trace_mul_nonneg {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  let S := CFC.sqrt A
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have htr : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [← hS_sq, Matrix.mul_assoc, Matrix.trace_mul_comm S, hSh.eq]
  rw [htr]
  have hpsd : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

private lemma dotProduct_posSemidef_eigenvalues {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) (x : p → ℂ) :
    star x ⬝ᵥ A *ᵥ x = ∑ k : p,
      ((hA.isHermitian.eigenvalues k : ℝ) : ℂ) *
        ((‖⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∧
    star x ⬝ᵥ x = ∑ k : p,
      ((‖⟪hA.isHermitian.eigenvectorBasis k, WithLp.toLp 2 x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  let x' : EuclideanSpace ℂ p := WithLp.toLp 2 x
  have hv : x' = ∑ k, ⟪hA.isHermitian.eigenvectorBasis k, x'⟫_ℂ •
      hA.isHermitian.eigenvectorBasis k :=
    (hA.isHermitian.eigenvectorBasis.sum_repr' x').symm
  refine ⟨?_, ?_⟩
  · have hdot : star x ⬝ᵥ A *ᵥ x = ⟪x', Matrix.toEuclideanLin A x'⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [hdot]
    conv_lhs => rw [hv]
    rw [hA.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [x', Complex.ofReal_pow]
    rfl
  · have hdot : star x ⬝ᵥ x = ⟪x', x'⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot]
    conv_lhs => rw [← hA.isHermitian.eigenvectorBasis.sum_repr' x']
    rw [hA.isHermitian.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.conj_mul, Complex.ofReal_pow]
    rfl

private lemma hermitian_dotProduct_mulVec_im_eq_zero {p : Type*} [Fintype p]
    {B : Matrix p p ℂ} (hB : B.IsHermitian) (x : p → ℂ) :
    (star x ⬝ᵥ B *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ B *ᵥ x) = star x ⬝ᵥ B *ᵥ x := by
    have h1 : star (star x ⬝ᵥ B *ᵥ x) = star (B *ᵥ x) ⬝ᵥ x := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : star (B *ᵥ x) ⬝ᵥ x = star x ⬝ᵥ Bᴴ *ᵥ x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hB.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma posSemidef_le_smul_one_of_eigenvalues_le {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) {t : ℝ}
    (ht : ∀ k : p, hA.isHermitian.eigenvalues k ≤ t) :
    A ≤ t • (1 : Matrix p p ℂ) := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (t • (1 : Matrix p p ℂ) - A).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t)).sub hA.isHermitian
  refine ⟨hH, fun x ↦ ?_⟩
  obtain ⟨hq, hx'⟩ := dotProduct_posSemidef_eigenvalues hA x
  have hre : 0 ≤ RCLike.re (star x ⬝ᵥ (t • (1 : Matrix p p ℂ) - A) *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, hx', hq, map_sub]
    simp only [RCLike.re_to_complex, Complex.real_smul, Complex.ofReal_re, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (ht k) (sq_nonneg _))
  have him : (star x ⬝ᵥ (t • (1 : Matrix p p ℂ) - A) *ᵥ x).im = 0 :=
    hermitian_dotProduct_mulVec_im_eq_zero hH x
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

private lemma smul_one_le_posSemidef_of_le_eigenvalues {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) {t : ℝ}
    (ht : ∀ k : p, t ≤ hA.isHermitian.eigenvalues k) :
    t • (1 : Matrix p p ℂ) ≤ A := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (A - t • (1 : Matrix p p ℂ)).IsHermitian :=
    hA.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all t))
  refine ⟨hH, fun x ↦ ?_⟩
  obtain ⟨hq, hx'⟩ := dotProduct_posSemidef_eigenvalues hA x
  have hre : 0 ≤ RCLike.re (star x ⬝ᵥ (A - t • (1 : Matrix p p ℂ)) *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, hx', hq, map_sub]
    simp only [RCLike.re_to_complex, Complex.real_smul, Complex.ofReal_re, ← Complex.ofReal_sum,
      ← Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (ht k) (sq_nonneg _))
  have him : (star x ⬝ᵥ (A - t • (1 : Matrix p p ℂ)) *ᵥ x).im = 0 :=
    hermitian_dotProduct_mulVec_im_eq_zero hH x
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

private lemma support_proj_conj_eq_self {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hkerAB : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Matrix.supportIsometry hB * ((Matrix.supportIsometry hB)ᴴ * A * Matrix.supportIsometry hB) *
        (Matrix.supportIsometry hB)ᴴ = A := by
  let W := Matrix.supportIsometry hB
  let P := W * Wᴴ
  have h1P_B : (1 - P) * B = 0 := Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hB
  have h1Ph : (1 - P).IsHermitian :=
    (Matrix.posSemidef_one_sub_supportIsometry_mul_conjTranspose hB).isHermitian
  have hB_1P : B * (1 - P) = 0 := by
    have hH := congrArg Matrix.conjTranspose h1P_B
    simpa [Matrix.conjTranspose_mul, hB.isHermitian.eq, h1Ph.eq] using hH
  have hA_1P : A * (1 - P) = 0 := by
    ext i j
    let col : p → ℂ := fun k ↦ (1 - P) k j
    have hcol_B : B *ᵥ col = 0 := by
      ext r
      exact congr_fun₂ hB_1P r j
    have hcol_A : A *ᵥ col = 0 := hkerAB (by simpa [Matrix.mulVecLin_apply] using hcol_B)
    exact congr_fun hcol_A i
  have h1P_A : (1 - P) * A = 0 := by
    have hH := congrArg Matrix.conjTranspose hA_1P
    simpa [Matrix.conjTranspose_mul, hA.isHermitian.eq, h1Ph.eq] using hH
  have hleft : P * A = A := by
    have h := h1P_A
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hright : A * P = A := by
    have h := hA_1P
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  calc
    W * (Wᴴ * A * W) * Wᴴ = (W * Wᴴ) * A * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = P * A * P := rfl
    _ = A := by rw [hleft, hright]

private lemma exists_pos_le_smul_of_ker_le {m : Type*} [Fintype m]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    ∃ c : ℝ, 0 < c ∧ ρ ≤ c • σ := by
  classical
  by_cases hσ0 : σ = 0
  · subst hσ0
    have hρ0 : ρ = 0 := by
      ext i j
      have hcol : Matrix.mulVecLin ρ (Pi.single j 1) = 0 :=
        hker (by simp)
      have hi := congr_fun hcol i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
    refine ⟨1, zero_lt_one, ?_⟩
    simp [hρ0]
  · let W := Matrix.supportIsometry hσ
    let σ₁ := Matrix.supportState hσ
    have hσ₁ : σ₁.PosDef := Matrix.posDef_supportState hσ
    have : Nonempty (Matrix.SupportIdx hσ) := Matrix.nonempty_supportIdx_of_ne_zero hσ hσ0
    have hPρP : W * (Wᴴ * ρ * W) * Wᴴ = ρ := support_proj_conj_eq_self hρ hσ hker
    let ρ₁ := Wᴴ * ρ * W
    have hρ₁ : ρ₁.PosSemidef := hρ.conjTranspose_mul_mul_same W
    let smin : ℝ := Finset.univ.inf' Finset.univ_nonempty hσ₁.isHermitian.eigenvalues
    have hsmin_pos : 0 < smin := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hσ₁.eigenvalues_pos k
    let rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty hρ₁.isHermitian.eigenvalues
    let c : ℝ := max 1 (rmax / smin)
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hrmax_le_csmin (k : Matrix.SupportIdx hσ) : hρ₁.isHermitian.eigenvalues k ≤ c * smin := by
      have hk_le : hρ₁.isHermitian.eigenvalues k ≤ rmax := Finset.le_sup' _ (Finset.mem_univ k)
      have h1 : rmax ≤ (rmax / smin) * smin := by rw [div_mul_cancel₀ _ hsmin_pos.ne']
      exact hk_le.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsmin_pos.le))
    have hρ₁_le_I : ρ₁ ≤ (c * smin) • (1 : Matrix (Matrix.SupportIdx hσ) _ ℂ) :=
      posSemidef_le_smul_one_of_eigenvalues_le hρ₁ hrmax_le_csmin
    have hI_le_σ₁ : smin • (1 : Matrix (Matrix.SupportIdx hσ) _ ℂ) ≤ σ₁ :=
      smul_one_le_posSemidef_of_le_eigenvalues hσ₁.posSemidef fun k ↦
        Finset.inf'_le _ (Finset.mem_univ k)
    have hρ₁_le_σ₁ : ρ₁ ≤ c • σ₁ := by
      have h1 : (c * smin) • (1 : Matrix (Matrix.SupportIdx hσ) _ ℂ) ≤ c • σ₁ := by
        rw [Matrix.le_iff]
        have hmul : c • σ₁ - (c * smin) • (1 : Matrix (Matrix.SupportIdx hσ) _ ℂ) =
            c • (σ₁ - smin • (1 : Matrix (Matrix.SupportIdx hσ) _ ℂ)) := by
          ext i j
          simp [Complex.real_smul]
          ring
        rw [hmul]
        exact (Matrix.le_iff.mp hI_le_σ₁).smul hc_pos.le
      exact hρ₁_le_I.trans h1
    refine ⟨c, hc_pos, ?_⟩
    rw [Matrix.le_iff]
    have hWσ : W * σ₁ * Wᴴ = σ := Matrix.supportIsometry_conj_supportState hσ
    have hsub : c • σ - ρ = W * (c • σ₁ - ρ₁) * Wᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hWσ,
        show W * ρ₁ * Wᴴ = ρ from hPρP]
    rw [hsub]
    exact (Matrix.le_iff.mp hρ₁_le_σ₁).mul_mul_conjTranspose_same W

private lemma mulVec_eq_zero_of_dotProduct_re_eq_zero {p : Type*} [Fintype p]
    {A : Matrix p p ℂ} (hA : A.PosSemidef) {x : p → ℂ} (h0 : RCLike.re (star x ⬝ᵥ A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  classical
  let S := CFC.sqrt A
  have hS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hquad : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = star x ⬝ᵥ A *ᵥ x := by
    have h1 : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = star x ⬝ᵥ Sᴴ *ᵥ (S *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul']
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, hSh.eq, Matrix.mulVec_mulVec, hS]
  have hsum : ∑ i : p, ‖(S *ᵥ x) i‖ ^ 2 = 0 := by
    have hre : RCLike.re (star (S *ᵥ x) ⬝ᵥ (S *ᵥ x)) = ∑ i : p, ‖(S *ᵥ x) i‖ ^ 2 := by
      have hc : star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = ∑ i : p, ((‖(S *ᵥ x) i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
          Complex.ofReal_pow]
      rw [hc, ← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
    linarith [hquad ▸ h0, hre]
  have hSx : S *ᵥ x = 0 := by
    ext i
    have hi : ‖(S *ᵥ x) i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  rw [← hS, ← Matrix.mulVec_mulVec, hSx, Matrix.mulVec_zero]

private lemma idTensorMap_conj_support {k : ℕ} {m n : Type*} [Fintype m]
    (W : Matrix n m ℂ) (X : Matrix (Fin k × m) (Fin k × m) ℂ) :
    Matrix.idTensorMap (Fin k)
      ({ toFun := fun Y ↦ W * Y * Wᴴ
         map_add' := fun A B ↦ by simp [Matrix.add_mul, Matrix.mul_add]
         map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] } :
        Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) X =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W) * X *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W)ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, one_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hca.symm]
    · simp
  · intro d _ hdb; simp [hdb.symm]
  · simp

private lemma hsInner_conj_of_conjTranspose_mul_self {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] {W : Matrix q p ℂ} (hW : Wᴴ * W = 1) (A B : Matrix p p ℂ) :
    hsInner (W * A * Wᴴ) (W * B * Wᴴ) = hsInner A B := by
  simp only [hsInner_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm W _]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Aᴴ Wᴴ W, hW, Matrix.mul_one, Matrix.mul_assoc (Aᴴ * B) Wᴴ W, hW,
    Matrix.mul_one]

/-- Data processing inequality for positive definite reference states $\sigma$ and
$\mathcal{E}(\sigma)$ (`arXiv:1904.06562`, Eq. `eqn::spi`). -/
theorem chiSquareDiv_map_le_of_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    (ρ : Matrix m m ℂ) {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    chiSquareDiv κ (E ρ) (E σ) ≤ chiSquareDiv κ ρ σ := by
  rw [chiSquareDiv_of_posDef κ (E ρ) hEσ, chiSquareDiv_of_posDef κ ρ hσ]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa [map_sub] using hsInner_omegaOp_channel_le hκ hE hσ hEσ (ρ - σ)

/-- **Data processing inequality** for quantum $\chi^2_{\kappa}$ divergences between arbitrary
density matrices $\rho, \sigma \in \mathfrak{D}_m$ (`arXiv:1904.06562`, Eq. `eqn::spi`). -/
theorem chiSquareDiv_map_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.PosSemidef ∧ σ.trace = 1) :
    chiSquareDiv κ (E ρ) (E σ) ≤ chiSquareDiv κ ρ σ := by
  classical
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hσ_psd : σ.PosSemidef := hσ.1
    have hσ_dm : σ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr hσ
    have hEσ_dm : (E σ).IsDensityMatrix := hE.isDensityMatrix hσ_dm
    have hEσ_psd : (E σ).PosSemidef := hEσ_dm.posSemidef
    have hσ_ne : σ ≠ 0 := fun h0 ↦ by have := hσ.2; simp [h0] at this
    obtain ⟨c, hc_pos, hρ_le⟩ := exists_pos_le_smul_of_ker_le hρ.posSemidef hσ_psd hker
    have hEρ_le : E ρ ≤ c • E σ := by
      rw [Matrix.le_iff]
      have heq : c • E σ - E ρ = E (c • σ - ρ) := by rw [map_sub, LinearMap.map_smul_of_tower]
      rw [heq]
      exact hE.isPositiveMap (Matrix.le_iff.mp hρ_le)
    have hE_ker : LinearMap.ker (E σ).mulVecLin ≤ LinearMap.ker (E ρ).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      have hEρ_psd : (E ρ).PosSemidef := (hE.isDensityMatrix hρ).posSemidef
      have hquad_le : RCLike.re (star x ⬝ᵥ (E ρ) *ᵥ x) ≤
          c * RCLike.re (star x ⬝ᵥ (E σ) *ᵥ x) := by
        have hdiff := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.le_iff.mp hEρ_le)).2 x
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul] at hdiff
        have hre := (RCLike.nonneg_iff.mp hdiff).1
        rw [map_sub] at hre
        simp only [RCLike.re_to_complex, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hre
        exact hre
      rw [hx, dotProduct_zero, map_zero, mul_zero] at hquad_le
      have hquad_nonneg : 0 ≤ RCLike.re (star x ⬝ᵥ (E ρ) *ᵥ x) :=
        (RCLike.nonneg_iff.mp (hEρ_psd.dotProduct_mulVec_nonneg x)).1
      exact mulVec_eq_zero_of_dotProduct_re_eq_zero hEρ_psd (le_antisymm hquad_le hquad_nonneg)
    let W₁ := Matrix.supportIsometry hσ_psd
    let σ₁ := Matrix.supportState hσ_psd
    let W₂ := Matrix.supportIsometry hEσ_psd
    let σ₂ := Matrix.supportState hEσ_psd
    have hσ₁ : σ₁.PosDef := Matrix.posDef_supportState hσ_psd
    have hσ₂ : σ₂.PosDef := Matrix.posDef_supportState hEσ_psd
    let P₂ := W₂ * W₂ᴴ
    have h1P₂_Eσ : (1 - P₂) * E σ = 0 :=
      Matrix.one_sub_supportIsometry_mul_conjTranspose_mul hEσ_psd
    have h1P₂_psd : (1 - P₂).PosSemidef :=
      Matrix.posSemidef_one_sub_supportIsometry_mul_conjTranspose hEσ_psd
    have hW₁_iso : W₁ᴴ * W₁ = 1 := Matrix.conjTranspose_mul_supportIsometry hσ_psd
    have hW₂_iso : W₂ᴴ * W₂ = 1 := Matrix.conjTranspose_mul_supportIsometry hEσ_psd
    have hP₁ρP₁ : W₁ * (W₁ᴴ * ρ * W₁) * W₁ᴴ = ρ :=
      support_proj_conj_eq_self hρ.posSemidef hσ_psd hker
    have hP₂EρP₂ : W₂ * (W₂ᴴ * E ρ * W₂) * W₂ᴴ = E ρ :=
      support_proj_conj_eq_self (hE.isDensityMatrix hρ).posSemidef hEσ_psd hE_ker
    let E₁ : Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ →ₗ[ℂ]
        Matrix (Matrix.SupportIdx hEσ_psd) (Matrix.SupportIdx hEσ_psd) ℂ :=
      { toFun := fun X ↦ W₂ᴴ * E (W₁ * X * W₁ᴴ) * W₂
        map_add' := fun X Y ↦ by simp only [Matrix.add_mul, Matrix.mul_add, map_add]
        map_smul' := fun c X ↦ by
          simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul, RingHom.id_apply] }
    have hE₁ : Matrix.IsQuantumChannel E₁ := by
      refine ⟨fun k X hX ↦ ?_, fun X ↦ ?_⟩
      · have hpsd1 : (Matrix.idTensorMap (Fin k)
            ({ toFun := fun Y ↦ W₁ * Y * W₁ᴴ
               map_add' := fun A B ↦ by simp [Matrix.add_mul, Matrix.mul_add]
               map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] } :
              Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ →ₗ[ℂ]
                Matrix m m ℂ) X).PosSemidef := by
          rw [idTensorMap_conj_support]; exact hX.mul_mul_conjTranspose_same _
        have hpsd2 := hE.isCompletelyPositiveMap k hpsd1
        have hcomp : Matrix.idTensorMap (Fin k) E₁ X = Matrix.idTensorMap (Fin k)
            ({ toFun := fun Y ↦ W₂ᴴ * Y * (W₂ᴴ)ᴴ
               map_add' := fun A B ↦ by simp [Matrix.add_mul, Matrix.mul_add]
               map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] } :
              Matrix n n ℂ →ₗ[ℂ]
                Matrix (Matrix.SupportIdx hEσ_psd) (Matrix.SupportIdx hEσ_psd) ℂ)
            (Matrix.idTensorMap (Fin k) E (Matrix.idTensorMap (Fin k)
              ({ toFun := fun Y ↦ W₁ * Y * W₁ᴴ
                 map_add' := fun A B ↦ by simp [Matrix.add_mul, Matrix.mul_add]
                 map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul] } :
                Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ →ₗ[ℂ]
                  Matrix m m ℂ) X)) := by
          ext ⟨a, i⟩ ⟨b, j⟩
          simp only [Matrix.idTensorMap_apply, E₁, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.conjTranspose_conjTranspose]
          refine congr_fun₂ (congrArg (fun M : Matrix n n ℂ ↦ W₂ᴴ * M * W₂) ?_) i j
          ext r s
          simp only [Matrix.idTensorMap_apply, Matrix.submatrix_apply]
          refine congr_fun₂ (congrArg E ?_) r s
          ext u v
          simp [Matrix.idTensorMap_apply]
        rw [hcomp, idTensorMap_conj_support]
        exact hpsd2.mul_mul_conjTranspose_same _
      · have htr_psd (Y : Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ)
            (hY : Y.PosSemidef) : (E₁ Y).trace = Y.trace := by
          have : Nonempty (Matrix.SupportIdx hσ_psd) :=
            Matrix.nonempty_supportIdx_of_ne_zero hσ_psd hσ_ne
          have hσ₁_1 : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker Y.mulVecLin := fun v hv ↦ by
            have hv0 : v = 0 := by
              by_contra hne
              have hpos := hσ₁.dotProduct_mulVec_pos hne
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
              simp [hv] at hpos
            simp [hv0]
          obtain ⟨d, -, hY_le⟩ := exists_pos_le_smul_of_ker_le hY hσ₁.posSemidef hσ₁_1
          have hWY_le : E (W₁ * Y * W₁ᴴ) ≤ d • E σ := by
            rw [Matrix.le_iff]
            have heq : d • E σ - E (W₁ * Y * W₁ᴴ) = E (W₁ * (d • σ₁ - Y) * W₁ᴴ) := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.supportIsometry_conj_supportState hσ_psd, map_sub,
                LinearMap.map_smul_of_tower]
            rw [heq]
            exact hE.isPositiveMap ((Matrix.le_iff.mp hY_le).mul_mul_conjTranspose_same W₁)
          have htr1P_nonneg : 0 ≤ RCLike.re ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace :=
            posSemidef_re_trace_mul_nonneg h1P₂_psd
              (hE.isPositiveMap (hY.mul_mul_conjTranspose_same W₁))
          have htr1P_le : RCLike.re ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace ≤ 0 := by
            have hdiff := posSemidef_re_trace_mul_nonneg h1P₂_psd (Matrix.le_iff.mp hWY_le)
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
              h1P₂_Eσ, Matrix.trace_zero, smul_zero, zero_sub, map_neg, neg_nonneg] at hdiff
            exact hdiff
          have htr1P_im : ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace.im = 0 := by
            have hEWYh := (hE.isPositiveMap (hY.mul_mul_conjTranspose_same W₁)).isHermitian
            have h1P₂h := h1P₂_psd.isHermitian
            have hconj : star ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace =
                ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace := by
              rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hEWYh.eq, h1P₂h.eq,
                Matrix.trace_mul_comm]
            exact Complex.conj_eq_iff_im.mp hconj
          have htr1P : ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace = 0 :=
            Complex.ext (le_antisymm htr1P_le htr1P_nonneg) htr1P_im
          calc
            (E₁ Y).trace = (W₂ * W₂ᴴ * E (W₁ * Y * W₁ᴴ)).trace := by
                change (W₂ᴴ * E (W₁ * Y * W₁ᴴ) * W₂).trace = _
                rw [Matrix.trace_mul_cycle]
            _ = (E (W₁ * Y * W₁ᴴ)).trace - ((1 - P₂) * E (W₁ * Y * W₁ᴴ)).trace := by
                rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, sub_sub_cancel]
            _ = (E (W₁ * Y * W₁ᴴ)).trace := by rw [htr1P, sub_zero]
            _ = (W₁ * Y * W₁ᴴ).trace := hE.isTracePreservingMap _
            _ = (W₁ᴴ * W₁ * Y).trace := by rw [Matrix.trace_mul_cycle]
            _ = Y.trace := by rw [hW₁_iso, Matrix.one_mul]
        let H₁ : Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ :=
          (2⁻¹ : ℂ) • (X + Xᴴ)
        let H₂ : Matrix (Matrix.SupportIdx hσ_psd) (Matrix.SupportIdx hσ_psd) ℂ :=
          (-(Complex.I / 2)) • (X - Xᴴ)
        have hH₁ : H₁.IsHermitian := by
          ext i j
          simp [H₁, Matrix.conjTranspose_apply, add_comm]
        have hH₂ : H₂.IsHermitian := by
          ext i j
          simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
            smul_eq_mul, star_mul', star_sub, star_neg, star_div₀, Complex.star_def,
            Complex.conj_I, star_ofNat, Complex.conj_conj]
          ring
        have hX_eq : X = (hH₁.posSemidefPart - hH₁.neg.posSemidefPart) +
            Complex.I • (hH₂.posSemidefPart - hH₂.neg.posSemidefPart) := by
          rw [hH₁.posSemidefPart_sub_neg, hH₂.posSemidefPart_sub_neg]
          ext i j
          simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring_nf
          simp [Complex.I_sq]
          ring
        rw [hX_eq]
        simp only [map_add, map_sub, map_smul, Matrix.trace_add, Matrix.trace_sub,
          Matrix.trace_smul, htr_psd _ hH₁.posSemidef_posSemidefPart,
          htr_psd _ hH₁.neg.posSemidef_posSemidefPart,
          htr_psd _ hH₂.posSemidef_posSemidefPart,
          htr_psd _ hH₂.neg.posSemidef_posSemidefPart]
    have hE₁σ₁ : E₁ σ₁ = σ₂ := by
      change W₂ᴴ * E (W₁ * σ₁ * W₁ᴴ) * W₂ = σ₂
      rw [Matrix.supportIsometry_conj_supportState hσ_psd, ← Matrix.supportState_def]
    have hE₁σ₁_pd : (E₁ σ₁).PosDef := hE₁σ₁ ▸ hσ₂
    let ρ₁ := W₁ᴴ * ρ * W₁
    have hE₁ρ₁ : E₁ ρ₁ = W₂ᴴ * E ρ * W₂ := by
      change W₂ᴴ * E (W₁ * ρ₁ * W₁ᴴ) * W₂ = _
      rw [hP₁ρP₁]
    have h_lhs : RCLike.re (hsInner (E ρ - E σ) (omegaOp κ (E σ) (E ρ - E σ))) =
        RCLike.re (hsInner (E₁ ρ₁ - E₁ σ₁) (omegaOp κ (E₁ σ₁) (E₁ ρ₁ - E₁ σ₁))) := by
      have h1 : E ρ - E σ = W₂ * (E₁ ρ₁ - E₁ σ₁) * W₂ᴴ := by
        rw [hE₁ρ₁, hE₁σ₁, Matrix.mul_sub, Matrix.sub_mul, hP₂EρP₂,
          Matrix.supportIsometry_conj_supportState hEσ_psd]
      have h2 : E σ = W₂ * (E₁ σ₁) * W₂ᴴ := by
        rw [hE₁σ₁, Matrix.supportIsometry_conj_supportState hEσ_psd]
      have hcov := omegaOp_conj_of_conjTranspose_mul_self κ hW₂_iso hE₁σ₁_pd.posSemidef
        (W₂ * (E₁ ρ₁ - E₁ σ₁) * W₂ᴴ)
      conv_lhs at hcov => rw [← h2, ← h1]
      have hconj : W₂ᴴ * (W₂ * (E₁ ρ₁ - E₁ σ₁) * W₂ᴴ) * W₂ = E₁ ρ₁ - E₁ σ₁ := by
        simp only [← Matrix.mul_assoc, hW₂_iso, Matrix.one_mul]
        rw [Matrix.mul_assoc, hW₂_iso, Matrix.mul_one]
      rw [hcov, hconj]
      nth_rw 1 [h1]
      rw [hsInner_conj_of_conjTranspose_mul_self hW₂_iso]
    have h_rhs : RCLike.re (hsInner (ρ - σ) (omegaOp κ σ (ρ - σ))) =
        RCLike.re (hsInner (ρ₁ - σ₁) (omegaOp κ σ₁ (ρ₁ - σ₁))) := by
      have h1 : ρ - σ = W₁ * (ρ₁ - σ₁) * W₁ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hP₁ρP₁, Matrix.supportIsometry_conj_supportState hσ_psd]
      have h2 : σ = W₁ * σ₁ * W₁ᴴ := (Matrix.supportIsometry_conj_supportState hσ_psd).symm
      have hcov := omegaOp_conj_of_conjTranspose_mul_self κ hW₁_iso hσ₁.posSemidef
        (W₁ * (ρ₁ - σ₁) * W₁ᴴ)
      conv_lhs at hcov => rw [← h2, ← h1]
      have hconj : W₁ᴴ * (W₁ * (ρ₁ - σ₁) * W₁ᴴ) * W₁ = ρ₁ - σ₁ := by
        simp only [← Matrix.mul_assoc, hW₁_iso, Matrix.one_mul]
        rw [Matrix.mul_assoc, hW₁_iso, Matrix.mul_one]
      rw [hcov, hconj]
      nth_rw 1 [h1]
      rw [hsInner_conj_of_conjTranspose_mul_self hW₁_iso]
    rw [chiSquareDiv_of_ker_le κ hE_ker, chiSquareDiv_of_ker_le κ hker]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h_lhs, h_rhs]
    simpa [map_sub] using hsInner_omegaOp_channel_le hκ hE₁ hσ₁ hE₁σ₁_pd (ρ₁ - σ₁)
  · rw [chiSquareDiv_of_not_ker_le κ hker]
    exact le_top

end Papers.arxiv_1904_06562
