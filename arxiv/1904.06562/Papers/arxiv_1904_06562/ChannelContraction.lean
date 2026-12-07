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

public import Papers.arxiv_1904_06562.KadisonSchwarz

import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Modular Operator Contraction for Quantum Chi-Square Divergences

Quadratic-form contraction of the Petz/Temme metric operator `omegaOp κ σ` under a quantum
channel `E` for Yu Cao and Jianfeng Lu, *Tensorization of the strong data processing inequality for
quantum chi-square divergences* (`arXiv:1904.06562v2`, §2.4):

- `hsInner_omegaOp_channel_le`: for `κ ∈ K`, positive definite `σ` with `E σ` positive definite,
  and any matrix `A`,
  `Re ⟨E A, omegaOp κ (E σ) (E A)⟩_HS ≤ Re ⟨A, omegaOp κ σ A⟩_HS`, proved via Hansen's operator
  inequality (`ContinuousLinearMap.IsOperatorMonotoneOn.hansen_le`) on
  `EuclideanSpace ℂ (Fin d × Fin d)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix PaperLib
open scoped ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_1904_06562

section ModularContraction

private lemma posSemidef_re_trace_mul_nonneg' {m : Type*} [Fintype m]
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

private def matEuc (p : Type*) :
    Matrix p p ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (p × p) where
  toFun A := WithLp.toLp 2 fun ij ↦ A ij.1 ij.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma matEuc_inner {p : Type*} [Fintype p] (A B : Matrix p p ℂ) :
    ⟪matEuc p A, matEuc p B⟫_ℂ = hsInner A B := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, hsInner_apply,
    Matrix.trace]
  have hmat (M : Matrix p p ℂ) (ij : p × p) : (matEuc p M).ofLp ij = M ij.1 ij.2 := rfl
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, hmat]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private def liftEucCLM {p q : Type} [Fintype p] [Fintype q]
    (L : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :
    EuclideanSpace ℂ (p × p) →L[ℂ] EuclideanSpace ℂ (q × q) :=
  ((matEuc q).toLinearMap ∘ₗ L ∘ₗ (matEuc p).symm.toLinearMap).toContinuousLinearMap

private lemma liftEucCLM_apply {p q : Type} [Fintype p] [Fintype q]
    (L : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (A : Matrix p p ℂ) :
    liftEucCLM L (matEuc p A) = matEuc q (L A) := by
  simp [liftEucCLM]

private lemma liftEucCLM_comp {p q r : Type} [Fintype p] [Fintype q] [Fintype r]
    (L₁ : Matrix q q ℂ →ₗ[ℂ] Matrix r r ℂ) (L₂ : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :
    liftEucCLM L₁ ∘L liftEucCLM L₂ = liftEucCLM (L₁ ∘ₗ L₂) := by
  ext v
  simp [liftEucCLM]

private lemma liftEucCLM_id {p : Type} [Fintype p] :
    liftEucCLM (LinearMap.id : Matrix p p ℂ →ₗ[ℂ] Matrix p p ℂ) = 1 := by
  ext v
  simp [liftEucCLM]

private def deltaOp {m : Type*} [Fintype m] [DecidableEq m] (σ : Matrix m m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
  lrMul σ σ⁻¹

private lemma deltaOp_apply {m : Type*} [Fintype m] [DecidableEq m] (σ X : Matrix m m ℂ) :
    deltaOp σ X = σ * X * σ⁻¹ := by
  simp [deltaOp]

private lemma isSelfAdjoint_deltaCLM {m : Type} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    IsSelfAdjoint (liftEucCLM (deltaOp σ)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  let X := (matEuc m).symm x
  let Y := (matEuc m).symm y
  have hx : matEuc m X = x := (matEuc m).apply_symm_apply x
  have hy : matEuc m Y = y := (matEuc m).apply_symm_apply y
  rw [← hx, ← hy]
  change ⟪liftEucCLM (deltaOp σ) (matEuc m X), matEuc m Y⟫_ℂ =
    ⟪matEuc m X, liftEucCLM (deltaOp σ) (matEuc m Y)⟫_ℂ
  rw [liftEucCLM_apply, liftEucCLM_apply, matEuc_inner, matEuc_inner,
    hsInner_apply, hsInner_apply, deltaOp_apply, deltaOp_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hσ.isHermitian.eq,
    hσ.isHermitian.inv.eq]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm σ⁻¹ _]
  simp only [Matrix.mul_assoc]

private lemma re_inner_deltaCLM_pos {m : Type} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) {x : EuclideanSpace ℂ (m × m)} (hx : x ≠ 0) :
    0 < RCLike.re ⟪x, liftEucCLM (deltaOp σ) x⟫_ℂ := by
  let X := (matEuc m).symm x
  have hx_eq : matEuc m X = x := (matEuc m).apply_symm_apply x
  have hX : X ≠ 0 := fun h0 ↦ hx (by rw [← hx_eq, h0, map_zero])
  let S := CFC.sqrt σ
  have hS_sq : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hSu : IsUnit S := isUnit_of_mul_isUnit_left (by rw [hS_sq]; exact hσ.isUnit)
  have hS_inv : S⁻¹ * S⁻¹ = σ⁻¹ := by rw [← hS_sq, Matrix.mul_inv_rev]
  have hS_inv_h : S⁻¹.IsHermitian := hSh.inv
  have hcyc : (Xᴴ * (σ * X * σ⁻¹)).trace = ((S * X * S⁻¹)ᴴ * (S * X * S⁻¹)).trace := by
    calc
      (Xᴴ * (σ * X * σ⁻¹)).trace
          = (Xᴴ * ((S * S) * X * (S⁻¹ * S⁻¹))).trace := by rw [hS_sq, hS_inv]
      _ = (Xᴴ * (S * S * X * S⁻¹) * S⁻¹).trace := by simp only [Matrix.mul_assoc]
      _ = (S⁻¹ * (Xᴴ * (S * S * X * S⁻¹))).trace := Matrix.trace_mul_comm _ S⁻¹
      _ = ((S * X * S⁻¹)ᴴ * (S * X * S⁻¹)).trace := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSh.eq, hS_inv_h.eq]
        simp only [Matrix.mul_assoc]
  have hne : S * X * S⁻¹ ≠ 0 := by
    intro h0
    apply hX
    have hdetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hSu
    have h1 : S⁻¹ * (S * X * S⁻¹) * S = X := by
      calc
        S⁻¹ * (S * X * S⁻¹) * S = (S⁻¹ * S) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [Matrix.nonsing_inv_mul _ hdetS, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, h0, Matrix.mul_zero, Matrix.zero_mul]
  have hSX_ne : matEuc m (S * X * S⁻¹) ≠ 0 := fun h0 ↦
    hne ((matEuc m).injective (by simpa using h0))
  have hinner : ⟪x, liftEucCLM (deltaOp σ) x⟫_ℂ = ‖matEuc m (S * X * S⁻¹)‖ ^ 2 := by
    rw [← hx_eq, liftEucCLM_apply, matEuc_inner, hsInner_apply, deltaOp_apply, hcyc,
      ← hsInner_apply, ← matEuc_inner, inner_self_eq_norm_sq_to_K]
    rfl
  rw [hinner]
  simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hSX_ne)

private lemma spectrum_deltaCLM_subset_Ioi {m : Type} [Fintype m] [DecidableEq m]
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) :
    spectrum ℝ (liftEucCLM (deltaOp σ)) ⊆ Set.Ioi 0 := by
  let T := liftEucCLM (deltaOp σ)
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_deltaCLM hσ
  have hT_nonneg : 0 ≤ T := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨hT_sa, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    by_cases hx : x = 0
    · simp [hx]
    · have hpos := (re_inner_deltaCLM_pos hσ hx).le
      rwa [← inner_conj_symm, RCLike.conj_re] at hpos
  let invL : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ := lrMul σ⁻¹ σ
  let Tinv := liftEucCLM invL
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det _).mp hσ.isUnit
  have hTTinv : T * Tinv = 1 := by
    change T ∘L Tinv = 1
    rw [liftEucCLM_comp, ← liftEucCLM_id (p := m)]
    congr 1
    ext1 X
    simp only [LinearMap.comp_apply, deltaOp_apply, invL, lrMul_apply, LinearMap.id_apply]
    calc
      σ * (σ⁻¹ * X * σ) * σ⁻¹ = (σ * σ⁻¹) * X * (σ * σ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]
  have hTinvT : Tinv * T = 1 := by
    change Tinv ∘L T = 1
    rw [liftEucCLM_comp, ← liftEucCLM_id (p := m)]
    congr 1
    ext1 X
    simp only [LinearMap.comp_apply, deltaOp_apply, invL, lrMul_apply, LinearMap.id_apply]
    calc
      σ⁻¹ * (σ * X * σ⁻¹) * σ = (σ⁻¹ * σ) * X * (σ⁻¹ * σ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_one]
  have hT_sp : IsStrictlyPositive T := ⟨hT_nonneg, ⟨⟨T, Tinv, hTTinv, hTinvT⟩, rfl⟩⟩
  exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hT_sa).mp hT_sp

private lemma cfc_deltaCLM_eq_hsInner_omegaOp {m : Type} [Fintype m] [DecidableEq m]
    (κ : ℝ → ℝ) (hcont_Ioi : ContinuousOn κ (Set.Ioi 0)) {σ : Matrix m m ℂ} (hσ : σ.PosDef)
    (A : Matrix m m ℂ) :
    ⟪matEuc m (A * (CFC.sqrt σ)⁻¹),
        cfc κ (liftEucCLM (deltaOp σ)) (matEuc m (A * (CFC.sqrt σ)⁻¹))⟫_ℂ =
      hsInner A (omegaOp κ σ A) := by
  let T := liftEucCLM (deltaOp σ)
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_deltaCLM hσ
  have hcont : ContinuousOn κ (spectrum ℝ T) := hcont_Ioi.mono (spectrum_deltaCLM_subset_Ioi hσ)
  let v := hσ.isHermitian.eigenvectorBasis
  let lam := hσ.isHermitian.eigenvalues
  have hv : ∀ j, σ *ᵥ ⇑(v j) = (lam j : ℂ) • ⇑(v j) := fun j ↦ by
    simpa [v, lam, RCLike.real_smul_eq_coe_smul] using hσ.isHermitian.mulVec_eigenvectorBasis j
  let P : m → m → Matrix m m ℂ := fun j k ↦ Matrix.vecMulVec (⇑(v j)) (star ⇑(v k))
  have horth (a b : m) : P a a * P b b = if a = b then P a a else 0 := by
    ext i q
    simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have hdot : ∑ x : m, star ((v a).ofLp x) * (v b).ofLp x = ⟪v a, v b⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    have hre : ∑ x : m, (v a).ofLp i * star ((v a).ofLp x) *
        ((v b).ofLp x * star ((v b).ofLp q)) =
        (v a).ofLp i * star ((v b).ofLp q) * ⟪v a, v b⟫_ℂ := by
      rw [← hdot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hre, orthonormal_iff_ite.mp v.orthonormal a b]
    by_cases hab : a = b
    · subst hab; simp [Matrix.vecMulVec_apply]
    · simp [hab]
  have hTP (j k : m) : T (matEuc m (P j k)) = (lam j / lam k : ℝ) • matEuc m (P j k) := by
    rw [liftEucCLM_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), ← map_smul]
    congr 1
    rw [deltaOp_apply]
    have h1 : σ * P j k = (lam j : ℂ) • P j k := by
      ext a b
      simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hsum : ∑ x : m, σ a x * ((v j).ofLp x * star ((v k).ofLp b)) =
          (∑ x : m, σ a x * (v j).ofLp x) * star ((v k).ofLp b) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsum, show (∑ x : m, σ a x * (v j).ofLp x) = (σ *ᵥ ⇑(v j)) a from rfl, hv j]
      simp [mul_assoc]
    have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det _).mp hσ.isUnit
    have hright : P j k * σ = (lam k : ℂ) • P j k := by
      ext a b
      simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hcol : ∑ x : m, star ((v k).ofLp x) * σ x b = (lam k : ℂ) * star ((v k).ofLp b) := by
        have hsym : ∑ x : m, star ((v k).ofLp x) * σ x b =
            star (∑ x : m, σ b x * (v k).ofLp x) := by
          simp only [star_sum, star_mul']
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx : star (σ b x) = σ x b := hσ.isHermitian.apply x b
          rw [hx, mul_comm]
        rw [hsym, show (∑ x : m, σ b x * (v k).ofLp x) = (σ *ᵥ ⇑(v k)) b from rfl, hv k]
        simp
      simp_rw [mul_assoc, ← Finset.mul_sum, hcol]
      ring
    have hP_σ_inv : P j k * σ⁻¹ = (((lam k)⁻¹ : ℝ) : ℂ) • P j k := by
      calc
        P j k * σ⁻¹ = ((((lam k)⁻¹ : ℝ) : ℂ) • (P j k * σ)) * σ⁻¹ := by
          rw [hright, smul_smul, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (hσ.eigenvalues_pos k).ne', Complex.ofReal_one, one_smul]
        _ = (((lam k)⁻¹ : ℝ) : ℂ) • P j k := by
          rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [Matrix.mul_assoc, hP_σ_inv, Matrix.mul_smul, h1, smul_smul, ← Complex.ofReal_mul,
      show (lam k)⁻¹ * lam j = lam j / lam k by rw [mul_comm, ← div_eq_mul_inv]]
    rfl
  have hcfcP (j k : m) :
      cfc κ T (matEuc m (P j k)) = (κ (lam j / lam k) : ℂ) • matEuc m (P j k) := by
    simpa [RCLike.real_smul_eq_coe_smul] using
      ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hT_sa hcont (hTP j k)
  have hsumP : ∑ j : m, P j j = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply v.toBasis.ext
    intro k
    have hon := orthonormal_iff_ite.mp v.orthonormal
    have hact (j : m) : Matrix.toEuclideanLin (P j j) (v k) = ⟪v j, v k⟫_ℂ • v j := by
      ext i
      simp [P, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [OrthonormalBasis.coe_toBasis, map_sum, LinearMap.sum_apply, hact, hon]
    simp
  have hsqrt_inv : (CFC.sqrt σ)⁻¹ = ∑ k : m, (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • P k k := by
    have hS : CFC.sqrt σ = ∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k := by
      have hsum : (∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k).PosSemidef ∧
          (∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) *
            (∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) = σ := by
        refine ⟨Matrix.posSemidef_sum _ fun k _ ↦ by
          simpa [RCLike.real_smul_eq_coe_smul] using
            (Matrix.posSemidef_vecMulVec_self_star ⇑(v k)).smul (Real.sqrt_nonneg (lam k)), ?_⟩
        ext a b
        have hsum_lam : σ = ∑ k : m, ((lam k : ℝ) : ℂ) • P k k := by
          calc
            σ = σ * 1 := (Matrix.mul_one σ).symm
            _ = σ * ∑ k : m, P k k := by rw [hsumP]
            _ = ∑ k : m, σ * P k k := Finset.mul_sum _ _ _
            _ = ∑ k : m, ((lam k : ℝ) : ℂ) • P k k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ext i j
              simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
                Matrix.smul_apply, smul_eq_mul]
              have hs : ∑ x : m, σ i x * ((v k).ofLp x * star ((v k).ofLp j)) =
                  (∑ x : m, σ i x * (v k).ofLp x) * star ((v k).ofLp j) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ ↦ by ring
              rw [hs, show (∑ x : m, σ i x * (v k).ofLp x) = (σ *ᵥ ⇑(v k)) i from rfl, hv k]
              simp [mul_assoc]
        have hsq_lam : ∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k *
            (((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) =
            ∑ k : m, ((lam k : ℝ) : ℂ) • P k k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, horth k k]
          simp only [↓reduceIte, smul_smul, ← Complex.ofReal_mul]
          rw [Real.mul_self_sqrt (hσ.eigenvalues_pos k).le]
        have hdiag_mul :
            (∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) *
              (∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) =
              ∑ k : m, ((Real.sqrt (lam k) : ℝ) : ℂ) • P k k *
                (((Real.sqrt (lam k) : ℝ) : ℂ) • P k k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single k₁]
          · intro k₂ _ hk
            simp [horth k₁ k₂, hk.symm]
          · simp
        rw [hdiag_mul, hsq_lam, ← hsum_lam]
      exact (CFC.sqrt_eq_iff σ _ hσ.posSemidef.nonneg hsum.1.nonneg).mpr hsum.2
    have hmul1 : (CFC.sqrt σ) * (∑ k : m, (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • P k k) = 1 := by
      rw [hS, Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, horth, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Complex.ofReal_mul]
      have hinv (k : m) : ((Real.sqrt (lam k))⁻¹ * Real.sqrt (lam k) : ℝ) = 1 :=
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (hσ.eigenvalues_pos k)).ne'
      simp_rw [hinv, Complex.ofReal_one, one_smul]
      exact hsumP
    exact Matrix.inv_eq_right_inv hmul1
  let u := A * (CFC.sqrt σ)⁻¹
  have hu_exp : u = ∑ j : m, ∑ k : m,
      (⟪v j, Matrix.toEuclideanLin A (v k)⟫_ℂ * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) • P j k := by
    calc
      u = 1 * (A * (CFC.sqrt σ)⁻¹) := (Matrix.one_mul _).symm
      _ = (∑ j : m, P j j) * A * (∑ k : m, (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • P k k) := by
          rw [hsumP, hsqrt_inv, Matrix.mul_assoc]
      _ = ∑ j : m, ∑ k : m, (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) • (P j j * A * P k k) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
      _ = ∑ j : m, ∑ k : m,
            (⟪v j, Matrix.toEuclideanLin A (v k)⟫_ℂ * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) •
              P j k := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hPjk : P j j * A * P k k = ⟪v j, Matrix.toEuclideanLin A (v k)⟫_ℂ • P j k := by
            ext a b
            simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
              Matrix.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
              Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
          rw [hPjk, smul_smul, mul_comm]
  have hP_inner (j₁ k₁ j₂ k₂ : m) :
      ⟪matEuc m (P j₁ k₁), matEuc m (P j₂ k₂)⟫_ℂ = if j₁ = j₂ ∧ k₁ = k₂ then 1 else 0 := by
    rw [matEuc_inner, hsInner_apply]
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star]
    have hleft : (∑ x : m, star ((v j₁).ofLp x) * (v j₂).ofLp x) = ⟪v j₁, v j₂⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    have hright : (∑ y : m, (v k₁).ofLp y * star ((v k₂).ofLp y)) = ⟪v k₂, v k₁⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply]
    have hfact :
        (∑ y : m, ∑ x : m, star ((v j₁).ofLp x) * (v k₁).ofLp y *
            ((v j₂).ofLp x * star ((v k₂).ofLp y))) =
          (∑ x : m, star ((v j₁).ofLp x) * (v j₂).ofLp x) *
            (∑ y : m, (v k₁).ofLp y * star ((v k₂).ofLp y)) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfact, hleft, hright, orthonormal_iff_ite.mp v.orthonormal j₁ j₂,
      orthonormal_iff_ite.mp v.orthonormal k₂ k₁]
    by_cases hj : j₁ = j₂ <;> by_cases hk : k₁ = k₂ <;> simp [hj, hk, eq_comm]
  have hu_euc : matEuc m u = ∑ j : m, ∑ k : m,
      (⟪v j, Matrix.toEuclideanLin A (v k)⟫_ℂ * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) •
        matEuc m (P j k) := by
    rw [hu_exp]
    simp only [map_sum, map_smul]
  have hcfu : cfc κ T (matEuc m u) = ∑ j : m, ∑ k : m,
      (⟪v j, Matrix.toEuclideanLin A (v k)⟫_ℂ * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) *
        (κ (lam j / lam k) : ℂ)) • matEuc m (P j k) := by
    rw [hu_euc]
    simp only [map_sum, map_smul, hcfcP, smul_smul]
  rw [show A * (CFC.sqrt σ)⁻¹ = u from rfl, hcfu, hu_euc]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, hP_inner]
  have hcollapse (j₁ k₁ : m) :
      (⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ * (((Real.sqrt (lam k₁))⁻¹ : ℝ) : ℂ) *
          (κ (lam j₁ / lam k₁) : ℂ)) *
        ∑ j₂ : m, ∑ k₂ : m,
          (starRingEnd ℂ) (⟪v j₂, Matrix.toEuclideanLin A (v k₂)⟫_ℂ *
            (((Real.sqrt (lam k₂))⁻¹ : ℝ) : ℂ)) *
            (if j₂ = j₁ ∧ k₂ = k₁ then (1 : ℂ) else 0) =
        ((κ (lam j₁ / lam k₁) / lam k₁ *
          ‖⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single k₁]
      · simp only [true_and, ↓reduceIte, mul_one, map_mul, Complex.conj_ofReal]
        have hre :
            (⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ *
                (((Real.sqrt (lam k₁))⁻¹ : ℝ) : ℂ) * (κ (lam j₁ / lam k₁) : ℂ)) *
              ((starRingEnd ℂ) ⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ *
                (((Real.sqrt (lam k₁))⁻¹ : ℝ) : ℂ)) =
              (κ (lam j₁ / lam k₁) : ℂ) * (((Real.sqrt (lam k₁))⁻¹ : ℝ) : ℂ) *
                (((Real.sqrt (lam k₁))⁻¹ : ℝ) : ℂ) *
                ((starRingEnd ℂ) ⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ *
                  ⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ) := by ring
        rw [hre, RCLike.conj_mul]
        have hlam_k : 0 < lam k₁ := hσ.eigenvalues_pos k₁
        have hinv : (Real.sqrt (lam k₁) : ℂ)⁻¹ * (Real.sqrt (lam k₁) : ℂ)⁻¹ = (lam k₁ : ℂ)⁻¹ := by
          rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hlam_k.le]
        simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, div_eq_mul_inv,
          mul_assoc, hinv]
        rfl
      · intro k₂ _ hk; simp [hk]
      · simp
    · intro j₂ _ hj; exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [hj]
    · simp
  trans ∑ j₁ : m, ∑ k₁ : m, ((κ (lam j₁ / lam k₁) / lam k₁ *
      ‖⟪v j₁, Matrix.toEuclideanLin A (v k₁)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)
  · exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ hcollapse j₁ k₁
  · exact (hsInner_omegaOp_eq_sum_eigenbasis κ hσ v lam hv A).symm

private lemma norm_adjoint_le_one_of_norm_le_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : H₁ →L[ℂ] H₂} (hM : ‖M‖ ≤ 1) : ‖M.adjoint‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound M.adjoint zero_le_one fun x ↦ ?_
  rw [one_mul]
  by_cases h0 : M.adjoint x = 0
  · simp [h0]
  · have hsq : ‖M.adjoint x‖ ^ 2 ≤ ‖M‖ * ‖x‖ * ‖M.adjoint x‖ := by
      calc
        ‖M.adjoint x‖ ^ 2 = RCLike.re ⟪M.adjoint x, M.adjoint x⟫_ℂ :=
          norm_sq_eq_re_inner (𝕜 := ℂ) _
        _ = RCLike.re ⟪M (M.adjoint x), x⟫_ℂ := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖⟪M (M.adjoint x), x⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖M (M.adjoint x)‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (‖M‖ * ‖M.adjoint x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (M.le_opNorm _) (norm_nonneg _)
        _ = ‖M‖ * ‖x‖ * ‖M.adjoint x‖ := by ring
    rw [sq] at hsq
    have h1 := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h0)).mp hsq
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hM (norm_nonneg x))

private lemma comp_adjoint_le_one_of_adjoint_comp_le_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : H₁ →L[ℂ] H₂} (hMM : M.adjoint ∘L M ≤ 1) : M ∘L M.adjoint ≤ 1 := by
  have hM_norm : ‖M‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound M zero_le_one fun y ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
      norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left]
    have hsa : IsSelfAdjoint (M.adjoint ∘L M) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
    have hre := (ContinuousLinearMap.le_iff_re_inner_le hsa (IsSelfAdjoint.one _)).mp hMM y
    simpa [ContinuousLinearMap.comp_apply, one_apply_eq_self] using hre
  have hM_adj_norm := norm_adjoint_le_one_of_norm_le_one hM_norm
  have hsa : IsSelfAdjoint (M ∘L M.adjoint) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  rw [ContinuousLinearMap.le_iff_re_inner_le hsa (IsSelfAdjoint.one _)]
  intro x
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ← ContinuousLinearMap.adjoint_inner_right, ← norm_sq_eq_re_inner (𝕜 := ℂ),
    ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hle1 : ‖M.adjoint x‖ ≤ 1 * ‖x‖ :=
    (M.adjoint.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM_adj_norm (norm_nonneg x))
  rw [one_mul] at hle1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle1

private lemma isSelfAdjoint_conj_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S A : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (S ∘L A ∘L S) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, hS.adjoint_eq, hA.adjoint_eq, ContinuousLinearMap.comp_assoc]

private lemma isSelfAdjoint_vConj_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (V : H₁ →L[ℂ] H₂) {A : H₂ →L[ℂ] H₂} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (V.adjoint ∘L A ∘L V) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hA.adjoint_eq,
    ContinuousLinearMap.comp_assoc]

private lemma conj_clm_le_conj_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S A B : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAB : A ≤ B) : S ∘L A ∘L S ≤ S ∘L B ∘L S := by
  rw [ContinuousLinearMap.le_iff_re_inner_le (isSelfAdjoint_conj_clm hS hA)
    (isSelfAdjoint_conj_clm hS hB)]
  intro y
  have hre := (ContinuousLinearMap.le_iff_re_inner_le hA hB).mp hAB (S y)
  have hsymL : ⟪(S ∘L A ∘L S) y, y⟫_ℂ = ⟪A (S y), S y⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact hS.isSymmetric _ _
  have hsymR : ⟪(S ∘L B ∘L S) y, y⟫_ℂ = ⟪B (S y), S y⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact hS.isSymmetric _ _
  rwa [hsymL, hsymR]

private noncomputable def vOpLin {dm dn : ℕ} (E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ]
    Matrix (Fin dn) (Fin dn) ℂ) (σ : Matrix (Fin dm) (Fin dm) ℂ) :
    Matrix (Fin dn) (Fin dn) ℂ →ₗ[ℂ] Matrix (Fin dm) (Fin dm) ℂ where
  toFun Y := Matrix.adjointMap E (Y * (CFC.sqrt (E σ))⁻¹) * CFC.sqrt σ
  map_add' Y₁ Y₂ := by rw [Matrix.add_mul, map_add, Matrix.add_mul]
  map_smul' c Y := by rw [Matrix.smul_mul, map_smul, Matrix.smul_mul]; rfl

private noncomputable def vStarLin {dm dn : ℕ} (E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ]
    Matrix (Fin dn) (Fin dn) ℂ) (σ : Matrix (Fin dm) (Fin dm) ℂ) :
    Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ where
  toFun X := E (X * CFC.sqrt σ) * (CFC.sqrt (E σ))⁻¹
  map_add' X₁ X₂ := by rw [Matrix.add_mul, map_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.smul_mul, map_smul, Matrix.smul_mul]; rfl

private lemma vOp_adjoint {dm dn : ℕ}
    {E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix (Fin dm) (Fin dm) ℂ} (_hσ : σ.PosSemidef)
    (_hEσ : (E σ).PosSemidef) :
    (liftEucCLM (vOpLin E σ)).adjoint = liftEucCLM (vStarLin E σ) := by
  have hSσ_h : (CFC.sqrt σ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hSEσ_h : (CFC.sqrt (E σ)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E σ))).isHermitian
  have hEadj_star : Matrix.IsStarPreservingMap (Matrix.adjointMap E) :=
    (isCompletelyPositiveMap_adjointMap
      hE.isCompletelyPositiveMap).isPositiveMap.isStarPreservingMap
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  let X := (matEuc (Fin dm)).symm x
  let Y := (matEuc (Fin dn)).symm y
  have hx : matEuc (Fin dm) X = x := (matEuc (Fin dm)).apply_symm_apply x
  have hy : matEuc (Fin dn) Y = y := (matEuc (Fin dn)).apply_symm_apply y
  rw [← hx, ← hy]
  change ⟪liftEucCLM (vStarLin E σ) (matEuc (Fin dm) X), matEuc (Fin dn) Y⟫_ℂ =
    ⟪matEuc (Fin dm) X, liftEucCLM (vOpLin E σ) (matEuc (Fin dn) Y)⟫_ℂ
  rw [liftEucCLM_apply, liftEucCLM_apply, matEuc_inner, matEuc_inner]
  have hre : hsInner (vOpLin E σ Y) X = hsInner Y (vStarLin E σ X) := by
    simp only [hsInner_apply, vOpLin, vStarLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.conjTranspose_mul, hSσ_h.eq, ← hEadj_star, Matrix.conjTranspose_mul,
      hSEσ_h.inv.eq, Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt σ) _, Matrix.mul_assoc,
      Matrix.trace_mul_adjointMap_eq]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (CFC.sqrt (E σ))⁻¹ _]
    simp only [Matrix.mul_assoc]
  calc
    hsInner (vStarLin E σ X) Y = star (hsInner Y (vStarLin E σ X)) := by
      rw [hsInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    _ = star (hsInner (vOpLin E σ Y) X) := by rw [hre]
    _ = hsInner X (vOpLin E σ Y) := by
      rw [hsInner_apply, hsInner_apply, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]

private lemma vOp_norm_le_one {dm dn : ℕ}
    {E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix (Fin dm) (Fin dm) ℂ}
    (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    ‖liftEucCLM (vOpLin E σ)‖ ≤ 1 := by
  let Sσ := CFC.sqrt σ
  let SEσ := CFC.sqrt (E σ)
  have hSσ_sq : Sσ * Sσ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSEσ_sq : SEσ * SEσ = E σ := CFC.sqrt_mul_sqrt_self (E σ) hEσ.posSemidef.nonneg
  have hSσ_h : Sσ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hSEσ_h : SEσ.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E σ))).isHermitian
  have hSEσ_u : IsUnit SEσ := isUnit_of_mul_isUnit_left (by rw [hSEσ_sq]; exact hEσ.isUnit)
  have hSEσ_det : IsUnit SEσ.det := (Matrix.isUnit_iff_isUnit_det _).mp hSEσ_u
  have hEadj_cp := isCompletelyPositiveMap_adjointMap hE.isCompletelyPositiveMap
  have hEadj_one : Matrix.adjointMap E 1 = 1 := hE.isTracePreservingMap.adjointMap_one
  refine ContinuousLinearMap.opNorm_le_bound (liftEucCLM (vOpLin E σ)) zero_le_one fun y ↦ ?_
  let Y := (matEuc (Fin dn)).symm y
  have hy : matEuc (Fin dn) Y = y := (matEuc (Fin dn)).apply_symm_apply y
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hy]
  let Z : Matrix (Fin dn) (Fin dn) ℂ := Y * SEσ⁻¹
  have hKS : (Matrix.adjointMap E Z)ᴴ * Matrix.adjointMap E Z ≤ Matrix.adjointMap E (Zᴴ * Z) :=
    kadison_schwarz_of_isCompletelyPositiveMap hEadj_cp hEadj_one.le Z
  have htr_le : RCLike.re (σ * ((Matrix.adjointMap E Z)ᴴ * Matrix.adjointMap E Z)).trace ≤
      RCLike.re (σ * Matrix.adjointMap E (Zᴴ * Z)).trace := by
    have hnonneg := posSemidef_re_trace_mul_nonneg' hσ.posSemidef (Matrix.le_iff.mp hKS)
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_nonneg] at hnonneg
    exact hnonneg
  have hVY_sq : ‖liftEucCLM (vOpLin E σ) (matEuc (Fin dn) Y)‖ ^ 2 =
      RCLike.re (σ * ((Matrix.adjointMap E Z)ᴴ * Matrix.adjointMap E Z)).trace := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), liftEucCLM_apply]
    simp only [vOpLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [matEuc_inner, hsInner_apply, Matrix.conjTranspose_mul, hSσ_h.eq]
    change RCLike.re ((Sσ * (Matrix.adjointMap E Z)ᴴ) * (Matrix.adjointMap E Z * Sσ)).trace = _
    rw [Matrix.trace_mul_comm (Sσ * (Matrix.adjointMap E Z)ᴴ) _, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Sσ Sσ, hSσ_sq,
      Matrix.trace_mul_comm (Matrix.adjointMap E Z * σ) (Matrix.adjointMap E Z)ᴴ,
      ← Matrix.mul_assoc (Matrix.adjointMap E Z)ᴴ (Matrix.adjointMap E Z) σ,
      Matrix.trace_mul_comm ((Matrix.adjointMap E Z)ᴴ * Matrix.adjointMap E Z) σ]
  have hY_sq : RCLike.re (σ * Matrix.adjointMap E (Zᴴ * Z)).trace = ‖matEuc (Fin dn) Y‖ ^ 2 := by
    have hadj : (σ * Matrix.adjointMap E (Zᴴ * Z)).trace = (E σ * (Zᴴ * Z)).trace := by
      rw [Matrix.trace_mul_comm σ _, Matrix.trace_mul_adjointMap_eq, Matrix.trace_mul_comm (E σ) _]
    have hEZ : (E σ * (Zᴴ * Z)).trace = (Yᴴ * Y).trace := by
      simp only [Z, Matrix.conjTranspose_mul, hSEσ_h.inv.eq, ← hSEσ_sq, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm SEσ (SEσ * (SEσ⁻¹ * (Yᴴ * (Y * SEσ⁻¹))))]
      calc
        (SEσ * (SEσ⁻¹ * (Yᴴ * (Y * SEσ⁻¹))) * SEσ).trace
            = ((SEσ * SEσ⁻¹) * (Yᴴ * Y * SEσ⁻¹ * SEσ)).trace := by simp only [Matrix.mul_assoc]
        _ = (Yᴴ * Y * (SEσ⁻¹ * SEσ)).trace := by
            rw [Matrix.mul_nonsing_inv _ hSEσ_det, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = (Yᴴ * Y).trace := by rw [Matrix.nonsing_inv_mul _ hSEσ_det, Matrix.mul_one]
    rw [hadj, hEZ, ← hsInner_apply, ← matEuc_inner, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

private lemma vOp_conj_delta_le {dm dn : ℕ}
    {E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ}
    (hE : Matrix.IsQuantumChannel E) {σ : Matrix (Fin dm) (Fin dm) ℂ}
    (hσ : σ.PosDef) (hEσ : (E σ).PosDef) :
    (liftEucCLM (vOpLin E σ)).adjoint ∘L liftEucCLM (deltaOp σ) ∘L liftEucCLM (vOpLin E σ) ≤
      liftEucCLM (deltaOp (E σ)) := by
  let V := liftEucCLM (vOpLin E σ)
  let Tσ := liftEucCLM (deltaOp σ)
  let TEσ := liftEucCLM (deltaOp (E σ))
  have hTσ_sa : IsSelfAdjoint Tσ := isSelfAdjoint_deltaCLM hσ
  have hTEσ_sa : IsSelfAdjoint TEσ := isSelfAdjoint_deltaCLM hEσ
  have hEadj_cp := isCompletelyPositiveMap_adjointMap hE.isCompletelyPositiveMap
  have hEadj_one : Matrix.adjointMap E 1 = 1 := hE.isTracePreservingMap.adjointMap_one
  have hEadj_star := hEadj_cp.isPositiveMap.isStarPreservingMap
  let Sσ := CFC.sqrt σ
  let SEσ := CFC.sqrt (E σ)
  have hSσ_sq : Sσ * Sσ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSEσ_sq : SEσ * SEσ = E σ := CFC.sqrt_mul_sqrt_self (E σ) hEσ.posSemidef.nonneg
  have hSσ_h : Sσ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian
  have hSEσ_h : SEσ.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E σ))).isHermitian
  have hSσ_u : IsUnit Sσ := isUnit_of_mul_isUnit_left (by rw [hSσ_sq]; exact hσ.isUnit)
  have hSσ_det : IsUnit Sσ.det := (Matrix.isUnit_iff_isUnit_det _).mp hSσ_u
  rw [ContinuousLinearMap.le_iff_re_inner_le (isSelfAdjoint_vConj_clm V hTσ_sa) hTEσ_sa]
  intro y
  let Y := (matEuc (Fin dn)).symm y
  have hy : matEuc (Fin dn) Y = y := (matEuc (Fin dn)).apply_symm_apply y
  rw [← hy]
  let Z : Matrix (Fin dn) (Fin dn) ℂ := Y * SEσ⁻¹
  have hKS : (Matrix.adjointMap E Z) * (Matrix.adjointMap E Z)ᴴ ≤ Matrix.adjointMap E (Z * Zᴴ) := by
    have h0 := kadison_schwarz_of_isCompletelyPositiveMap hEadj_cp hEadj_one.le Zᴴ
    rwa [Matrix.conjTranspose_conjTranspose, hEadj_star Z, Matrix.conjTranspose_conjTranspose]
      at h0
  have htr_le : RCLike.re (σ * (Matrix.adjointMap E Z * (Matrix.adjointMap E Z)ᴴ)).trace ≤
      RCLike.re (σ * Matrix.adjointMap E (Z * Zᴴ)).trace := by
    have hnonneg := posSemidef_re_trace_mul_nonneg' hσ.posSemidef (Matrix.le_iff.mp hKS)
    rw [Matrix.mul_sub, Matrix.trace_sub, map_sub, sub_nonneg] at hnonneg
    exact hnonneg
  have hlhs : RCLike.re ⟪(V.adjoint ∘L Tσ ∘L V) (matEuc (Fin dn) Y), matEuc (Fin dn) Y⟫_ℂ =
      RCLike.re (σ * (Matrix.adjointMap E Z * (Matrix.adjointMap E Z)ᴴ)).trace := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    have hsym : ⟪Tσ (V (matEuc (Fin dn) Y)), V (matEuc (Fin dn) Y)⟫_ℂ =
        ⟪V (matEuc (Fin dn) Y), Tσ (V (matEuc (Fin dn) Y))⟫_ℂ := hTσ_sa.isSymmetric _ _
    rw [hsym]
    change RCLike.re ⟪liftEucCLM (vOpLin E σ) (matEuc (Fin dn) Y),
      liftEucCLM (deltaOp σ) (liftEucCLM (vOpLin E σ) (matEuc (Fin dn) Y))⟫_ℂ = _
    rw [liftEucCLM_apply, liftEucCLM_apply, matEuc_inner, hsInner_apply]
    simp only [vOpLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [deltaOp_apply, Matrix.conjTranspose_mul, hSσ_h.eq,
      show σ⁻¹ = Sσ⁻¹ * Sσ⁻¹ from by rw [← hSσ_sq, Matrix.mul_inv_rev]]
    have hc1 : Sσ * (Matrix.adjointMap E Z)ᴴ * (σ * (Matrix.adjointMap E Z * Sσ) *
        (Sσ⁻¹ * Sσ⁻¹)) = Sσ * ((Matrix.adjointMap E Z)ᴴ * σ * Matrix.adjointMap E Z) * Sσ⁻¹ := by
      simp only [Matrix.mul_assoc]
      congr 4
      rw [← Matrix.mul_assoc Sσ Sσ⁻¹ Sσ⁻¹, Matrix.mul_nonsing_inv _ hSσ_det, Matrix.one_mul]
    rw [hc1, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hSσ_det, Matrix.one_mul,
      Matrix.trace_mul_comm ((Matrix.adjointMap E Z)ᴴ * σ) (Matrix.adjointMap E Z),
      ← Matrix.mul_assoc, Matrix.trace_mul_comm _ σ]
  have hrhs : RCLike.re (σ * Matrix.adjointMap E (Z * Zᴴ)).trace =
      RCLike.re ⟪TEσ (matEuc (Fin dn) Y), matEuc (Fin dn) Y⟫_ℂ := by
    have hadj : (σ * Matrix.adjointMap E (Z * Zᴴ)).trace = (E σ * (Z * Zᴴ)).trace := by
      rw [Matrix.trace_mul_comm σ _, Matrix.trace_mul_adjointMap_eq, Matrix.trace_mul_comm (E σ) _]
    have hEZ : (E σ * (Z * Zᴴ)).trace = (Yᴴ * (E σ * Y * (E σ)⁻¹)).trace := by
      have hEσ_inv : (E σ)⁻¹ = SEσ⁻¹ * SEσ⁻¹ := by rw [← hSEσ_sq, Matrix.mul_inv_rev]
      simp only [Z, Matrix.conjTranspose_mul, hSEσ_h.inv.eq, hEσ_inv, ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm _ Yᴴ]
      simp only [Matrix.mul_assoc]
    rw [hadj, hEZ, ← inner_conj_symm, RCLike.conj_re]
    dsimp only [TEσ]
    rw [liftEucCLM_apply, matEuc_inner, hsInner_apply, deltaOp_apply]
  rw [hlhs, ← hrhs]
  exact htr_le

private lemma hsInner_omegaOp_channel_le_fin {dm dn : ℕ}
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ}
    (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix (Fin dm) (Fin dm) ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef)
    (A : Matrix (Fin dm) (Fin dm) ℂ) :
    RCLike.re (hsInner (E A) (omegaOp κ (E σ) (E A))) ≤ RCLike.re (hsInner A (omegaOp κ σ A)) := by
  let Hm := EuclideanSpace ℂ (Fin dm × Fin dm)
  let Hn := EuclideanSpace ℂ (Fin dn × Fin dn)
  let Tσ : Hm →L[ℂ] Hm := liftEucCLM (deltaOp σ)
  let TEσ : Hn →L[ℂ] Hn := liftEucCLM (deltaOp (E σ))
  have hTσ_sa : IsSelfAdjoint Tσ := isSelfAdjoint_deltaCLM hσ
  have hTEσ_sa : IsSelfAdjoint TEσ := isSelfAdjoint_deltaCLM hEσ
  have hsTσ : spectrum ℝ Tσ ⊆ Set.Ioi 0 := spectrum_deltaCLM_subset_Ioi hσ
  have hsTEσ : spectrum ℝ TEσ ⊆ Set.Ioi 0 := spectrum_deltaCLM_subset_Ioi hEσ
  let V : Hn →L[ℂ] Hm := liftEucCLM (vOpLin E σ)
  have hV_adj : V.adjoint = liftEucCLM (vStarLin E σ) :=
    vOp_adjoint hE hσ.posSemidef hEσ.posSemidef
  have hV_norm : ‖V‖ ≤ 1 := vOp_norm_le_one hE hσ hEσ
  have hVTσV : V.adjoint ∘L Tσ ∘L V ≤ TEσ := vOp_conj_delta_le hE hσ hEσ
  have hκ_cont : ContinuousOn κ (Set.Ioi 0) := by
    simpa using (isOperatorKappa_iff.mp hκ).2.1.continuousOn.neg
  have hf_om : ContinuousLinearMap.IsOperatorMonotoneOn.{0} (Set.Ioi 0) (fun x : ℝ ↦ (κ x)⁻¹) :=
    (isOperatorKappa_iff.mp hκ).2.1.inv_neg (isOperatorKappa_iff.mp hκ).1
  have hf_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (κ x)⁻¹ := fun x hx ↦
    (inv_pos.mpr ((isOperatorKappa_iff.mp hκ).1 x hx)).le
  have hhan := hf_om.hansen_le hf_nonneg hV_norm hTσ_sa hTEσ_sa hsTσ hsTEσ hVTσV
  let f : ℝ → ℝ := fun x ↦ (κ x)⁻¹
  let sqS : Hn →L[ℂ] Hn := cfc (fun x ↦ Real.sqrt (κ x)) TEσ
  let sqT : Hm →L[ℂ] Hm := cfc (fun x ↦ Real.sqrt (κ x)) Tσ
  let sqT_inv : Hm →L[ℂ] Hm := cfc (fun x ↦ Real.sqrt (f x)) Tσ
  have hcont_sqT : ContinuousOn (fun x ↦ Real.sqrt (κ x)) (spectrum ℝ Tσ) :=
    (hκ_cont.mono hsTσ).sqrt
  have hcont_sqT_inv : ContinuousOn (fun x ↦ Real.sqrt (f x)) (spectrum ℝ Tσ) :=
    ((hκ_cont.inv₀ fun x hx ↦ ((isOperatorKappa_iff.mp hκ).1 x hx).ne').mono hsTσ).sqrt
  have hcont_sqS : ContinuousOn (fun x ↦ Real.sqrt (κ x)) (spectrum ℝ TEσ) :=
    (hκ_cont.mono hsTEσ).sqrt
  have hcont_fS : ContinuousOn f (spectrum ℝ TEσ) :=
    (hκ_cont.inv₀ fun x hx ↦ ((isOperatorKappa_iff.mp hκ).1 x hx).ne').mono hsTEσ
  have hsqS_sa : IsSelfAdjoint sqS := cfc_predicate _ TEσ
  have hsqT_sa : IsSelfAdjoint sqT := cfc_predicate _ Tσ
  have hsqT_inv_sa : IsSelfAdjoint sqT_inv := cfc_predicate _ Tσ
  have hsqT_mul_inv : sqT * sqT_inv = 1 := by
    rw [← cfc_mul _ _ Tσ hcont_sqT hcont_sqT_inv, ← cfc_one ℝ Tσ hTσ_sa]
    refine cfc_congr fun x hx ↦ ?_
    have hkx : 0 < κ x := (isOperatorKappa_iff.mp hκ).1 x (hsTσ hx)
    dsimp only [f]
    rw [Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.mpr hkx).ne', Pi.one_apply]
  have hsqS_sq : sqS * sqS = cfc κ TEσ := by
    rw [← cfc_mul _ _ TEσ hcont_sqS hcont_sqS]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt ((isOperatorKappa_iff.mp hκ).1 x (hsTEσ hx)).le
  have hsqT_sq : sqT * sqT = cfc κ Tσ := by
    rw [← cfc_mul _ _ Tσ hcont_sqT hcont_sqT]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt ((isOperatorKappa_iff.mp hκ).1 x (hsTσ hx)).le
  have hsqT_inv_sq : sqT_inv * sqT_inv = cfc f Tσ := by
    rw [← cfc_mul _ _ Tσ hcont_sqT_inv hcont_sqT_inv]
    exact cfc_congr fun x hx ↦ Real.mul_self_sqrt (hf_nonneg x (hsTσ hx))
  have hsqS_f_sqS : sqS * cfc f TEσ * sqS = 1 := by
    have hm1 : sqS * cfc f TEσ = cfc (fun x ↦ Real.sqrt (κ x) * f x) TEσ :=
      (cfc_mul (fun x ↦ Real.sqrt (κ x)) f TEσ hcont_sqS hcont_fS).symm
    have hm2 : cfc (fun x ↦ Real.sqrt (κ x) * f x) TEσ * sqS =
        cfc (fun x ↦ (Real.sqrt (κ x) * f x) * Real.sqrt (κ x)) TEσ :=
      (cfc_mul (fun x ↦ Real.sqrt (κ x) * f x) (fun x ↦ Real.sqrt (κ x)) TEσ
        (hcont_sqS.mul hcont_fS) hcont_sqS).symm
    rw [hm1, hm2, ← cfc_one ℝ TEσ hTEσ_sa]
    refine cfc_congr fun x hx ↦ ?_
    have hkx : 0 < κ x := (isOperatorKappa_iff.mp hκ).1 x (hsTEσ hx)
    dsimp only [f]
    rw [mul_right_comm, Real.mul_self_sqrt hkx.le, mul_inv_cancel₀ hkx.ne', Pi.one_apply]
  let M : Hn →L[ℂ] Hm := sqT_inv ∘L V ∘L sqS
  have hMM : M.adjoint ∘L M ≤ 1 := by
    have hadj : M.adjoint = sqS ∘L V.adjoint ∘L sqT_inv := by
      simp only [M, ContinuousLinearMap.adjoint_comp, hsqS_sa.adjoint_eq, hsqT_inv_sa.adjoint_eq,
        ContinuousLinearMap.comp_assoc]
    have hcomp : M.adjoint ∘L M = sqS ∘L (V.adjoint ∘L cfc f Tσ ∘L V) ∘L sqS := by
      rw [hadj]
      have hsq : sqT_inv ∘L sqT_inv = cfc f Tσ := hsqT_inv_sq
      calc
        (sqS ∘L V.adjoint ∘L sqT_inv) ∘L (sqT_inv ∘L V ∘L sqS)
            = sqS ∘L (V.adjoint ∘L (sqT_inv ∘L sqT_inv) ∘L V) ∘L sqS := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = sqS ∘L (V.adjoint ∘L cfc f Tσ ∘L V) ∘L sqS := by rw [hsq]
    rw [hcomp]
    have hle1 : sqS ∘L (V.adjoint ∘L cfc f Tσ ∘L V) ∘L sqS ≤ sqS ∘L cfc f TEσ ∘L sqS :=
      conj_clm_le_conj_clm hsqS_sa (isSelfAdjoint_vConj_clm V (cfc_predicate f Tσ))
        (cfc_predicate f TEσ) hhan
    exact hle1.trans_eq hsqS_f_sqS
  have hMM_adj : M ∘L M.adjoint ≤ 1 := comp_adjoint_le_one_of_adjoint_comp_le_one hMM
  have hsqT_M : sqT ∘L M = V ∘L sqS := by
    apply ContinuousLinearMap.ext
    intro y
    change (sqT * sqT_inv) (V (sqS y)) = V (sqS y)
    rw [hsqT_mul_inv, one_apply_eq_self]
  have hVSV_le : V ∘L cfc κ TEσ ∘L V.adjoint ≤ cfc κ Tσ := by
    have hadj : sqS ∘L V.adjoint = M.adjoint ∘L sqT := by
      have h := congrArg ContinuousLinearMap.adjoint hsqT_M
      simpa [ContinuousLinearMap.adjoint_comp, hsqS_sa.adjoint_eq, hsqT_sa.adjoint_eq] using h.symm
    have hVSV_eq : V ∘L cfc κ TEσ ∘L V.adjoint = sqT ∘L (M ∘L M.adjoint) ∘L sqT := by
      have hsq : cfc κ TEσ = sqS ∘L sqS := hsqS_sq.symm
      calc
        V ∘L cfc κ TEσ ∘L V.adjoint = V ∘L (sqS ∘L sqS) ∘L V.adjoint := by rw [hsq]
        _ = (V ∘L sqS) ∘L (sqS ∘L V.adjoint) := by simp only [ContinuousLinearMap.comp_assoc]
        _ = (sqT ∘L M) ∘L (M.adjoint ∘L sqT) := by rw [hsqT_M, hadj]
        _ = sqT ∘L (M ∘L M.adjoint) ∘L sqT := by simp only [ContinuousLinearMap.comp_assoc]
    rw [hVSV_eq]
    have hsa_MM : IsSelfAdjoint (M ∘L M.adjoint) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint]
    have hle := conj_clm_le_conj_clm hsqT_sa hsa_MM (IsSelfAdjoint.one _) hMM_adj
    have h1 : sqT ∘L (1 : Hm →L[ℂ] Hm) ∘L sqT = cfc κ Tσ := by
      rw [← hsqT_sq]
      ext y
      rfl
    exact hle.trans_eq h1
  let Sσ := CFC.sqrt σ
  let SEσ := CFC.sqrt (E σ)
  have hSσ_sq : Sσ * Sσ = σ := CFC.sqrt_mul_sqrt_self σ hσ.posSemidef.nonneg
  have hSσ_u : IsUnit Sσ := isUnit_of_mul_isUnit_left (by rw [hSσ_sq]; exact hσ.isUnit)
  have hSσ_det : IsUnit Sσ.det := (Matrix.isUnit_iff_isUnit_det _).mp hSσ_u
  let u := matEuc (Fin dm) (A * Sσ⁻¹)
  have hVu : V.adjoint u = matEuc (Fin dn) (E A * SEσ⁻¹) := by
    rw [hV_adj]
    change liftEucCLM (vStarLin E σ) (matEuc (Fin dm) (A * Sσ⁻¹)) = _
    rw [liftEucCLM_apply]
    congr 1
    change E (A * Sσ⁻¹ * Sσ) * SEσ⁻¹ = E A * SEσ⁻¹
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSσ_det, Matrix.mul_one]
  have hsaL : IsSelfAdjoint (V ∘L cfc κ TEσ ∘L V.adjoint) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      (cfc_predicate κ TEσ).adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hquad := (ContinuousLinearMap.le_iff_re_inner_le hsaL (cfc_predicate κ Tσ)).mp hVSV_le u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, hVu] at hquad
  have hquad' : RCLike.re ⟪matEuc (Fin dn) (E A * SEσ⁻¹),
        cfc κ TEσ (matEuc (Fin dn) (E A * SEσ⁻¹))⟫_ℂ ≤
      RCLike.re ⟪u, cfc κ Tσ u⟫_ℂ := by
    rw [← inner_conj_symm (matEuc (Fin dn) (E A * SEσ⁻¹)) _, RCLike.conj_re,
      ← inner_conj_symm u _, RCLike.conj_re]
    exact hquad
  rw [cfc_deltaCLM_eq_hsInner_omegaOp κ hκ_cont hEσ (E A),
    cfc_deltaCLM_eq_hsInner_omegaOp κ hκ_cont hσ A] at hquad'
  exact hquad'

private lemma hsInner_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : p ≃ q) (U V : Matrix q q ℂ) :
    hsInner (U.submatrix e e) (V.submatrix e e) = hsInner U V := by
  simp only [hsInner_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  trans ∑ i : p, ∑ k : q, star (U k (e i)) * V k (e i)
  · exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e fun k ↦ star (U k (e i)) * V k (e i)
  · exact Equiv.sum_comp e fun i ↦ ∑ k : q, star (U k i) * V k i

/-- **Quadratic-form data processing contraction**: for any $\kappa \in \mathcal{K}$, any quantum
channel $\mathcal{E}$, any positive definite $\sigma$ with $\mathcal{E}(\sigma) > 0$, and any
matrix $A$, $\mathrm{Re}\,\langle \mathcal{E}(A), \Omega_{\mathcal{E}(\sigma)}^{\kappa}
(\mathcal{E}(A))\rangle_{\mathrm{HS}} \le \mathrm{Re}\,\langle A,
\Omega_{\sigma}^{\kappa}(A)\rangle_{\mathrm{HS}}$. -/
theorem hsInner_omegaOp_channel_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E)
    {σ : Matrix m m ℂ} (hσ : σ.PosDef) (hEσ : (E σ).PosDef) (A : Matrix m m ℂ) :
    RCLike.re (hsInner (E A) (omegaOp κ (E σ) (E A))) ≤ RCLike.re (hsInner A (omegaOp κ σ A)) := by
  let dm := Fintype.card m
  let dn := Fintype.card n
  let em : Fin dm ≃ m := (Fintype.equivFin m).symm
  let en : Fin dn ≃ n := (Fintype.equivFin n).symm
  let E' : Matrix (Fin dm) (Fin dm) ℂ →ₗ[ℂ] Matrix (Fin dn) (Fin dn) ℂ :=
    { toFun := fun X ↦ (E (X.submatrix em.symm em.symm)).submatrix en en
      map_add' := fun X Y ↦ by
        have h1 : (X + Y).submatrix em.symm em.symm =
            X.submatrix em.symm em.symm + Y.submatrix em.symm em.symm := rfl
        rw [h1, map_add]
        rfl
      map_smul' := fun c X ↦ by
        have h1 : (c • X).submatrix em.symm em.symm =
            c • X.submatrix em.symm em.symm := rfl
        rw [h1, map_smul]
        rfl }
  have hE' : Matrix.IsQuantumChannel E' := by
    refine ⟨fun k X hX ↦ ?_, fun X ↦ ?_⟩
    · let eM : (Fin k × m) ≃ (Fin k × Fin dm) := (Equiv.refl (Fin k)).prodCongr em.symm
      let eN : (Fin k × Fin dn) ≃ (Fin k × n) := (Equiv.refl (Fin k)).prodCongr en
      have hid : Matrix.idTensorMap (Fin k) E' X =
          (Matrix.idTensorMap (Fin k) E (X.submatrix eM eM)).submatrix eN eN := by
        ext ⟨a, i⟩ ⟨b, j⟩
        simp only [Matrix.idTensorMap_apply, E', LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.submatrix_apply]
        congr 2
      rw [hid]
      exact (hE.isCompletelyPositiveMap k (hX.submatrix eM)).submatrix eN
    · have htr1 : ((E (X.submatrix em.symm em.symm)).submatrix en en).trace =
          (E (X.submatrix em.symm em.symm)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp en fun j ↦ E (X.submatrix em.symm em.symm) j j
      have htr2 : (X.submatrix em.symm em.symm).trace = X.trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp em.symm fun i ↦ X i i
      exact htr1.trans ((hE.isTracePreservingMap _).trans htr2)
  let σ' := σ.submatrix em em
  let A' := A.submatrix em em
  have hσ' : σ'.PosDef := hσ.submatrix em.injective
  have hEσ'_eq : E' σ' = (E σ).submatrix en en := by
    change (E ((σ.submatrix em em).submatrix em.symm em.symm)).submatrix en en = _
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hE'A'_eq : E' A' = (E A).submatrix en en := by
    change (E ((A.submatrix em em).submatrix em.symm em.symm)).submatrix en en = _
    rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hEσ' : (E' σ').PosDef := by
    rw [hEσ'_eq]; exact hEσ.submatrix en.injective
  have hle := hsInner_omegaOp_channel_le_fin hκ hE' hσ' hEσ' A'
  rw [hEσ'_eq, hE'A'_eq, omegaOp_submatrix_equiv κ en hEσ.posSemidef (E A),
    hsInner_submatrix_equiv en (E A) (omegaOp κ (E σ) (E A)),
    show σ' = σ.submatrix em em from rfl, show A' = A.submatrix em em from rfl,
    omegaOp_submatrix_equiv κ em hσ.posSemidef A,
    hsInner_submatrix_equiv em A (omegaOp κ σ A)] at hle
  exact hle

end ModularContraction

end Papers.arxiv_1904_06562
