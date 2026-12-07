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

public import Papers.arxiv_1904_06562.BinaryTensorization
public import Papers.arxiv_1904_06562.KappaBounds

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Multipartite Tensorization of Quantum Chi-Square SDPI (`arXiv:1904.06562`)

General $N$-partite tensorization of the quantum $\chi^2_{\kappa}$ SDPI constant from Yu Cao and
Jianfeng Lu, *Tensorization of the strong data processing inequality for quantum chi-square
divergences* (`arXiv:1904.06562v2`, §1 lines 313–348 and §3 lines 958–960):

## Main declarations

- `reindexMap`, `reindexMap_def`, `reindexMap_apply`, `reindexMap_refl`, `reindexMap_comp`,
  `reindexMap_isQuantumChannel`, `reindexMap_isQCChannel`, `sdpiConst_reindexMap`
- `piKronecker_isDensityMatrix`, `piTensorMap_piKronecker`, `piTensorMap_siteSplit`,
  `piTensorMap_isQuantumChannel`, `piTensorMap_isQCChannel`
- `chisq_tensorize_half`, `chisq_tensorize_qc`, `chisq_tensorize`, `chisq_tensorize_fin_half`,
  `chisq_tensorize_fin_qc`, `chisq_tensorize_fin`
- `chisq_tensorize_kappaAlpha`, `chisq_tensorize_kappaWYD_three_halves`,
  `chisq_tensorize_kappaWYD_two`, `chisq_tensorize_kappaMax`

## Source correspondence

Cites `main.tex` (`arXiv:1904.06562v2`, lines 313–348, 958–960):
- , : `chisq_tensorize_half`,
  `chisq_tensorize_qc`, `chisq_tensorize`, `chisq_tensorize_fin*`.
- Remark `(i)` (lines 331–340, 531–570): `chisq_tensorize_kappaAlpha`,
  `chisq_tensorize_kappaWYD_three_halves`, `chisq_tensorize_kappaWYD_two`,
  `chisq_tensorize_kappaMax`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_1904_06562

/-! ### 1. Equivalence Invariance of Channels, QC Channels, and `sdpiConst` -/

section ReindexInvariance

/-- Reindex a matrix linear map `E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ` along index equivalences
`e₁ : m' ≃ m` and `e₂ : n' ≃ n`. -/
def reindexMap {m m' n n' : Type*} (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix m' m' ℂ →ₗ[ℂ] Matrix n' n' ℂ where
  toFun X := (E (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂
  map_add' X Y := by
    rw [show (X + Y).submatrix e₁.symm e₁.symm =
      X.submatrix e₁.symm e₁.symm + Y.submatrix e₁.symm e₁.symm from rfl, map_add]; rfl
  map_smul' c X := by
    rw [show (c • X).submatrix e₁.symm e₁.symm =
      c • X.submatrix e₁.symm e₁.symm from rfl, map_smul]; rfl

/-- Definitional expansion of `reindexMap`. -/
theorem reindexMap_def {m m' n n' : Type*} (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    reindexMap e₁ e₂ E =
      { toFun := fun X ↦ (E (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂
        map_add' := fun X Y ↦ by
          rw [show (X + Y).submatrix e₁.symm e₁.symm =
            X.submatrix e₁.symm e₁.symm + Y.submatrix e₁.symm e₁.symm from rfl, map_add]; rfl
        map_smul' := fun c X ↦ by
          rw [show (c • X).submatrix e₁.symm e₁.symm =
            c • X.submatrix e₁.symm e₁.symm from rfl, map_smul]; rfl } := by
  rfl

/-- Evaluation formula for `reindexMap`. -/
@[simp, grind =]
theorem reindexMap_apply {m m' n n' : Type*} (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m' m' ℂ) :
    reindexMap e₁ e₂ E X = (E (X.submatrix e₁.symm e₁.symm)).submatrix e₂ e₂ := by
  rfl

/-- Reindexing along identity equivalences is the identity on superoperators. -/
@[simp]
theorem reindexMap_refl {m n : Type*} (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    reindexMap (Equiv.refl m) (Equiv.refl n) E = E := by
  ext1 X; simp

/-- Functoriality of `reindexMap` under composition of index equivalences. -/
theorem reindexMap_comp {m m' m'' n n' n'' : Type*}
    (e₁ : m' ≃ m) (e₁' : m'' ≃ m') (e₂ : n' ≃ n) (e₂' : n'' ≃ n')
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    reindexMap e₁' e₂' (reindexMap e₁ e₂ E) = reindexMap (e₁'.trans e₁) (e₂'.trans e₂) E := by
  ext1 X; simp only [reindexMap_apply, Matrix.submatrix_submatrix]; rfl

private lemma submatrix_mul_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) (A B : Matrix p p ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun k ↦ A (e i) k * B k (e j)

private lemma trace_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) (A : Matrix p p ℂ) : (A.submatrix e e).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun i ↦ A i i

private lemma isDensityMatrix_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) {ρ : Matrix p p ℂ} (hρ : ρ.IsDensityMatrix) :
    (ρ.submatrix e e).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨(Matrix.posSemidef_submatrix_equiv e).mpr hρ.posSemidef,
    (trace_submatrix_equiv e ρ).trans hρ.trace⟩

private lemma submatrix_equiv_eq_unitaryChannel {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] (e : q ≃ p) :
    ∃ U : Matrix q p ℂ, Uᴴ * U = 1 ∧
      ∀ X : Matrix p p ℂ, X.submatrix e e = Matrix.unitaryChannel U X := by
  classical
  let U : Matrix q p ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  refine ⟨U, ?_, fun X ↦ ?_⟩
  · ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · simp [e.apply_symm_apply]
    · intro i _ hia; simp [show e i ≠ a from fun h ↦ hia (e.eq_symm_apply.mpr h)]
    · simp
  · ext a b; simp only [Matrix.unitaryChannel_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      U, Matrix.of_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (e b)]
    · simp only [↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro j _ hja; simp [hja.symm]
      · simp
    · intro k _ hkb; simp [hkb.symm]
    · simp

/-- Reindexing along index equivalences preserves `Matrix.IsQuantumChannel`. -/
theorem reindexMap_isQuantumChannel {m m' n n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [Fintype n'] (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    {E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hE : Matrix.IsQuantumChannel E) :
    Matrix.IsQuantumChannel (reindexMap e₁ e₂ E) := by
  classical
  obtain ⟨U₁, hU₁, hact₁⟩ := submatrix_equiv_eq_unitaryChannel e₁.symm
  obtain ⟨U₂, hU₂, hact₂⟩ := submatrix_equiv_eq_unitaryChannel e₂
  rw [show reindexMap e₁ e₂ E =
      (Matrix.unitaryChannel U₂).comp (E.comp (Matrix.unitaryChannel U₁)) from by
    ext1 X; simp only [reindexMap_apply, LinearMap.comp_apply, hact₁, hact₂]]
  exact (Matrix.isQuantumChannel_unitaryChannel hU₂).comp
    (hE.comp (Matrix.isQuantumChannel_unitaryChannel hU₁))

/-- Reindexing along an index equivalence preserves quantum-classical channels (`IsQCChannel`). -/
theorem reindexMap_isQCChannel {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β)
    {E : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ} (hE : IsQCChannel E) :
    IsQCChannel (reindexMap e e E) := by
  rw [isQCChannel_iff] at hE ⊢; obtain ⟨F, ψ, hF, rfl⟩ := hE
  let F' : α → Matrix α α ℂ := fun i ↦ (F (e i)).submatrix e e
  let U : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm
  let ψ' : OrthonormalBasis α ℂ (EuclideanSpace ℂ α) := (ψ.map U).reindex e.symm
  refine ⟨F', ψ', ⟨fun i ↦ (hF.1 (e i)).submatrix e, by
    ext a b; simp only [Matrix.sum_apply, F', Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e fun j ↦ F j (e a) (e b)]
    simpa [Matrix.sum_apply, Matrix.one_apply] using congr_fun₂ hF.2 (e a) (e b)⟩, ?_⟩
  ext1 X; ext a b
  have hψ' (i x : α) : (ψ' i).ofLp x = (ψ (e i)).ofLp (e x) := by
    change ((ψ.map U).reindex e.symm i).ofLp x = _
    rw [OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply]
    simp only [Equiv.symm_symm, U, LinearIsometryEquiv.piLpCongrLeft_apply]; rfl
  have htr (i : α) : (F' i * X).trace = (F (e i) * X.submatrix e.symm e.symm).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, F', Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e fun u ↦ ∑ v : β, F (e i) u v * X (e.symm v) (e.symm u)]
    simp_rw [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Equiv.sum_comp e fun v ↦ F (e i) (e r) v * X (e.symm v) r]; simp
  simp only [reindexMap_apply, qcChannel_apply, Matrix.submatrix_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply, hψ', htr]
  exact (Equiv.sum_comp e fun j ↦
    (F j * X.submatrix e.symm e.symm).trace * ((ψ j).ofLp (e a) * star ((ψ j).ofLp (e b)))).symm

private lemma omegaOp_submatrix_equiv_all {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (κ : ℝ → ℝ) (e : q ≃ p) (σ X : Matrix p p ℂ) :
    omegaOp κ (σ.submatrix e e) (X.submatrix e e) = (omegaOp κ σ X).submatrix e e := by
  by_cases hσ : σ.PosSemidef
  · exact omegaOp_submatrix_equiv κ e hσ X
  · have hσ' : ¬(σ.submatrix e e).PosSemidef :=
      fun h ↦ hσ ((Matrix.posSemidef_submatrix_equiv e).mp h)
    rw [omegaOp_of_not_posSemidef κ hσ', omegaOp_of_not_posSemidef κ hσ]; rfl

private lemma hsInner_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) (A B : Matrix p p ℂ) :
    hsInner (A.submatrix e e) (B.submatrix e e) = hsInner A B := by
  rw [hsInner_apply, hsInner_apply, show (A.submatrix e e)ᴴ = Aᴴ.submatrix e e from rfl,
    submatrix_mul_submatrix_equiv, trace_submatrix_equiv]

private lemma mulVec_submatrix_equiv {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) (A : Matrix p p ℂ) (x : q → ℂ) :
    A.submatrix e e *ᵥ x = (A *ᵥ (x ∘ e.symm)) ∘ e := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  simpa using Equiv.sum_comp e fun k ↦ A (e i) k * x (e.symm k)

private lemma ker_mulVecLin_le_submatrix_iff {p q : Type*} [Fintype p] [Fintype q]
    (e : q ≃ p) (A B : Matrix p p ℂ) :
    LinearMap.ker (A.submatrix e e).mulVecLin ≤ LinearMap.ker (B.submatrix e e).mulVecLin ↔
      LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
  have hker (M : Matrix p p ℂ) (x : q → ℂ) :
      x ∈ LinearMap.ker (M.submatrix e e).mulVecLin ↔ (x ∘ e.symm) ∈ LinearMap.ker M.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_submatrix_equiv]
    exact ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (e.symm k),
      fun h ↦ funext fun i ↦ by simpa using congrFun h (e i)⟩
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ (hker B x).mpr (h ((hker A x).mp hx))⟩
  have hB := h ((hker A (y ∘ e)).mpr (by simpa [Function.comp_assoc] using hy))
  rw [hker B (y ∘ e)] at hB; simpa [Function.comp_assoc] using hB

private lemma chiSquareDivReal_submatrix_equiv {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (κ : ℝ → ℝ) (e : q ≃ p) (ρ σ : Matrix p p ℂ) :
    chiSquareDivReal κ (ρ.submatrix e e) (σ.submatrix e e) = chiSquareDivReal κ ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' := (ker_mulVecLin_le_submatrix_iff e σ ρ).mpr hker
    rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_ker_le κ hker',
      chiSquareDiv_of_ker_le κ hker, show ρ.submatrix e e - σ.submatrix e e =
        (ρ - σ).submatrix e e from rfl, omegaOp_submatrix_equiv_all, hsInner_submatrix_equiv]
  · have hker' : ¬LinearMap.ker (σ.submatrix e e).mulVecLin ≤
        LinearMap.ker (ρ.submatrix e e).mulVecLin :=
      mt (ker_mulVecLin_le_submatrix_iff e σ ρ).mp hker
    rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_not_ker_le κ hker',
      chiSquareDiv_of_not_ker_le κ hker]

/-- Invariance of the SDPI constant `sdpiConst` under `reindexMap`. -/
theorem sdpiConst_reindexMap {m m' n n' : Type*} [Fintype m] [DecidableEq m]
    [Fintype m'] [DecidableEq m'] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (κ : ℝ → ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (σ : Matrix m m ℂ) :
    sdpiConst κ (reindexMap e₁ e₂ E) (σ.submatrix e₁ e₁) = sdpiConst κ E σ := by
  rw [sdpiConst_def, sdpiConst_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ρ', hρ', hne, hker1, hker2, rfl⟩
    let ρ : Matrix m m ℂ := ρ'.submatrix e₁.symm e₁.symm
    have hρ'_eq : ρ' = ρ.submatrix e₁ e₁ := by simp [ρ, Matrix.submatrix_submatrix]
    have hEρ' : reindexMap e₁ e₂ E ρ' = (E ρ).submatrix e₂ e₂ := by simp [reindexMap_apply, ρ]
    have hEσ' : reindexMap e₁ e₂ E (σ.submatrix e₁ e₁) = (E σ).submatrix e₂ e₂ := by
      simp [reindexMap_apply, Matrix.submatrix_submatrix]
    rw [hρ'_eq, ker_mulVecLin_le_submatrix_iff] at hker1
    rw [hEρ', hEσ', ker_mulVecLin_le_submatrix_iff] at hker2
    exact ⟨ρ, isDensityMatrix_submatrix_equiv e₁.symm hρ', fun heq ↦ hne (by rw [hρ'_eq, heq]),
      hker1, hker2, by
      rw [hEρ', hEσ', hρ'_eq, chiSquareDivReal_submatrix_equiv, chiSquareDivReal_submatrix_equiv]⟩
  · rintro ⟨ρ, hρ, hne, hker1, hker2, rfl⟩
    have hEρ' : reindexMap e₁ e₂ E (ρ.submatrix e₁ e₁) = (E ρ).submatrix e₂ e₂ := by
      simp [reindexMap_apply, Matrix.submatrix_submatrix]
    have hEσ' : reindexMap e₁ e₂ E (σ.submatrix e₁ e₁) = (E σ).submatrix e₂ e₂ := by
      simp [reindexMap_apply, Matrix.submatrix_submatrix]
    refine ⟨ρ.submatrix e₁ e₁, isDensityMatrix_submatrix_equiv e₁ hρ,
      fun heq ↦ hne (Matrix.submatrix_injective e₁.surjective e₁.surjective heq),
      (ker_mulVecLin_le_submatrix_iff e₁ σ ρ).mpr hker1,
      by rw [hEρ', hEσ']; exact (ker_mulVecLin_le_submatrix_iff e₂ (E σ) (E ρ)).mpr hker2,
      by rw [hEρ', hEσ', chiSquareDivReal_submatrix_equiv, chiSquareDivReal_submatrix_equiv]⟩

end ReindexInvariance

/-! ### 2. Site-Splitting Identification for `piTensorMap` and `piKronecker` -/

section MultipartiteSplitting

/-- Multi-factor Kronecker products of density matrices are density matrices. -/
theorem piKronecker_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hσ : ∀ j, (σ j).IsDensityMatrix) : (Matrix.piKronecker σ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.PosSemidef.piKronecker fun j ↦ (hσ j).posSemidef, ?_⟩
  rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun j _ ↦ (hσ j).trace

/-- Action of `piTensorMap E` on a product matrix `Matrix.piKronecker M`. -/
theorem piTensorMap_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ)
    (M : ∀ j, Matrix (α j) (α j) ℂ) :
    piTensorMap E (Matrix.piKronecker M) = Matrix.piKronecker (fun j ↦ E j (M j)) := by
  have hM (j : ι) : E j (M j) = ∑ p : α j × α j, M j p.1 p.2 • E j (Matrix.single p.1 p.2 1) := by
    conv_lhs => rw [matrix_eq_sum_single (M j)]
    simp_rw [map_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  let e : (∀ j, α j × α j) ≃ (∀ j, α j) × (∀ j, α j) :=
    ⟨fun p ↦ (fun j ↦ (p j).1, fun j ↦ (p j).2), fun q j ↦ (q.1 j, q.2 j),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext u v; simp only [piTensorMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.piKronecker_apply, hM]
  rw [Fintype.prod_sum fun j (p : α j × α j) ↦
      M j p.1 p.2 * E j (Matrix.single p.1 p.2 1) (u j) (v j),
    ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    simp only [e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]

private lemma single_eq_piKronecker {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ j, DecidableEq (α j)] (σ τ : ∀ j, α j) :
    Matrix.single σ τ (1 : ℂ) =
      Matrix.piKronecker (fun j ↦ Matrix.single (σ j) (τ j) (1 : ℂ)) := by
  ext x y; simp only [Matrix.single_apply, Matrix.piKronecker_apply]
  by_cases h : σ = x ∧ τ = y
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]; by_contra hne
    have hall : ∀ j, σ j = x j ∧ τ j = y j := by
      by_contra hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_iff.mpr fun h' ↦ False.elim (hj h'.1 h'.2))).symm
    exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩

private lemma matrix_eq_sum_single_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (X : Matrix (∀ j, α j) (∀ j, α j) ℂ) :
    X = ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
      X σ τ • Matrix.piKronecker (fun j ↦ Matrix.single (σ j) (τ j) (1 : ℂ)) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    rw [show Matrix.single σ τ (X σ τ) = X σ τ • Matrix.single σ τ (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], single_eq_piKronecker]

private lemma piTensorMap_siteSplit_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ) (i : ι)
    (M : ∀ j, Matrix (α j) (α j) ℂ) :
    reindexMap (Matrix.piSplitRight i α).symm (Matrix.piSplitRight i β).symm (piTensorMap E)
        (Matrix.sitePerm i (Matrix.piKronecker M)) =
      tensorMap (piTensorMap fun j : {j : ι // j ≠ i} ↦ E j.1) (E i)
        (Matrix.sitePerm i (Matrix.piKronecker M)) := by
  have hlhs : ((Matrix.sitePerm i (Matrix.piKronecker M)).submatrix
      (Matrix.piSplitRight i α) (Matrix.piSplitRight i α)) = Matrix.piKronecker M := by
    ext σ τ; simp [Matrix.sitePerm_apply]
  rw [reindexMap_apply, Equiv.symm_symm, hlhs, piTensorMap_piKronecker,
    ← Matrix.sitePerm_def i (Matrix.piKronecker fun j ↦ E j (M j)), Matrix.sitePerm_piKronecker,
    Matrix.sitePerm_piKronecker, tensorMap_kronecker, piTensorMap_piKronecker]

/-- Site-splitting identification: reindexing `piTensorMap E` along `Matrix.piSplitRight i`
turns it into the binary tensor product `tensorMap (piTensorMap (E|_{≠ i})) (E i)`. -/
theorem piTensorMap_siteSplit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ) (i : ι) :
    reindexMap (Matrix.piSplitRight i α).symm (Matrix.piSplitRight i β).symm (piTensorMap E) =
      tensorMap (piTensorMap fun j : {j : ι // j ≠ i} ↦ E j.1) (E i) := by
  ext1 Y
  let X : Matrix (∀ j, α j) (∀ j, α j) ℂ :=
    Y.submatrix (Matrix.piSplitRight i α) (Matrix.piSplitRight i α)
  have hsite : Y = ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
      X σ τ • Matrix.sitePerm i
        (Matrix.piKronecker (fun j ↦ Matrix.single (σ j) (τ j) (1 : ℂ))) := by
    ext p q
    have h0 := congr_fun₂ (matrix_eq_sum_single_piKronecker X)
      ((Matrix.piSplitRight i α).symm p) ((Matrix.piSplitRight i α).symm q)
    simpa [X, Matrix.sum_apply, Matrix.smul_apply, Matrix.sitePerm_apply] using h0
  rw [hsite]; simp only [map_sum, map_smul, piTensorMap_siteSplit_piKronecker]

/-- Multipartite tensor products of quantum channels are quantum channels. -/
theorem piTensorMap_isQuantumChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [∀ j, Fintype (β j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ}
    (hE : ∀ j, Matrix.IsQuantumChannel (E j)) : Matrix.IsQuantumChannel (piTensorMap E) := by
  classical
  induction hn : Fintype.card ι generalizing ι α β E with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have : Unique (∀ j, α j) := ⟨⟨isEmptyElim⟩, fun _ ↦ funext isEmptyElim⟩
    have : Unique (∀ j, β j) := ⟨⟨isEmptyElim⟩, fun _ ↦ funext isEmptyElim⟩
    let U : Matrix (∀ j, β j) (∀ j, α j) ℂ := Matrix.of fun _ _ ↦ 1
    have hU : Uᴴ * U = 1 := by
      ext a b; rw [Subsingleton.elim a b, Matrix.one_apply_eq]; simp [Matrix.mul_apply, U]
    have hEq : piTensorMap E = Matrix.unitaryChannel U := by
      ext1 X; ext u v
      simp only [piTensorMap_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul,
        Matrix.piKronecker_apply, Fintype.prod_empty, mul_one, Matrix.unitaryChannel_apply,
        Matrix.mul_apply, U, Matrix.of_apply, Matrix.conjTranspose_apply, star_one, one_mul,
        Subsingleton.elim u default, Subsingleton.elim v default]
    rw [hEq]; exact Matrix.isQuantumChannel_unitaryChannel hU
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hsplit : Matrix.IsQuantumChannel (reindexMap (Matrix.piSplitRight i₀ α).symm
        (Matrix.piSplitRight i₀ β).symm (piTensorMap E)) := by
      rw [piTensorMap_siteSplit]
      exact tensorMap_isQuantumChannel
        (ih (fun j ↦ hE j.1) (by rw [Fintype.card_subtype_compl, hn]; simp)) (hE i₀)
    simpa [reindexMap_comp] using
      reindexMap_isQuantumChannel (Matrix.piSplitRight i₀ α) (Matrix.piSplitRight i₀ β) hsplit

/-- Multipartite tensor products of quantum-classical channels are quantum-classical channels. -/
theorem piTensorMap_isQCChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) : IsQCChannel (piTensorMap E) := by
  induction hn : Fintype.card ι generalizing ι α E with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have : Unique (∀ j, α j) := ⟨⟨isEmptyElim⟩, fun _ ↦ funext isEmptyElim⟩
    rw [isQCChannel_iff]
    refine ⟨fun _ ↦ 1, EuclideanSpace.basisFun (∀ j, α j) ℂ, ⟨fun _ ↦ .one, by
      simp [Finset.univ_unique]⟩, ?_⟩
    ext1 X; ext u v
    simp only [piTensorMap_apply, qcChannel_apply, Fintype.sum_unique, Matrix.smul_apply,
      smul_eq_mul, Matrix.piKronecker_apply, Fintype.prod_empty, Matrix.one_mul, Matrix.trace,
      Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, EuclideanSpace.basisFun_apply,
      PiLp.ofLp_single, Subsingleton.elim u default, Subsingleton.elim v default,
      Pi.single_eq_same, star_one, mul_one]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hsplit : IsQCChannel (reindexMap (Matrix.piSplitRight i₀ α).symm
        (Matrix.piSplitRight i₀ α).symm (piTensorMap E)) := by
      rw [piTensorMap_siteSplit]
      exact isQCChannel_tensorMap
        (ih (fun j ↦ hE j.1) (by rw [Fintype.card_subtype_compl, hn]; simp)) (hE i₀)
    simpa [reindexMap_comp] using reindexMap_isQCChannel (Matrix.piSplitRight i₀ α) hsplit

end MultipartiteSplitting

/-! ### 3. Main Tensorization Theorem (`thm::chisq_tensorize`) and Remark `(i)` -/

section MainTensorization

private lemma reindexMap_piTensorMap_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (huniq : Unique ι) {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    (E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ) :
    reindexMap (@Equiv.piUnique ι huniq α).symm (@Equiv.piUnique ι huniq β).symm
        (piTensorMap E) = E huniq.default := by
  let : Unique ι := huniq
  ext1 X
  simp only [reindexMap_apply, Equiv.symm_symm, piTensorMap_apply, Matrix.submatrix_apply,
    Equiv.piUnique_apply]
  have hsum :
      (∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
        X (σ default) (τ default) •
          Matrix.piKronecker (fun j ↦ E j (Matrix.single (σ j) (τ j) (1 : ℂ)))).submatrix
        (Equiv.piUnique β).symm (Equiv.piUnique β).symm =
      ∑ σ : ∀ j, α j, ∑ τ : ∀ j, α j,
        X (σ default) (τ default) • E default (Matrix.single (σ default) (τ default) (1 : ℂ)) := by
    ext r s; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.piKronecker_apply, Fintype.prod_unique, Equiv.piUnique_symm_apply]; rfl
  rw [hsum, ← Equiv.sum_comp (Equiv.piUnique α).symm]
  simp only [Equiv.piUnique_symm_apply, uniqueElim_default]
  have hinner (a : α default) :
      (∑ τ : ∀ j, α j, X a (τ default) • E default (Matrix.single a (τ default) (1 : ℂ))) =
        ∑ b : α default, X a b • E default (Matrix.single a b (1 : ℂ)) := by
    rw [← Equiv.sum_comp (Equiv.piUnique α).symm]; simp
  simp_rw [hinner, ← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one,
    ← matrix_eq_sum_single X]

private lemma piKronecker_submatrix_piUnique {ι : Type*} [Fintype ι] (huniq : Unique ι)
    {α : ι → Type*} (σ : ∀ j, Matrix (α j) (α j) ℂ) :
    (Matrix.piKronecker σ).submatrix (@Equiv.piUnique ι huniq α).symm
        (@Equiv.piUnique ι huniq α).symm = σ huniq.default := by
  let : Unique ι := huniq
  ext r s; simp [Matrix.piKronecker_apply]

private lemma finset_sup'_eq_max_subtype_ne {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (i₀ : ι) [Nonempty {j : ι // j ≠ i₀}] (f : ι → ℝ) :
    max (Finset.sup' Finset.univ Finset.univ_nonempty (fun j : {j : ι // j ≠ i₀} ↦ f j.1))
        (f i₀) =
      Finset.sup' Finset.univ Finset.univ_nonempty f := by
  refine le_antisymm
    (max_le (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' f (Finset.mem_univ j.1))
      (Finset.le_sup' f (Finset.mem_univ i₀)))
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  by_cases h : j = i₀
  · subst h; exact le_max_right _ _
  · exact (Finset.le_sup' (fun k : {k : ι // k ≠ i₀} ↦ f k.1)
      (Finset.mem_univ ⟨j, h⟩)).trans (le_max_left _ _)

private lemma omegaOp_eq_of_eqOn {p : Type*} [Fintype p] [DecidableEq p] {κ₁ κ₂ : ℝ → ℝ}
    (hκ : ∀ x ∈ Set.Ioi (0 : ℝ), κ₁ x = κ₂ x) (τ X : Matrix p p ℂ) :
    omegaOp κ₁ τ X = omegaOp κ₂ τ X := by
  by_cases hτ : τ.PosSemidef
  · rw [omegaOp_apply κ₁ hτ, omegaOp_apply κ₂ hτ]
    refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hκ (r / s) (div_pos (mem_posSpectrumFinset.mp hr).1 (mem_posSpectrumFinset.mp hs).1)]
  · rw [omegaOp_of_not_posSemidef κ₁ hτ, omegaOp_of_not_posSemidef κ₂ hτ]

private lemma chiSquareDivReal_eq_of_eqOn {p : Type*} [Fintype p] [DecidableEq p]
    {κ₁ κ₂ : ℝ → ℝ} (hκ : ∀ x ∈ Set.Ioi (0 : ℝ), κ₁ x = κ₂ x) (ρ τ : Matrix p p ℂ) :
    chiSquareDivReal κ₁ ρ τ = chiSquareDivReal κ₂ ρ τ := by
  by_cases hker : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_ker_le κ₁ hker,
      chiSquareDiv_of_ker_le κ₂ hker, omegaOp_eq_of_eqOn hκ]
  · rw [chiSquareDivReal_def, chiSquareDivReal_def, chiSquareDiv_of_not_ker_le κ₁ hker,
      chiSquareDiv_of_not_ker_le κ₂ hker]

private lemma sdpiConst_eq_of_eqOn {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {κ₁ κ₂ : ℝ → ℝ}
    (hκ : ∀ x ∈ Set.Ioi (0 : ℝ), κ₁ x = κ₂ x)
    (E : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (σ : Matrix m m ℂ) :
    sdpiConst κ₁ E σ = sdpiConst κ₂ E σ := by
  simp only [sdpiConst_def]; simp_rw [chiSquareDivReal_eq_of_eqOn hκ]

/-- **Theorem `thm::chisq_tensorize` Case (i)** (`eq:mainthm`, arbitrary finite products): for
$\kappa = \kappa_{1/2}$ and any quantum channels $\mathcal{E}_j$ with $\sigma_j,
\mathcal{E}_j(\sigma_j) > 0$,
`sdpiConst kappaHalf (piTensorMap E) (Matrix.piKronecker σ)` equals
`Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst kappaHalf (E j) (σ j))`. -/
theorem chisq_tensorize_half {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, Matrix.IsQuantumChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst kappaHalf (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst kappaHalf (E j) (σ j)) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  induction N generalizing ι α β E σ with
  | zero =>
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hN
    let huniq : Unique ι := ⟨⟨i₀⟩, hi₀⟩
    have hre := sdpiConst_reindexMap kappaHalf (@Equiv.piUnique ι huniq α).symm
      (@Equiv.piUnique ι huniq β).symm (piTensorMap E) (Matrix.piKronecker σ)
    rw [reindexMap_piTensorMap_unique huniq E, piKronecker_submatrix_piUnique huniq σ] at hre
    rw [← hre]
    exact le_antisymm
      (Finset.le_sup' (fun j ↦ sdpiConst kappaHalf (E j) (σ j)) (Finset.mem_univ huniq.default))
      (Finset.sup'_le _ _ fun j _ ↦ by rw [hi₀ j]; exact le_rfl)
  | succ n ih =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hcard' : Fintype.card {j : ι // j ≠ i₀} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hN]; simp
    have : Nonempty {j : ι // j ≠ i₀} := Fintype.card_pos_iff.mp (by omega)
    have hre := sdpiConst_reindexMap kappaHalf (Matrix.piSplitRight i₀ α).symm
      (Matrix.piSplitRight i₀ β).symm (piTensorMap E) (Matrix.piKronecker σ)
    rw [piTensorMap_siteSplit, ← Matrix.sitePerm_def, Matrix.sitePerm_piKronecker i₀ σ] at hre
    rw [← hre, sdpiConst_tensorMap_half
      (piTensorMap_isQuantumChannel fun j : {j : ι // j ≠ i₀} ↦ hE j.1) (hE i₀)
      (piKronecker_isDensityMatrix fun j : {j : ι // j ≠ i₀} ↦ hσ_dm j.1)
      (Matrix.PosDef.piKronecker fun j : {j : ι // j ≠ i₀} ↦ hσ j.1)
      (by rw [piTensorMap_piKronecker]; exact Matrix.PosDef.piKronecker fun j ↦ hEσ j.1)
      (hσ_dm i₀) (hσ i₀) (hEσ i₀),
      ih (fun j ↦ hE j.1) (fun j ↦ hσ_dm j.1) (fun j ↦ hσ j.1) (fun j ↦ hEσ j.1) hcard']
    exact finset_sup'_eq_max_subtype_ne i₀ (fun j ↦ sdpiConst kappaHalf (E j) (σ j))

/-- **Theorem `thm::chisq_tensorize` Case (ii)** (`eq:mainthm`, arbitrary finite products): for
$\kappa \in \mathcal{K}$ with $\kappa \ge \kappa_{1/2}$ on $(0, \infty)$ and any quantum-classical
(QC) channels $\mathcal{E}_j$ with $\sigma_j, \mathcal{E}_j(\sigma_j) > 0$,
`sdpiConst κ (piTensorMap E) (Matrix.piKronecker σ) = sup_j sdpiConst κ (E j) (σ j)`. -/
theorem chisq_tensorize_qc {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst κ (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst κ (E j) (σ j)) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  induction N generalizing ι α E σ with
  | zero =>
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hN
    let huniq : Unique ι := ⟨⟨i₀⟩, hi₀⟩
    have hre := sdpiConst_reindexMap κ (@Equiv.piUnique ι huniq α).symm
      (@Equiv.piUnique ι huniq α).symm (piTensorMap E) (Matrix.piKronecker σ)
    rw [reindexMap_piTensorMap_unique huniq E, piKronecker_submatrix_piUnique huniq σ] at hre
    rw [← hre]
    exact le_antisymm
      (Finset.le_sup' (fun j ↦ sdpiConst κ (E j) (σ j)) (Finset.mem_univ huniq.default))
      (Finset.sup'_le _ _ fun j _ ↦ by rw [hi₀ j]; exact le_rfl)
  | succ n ih =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hcard' : Fintype.card {j : ι // j ≠ i₀} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hN]; simp
    have : Nonempty {j : ι // j ≠ i₀} := Fintype.card_pos_iff.mp (by omega)
    have hre := sdpiConst_reindexMap κ (Matrix.piSplitRight i₀ α).symm
      (Matrix.piSplitRight i₀ α).symm (piTensorMap E) (Matrix.piKronecker σ)
    rw [piTensorMap_siteSplit, ← Matrix.sitePerm_def, Matrix.sitePerm_piKronecker i₀ σ] at hre
    rw [← hre, sdpiConst_tensorMap_qc hκ hge
      (piTensorMap_isQCChannel fun j : {j : ι // j ≠ i₀} ↦ hE j.1) (hE i₀)
      (piKronecker_isDensityMatrix fun j : {j : ι // j ≠ i₀} ↦ hσ_dm j.1)
      (Matrix.PosDef.piKronecker fun j : {j : ι // j ≠ i₀} ↦ hσ j.1)
      (by rw [piTensorMap_piKronecker]; exact Matrix.PosDef.piKronecker fun j ↦ hEσ j.1)
      (hσ_dm i₀) (hσ i₀) (hEσ i₀),
      ih (fun j ↦ hE j.1) (fun j ↦ hσ_dm j.1) (fun j ↦ hσ j.1) (fun j ↦ hEσ j.1) hcard']
    exact finset_sup'_eq_max_subtype_ne i₀ (fun j ↦ sdpiConst κ (E j) (σ j))

/-- **Theorem `thm::chisq_tensorize`** (`eq:mainthm`): multipartite tensorization of the quantum
$\chi^2_{\kappa}$ SDPI constant under either Case (i) ($\kappa = \kappa_{1/2}$ on $(0, \infty)$)
or Case (ii) ($\kappa \ge \kappa_{1/2}$ on $(0, \infty)$ and all $\mathcal{E}_j$ QC channels). -/
theorem chisq_tensorize {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, Matrix.IsQuantumChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef)
    (hcase : (∀ x ∈ Set.Ioi (0 : ℝ), κ x = kappaHalf x) ∨
      ((∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x) ∧ ∀ j, IsQCChannel (E j))) :
    sdpiConst κ (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst κ (E j) (σ j)) := by
  rcases hcase with hhalf | ⟨hge, hE_qc⟩
  · rw [sdpiConst_eq_of_eqOn hhalf]; simp_rw [sdpiConst_eq_of_eqOn hhalf]
    exact chisq_tensorize_half hE hσ_dm hσ hEσ
  · exact chisq_tensorize_qc hκ hge hE_qc hσ_dm hσ hEσ

/-- `Fin (N + 1)` specialization of `chisq_tensorize_half` matching $1 \le j \le N$. -/
theorem chisq_tensorize_fin_half {N : ℕ} {α β : Fin (N + 1) → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]
    {E : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (β j) (β j) ℂ}
    {σ : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ} (hE : ∀ j, Matrix.IsQuantumChannel (E j))
    (hσ_dm : ∀ j, (σ j).IsDensityMatrix) (hσ : ∀ j, (σ j).PosDef)
    (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst kappaHalf (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst kappaHalf (E j) (σ j)) :=
  chisq_tensorize_half hE hσ_dm hσ hEσ

/-- `Fin (N + 1)` specialization of `chisq_tensorize_qc` matching $1 \le j \le N$. -/
theorem chisq_tensorize_fin_qc {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ) (hge : ∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x)
    {E : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ}
    {σ : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ} (hE : ∀ j, IsQCChannel (E j))
    (hσ_dm : ∀ j, (σ j).IsDensityMatrix) (hσ : ∀ j, (σ j).PosDef)
    (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst κ (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst κ (E j) (σ j)) :=
  chisq_tensorize_qc hκ hge hE hσ_dm hσ hEσ

/-- `Fin (N + 1)` specialization of `chisq_tensorize` matching $1 \le j \le N$. -/
theorem chisq_tensorize_fin {N : ℕ} {α : Fin (N + 1) → Type*}
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] {κ : ℝ → ℝ} (hκ : IsOperatorKappa κ)
    {E : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ}
    {σ : ∀ j : Fin (N + 1), Matrix (α j) (α j) ℂ} (hE : ∀ j, Matrix.IsQuantumChannel (E j))
    (hσ_dm : ∀ j, (σ j).IsDensityMatrix) (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef)
    (hcase : (∀ x ∈ Set.Ioi (0 : ℝ), κ x = kappaHalf x) ∨
      ((∀ x ∈ Set.Ioi (0 : ℝ), kappaHalf x ≤ κ x) ∧ ∀ j, IsQCChannel (E j))) :
    sdpiConst κ (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst κ (E j) (σ j)) :=
  chisq_tensorize hκ hE hσ_dm hσ hEσ hcase

/-- Remark `(i)` corollary for $\kappa_{\alpha}$ ($\alpha \in [0, 1]$) on QC channels. -/
theorem chisq_tensorize_kappaAlpha {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {γ : ι → Type*} [∀ j, Fintype (γ j)] [∀ j, DecidableEq (γ j)]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {E : ∀ j, Matrix (γ j) (γ j) ℂ →ₗ[ℂ] Matrix (γ j) (γ j) ℂ} {σ : ∀ j, Matrix (γ j) (γ j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst (kappaAlpha α) (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst (kappaAlpha α) (E j) (σ j)) :=
  chisq_tensorize_qc (isOperatorKappa_kappaAlpha hα) (fun _ hx ↦ kappaHalf_le_kappaAlpha α hx)
    hE hσ_dm hσ hEσ

/-- Remark `(i)` corollary for $\kappa_{3/2}^{\mathrm{WYD}}$ on QC channels. -/
theorem chisq_tensorize_kappaWYD_three_halves {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst (kappaWYD (3 / 2)) (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j ↦ sdpiConst (kappaWYD (3 / 2)) (E j) (σ j)) :=
  chisq_tensorize_qc isOperatorKappa_kappaWYD_three_halves
    (fun _ hx ↦ kappaHalf_le_kappaWYD_three_halves hx) hE hσ_dm hσ hEσ

/-- Remark `(i)` corollary for $\kappa_{2}^{\mathrm{WYD}}$ on QC channels. -/
theorem chisq_tensorize_kappaWYD_two {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst (kappaWYD 2) (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun j ↦ sdpiConst (kappaWYD 2) (E j) (σ j)) :=
  chisq_tensorize_qc isOperatorKappa_kappaWYD_two (fun _ hx ↦ kappaHalf_le_kappaWYD_two hx)
    hE hσ_dm hσ hEσ

/-- Remark `(i)` corollary for $\kappa_{\max}$ on QC channels. -/
theorem chisq_tensorize_kappaMax {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)]
    {E : ∀ j, Matrix (α j) (α j) ℂ →ₗ[ℂ] Matrix (α j) (α j) ℂ} {σ : ∀ j, Matrix (α j) (α j) ℂ}
    (hE : ∀ j, IsQCChannel (E j)) (hσ_dm : ∀ j, (σ j).IsDensityMatrix)
    (hσ : ∀ j, (σ j).PosDef) (hEσ : ∀ j, (E j (σ j)).PosDef) :
    sdpiConst kappaMax (piTensorMap E) (Matrix.piKronecker σ) =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun j ↦ sdpiConst kappaMax (E j) (σ j)) :=
  chisq_tensorize_qc isOperatorKappa_kappaMax (fun _ hx ↦ kappaHalf_le_kappaMax hx)
    hE hσ_dm hσ hEσ

end MainTensorization

end Papers.arxiv_1904_06562
