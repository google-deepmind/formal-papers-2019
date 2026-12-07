module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Zander, Jürgen Beyerer, "The Mueller
   matrix cone and its application to filtering", arXiv:1910.12653 (v2),
   https://arxiv.org/abs/1910.12653v2. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WielandtMirsky
public import Papers.arxiv_1910_12653.AmbientIsometry
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Optimal Filtering of Mueller Matrices (Zander–Beyerer, Section 3)

Formalizes Section 3 (*Optimal filtering revisited*) of *The Mueller matrix cone and its
application to filtering* (`arXiv:1910.12653v2`):

- **Theorem **: Hermitian Li–Tsing best-approximation theorem for
  unitarily invariant norms and specifically the Frobenius norm on `Mₙ(ℂ)`.
- **Corollary **: Nearness minimization in `ℳ_Y ⊆ M₄(ℝ)` reduces
  to finding `d ∈ Y` minimizing Euclidean distance `√(∑ i, (d i - a i)^2)` to the eigenvalues
  `a` of `cloudeTransform M`.
- **Cloude and rank-1 non-depolarising optimal filters**: Exact optimality of
  `fun i ↦ max (a i) 0` over `muellerCone` and `![max (a 0) 0, 0, 0, 0]` over
  `{N | IsNonDepolarising N}`.
- **Unlabeled Weyl's Theorem**: `a_i + b_{n-1} ≤ c_i ≤ a_i + b_0` for `C = A + B`.
- **Ideal depolariser + non-depolarising decomposition `P + D`**: Exact equivalence with
  `T(M) ∈ S_E` (`E = {x | x₀ ≥ x₁ = x₂ = x₃ ≥ 0}`) and exact optimal filter
  `![max (a 0) 0, max c 0, max c 0, max c 0]` (agreeing with `![a 0, c, c, c]` when `0 ≤ c`).
-/

noncomputable section

namespace Papers.arxiv_1910_12653

public section

open Matrix Complex Module
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius

/-! ### 1. Spectrum Constraint Sets and Theorem  -/

/-- Closed cone-slice `{(x₁, …, xₙ) ∈ ℝⁿ : x₁ ≥ … ≥ xₙ ≥ c}`. -/
def antitoneGe (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | Antitone x ∧ ∀ i : Fin n, c ≤ x i}

theorem mem_antitoneGe_iff {n : ℕ} {c : ℝ} {x : Fin n → ℝ} :
    x ∈ antitoneGe n c ↔ Antitone x ∧ ∀ i : Fin n, c ≤ x i := by
  rfl

theorem isClosed_antitoneGe (n : ℕ) (c : ℝ) : IsClosed (antitoneGe n c) := by
  have heq : antitoneGe n c =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x j ≤ x i}) ∩
        (⋂ i : Fin n, {x : Fin n → ℝ | c ≤ x i}) := by
    ext x
    simp only [mem_antitoneGe_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_le (continuous_apply j) (continuous_apply i)
  · refine isClosed_iInter fun i ↦ ?_
    exact isClosed_le continuous_const (continuous_apply i)

/-- Unitary spectrum orbit `S_Y = {Vᴴ [d] V : V ∈ U(n), d ∈ Y}` in `Mₙ(ℂ)`. -/
def unitarySpectrumSet {n : ℕ} (Y : Set (Fin n → ℝ)) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {X | ∃ (V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ), d ∈ Y ∧
    X = star (V : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)}

theorem mem_unitarySpectrumSet_iff {n : ℕ} {Y : Set (Fin n → ℝ)}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ unitarySpectrumSet Y ↔
      ∃ (V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ), d ∈ Y ∧
        X = star (V : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (V : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Mueller-side spectrum orbit `ℳ_Y = {T⁻¹(Vᴴ [d] V) : V ∈ U(4), d ∈ Y}` in `M₄(ℝ)`. -/
def muellerSpectrumSet (Y : Set (Fin 4 → ℝ)) : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {M | cloudeTransform M ∈ unitarySpectrumSet Y}

theorem mem_muellerSpectrumSet_iff {Y : Set (Fin 4 → ℝ)} {M : Matrix (Fin 4) (Fin 4) ℝ} :
    M ∈ muellerSpectrumSet Y ↔ cloudeTransform M ∈ unitarySpectrumSet Y := by
  rfl

private lemma isHermitian_unitaryDiag {n : ℕ} (V : unitaryGroup (Fin n) ℂ) (d : Fin n → ℝ) :
    (star (V : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_assoc]
  congr 2
  exact Matrix.isHermitian_diagonal_iff.mpr fun i ↦ conj_ofReal _

private lemma frobenius_norm_eq_seminorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n)) (Matrix.toEuclideanLin M) := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have htoLin : Matrix.toEuclideanLin M = Matrix.toLin b.toBasis b.toBasis M :=
    congrArg (· M) Matrix.toEuclideanLin_eq_toLin_orthonormal
  have hmat : (Matrix.toEuclideanLin M).toMatrix b.toBasis b.toBasis = M := by
    rw [htoLin, LinearMap.toMatrix_toLin]
  calc ‖M‖ = ‖(Matrix.toEuclideanLin M).toMatrix b.toBasis b.toBasis‖ := by rw [hmat]
    _ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
          (EuclideanSpace ℂ (Fin n)) (Matrix.toEuclideanLin M) :=
        LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin M) b b

private lemma frobenius_norm_diagonal_real {n : ℕ} (v : Fin n → ℝ) :
    ‖(diagonal fun i ↦ (v i : ℂ))‖ = Real.sqrt (∑ i : Fin n, v i ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [diagonal_apply, Real.rpow_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)‖ = ‖X‖ := by
  rw [frobenius_norm_eq_seminorm, frobenius_norm_eq_seminorm]
  let U' : unitaryGroup (Fin n) ℂ := U⁻¹
  have hcoe_inv : ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      star (U : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 : (U : Matrix (Fin n) (Fin n) ℂ) *
        ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      change ((U * U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [mul_inv_cancel, OneMemClass.coe_one]
    calc ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = 1 * ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := (one_mul _).symm
      _ = (star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
            ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [Unitary.coe_star_mul_self U]
      _ = star (U : Matrix (Fin n) (Fin n) ℂ) := by rw [mul_assoc, h1, mul_one]
  rw [← hcoe_inv]
  refine (TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
    (EuclideanSpace ℂ (Fin n))).map_eq_of_singularValues_eq ?_
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary,
    Matrix.singularValues_toEuclideanLin_unitary_mul]

/-- **Theorem  (general unitarily invariant norm form)**:
for a nonempty closed subset `Y ⊆ antitoneGe n c`, a Hermitian matrix `A = Uᴴ [a] U` with
`a ∈ antitoneGe n c`, and any unitarily invariant seminorm `N`, there exists `b ∈ Y` achieving the
minimum `N (A - Uᴴ [b] U) ≤ N (A - X)` over all `X ∈ unitarySpectrumSet Y`. -/
theorem exists_nearest_diagonal_spectrum_of_unitarilyInvariantSeminorm
    {n : ℕ} {c : ℝ} {Y : Set (Fin n → ℝ)} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_sub : Y ⊆ antitoneGe n c) (U : unitaryGroup (Fin n) ℂ) {a : Fin n → ℝ}
    (ha : a ∈ antitoneGe n c)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ (Fin n))
      (EuclideanSpace ℂ (Fin n))) :
    ∃ b ∈ Y, ∀ X ∈ unitarySpectrumSet Y,
      N (Matrix.toEuclideanLin ((star (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)) -
          (star (U : Matrix (Fin n) (Fin n) ℂ) *
            diagonal (fun i ↦ (b i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)))) ≤
        N (Matrix.toEuclideanLin ((star (U : Matrix (Fin n) (Fin n) ℂ) *
          diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)) - X)) := by
  obtain ⟨b, hbY, hb_min⟩ :=
    Matrix.IsHermitian.exists_unitarilyInvariantSeminorm_nearest_diagonal_spectrum
      hY_ne hY_closed (fun x hx ↦ (hY_sub hx).1) U ha.1 N
  refine ⟨b, hbY, fun X hX ↦ ?_⟩
  rcases hX with ⟨V, x, hx, rfl⟩
  exact hb_min V x hx

/-- **Theorem  (Frobenius norm specialization)**. -/
theorem exists_nearest_diagonal_spectrum_frobenius
    {n : ℕ} {c : ℝ} {Y : Set (Fin n → ℝ)} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_sub : Y ⊆ antitoneGe n c) (U : unitaryGroup (Fin n) ℂ) {a : Fin n → ℝ}
    (ha : a ∈ antitoneGe n c) :
    ∃ b ∈ Y, ∀ X ∈ unitarySpectrumSet Y,
      ‖(star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)) -
        (star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (b i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ))‖ ≤
        ‖(star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)) - X‖ := by
  let Nfrob := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
    (EuclideanSpace ℂ (Fin n))
  obtain ⟨b, hbY, hb_min⟩ := exists_nearest_diagonal_spectrum_of_unitarilyInvariantSeminorm
    hY_ne hY_closed hY_sub U ha Nfrob
  refine ⟨b, hbY, fun X hX ↦ ?_⟩
  rw [frobenius_norm_eq_seminorm, frobenius_norm_eq_seminorm]
  exact hb_min X hX

/-! ### 2. Corollary  and Mueller Filtering -/

/-- Inverse Cloude image of a Hermitian matrix `Uᴴ [d] U` as a real `4 × 4` matrix. -/
def invUnitaryDiag (U : unitaryGroup (Fin 4) ℂ) (d : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  invCloudeTransformHerm
    (Matrix.HermFrobenius.ofIsHermitian
      (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        (U : Matrix (Fin 4) (Fin 4) ℂ))
      (isHermitian_unitaryDiag U d))

theorem cloudeTransform_invUnitaryDiag (U : unitaryGroup (Fin 4) ℂ) (d : Fin 4 → ℝ) :
    cloudeTransform (invUnitaryDiag U d) =
      star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        (U : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [invUnitaryDiag, ← toMatrix_cloudeTransformHerm,
    cloudeTransformHerm_invCloudeTransformHerm, Matrix.HermFrobenius.toMatrix_ofIsHermitian]

theorem invUnitaryDiag_mem_muellerSpectrumSet {Y : Set (Fin 4 → ℝ)}
    (U : unitaryGroup (Fin 4) ℂ) {d : Fin 4 → ℝ} (hd : d ∈ Y) :
    invUnitaryDiag U d ∈ muellerSpectrumSet Y := by
  rw [mem_muellerSpectrumSet_iff, cloudeTransform_invUnitaryDiag]
  exact ⟨U, d, hd, rfl⟩

/-- Exact Frobenius distance from `M` (with `T(M) = Uᴴ [a] U`) to `invUnitaryDiag U d` equals
the Euclidean distance `√(∑ i, (a i - d i)^2)`. -/
theorem dist_invUnitaryDiag_eq_sqrt_sum_sq {M : Matrix (Fin 4) (Fin 4) ℝ}
    (U : unitaryGroup (Fin 4) ℂ) (a d : Fin 4 → ℝ)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ)) :
    ‖M - invUnitaryDiag U d‖ = Real.sqrt (∑ i : Fin 4, (a i - d i) ^ 2) := by
  have hiso : ‖M - invUnitaryDiag U d‖ =
      ‖cloudeTransformHerm (M - invUnitaryDiag U d)‖ :=
    (norm_cloudeTransformHerm _).symm
  have hnorm : ‖cloudeTransformHerm (M - invUnitaryDiag U d)‖ =
      ‖cloudeTransform M - cloudeTransform (invUnitaryDiag U d)‖ := by
    change ‖(cloudeTransformHerm (M - invUnitaryDiag U d)).toMatrix‖ = _
    rw [toMatrix_cloudeTransformHerm, map_sub]
  rw [hiso, hnorm, hTM, cloudeTransform_invUnitaryDiag]
  have hsub :
      (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) -
        (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) =
        star (U : Matrix (Fin 4) (Fin 4) ℂ) *
          (diagonal fun i ↦ ((a i - d i : ℝ) : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [← sub_mul, ← mul_sub, diagonal_sub]
    congr 2; ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub, frobenius_norm_unitary_conj, frobenius_norm_diagonal_real]

private lemma eigenvalues₀_unitaryDiag {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    {d : Fin n → ℝ} (hd : Antitone d) (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_unitaryDiag U d).eigenvalues₀ i =
      d (finCongr (Fintype.card_fin n) i) := by
  let B := star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun j ↦ (d j : ℂ)) *
    (U : Matrix (Fin n) (Fin n) ℂ)
  have hB : B.IsHermitian := isHermitian_unitaryDiag U d
  let TB := Matrix.toEuclideanLin B
  have hTB : TB.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB
  let hm : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := finrank_euclideanSpace
  let eU : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv U⁻¹
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℂ (EuclideanSpace ℂ (Fin n)) :=
    ((EuclideanSpace.basisFun (Fin n) ℂ).map eU).reindex (finCongr (Fintype.card_fin n)).symm
  have hcoe_inv : ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      star (U : Matrix (Fin n) (Fin n) ℂ) := by
    have h1 : (U : Matrix (Fin n) (Fin n) ℂ) *
        ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      change ((U * U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [mul_inv_cancel, OneMemClass.coe_one]
    calc ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        = 1 * ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := (one_mul _).symm
      _ = (star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)) *
            ((U⁻¹ : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [Unitary.coe_star_mul_self U]
      _ = star (U : Matrix (Fin n) (Fin n) ℂ) := by rw [mul_assoc, h1, mul_one]
  have hb_eig : ∀ k : Fin (Fintype.card (Fin n)),
      TB (b k) = (d (finCongr (Fintype.card_fin n) k) : ℂ) • b k := fun k ↦ by
    let j := finCongr (Fintype.card_fin n) k
    have hbk : b k = eU (EuclideanSpace.basisFun (Fin n) ℂ j) := by
      simp [b, j]
    rw [hbk]
    apply PiLp.ext
    intro r
    have hUe : (eU (EuclideanSpace.basisFun (Fin n) ℂ j)).ofLp =
        (star (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
          (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp := by
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, hcoe_inv]
    have hUmul : (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.coe_mul_star_self U
    have hB_mul : B * star (U : Matrix (Fin n) (Fin n) ℂ) =
        star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun x ↦ (d x : ℂ)) := by
      simp only [B, mul_assoc, hUmul, mul_one]
    have hdiag_mv : diagonal (fun x ↦ (d x : ℂ)) *ᵥ
          (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp =
        (d j : ℂ) • (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp := by
      ext i
      simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
      by_cases hij : i = j <;> simp [hij]
    have hmulVec : B *ᵥ (eU (EuclideanSpace.basisFun (Fin n) ℂ j)).ofLp =
        (d j : ℂ) • (eU (EuclideanSpace.basisFun (Fin n) ℂ j)).ofLp := by
      rw [hUe, mulVec_mulVec, hB_mul, ← mulVec_mulVec, hdiag_mv, mulVec_smul]
    change (B *ᵥ (eU (EuclideanSpace.basisFun (Fin n) ℂ j)).ofLp) r =
      ((d j : ℂ) • eU (EuclideanSpace.basisFun (Fin n) ℂ j)).ofLp r
    rw [hmulVec]
    rfl
  exact congrFun (hTB.eigenvalues_eq_of_eigenbasis hm b
    (fun a b hab ↦ hd (Fin.le_def.mp hab)) hb_eig) i

/-- Lower bound underlying Corollary : for any
`N ∈ muellerSpectrumSet Y` with spectrum `x ∈ Y`, `√(∑ i, (a i - x i)^2) ≤ ‖M - N‖`. -/
theorem sqrt_sum_sq_eigenvalues_sub_le_norm_sub
    {M N : Matrix (Fin 4) (Fin 4) ℝ} (U V : unitaryGroup (Fin 4) ℂ) {a x : Fin 4 → ℝ}
    (ha : Antitone a) (hx : Antitone x)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ))
    (hTN : cloudeTransform N = star (V : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (x i : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ)) :
    Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2) ≤ ‖M - N‖ := by
  have hnorm_eq : ‖M - N‖ = ‖cloudeTransform M - cloudeTransform N‖ := by
    have hiso := (norm_cloudeTransformHerm (M - N)).symm
    change ‖M - N‖ = ‖(cloudeTransformHerm (M - N)).toMatrix‖ at hiso
    rwa [toMatrix_cloudeTransformHerm, map_sub] at hiso
  rw [hnorm_eq, hTM, hTN]
  let A := star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
    (U : Matrix (Fin 4) (Fin 4) ℂ)
  let B := star (V : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (x i : ℂ)) *
    (V : Matrix (Fin 4) (Fin 4) ℂ)
  have hA : A.IsHermitian := isHermitian_unitaryDiag U a
  have hB : B.IsHermitian := isHermitian_unitaryDiag V x
  let e0 : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  let Nfrob := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin 4))
    (EuclideanSpace ℂ (Fin 4))
  have hmir := hA.unitarilyInvariantSeminorm_diagonal_eigenvalues₀_sub_le hB e0 Nfrob
  have hmir_diag :
      ‖diagonal fun i : Fin 4 ↦
          ((hA.eigenvalues₀ (e0.symm i) - hB.eigenvalues₀ (e0.symm i) : ℝ) : ℂ)‖ ≤
        ‖A - B‖ := by
    rwa [← frobenius_norm_eq_seminorm, ← frobenius_norm_eq_seminorm] at hmir
  have hdiag : (diagonal fun i : Fin 4 ↦
        ((hA.eigenvalues₀ (e0.symm i) - hB.eigenvalues₀ (e0.symm i) : ℝ) : ℂ)) =
      diagonal fun i ↦ ((a i - x i : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [eigenvalues₀_unitaryDiag U ha, eigenvalues₀_unitaryDiag V hx, e0]
    · simp [hij]
  rw [hdiag, frobenius_norm_diagonal_real] at hmir_diag
  exact hmir_diag

/-- **Corollary  (existence and eigenvalue-nearness)**:
given nonempty closed `Y ⊆ antitoneGe 4 c` and `M : M₄(ℝ)` with `T(M) = Uᴴ [a] U` (`Antitone a`):
1. Any `d ∈ Y` minimizing `√(∑ i, (a i - d i)^2)` over `Y` gives a nearest matrix
   `invUnitaryDiag U d ∈ muellerSpectrumSet Y` to `M` in the Frobenius norm.
2. Such a minimizer `d ∈ Y` always exists. -/
theorem nearest_muellerSpectrumSet_of_isMinOn
    {c : ℝ} {Y : Set (Fin 4 → ℝ)} (hY_sub : Y ⊆ antitoneGe 4 c)
    (U : unitaryGroup (Fin 4) ℂ) {M : Matrix (Fin 4) (Fin 4) ℝ} {a : Fin 4 → ℝ}
    (ha : Antitone a)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ))
    {d : Fin 4 → ℝ} (hdY : d ∈ Y)
    (hd_min : ∀ x ∈ Y, Real.sqrt (∑ i : Fin 4, (a i - d i) ^ 2) ≤
      Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2)) :
    invUnitaryDiag U d ∈ muellerSpectrumSet Y ∧
      ∀ N ∈ muellerSpectrumSet Y, ‖M - invUnitaryDiag U d‖ ≤ ‖M - N‖ := by
  refine ⟨invUnitaryDiag_mem_muellerSpectrumSet U hdY, fun N hN ↦ ?_⟩
  rcases hN with ⟨V, x, hxY, hTN⟩
  rw [dist_invUnitaryDiag_eq_sqrt_sum_sq U a d hTM]
  exact (hd_min x hxY).trans
    (sqrt_sum_sq_eigenvalues_sub_le_norm_sub U V ha (hY_sub hxY).1 hTM hTN)

theorem exists_nearest_muellerSpectrumSet
    {c : ℝ} {Y : Set (Fin 4 → ℝ)} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hY_sub : Y ⊆ antitoneGe 4 c) (U : unitaryGroup (Fin 4) ℂ)
    {M : Matrix (Fin 4) (Fin 4) ℝ} {a : Fin 4 → ℝ} (ha : Antitone a)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ)) :
    ∃ d ∈ Y,
      (∀ x ∈ Y, Real.sqrt (∑ i : Fin 4, (a i - d i) ^ 2) ≤
        Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2)) ∧
      invUnitaryDiag U d ∈ muellerSpectrumSet Y ∧
      ∀ N ∈ muellerSpectrumSet Y, ‖M - invUnitaryDiag U d‖ ≤ ‖M - N‖ := by
  let Nfrob := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin 4))
    (EuclideanSpace ℂ (Fin 4))
  obtain ⟨d, hdY, hd_min⟩ :=
    Matrix.IsHermitian.exists_unitarilyInvariantSeminorm_nearest_diagonal_spectrum
      hY_ne hY_closed (fun x hx ↦ (hY_sub hx).1) U ha Nfrob
  have hd_norm : ∀ x ∈ Y, Real.sqrt (∑ i : Fin 4, (a i - d i) ^ 2) ≤
      Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2) := fun x hx ↦ by
    have hle := hd_min U x hx
    rw [← frobenius_norm_eq_seminorm, ← frobenius_norm_eq_seminorm] at hle
    have hle' :
        ‖(star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
              (U : Matrix (Fin 4) (Fin 4) ℂ)) -
            (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
              (U : Matrix (Fin 4) (Fin 4) ℂ))‖ ≤
          ‖(star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
              (U : Matrix (Fin 4) (Fin 4) ℂ)) -
            (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (x i : ℂ)) *
              (U : Matrix (Fin 4) (Fin 4) ℂ))‖ := hle
    have hsub1 : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) -
        (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) =
        star (U : Matrix (Fin 4) (Fin 4) ℂ) *
          (diagonal fun i ↦ ((a i - d i : ℝ) : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hsub2 : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) -
        (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (x i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)) =
        star (U : Matrix (Fin 4) (Fin 4) ℂ) *
          (diagonal fun i ↦ ((a i - x i : ℝ) : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub1, hsub2, frobenius_norm_unitary_conj, frobenius_norm_unitary_conj,
      frobenius_norm_diagonal_real, frobenius_norm_diagonal_real] at hle'
    exact hle'
  obtain ⟨hmem, hopt⟩ := nearest_muellerSpectrumSet_of_isMinOn hY_sub U ha hTM hdY hd_norm
  exact ⟨d, hdY, hd_norm, hmem, hopt⟩

/-! ### 3. Cloude Filter, Rank-1 Non-Depolarising Filter, Weyl, and `P + D` Filter -/

/-- Every Hermitian matrix `H : Mₙ(ℂ)` admits a unitary diagonalization with antitone
eigenvalues `a : Fin n → ℝ` (namely its descending eigenvalues `hH.eigenvalues₀`). -/
theorem exists_unitary_conj_diagonal_antitone {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ∃ (U : unitaryGroup (Fin n) ℂ) (a : Fin n → ℝ), Antitone a ∧
      H = star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ) := by
  let hm : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := finrank_euclideanSpace
  let TH := Matrix.toEuclideanLin H
  have hTH : TH.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  let a : Fin n → ℝ := fun i ↦ hTH.eigenvalues hm ((finCongr (Fintype.card_fin n)).symm i)
  have ha : Antitone a := fun i j hij ↦ hTH.eigenvalues_antitone hm (Fin.le_def.mpr hij)
  let b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (hTH.eigenvectorBasis hm).reindex (finCongr (Fintype.card_fin n))
  let U0 : Matrix (Fin n) (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix b.toBasis
  have hU0 : U0 ∈ unitaryGroup (Fin n) ℂ :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  let U : unitaryGroup (Fin n) ℂ := ⟨star U0, Unitary.star_mem hU0⟩
  refine ⟨U, a, ha, ?_⟩
  have heig : ∀ j : Fin n, H *ᵥ (b j).ofLp = (a j : ℂ) • (b j).ofLp := fun j ↦ by
    have h1 := hTH.apply_eigenvectorBasis hm ((finCongr (Fintype.card_fin n)).symm j)
    have h2 : TH (b j) = (a j : ℂ) • b j := by
      change TH ((hTH.eigenvectorBasis hm).reindex (finCongr (Fintype.card_fin n)) j) =
        ((a j : ℝ) : ℂ) •
          ((hTH.eigenvectorBasis hm).reindex (finCongr (Fintype.card_fin n)) j)
      rw [OrthonormalBasis.coe_reindex, Function.comp_apply]
      exact h1
    ext r
    exact congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp r) h2
  have hUcol : ∀ k : Fin n, U0 *ᵥ (EuclideanSpace.basisFun (Fin n) ℂ k).ofLp = (b k).ofLp :=
    fun k ↦ by
      ext i
      simp [U0, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis]
  have hstar_U : star (U : Matrix (Fin n) (Fin n) ℂ) = U0 := star_star U0
  have hstar_mul : star U0 * U0 = 1 := Unitary.coe_star_mul_self ⟨U0, hU0⟩
  have hbasis_eq : ∀ j : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ (b j).ofLp =
      (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp := fun j ↦ by
    change star U0 *ᵥ (b j).ofLp = _
    rw [← hUcol j, mulVec_mulVec, hstar_mul, one_mulVec]
  apply Matrix.toEuclideanLin.injective
  refine b.toBasis.ext fun j ↦ ?_
  apply PiLp.ext
  intro r
  have hdiag_j : diagonal (fun i ↦ (a i : ℂ)) *ᵥ (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp =
      (a j : ℂ) • (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp := by
    ext i
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases hij : i = j <;> simp [hij]
  have hB_mv : (star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
      (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (b j).ofLp = H *ᵥ (b j).ofLp := by
    calc (star (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
            (U : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (b j).ofLp
        = U0 *ᵥ (diagonal (fun i ↦ (a i : ℂ)) *ᵥ ((U : Matrix (Fin n) (Fin n) ℂ) *ᵥ
            (b j).ofLp)) := by rw [hstar_U, mulVec_mulVec, mulVec_mulVec]
      _ = U0 *ᵥ (diagonal (fun i ↦ (a i : ℂ)) *ᵥ
            (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp) := by rw [hbasis_eq j]
      _ = U0 *ᵥ ((a j : ℂ) • (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp) := by rw [hdiag_j]
      _ = (a j : ℂ) • (U0 *ᵥ (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp) := mulVec_smul _ _ _
      _ = (a j : ℂ) • (b j).ofLp := by rw [hUcol j]
      _ = H *ᵥ (b j).ofLp := (heig j).symm
  exact congrFun hB_mv.symm r

theorem muellerSpectrumSet_antitoneGe_zero :
    muellerSpectrumSet (antitoneGe 4 0) = muellerCone := by
  ext M
  simp only [mem_muellerSpectrumSet_iff, mem_unitarySpectrumSet_iff, mem_antitoneGe_iff,
    mem_muellerCone_iff, isMuellerMatrix_iff_posSemidef]
  refine ⟨?_, fun hPSD ↦ ?_⟩
  · rintro ⟨V, d, ⟨_, hd0⟩, hTM⟩
    rw [hTM]
    have hdiag : (diagonal fun i : Fin 4 ↦ (d i : ℂ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (hd0 i)
    have hconj := hdiag.mul_mul_conjTranspose_same (star (V : Matrix (Fin 4) (Fin 4) ℂ))
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using hconj
  · obtain ⟨U, a, ha, hTM⟩ := exists_unitary_conj_diagonal_antitone hPSD.isHermitian
    refine ⟨U, a, ⟨ha, fun i ↦ ?_⟩, hTM⟩
    have hPSD' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun j ↦ (a j : ℂ)) *
        (U : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := hTM ▸ hPSD
    have ha_eig := eigenvalues₀_unitaryDiag U ha (finCongr (Fintype.card_fin 4).symm i)
    have hpos := hPSD'.eigenvalues₀_nonneg (finCongr (Fintype.card_fin 4).symm i)
    have heq : a (finCongr (Fintype.card_fin 4) (finCongr (Fintype.card_fin 4).symm i)) = a i := by
      simp
    linarith

/-- Cloude filter spectrum: truncates negative eigenvalues to zero (`a' i = max (a i) 0`). -/
def cloudeFilterSpectrum (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ max (a i) 0

theorem cloudeFilterSpectrum_mem_antitoneGe_zero {a : Fin 4 → ℝ} (ha : Antitone a) :
    cloudeFilterSpectrum a ∈ antitoneGe 4 0 :=
  ⟨fun _ _ hij ↦ max_le_max_right 0 (ha hij), fun _ ↦ le_max_right _ _⟩

theorem cloudeFilterSpectrum_eq_self_of_nonneg {a : Fin 4 → ℝ} (ha : ∀ i, 0 ≤ a i) :
    cloudeFilterSpectrum a = a := by
  ext i
  exact max_eq_left (ha i)

private lemma sq_sub_max_zero_le {a x : ℝ} (hx : 0 ≤ x) :
    (a - max a 0) ^ 2 ≤ (a - x) ^ 2 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, sub_zero]
    nlinarith
  · rw [max_eq_left ha, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- **Cloude filter optimality** (Section 3, L291–298): for any measured real matrix `M` with
`cloudeTransform M = Uᴴ [a] U` (`Antitone a`), `invUnitaryDiag U (cloudeFilterSpectrum a)`
is the nearest physical Mueller matrix in `muellerCone` in the Frobenius norm. -/
theorem cloudeFilter_optimal {M : Matrix (Fin 4) (Fin 4) ℝ} (U : unitaryGroup (Fin 4) ℂ)
    {a : Fin 4 → ℝ} (ha : Antitone a)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ)) :
    invUnitaryDiag U (cloudeFilterSpectrum a) ∈ muellerCone ∧
      ∀ N ∈ muellerCone, ‖M - invUnitaryDiag U (cloudeFilterSpectrum a)‖ ≤ ‖M - N‖ := by
  have hd_min : ∀ x ∈ antitoneGe 4 0,
      Real.sqrt (∑ i : Fin 4, (a i - cloudeFilterSpectrum a i) ^ 2) ≤
        Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2) := fun x hx ↦
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ sq_sub_max_zero_le (hx.2 i))
  obtain ⟨hmem, hopt⟩ := nearest_muellerSpectrumSet_of_isMinOn Set.Subset.rfl U ha hTM
    (cloudeFilterSpectrum_mem_antitoneGe_zero ha) hd_min
  rw [muellerSpectrumSet_antitoneGe_zero] at hmem hopt
  exact ⟨hmem, hopt⟩

/-- Spectrum set corresponding to rank-`≤ 1` (non-depolarising) Mueller matrices. -/
def nonDepolSpectrumSet : Set (Fin 4 → ℝ) :=
  {x | Antitone x ∧ 0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0}

theorem mem_nonDepolSpectrumSet_iff {x : Fin 4 → ℝ} :
    x ∈ nonDepolSpectrumSet ↔ Antitone x ∧ 0 ≤ x 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rfl

theorem nonDepolSpectrumSet_subset_antitoneGe_zero :
    nonDepolSpectrumSet ⊆ antitoneGe 4 0 := fun x hx ↦
  ⟨hx.1, fun i ↦ by fin_cases i <;> simp [hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]⟩

theorem nonDepolSpectrumSet_nonempty : nonDepolSpectrumSet.Nonempty :=
  ⟨0, antitone_const, le_rfl, rfl, rfl, rfl⟩

theorem isClosed_nonDepolSpectrumSet : IsClosed nonDepolSpectrumSet := by
  have heq : nonDepolSpectrumSet =
      antitoneGe 4 0 ∩ {x : Fin 4 → ℝ | x 1 = 0} ∩ {x : Fin 4 → ℝ | x 2 = 0} ∩
        {x : Fin 4 → ℝ | x 3 = 0} := by
    ext x
    simp only [mem_nonDepolSpectrumSet_iff, mem_antitoneGe_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨⟨⟨⟨h.1, fun i ↦ by
        fin_cases i <;> simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]⟩, h.2.2.1⟩, h.2.2.2.1⟩,
      h.2.2.2.2⟩,
      fun h ↦ ⟨h.1.1.1.1, h.1.1.1.2 0, h.1.1.2, h.1.2, h.2⟩⟩
  rw [heq]
  exact (((isClosed_antitoneGe 4 0).inter (isClosed_eq (continuous_apply 1) continuous_const)).inter
    (isClosed_eq (continuous_apply 2) continuous_const)).inter
    (isClosed_eq (continuous_apply 3) continuous_const)

/-- Rank-1 / non-depolarising spectrum orbit equals `{N | IsNonDepolarising N}`. -/
theorem muellerSpectrumSet_nonDepolSpectrumSet :
    muellerSpectrumSet nonDepolSpectrumSet =
      {N : Matrix (Fin 4) (Fin 4) ℝ | IsNonDepolarising N} := by
  ext N
  rw [mem_muellerSpectrumSet_iff, mem_unitarySpectrumSet_iff]
  change _ ↔ IsNonDepolarising N
  refine ⟨?_, ?_⟩
  · rintro ⟨V, d, hd, hTN⟩
    let v : Fin 4 → ℂ := fun i ↦
      ((Real.sqrt (d 0) : ℝ) : ℂ) * star (V : Matrix (Fin 4) (Fin 4) ℂ) i 0
    refine (isNonDepolarising_iff).mpr ⟨jonesOfVector v, ?_⟩
    apply cloudeTransformHermEquiv.injective
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [cloudeTransformHermEquiv_apply, cloudeTransformHermEquiv_apply,
      toMatrix_cloudeTransformHerm, toMatrix_cloudeTransformHerm,
      cloudeTransform_muellerOfJones, jonesVector_jonesOfVector, hTN]
    ext a b
    have hVab : (star (V : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (d i : ℂ)) *
        (V : Matrix (Fin 4) (Fin 4) ℂ)) a b =
        star (V : Matrix (Fin 4) (Fin 4) ℂ) a 0 * (d 0 : ℂ) *
          (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b := by
      simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Fin.sum_univ_four]
      simp [hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2]
    rw [hVab]
    have hsq : ((Real.sqrt (d 0) : ℝ) : ℂ) * ((Real.sqrt (d 0) : ℝ) : ℂ) = (d 0 : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hd.2.1
    have hstarV : starRingEnd ℂ (star (V : Matrix (Fin 4) (Fin 4) ℂ) b 0) =
        (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b := by
      rw [← RCLike.star_def, star_eq_conjTranspose, Matrix.conjTranspose_apply, star_star]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, v, RCLike.star_def, map_mul,
      Complex.conj_ofReal, hstarV]
    calc star (V : Matrix (Fin 4) (Fin 4) ℂ) a 0 * (d 0 : ℂ) * (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b
        = (d 0 : ℂ) * star (V : Matrix (Fin 4) (Fin 4) ℂ) a 0 *
            (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b := by ring
      _ = (((Real.sqrt (d 0) : ℝ) : ℂ) * ((Real.sqrt (d 0) : ℝ) : ℂ)) *
            star (V : Matrix (Fin 4) (Fin 4) ℂ) a 0 * (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b := by
            rw [hsq]
      _ = ((Real.sqrt (d 0) : ℝ) : ℂ) * star (V : Matrix (Fin 4) (Fin 4) ℂ) a 0 *
            (((Real.sqrt (d 0) : ℝ) : ℂ) * (V : Matrix (Fin 4) (Fin 4) ℂ) 0 b) := by ring
  · intro hN
    rcases (isNonDepolarising_iff).mp hN with ⟨J, rfl⟩
    have hPSD := posSemidef_cloudeTransform_muellerOfJones J
    have hrank : (cloudeTransform (muellerOfJones J)).rank ≤ 1 := by
      rw [cloudeTransform_muellerOfJones]
      exact Matrix.rank_vecMulVec_le (jonesVector J) (star (jonesVector J))
    obtain ⟨U, a, ha, hTM⟩ := exists_unitary_conj_diagonal_antitone hPSD.isHermitian
    refine ⟨U, a, ⟨ha, ?_, ?_, ?_, ?_⟩, hTM⟩
    · have hPSD' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := hTM ▸ hPSD
      have ha_eig := eigenvalues₀_unitaryDiag U ha (finCongr (Fintype.card_fin 4).symm 0)
      have hpos := hPSD'.eigenvalues₀_nonneg (finCongr (Fintype.card_fin 4).symm 0)
      simpa using ha_eig ▸ hpos
    · have hPSD' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := hTM ▸ hPSD
      have hrank' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).rank ≤ 1 := hTM ▸ hrank
      have hzeros := (hPSD'.rank_le_iff_eigenvalues₀_eq_zero 1).mp hrank'
        (finCongr (Fintype.card_fin 4).symm 1) (by simp)
      have ha_eig := eigenvalues₀_unitaryDiag U ha (finCongr (Fintype.card_fin 4).symm 1)
      simpa using ha_eig.symm.trans hzeros
    · have hPSD' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := hTM ▸ hPSD
      have hrank' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).rank ≤ 1 := hTM ▸ hrank
      have hzeros := (hPSD'.rank_le_iff_eigenvalues₀_eq_zero 1).mp hrank'
        (finCongr (Fintype.card_fin 4).symm 2) (by simp)
      have ha_eig := eigenvalues₀_unitaryDiag U ha (finCongr (Fintype.card_fin 4).symm 2)
      simpa using ha_eig.symm.trans hzeros
    · have hPSD' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).PosSemidef := hTM ▸ hPSD
      have hrank' : (star (U : Matrix (Fin 4) (Fin 4) ℂ) * diagonal (fun i ↦ (a i : ℂ)) *
          (U : Matrix (Fin 4) (Fin 4) ℂ)).rank ≤ 1 := hTM ▸ hrank
      have hzeros := (hPSD'.rank_le_iff_eigenvalues₀_eq_zero 1).mp hrank'
        (finCongr (Fintype.card_fin 4).symm 3) (by simp)
      have ha_eig := eigenvalues₀_unitaryDiag U ha (finCongr (Fintype.card_fin 4).symm 3)
      simpa using ha_eig.symm.trans hzeros

/-- Rank-1 non-depolarising filter spectrum `(max (a 0) 0, 0, 0, 0)`. -/
def nonDepolFilterSpectrum (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![max (a 0) 0, 0, 0, 0]

theorem nonDepolFilterSpectrum_apply (a : Fin 4 → ℝ) :
    nonDepolFilterSpectrum a = ![max (a 0) 0, 0, 0, 0] := by
  rfl

theorem nonDepolFilterSpectrum_mem (a : Fin 4 → ℝ) :
    nonDepolFilterSpectrum a ∈ nonDepolSpectrumSet := by
  refine ⟨fun i j hij ↦ ?_, le_max_right _ _, rfl, rfl, rfl⟩
  fin_cases i <;> fin_cases j <;> simp [nonDepolFilterSpectrum] at hij ⊢

theorem nonDepolFilterSpectrum_of_nonneg {a : Fin 4 → ℝ} (ha0 : 0 ≤ a 0) :
    nonDepolFilterSpectrum a = ![a 0, 0, 0, 0] := by
  simp [nonDepolFilterSpectrum, max_eq_left ha0]

/-- **Rank-1 non-depolarising optimal filter** (Section 3, L298–300): for `cloudeTransform M =
Uᴴ [a] U` (`Antitone a`), `invUnitaryDiag U (nonDepolFilterSpectrum a)` is the nearest
non-depolarising Mueller matrix to `M` in the Frobenius norm. -/
theorem nonDepolFilter_optimal {M : Matrix (Fin 4) (Fin 4) ℝ} (U : unitaryGroup (Fin 4) ℂ)
    {a : Fin 4 → ℝ} (ha : Antitone a)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ)) :
    IsNonDepolarising (invUnitaryDiag U (nonDepolFilterSpectrum a)) ∧
      ∀ N, IsNonDepolarising N →
        ‖M - invUnitaryDiag U (nonDepolFilterSpectrum a)‖ ≤ ‖M - N‖ := by
  have hd_min : ∀ x ∈ nonDepolSpectrumSet,
      Real.sqrt (∑ i : Fin 4, (a i - nonDepolFilterSpectrum a i) ^ 2) ≤
        Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2) := fun x hx ↦ by
    apply Real.sqrt_le_sqrt
    suffices (a 0 - max (a 0) 0) ^ 2 ≤ (a 0 - x 0) ^ 2 by
      simpa [Fin.sum_univ_four, nonDepolFilterSpectrum, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2]
    exact sq_sub_max_zero_le (a := a 0) hx.2.1
  obtain ⟨hmem, hopt⟩ := nearest_muellerSpectrumSet_of_isMinOn
    nonDepolSpectrumSet_subset_antitoneGe_zero U ha hTM (nonDepolFilterSpectrum_mem a) hd_min
  rw [muellerSpectrumSet_nonDepolSpectrumSet] at hmem hopt
  exact ⟨hmem, hopt⟩

/-- Unlabeled **Weyl's eigenvalue inequality** (Section 3, L307–311): if `A, B` are Hermitian
`n × n` matrices (`n ≥ 1`) with `C = A + B`, then for every index `i`:
`a_i + b_{n-1} ≤ c_i ≤ a_i + b_0`. -/
theorem weyl_eigenvalues₀_bounds {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ≤
        (hA.add hB).eigenvalues₀ i ∧
      (hA.add hB).eigenvalues₀ i ≤
        hA.eigenvalues₀ i + hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  refine ⟨?_, ?_⟩
  · refine hA.le_eigenvalues₀_add hB (i := i)
      (j := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) (k := i) ?_
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    simp only
    omega
  · refine hA.eigenvalues₀_add_le hB (i := i) (j := ⟨0, Fintype.card_pos⟩) (k := i) ?_
    simp

/-- A real `4 × 4` matrix is an ideal (perfectly) depolarising matrix if its only potentially
nonzero entry is the `(0, 0)` upper-left entry. -/
def IsIdealDepolariser (D : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j : Fin 4, (i ≠ 0 ∨ j ≠ 0) → D i j = 0

theorem isIdealDepolariser_iff {D : Matrix (Fin 4) (Fin 4) ℝ} :
    IsIdealDepolariser D ↔ ∀ i j : Fin 4, (i ≠ 0 ∨ j ≠ 0) → D i j = 0 := by
  rfl

/-- Canonical ideal depolariser with upper-left entry `d`. -/
def idealDepolariser (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then d else 0

@[simp]
theorem idealDepolariser_apply (d : ℝ) (i j : Fin 4) :
    idealDepolariser d i j = if i = 0 ∧ j = 0 then d else 0 := by
  rfl

theorem isIdealDepolariser_idealDepolariser (d : ℝ) :
    IsIdealDepolariser (idealDepolariser d) := fun i j hij ↦ by
  simp only [idealDepolariser, Matrix.of_apply]
  rcases hij with hi | hj
  · simp [hi]
  · simp [hj]

theorem eq_idealDepolariser_of_isIdealDepolariser {D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : IsIdealDepolariser D) : D = idealDepolariser (D 0 0) := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi hj; simp [idealDepolariser]
  · simp [idealDepolariser, hj, hD i j (Or.inr hj)]
  · simp [idealDepolariser, hi, hD i j (Or.inl hi)]
  · simp [idealDepolariser, hi, hD i j (Or.inl hi)]

theorem cloudeTransform_idealDepolariser (d : ℝ) :
    cloudeTransform (idealDepolariser d) =
      ((d / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext a b
  rw [cloudeTransform_apply, cloudeTransformC_apply]
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
      ((idealDepolariser d).map Complex.ofReal i j) *
        (pauliBasis a * pauliBasis i * pauliBasis b * pauliBasis j).trace =
      (d : ℂ) * (pauliBasis a * pauliBasis b).trace := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [idealDepolariser, hi]) (by simp)]
    rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [idealDepolariser, hj]) (by simp)]
    simp [idealDepolariser]
  rw [hsum, trace_pauliBasis_mul_pauliBasis]
  by_cases hab : a = b
  · subst hab; simp; ring
  · simp [hab]

/-- Weyl's inequality application in Section 3 (L312–314): adding an ideal depolariser `D`
with upper-left entry `d` shifts every sorted eigenvalue of `cloudeTransform P` by `d / 2`. -/
theorem depolNondepol_weyl_eigenvalues_shift (P : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ)
    (i : Fin (Fintype.card (Fin 4))) :
    ((isHermitian_cloudeTransform P).add
      (isHermitian_cloudeTransform (idealDepolariser d))).eigenvalues₀ i =
      (isHermitian_cloudeTransform P).eigenvalues₀ i + d / 2 := by
  have hB : cloudeTransform (idealDepolariser d) =
      ((d / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := cloudeTransform_idealDepolariser d
  have hBeigs : ∀ k : Fin (Fintype.card (Fin 4)),
      (isHermitian_cloudeTransform (idealDepolariser d)).eigenvalues₀ k = d / 2 := fun k ↦ by
    have h1 : cloudeTransform (idealDepolariser d) =
        star ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) *
          diagonal (fun _ ↦ ((d / 2 : ℝ) : ℂ)) *
          ((1 : unitaryGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [hB, hab]
    have hcongr := eigenvalues₀_unitaryDiag (1 : unitaryGroup (Fin 4) ℂ)
      (antitone_const : Antitone (fun _ : Fin 4 ↦ d / 2)) k
    have htrans : (isHermitian_cloudeTransform (idealDepolariser d)).eigenvalues₀ k =
        (isHermitian_unitaryDiag (1 : unitaryGroup (Fin 4) ℂ)
          (fun _ : Fin 4 ↦ d / 2)).eigenvalues₀ k := by
      simp only [h1]
    exact htrans.trans hcongr
  obtain ⟨hlo, hhi⟩ := weyl_eigenvalues₀_bounds (isHermitian_cloudeTransform P)
    (isHermitian_cloudeTransform (idealDepolariser d)) i
  rw [hBeigs] at hlo hhi
  exact le_antisymm hhi hlo

/-- Spectrum set `E = {x ∈ ℝ⁴ : x₀ ≥ x₁ = x₂ = x₃ ≥ 0}` of Mueller matrices decomposing as
`P + D` (non-depolarising plus ideal depolariser). -/
def depolNondepolSpectrumSet : Set (Fin 4 → ℝ) :=
  {x | x 1 ≤ x 0 ∧ x 2 = x 1 ∧ x 3 = x 1 ∧ 0 ≤ x 1}

theorem mem_depolNondepolSpectrumSet_iff {x : Fin 4 → ℝ} :
    x ∈ depolNondepolSpectrumSet ↔ x 1 ≤ x 0 ∧ x 2 = x 1 ∧ x 3 = x 1 ∧ 0 ≤ x 1 := by
  rfl

theorem depolNondepolSpectrumSet_subset_antitoneGe_zero :
    depolNondepolSpectrumSet ⊆ antitoneGe 4 0 := fun x hx ↦ by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [hx.1, hx.2.1, hx.2.2.1] at hij ⊢
  · fin_cases i <;> simp <;> linarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

theorem depolNondepolSpectrumSet_nonempty : depolNondepolSpectrumSet.Nonempty :=
  ⟨0, le_rfl, rfl, rfl, le_rfl⟩

theorem isClosed_depolNondepolSpectrumSet : IsClosed depolNondepolSpectrumSet := by
  have heq : depolNondepolSpectrumSet =
      {x : Fin 4 → ℝ | x 1 ≤ x 0} ∩ {x : Fin 4 → ℝ | x 2 = x 1} ∩
        {x : Fin 4 → ℝ | x 3 = x 1} ∩ {x : Fin 4 → ℝ | 0 ≤ x 1} := by
    ext x
    simp [mem_depolNondepolSpectrumSet_iff, and_assoc]
  rw [heq]
  exact (((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
    (isClosed_eq (continuous_apply 2) (continuous_apply 1))).inter
    (isClosed_eq (continuous_apply 3) (continuous_apply 1))).inter
    (isClosed_le continuous_const (continuous_apply 1))

/-- Characterization of `muellerSpectrumSet depolNondepolSpectrumSet` (Section 3, L317–323):
a matrix `M` lies in `T⁻¹(S_E)` iff it decomposes as `P + D` with `IsNonDepolarising P` and
`IsIdealDepolariser D` having `0 ≤ D 0 0`. -/
theorem mem_muellerSpectrumSet_depolNondepol_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M ∈ muellerSpectrumSet depolNondepolSpectrumSet ↔
      ∃ P D : Matrix (Fin 4) (Fin 4) ℝ,
        IsNonDepolarising P ∧ IsIdealDepolariser D ∧ 0 ≤ D 0 0 ∧ M = P + D := by
  refine ⟨?_, ?_⟩
  · intro hM
    rcases (mem_muellerSpectrumSet_iff.mp hM) with ⟨V, x, hx, hTM⟩
    let d : ℝ := 2 * x 1
    let D : Matrix (Fin 4) (Fin 4) ℝ := idealDepolariser d
    let P : Matrix (Fin 4) (Fin 4) ℝ := M - D
    refine ⟨P, D, ?_, isIdealDepolariser_idealDepolariser d, ?_, ?_⟩
    · have hP_mem : P ∈ muellerSpectrumSet nonDepolSpectrumSet := by
        rw [mem_muellerSpectrumSet_iff, mem_unitarySpectrumSet_iff]
        let p : Fin 4 → ℝ := ![x 0 - x 1, 0, 0, 0]
        refine ⟨V, p, ⟨fun i j hij ↦ ?_, sub_nonneg.mpr hx.1, rfl, rfl, rfl⟩, ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [p, sub_nonneg.mpr hx.1] at hij ⊢
        · have hsub : cloudeTransform P = cloudeTransform M - cloudeTransform D := by
            simp only [P, map_sub]
          rw [hsub, hTM, cloudeTransform_idealDepolariser]
          have hd2 : ((d / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
              star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                diagonal (fun _ : Fin 4 ↦ (x 1 : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ) := by
            have hd' : d / 2 = x 1 := by simp [d]
            rw [hd']
            calc (x 1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
                = (x 1 : ℂ) • (star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                    (V : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [Unitary.coe_star_mul_self V]
              _ = (star (V : Matrix (Fin 4) (Fin 4) ℂ) * ((x 1 : ℂ) • 1)) *
                    (V : Matrix (Fin 4) (Fin 4) ℂ) := by
                  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
              _ = star (V : Matrix (Fin 4) (Fin 4) ℂ) *
                    diagonal (fun _ : Fin 4 ↦ (x 1 : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ) := by
                  rw [Matrix.smul_one_eq_diagonal]
          rw [hd2, ← sub_mul, ← mul_sub, diagonal_sub]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij
            fin_cases i <;> simp [p, hx.2.1, hx.2.2.1]
          · simp [hij]
      rwa [muellerSpectrumSet_nonDepolSpectrumSet] at hP_mem
    · simp [D, idealDepolariser, d]; linarith [hx.2.2.2]
    · simp [P]
  · rintro ⟨P, D, hP, hD, hD0, rfl⟩
    have hP_mem : P ∈ muellerSpectrumSet nonDepolSpectrumSet := by
      rw [muellerSpectrumSet_nonDepolSpectrumSet]; exact hP
    rcases mem_muellerSpectrumSet_iff.mp hP_mem with ⟨V, p, hp, hTP⟩
    have hDeq : D = idealDepolariser (D 0 0) := eq_idealDepolariser_of_isIdealDepolariser hD
    let δ : ℝ := D 0 0 / 2
    let x : Fin 4 → ℝ := ![p 0 + δ, δ, δ, δ]
    rw [mem_muellerSpectrumSet_iff, mem_unitarySpectrumSet_iff]
    refine ⟨V, x, ⟨by simp [x, hp.2.1], rfl, rfl, by change 0 ≤ δ; positivity⟩, ?_⟩
    rw [map_add, hTP, hDeq, cloudeTransform_idealDepolariser]
    have hdiag_δ : ((D 0 0 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        star (V : Matrix (Fin 4) (Fin 4) ℂ) *
          diagonal (fun _ : Fin 4 ↦ (δ : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ) := by
      change (δ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) = _
      calc (δ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
          = (δ : ℂ) • (star (V : Matrix (Fin 4) (Fin 4) ℂ) *
              (V : Matrix (Fin 4) (Fin 4) ℂ)) := by rw [Unitary.coe_star_mul_self V]
        _ = (star (V : Matrix (Fin 4) (Fin 4) ℂ) * ((δ : ℂ) • 1)) *
              (V : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = star (V : Matrix (Fin 4) (Fin 4) ℂ) *
              diagonal (fun _ : Fin 4 ↦ (δ : ℂ)) * (V : Matrix (Fin 4) (Fin 4) ℂ) := by
            rw [Matrix.smul_one_eq_diagonal]
    rw [hdiag_δ, ← add_mul, ← mul_add, diagonal_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [x, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
    · simp [hij]

/-- Optimal spectrum projection onto `depolNondepolSpectrumSet`:
`(max (a 0) 0, max c 0, max c 0, max c 0)` where `c = (a 1 + a 2 + a 3) / 3`. -/
def depolNondepolFilterSpectrum (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let c := (a 1 + a 2 + a 3) / 3
  ![max (a 0) 0, max c 0, max c 0, max c 0]

theorem depolNondepolFilterSpectrum_apply (a : Fin 4 → ℝ) :
    depolNondepolFilterSpectrum a =
      ![max (a 0) 0, max ((a 1 + a 2 + a 3) / 3) 0,
        max ((a 1 + a 2 + a 3) / 3) 0, max ((a 1 + a 2 + a 3) / 3) 0] := by
  rfl

theorem depolNondepolFilterSpectrum_mem {a : Fin 4 → ℝ} (ha : Antitone a) :
    depolNondepolFilterSpectrum a ∈ depolNondepolSpectrumSet := by
  have hc_le : (a 1 + a 2 + a 3) / 3 ≤ a 0 := by
    have h1 : a 1 ≤ a 0 := ha (by decide)
    have h2 : a 2 ≤ a 0 := ha (by decide)
    have h3 : a 3 ≤ a 0 := ha (by decide)
    linarith
  refine ⟨?_, rfl, rfl, le_max_right _ _⟩
  simp only [depolNondepolFilterSpectrum, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact max_le_max_right 0 hc_le

theorem depolNondepolFilterSpectrum_of_nonneg {a : Fin 4 → ℝ} (ha : Antitone a)
    (hc : 0 ≤ (a 1 + a 2 + a 3) / 3) :
    depolNondepolFilterSpectrum a =
      ![a 0, (a 1 + a 2 + a 3) / 3, (a 1 + a 2 + a 3) / 3, (a 1 + a 2 + a 3) / 3] := by
  have ha0 : 0 ≤ a 0 := by
    have h1 : a 1 ≤ a 0 := ha (by decide)
    have h2 : a 2 ≤ a 0 := ha (by decide)
    have h3 : a 3 ≤ a 0 := ha (by decide)
    linarith
  simp only [depolNondepolFilterSpectrum]
  rw [max_eq_left ha0, max_eq_left hc]

/-- **Optimal `P + D` filter** (Section 3, L324–330): given `cloudeTransform M = Uᴴ [a] U`
(`Antitone a`), `invUnitaryDiag U (depolNondepolFilterSpectrum a)` is the nearest Mueller matrix
decomposable as `P + D` (non-depolarising + nonnegative ideal depolariser) in the Frobenius norm.
-/
theorem depolNondepolFilter_optimal {M : Matrix (Fin 4) (Fin 4) ℝ} (U : unitaryGroup (Fin 4) ℂ)
    {a : Fin 4 → ℝ} (ha : Antitone a)
    (hTM : cloudeTransform M = star (U : Matrix (Fin 4) (Fin 4) ℂ) *
      diagonal (fun i ↦ (a i : ℂ)) * (U : Matrix (Fin 4) (Fin 4) ℂ)) :
    (∃ P D : Matrix (Fin 4) (Fin 4) ℝ,
        IsNonDepolarising P ∧ IsIdealDepolariser D ∧ 0 ≤ D 0 0 ∧
        invUnitaryDiag U (depolNondepolFilterSpectrum a) = P + D) ∧
      ∀ N : Matrix (Fin 4) (Fin 4) ℝ,
        (∃ P D : Matrix (Fin 4) (Fin 4) ℝ,
          IsNonDepolarising P ∧ IsIdealDepolariser D ∧ 0 ≤ D 0 0 ∧ N = P + D) →
        ‖M - invUnitaryDiag U (depolNondepolFilterSpectrum a)‖ ≤ ‖M - N‖ := by
  have hd_min : ∀ x ∈ depolNondepolSpectrumSet,
      Real.sqrt (∑ i : Fin 4, (a i - depolNondepolFilterSpectrum a i) ^ 2) ≤
        Real.sqrt (∑ i : Fin 4, (a i - x i) ^ 2) := fun x hx ↦ by
    apply Real.sqrt_le_sqrt
    set m := (a 1 + a 2 + a 3) / 3
    have hsum1 : ∑ i : Fin 4, (a i - depolNondepolFilterSpectrum a i) ^ 2 =
        (a 0 - max (a 0) 0) ^ 2 +
          ((a 1 - max m 0) ^ 2 + (a 2 - max m 0) ^ 2 + (a 3 - max m 0) ^ 2) := by
      simp [Fin.sum_univ_four, depolNondepolFilterSpectrum, m]; ring
    have hsum2 : ∑ i : Fin 4, (a i - x i) ^ 2 =
        (a 0 - x 0) ^ 2 + ((a 1 - x 1) ^ 2 + (a 2 - x 1) ^ 2 + (a 3 - x 1) ^ 2) := by
      simp [Fin.sum_univ_four, hx.2.1, hx.2.2.1]; ring
    have hid_d : (a 1 - max m 0) ^ 2 + (a 2 - max m 0) ^ 2 + (a 3 - max m 0) ^ 2 =
        3 * (m - max m 0) ^ 2 + ((a 1 - m) ^ 2 + (a 2 - m) ^ 2 + (a 3 - m) ^ 2) := by
      simp only [m]; ring
    have hid_x : (a 1 - x 1) ^ 2 + (a 2 - x 1) ^ 2 + (a 3 - x 1) ^ 2 =
        3 * (m - x 1) ^ 2 + ((a 1 - m) ^ 2 + (a 2 - m) ^ 2 + (a 3 - m) ^ 2) := by
      simp only [m]; ring
    have hx0 : 0 ≤ x 0 := (depolNondepolSpectrumSet_subset_antitoneGe_zero hx).2 0
    have h0 := sq_sub_max_zero_le (a := a 0) hx0
    have hm := sq_sub_max_zero_le (a := m) hx.2.2.2
    linarith
  obtain ⟨hmem, hopt⟩ := nearest_muellerSpectrumSet_of_isMinOn
    depolNondepolSpectrumSet_subset_antitoneGe_zero U ha hTM
    (depolNondepolFilterSpectrum_mem ha) hd_min
  refine ⟨(mem_muellerSpectrumSet_depolNondepol_iff _).mp hmem, fun N hN ↦ ?_⟩
  exact hopt N ((mem_muellerSpectrumSet_depolNondepol_iff N).mpr hN)

end

end Papers.arxiv_1910_12653

end
