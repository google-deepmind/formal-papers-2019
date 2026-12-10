module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_1902_03223.NPMGeometry
public import PaperLib.Probability.Concentration.MatrixProduct
import Papers.arxiv_1902_03223.MatrixProductTailBound
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population products for Oja's method

The deterministic part of Lemma 4 of arXiv:1902.03223v4. The comparison retains
the change in the conditional second moments. All products and norms are the
actual reverse-ordered matrix products and Euclidean operator norms.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

/-- A matrix power obeys a common norm envelope, including empty matrices. -/
theorem matrix_power_norm_le {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    {m : ℝ} (hm : 0 ≤ m) (hG : ‖G‖ ≤ m) (n : ℕ) : ‖G ^ n‖ ≤ m ^ n := by
  induction n with
  | zero => simpa using (Matrix.l2_opNorm_one_le (n := Fin p) (𝕜 := ℝ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hG (norm_nonneg _) (pow_nonneg hm _))

/-- Telescoping estimate for the genuine reverse product. The envelope is
deliberately uniform so it applies to the fixed population comparison. -/
theorem reverse_product_sub_power_norm_le {p : ℕ}
    (F : ℕ → Matrix (Fin p) (Fin p) ℝ) (G : Matrix (Fin p) (Fin p) ℝ)
    {m : ℝ} (hm : 1 ≤ m) (hG : ‖G‖ ≤ m) (n : ℕ)
    (hF : ∀ i < n, ‖F i‖ ≤ m) :
    ‖Matrix.reverseProd F n - G ^ n‖ ≤
      m ^ n * ∑ i ∈ Finset.range n, ‖F i - G‖ := by
  have hmzero : 0 ≤ m := zero_le_one.trans hm
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi ↦ hF i (by omega))
    have hsplit : F n * Matrix.reverseProd F n - G * G ^ n =
        F n * (Matrix.reverseProd F n - G ^ n) + (F n - G) * G ^ n := by
      simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [Matrix.reverseProd_succ, pow_succ', hsplit, Finset.sum_range_succ]
    have hpow := matrix_power_norm_le G hmzero hG n
    have hterm : ‖F n - G‖ * m ^ n ≤ m * (‖F n - G‖ * m ^ n) := by
      nlinarith [mul_nonneg (norm_nonneg (F n - G)) (pow_nonneg hmzero n)]
    calc
      _ ≤ ‖F n * (Matrix.reverseProd F n - G ^ n)‖ + ‖(F n - G) * G ^ n‖ :=
        norm_add_le _ _
      _ ≤ ‖F n‖ * ‖Matrix.reverseProd F n - G ^ n‖ + ‖F n - G‖ * ‖G ^ n‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ m * (m ^ n * ∑ i ∈ Finset.range n, ‖F i - G‖) + ‖F n - G‖ * m ^ n :=
        add_le_add (mul_le_mul (hF n (by omega)) hprev (norm_nonneg _)
          (le_trans (norm_nonneg _) (hF n (by omega))))
          (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
      _ ≤ m * (m ^ n * ∑ i ∈ Finset.range n, ‖F i - G‖) +
          m * (‖F n - G‖ * m ^ n) := add_le_add le_rfl hterm
      _ = _ := by rw [pow_succ]; ring

/-- Exact sum of the integer distances to the last observation in a block. -/
theorem sum_backward_block_indices {B : ℕ} (hB : 0 < B) :
    (∑ i ∈ Finset.range B, ((B - 1 - i : ℕ) : ℝ)) = (B : ℝ) * (B - 1) / 2 := by
  rw [Finset.sum_range_reflect (fun i ↦ (i : ℝ)) B]
  have hsum : (∑ i ∈ Finset.range B, (i : ℝ)) * 2 = (B : ℝ) * ((B - 1 : ℕ) : ℝ) := by
    have hc := congrArg (fun n : ℕ ↦ (n : ℝ)) (Finset.sum_range_id_mul_two B)
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum] using hc
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hsum
  linarith

/-- Actual conditional population products stay near the powered covariance at
the block endpoint. The term `b` retains conditioning bias; it is not discarded. -/
theorem oja_population_product_perturbation {p B : ℕ} (hB : 0 < B)
    (C S : ℕ → Matrix (Fin p) (Fin p) ℝ) (Send : Matrix (Fin p) (Fin p) ℝ)
    {a b Γ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hΓ : 0 ≤ Γ)
    (hC : ∀ i < B, ‖C i - S i‖ ≤ b) (hS : ∀ i < B, ‖S i‖ ≤ a)
    (hdrift : ∀ i < B, ‖S i - Send‖ ≤ Γ * ((B - 1 - i : ℕ) : ℝ))
    (hEnd : ‖Send‖ ≤ a) :
    ‖Matrix.reverseProd (fun i ↦ 1 + (B : ℝ)⁻¹ • C i) B -
        (1 + (B : ℝ)⁻¹ • Send) ^ B‖ ≤
      Real.exp (a + b) * ((B : ℝ) * Γ / 2 + b) := by
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hinv : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hBreal.le
  have hnormC : ∀ i < B, ‖C i‖ ≤ a + b := by
    intro i hi
    calc
      ‖C i‖ = ‖(C i - S i) + S i‖ := by rw [sub_add_cancel]
      _ ≤ ‖C i - S i‖ + ‖S i‖ := norm_add_le _ _
      _ ≤ b + a := add_le_add (hC i hi) (hS i hi)
      _ = _ := add_comm _ _
  have hfactor : ∀ X : Matrix (Fin p) (Fin p) ℝ,
      ‖X‖ ≤ a + b → ‖1 + (B : ℝ)⁻¹ • X‖ ≤ 1 + (a + b) / B := by
    intro X hX
    simpa only [div_eq_mul_inv, mul_comm] using matrix_one_add_smul_norm_le X hinv hX
  have hdiff : ∀ i < B,
      ‖(1 + (B : ℝ)⁻¹ • C i) - (1 + (B : ℝ)⁻¹ • Send)‖ ≤
        (B : ℝ)⁻¹ * (b + Γ * ((B - 1 - i : ℕ) : ℝ)) := by
    intro i hi
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hinv]
    apply mul_le_mul_of_nonneg_left _ hinv
    have hs : C i - Send = (C i - S i) + (S i - Send) := by abel
    rw [hs]
    exact (norm_add_le _ _).trans (add_le_add (hC i hi) (hdrift i hi))
  have hsum : (∑ i ∈ Finset.range B,
      ‖(1 + (B : ℝ)⁻¹ • C i) - (1 + (B : ℝ)⁻¹ • Send)‖) ≤
        (B : ℝ) * Γ / 2 + b := by
    calc
      _ ≤ ∑ i ∈ Finset.range B,
          (B : ℝ)⁻¹ * (b + Γ * ((B - 1 - i : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
      _ = b + Γ * (B - 1) / 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_backward_block_indices hB]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      _ ≤ _ := by nlinarith
  have hm : 1 ≤ 1 + (a + b) / B :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg ha hb) hBreal.le)
  have hprod := reverse_product_sub_power_norm_le
    (fun i ↦ 1 + (B : ℝ)⁻¹ • C i) (1 + (B : ℝ)⁻¹ • Send) hm
    (hfactor Send (hEnd.trans (le_add_of_nonneg_right hb))) B
    (fun i hi ↦ hfactor (C i) (hnormC i hi))
  exact hprod.trans (mul_le_mul (near_identity_growth_le_exp hB (add_nonneg ha hb))
    hsum (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Real.exp_pos _).le)

/-- Affine powers of a positive covariance preserve its genuine ordered
orthogonal eigenbasis. No spectral subspace is postulated for the powered matrix. -/
theorem positive_affine_power_eigendecomp {p : ℕ}
    {M Q : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Matrix.IsAbsSortedEigendecomp ((1 + c • M) ^ B) Q (fun i ↦ (1 + c * d i) ^ B) := by
  have hd (i : Fin p) : 0 ≤ d i := by
    obtain ⟨hdi, _⟩ := hQ.posSemidef_eq_singularValue hM i
    exact hdi
  let D := Matrix.diagonal (fun i ↦ 1 + c * d i)
  have hdiag : D = 1 + c • Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [D, Matrix.diagonal, hij]
  have hbase : 1 + c • M = Q * D * Qᵀ := by
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, ← hQ.decomp, hQ.mul_transpose]
  have hpow : (Q * D * Qᵀ) ^ B = Q * D ^ B * Qᵀ := by
    induction B with
    | zero => simp [hQ.mul_transpose]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qᵀ Q (D * Qᵀ), hQ.transpose_mul, Matrix.one_mul]
  rw [Matrix.isAbsSortedEigendecomp_def]
  refine ⟨hQ.mem_orthogonalGroup, ?_, ?_⟩
  · rw [hbase, hpow]
    simp only [D, Matrix.diagonal_pow]
    rfl
  · intro i j hij
    have hanti := hQ.antitone_abs hij
    -- Antitonicity is stated for the absolute values of the eigenvalue function.
    change |d j| ≤ |d i| at hanti
    rw [abs_of_nonneg (hd i), abs_of_nonneg (hd j)] at hanti
    -- Expose the absolute values of the transformed eigenvalues.
    change |(1 + c * d j) ^ B| ≤ |(1 + c * d i) ^ B|
    have hi : 0 ≤ 1 + c * d i := add_nonneg zero_le_one (mul_nonneg hc (hd i))
    have hj : 0 ≤ 1 + c * d j := add_nonneg zero_le_one (mul_nonneg hc (hd j))
    rw [abs_of_nonneg (pow_nonneg hj _), abs_of_nonneg (pow_nonneg hi _)]
    exact pow_le_pow_left₀ hj (by nlinarith) B

/-- Exact singular-value formula for the powered positive population operator. -/
theorem positive_affine_power_singularValue {p : ℕ}
    {M Q : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hQ : Matrix.IsAbsSortedEigendecomp M Q d) (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (B : ℕ) (i : Fin p) :
    ((1 + c • M) ^ B).singularValue i = (1 + c * M.singularValue i) ^ B := by
  have h := (positive_affine_power_eigendecomp hQ hM hc B).abs_eigenvalue_eq_singularValue i
  obtain ⟨hd_nonneg, hd_value⟩ := hQ.posSemidef_eq_singularValue hM i
  -- The transformed eigenvalue function is definitionally an affine power.
  change |(1 + c * d i) ^ B| = _ at h
  rw [abs_of_nonneg (pow_nonneg (add_nonneg zero_le_one (mul_nonneg hc hd_nonneg)) _),
    hd_value] at h
  exact h.symm

/-- Oja's powered endpoint covariance has the original signal projector, the
advertised signal floor, and the exact noise eigenvalue, for every full-model
signal matrix satisfying the gap condition. -/
theorem exists_oja_population_eigendecomp {p k B : ℕ}
    (hk : 0 < k) (hkp : k < p) (hB : 0 < B)
    {δ : ℝ} (hδ : 0 < δ) (A : SignalMatrix p k)
    (hstrength : δ ≤ (signalCovariance A).singularValue (k - 1)) (σ : ℝ) :
    ∃ (Q : Matrix (Fin p) (Fin p) ℝ) (d : Fin p → ℝ),
      Matrix.IsAbsSortedEigendecomp
        ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B) Q d ∧
      (1 + (δ + σ ^ 2) / B) ^ B ≤
        ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue (k - 1) ∧
      ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue k =
        (1 + σ ^ 2 / B) ^ B ∧
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
        (Matrix.topCols k hkp.le Q * (Matrix.topCols k hkp.le Q)ᵀ) = signalProjection A ∧
      0 < (1 + (δ + σ ^ 2) / B) ^ B - (1 + σ ^ 2 / B) ^ B ∧
      (1 + (δ + σ ^ 2) / B) ^ B - (1 + σ ^ 2 / B) ^ B ≤
        ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue (k - 1) -
          ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue k := by
  obtain ⟨Q, d, hQ, hsignal, hnoise, hproj⟩ :=
    exists_observation_eigendecomp hk hkp hδ A hstrength σ
  have hBreal : (0 : ℝ) < B := by exact_mod_cast hB
  have hinv : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hBreal.le
  have hPSD := observationCovariance_posSemidef A σ
  have hvalue (i : Fin p) :
      ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue i =
        (1 + (observationCovariance A σ).singularValue i / B) ^ B := by
    simpa only [div_eq_mul_inv, mul_comm] using
      positive_affine_power_singularValue hQ hPSD hinv B i
  have htop : (1 + (δ + σ ^ 2) / B) ^ B ≤
      ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue (k - 1) := by
    rw [hvalue ⟨k - 1, by omega⟩]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hsignal hBreal.le)
  have htail : ((1 + (B : ℝ)⁻¹ • observationCovariance A σ) ^ B).singularValue k =
      (1 + σ ^ 2 / B) ^ B := by rw [hvalue ⟨k, hkp⟩, hnoise]
  have hgap : 0 < (1 + (δ + σ ^ 2) / B) ^ B - (1 + σ ^ 2 / B) ^ B := by
    apply sub_pos.mpr
    apply pow_lt_pow_left₀ _ (by positivity) hB.ne'
    have hs : σ ^ 2 < δ + σ ^ 2 := by linarith
    have hdiv := div_lt_div_of_pos_right hs hBreal
    linarith
  refine ⟨Q, fun i ↦ (1 + (B : ℝ)⁻¹ * d i) ^ B,
    positive_affine_power_eigendecomp hQ hPSD hinv B, htop, htail, hproj, hgap, ?_⟩
  rw [htail]
  linarith

end

end

end Papers.arxiv_1902_03223
