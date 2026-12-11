module

/-
Copyright (c) 2026 Minchan Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bienstock, Minchan Jeong, Apurv
   Shukla, Se-Young Yun, "Robust Streaming PCA", arXiv:1902.03223 (v4),
   https://arxiv.org/abs/1902.03223. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_03223.MatrixEvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Backward complement and forward signal products

The deterministic frame constructions in Steps 1 and 2 of the proof of Theorem 20
of arXiv:1902.03223v4. Bounds are required only at the finitely many used blocks.
-/

namespace Papers.arxiv_1902_03223

public section

noncomputable section

open scoped Matrix InnerProductSpace

private theorem euclidean_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

/-- A lower singular-value bound on a frame controls every vector in its range. -/
theorem frame_image_lower_bound {p k : ℕ} (hk : 0 < k)
    (F : Matrix (Fin p) (Fin p) ℝ) {Y : Matrix (Fin p) (Fin k) ℝ}
    (hY : Y.IsOrthonormalCols) {c : ℝ} (hlower : c ≤ (F * Y).singularValue (k - 1))
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ LinearMap.range Y.toEuclideanLin) :
    c * ‖x‖ ≤ ‖F.toEuclideanLin x‖ := by
  obtain ⟨z, rfl⟩ := hx
  rw [hY.norm_toEuclideanLin, ← euclidean_mul_apply]
  exact (mul_le_mul_of_nonneg_right hlower (norm_nonneg z)).trans
    (Matrix.singularValue_min_mul_norm_le_norm_apply hk (F * Y) z)

/-- Multiplication preserves equality of genuine Euclidean column spaces. -/
theorem matrix_range_mul_eq {p k r : ℕ} (F : Matrix (Fin p) (Fin p) ℝ)
    {X : Matrix (Fin p) (Fin k) ℝ} {Y : Matrix (Fin p) (Fin r) ℝ}
    (hrange : LinearMap.range X.toEuclideanLin = LinearMap.range Y.toEuclideanLin) :
    LinearMap.range (F * X).toEuclideanLin = LinearMap.range (F * Y).toEuclideanLin :=
  le_antisymm (matrix_range_transport F hrange.le le_rfl)
    (matrix_range_transport F hrange.ge le_rfl)

/-- Step 1 of Theorem 20: backward construction yields an initial complement
whose whole product lies in the chosen terminal range and has the product ceiling. -/
theorem backward_complement_product {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    {Y : Matrix (Fin p) (Fin (p - k)) ℝ} (hY : Y.IsOrthonormalCols)
    (hnear : Matrix.spectralNorm ((Matrix.topCols k hkp.le (Q n))ᵀ * Y) ≤ ε + η) :
    ∃ N : Matrix (Fin p) (Fin (p - k)) ℝ, N.IsOrthonormalCols ∧
      Matrix.spectralNorm ((Matrix.topCols k hkp.le (Q 0))ᵀ * N) ≤ ε ∧
      LinearMap.range (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * N).toEuclideanLin ≤
        LinearMap.range Y.toEuclideanLin ∧
      Matrix.spectralNorm (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * N) ≤
        ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) ^ (n + 1) := by
  induction n generalizing Y with
  | zero =>
      obtain ⟨N, hN, hrange, hoverlap, hbound⟩ := orthogonal_amplification hk hkp
        (hQ 0 le_rfl) hY hreg (hgap 0 le_rfl) (htail 0 le_rfl) (hE 0 le_rfl) hnear
      refine ⟨N, hN, hoverlap, ?_, ?_⟩
      · simpa only [Nat.zero_add, Matrix.reverseProd_one] using hrange
      · simpa only [Nat.zero_add, Matrix.reverseProd_one, pow_one] using hbound
  | succ n ih =>
      obtain ⟨Ypre, hYpre, hrange_last, hoverlap_last, hbound_last⟩ :=
        orthogonal_amplification hk hkp (hQ (n + 1) le_rfl) hY hreg
          (hgap (n + 1) le_rfl) (htail (n + 1) le_rfl) (hE (n + 1) le_rfl) hnear
      have hQprev := hQ n (by omega)
      have hQlast := hQ (n + 1) le_rfl
      have hUprev := Matrix.topCols_isOrthonormalCols k hkp.le hQprev.mem_orthogonalGroup
      have hUlast := Matrix.topCols_isOrthonormalCols k hkp.le hQlast.mem_orthogonalGroup
      have hUplast := Matrix.complCols_isOrthonormalCols k hkp.le hQlast.mem_orthogonalGroup
      have hsumlast := Matrix.topCols_mul_transpose_add_complCols k hkp.le
        hQlast.mem_orthogonalGroup
      have hcross := Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
        hUprev hUlast hUplast hsumlast
      have hprojector : Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ -
            Matrix.topCols k hkp.le (Q (n + 1)) * (Matrix.topCols k hkp.le (Q (n + 1)))ᵀ) ≤
          η := hcross.trans_le (hdrift n le_rfl)
      have hnearpre : Matrix.spectralNorm
          ((Matrix.topCols k hkp.le (Q n))ᵀ * Ypre) ≤ ε + η := by
        have h := (leading_overlap_transport hUprev hUlast hYpre).trans
          (add_le_add hprojector hoverlap_last)
        linarith
      obtain ⟨N, hN, hoverlap, hrange, hbound⟩ := ih
        (fun i hi ↦ hQ i (by omega)) (fun i hi ↦ hgap i (by omega))
        (fun i hi ↦ htail i (by omega)) (fun i hi ↦ hE i (by omega))
        (fun i hi ↦ hdrift i (by omega)) hYpre hnearpre
      refine ⟨N, hN, hoverlap, ?_, ?_⟩
      · have h := matrix_range_transport (M (n + 1) + E (n + 1)) hrange hrange_last
        simpa only [Matrix.reverseProd_succ, Matrix.mul_assoc] using h
      · rw [Matrix.reverseProd_succ, Matrix.mul_assoc]
        have h := frame_image_norm_le (M (n + 1) + E (n + 1)) hYpre hrange
        have hc : 0 ≤ (noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2) :=
          (div_pos (add_pos_of_nonneg_of_pos hreg.noise_nonneg hreg.budget_pos)
            hreg.sqrt_combined_pos).le
        have hprod := mul_le_mul hbound_last hbound (Matrix.spectralNorm_nonneg _) hc
        exact (h.trans hprod).trans_eq (pow_succ' _ _).symm

/-- Step 2 of Theorem 20: a nearby initial signal frame generates an actual
orthonormal terminal frame with the same product range, distance at most `ε`,
and the multiplicative signal floor on every coefficient vector. -/
theorem forward_signal_product {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η)
    {W₀ : Matrix (Fin p) (Fin k) ℝ} (hW₀ : W₀.IsOrthonormalCols)
    (hstart : Matrix.spectralNorm
      (Matrix.topCols k hkp.le (Q 0) * (Matrix.topCols k hkp.le (Q 0))ᵀ - W₀ * W₀ᵀ) ≤ ε + η) :
    ∃ W : Matrix (Fin p) (Fin k) ℝ, W.IsOrthonormalCols ∧
      LinearMap.range W.toEuclideanLin =
        LinearMap.range (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).toEuclideanLin ∧
      Matrix.spectralNorm
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ - W * Wᵀ) ≤ ε ∧
      ∀ z : EuclideanSpace ℝ (Fin k),
        (Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ) ^ (n + 1) * ‖z‖ ≤
          ‖(Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).toEuclideanLin z‖ := by
  induction n with
  | zero =>
      obtain ⟨hfloor, W, hW, hrange, hdist⟩ := signal_amplification hk hkp
        (hQ 0 le_rfl) hW₀ hreg (hgap 0 le_rfl) (htail 0 le_rfl) (hE 0 le_rfl) hstart
      refine ⟨W, hW, ?_, hdist, ?_⟩
      · simpa only [Nat.zero_add, Matrix.reverseProd_one] using hrange
      · intro z
        simpa only [Nat.zero_add, Matrix.reverseProd_one, pow_one] using
          (mul_le_mul_of_nonneg_right hfloor (norm_nonneg z)).trans
            (Matrix.singularValue_min_mul_norm_le_norm_apply hk ((M 0 + E 0) * W₀) z)
  | succ n ih =>
      obtain ⟨Wpre, hWpre, hrange_pre, hdist_pre, hstretch_pre⟩ := ih
        (fun i hi ↦ hQ i (by omega)) (fun i hi ↦ hgap i (by omega))
        (fun i hi ↦ htail i (by omega)) (fun i hi ↦ hE i (by omega))
        (fun i hi ↦ hdrift i (by omega))
      have hQprev := hQ n (by omega)
      have hQlast := hQ (n + 1) le_rfl
      have hUprev := Matrix.topCols_isOrthonormalCols k hkp.le hQprev.mem_orthogonalGroup
      have hUlast := Matrix.topCols_isOrthonormalCols k hkp.le hQlast.mem_orthogonalGroup
      have hUplast := Matrix.complCols_isOrthonormalCols k hkp.le hQlast.mem_orthogonalGroup
      have hsumlast := Matrix.topCols_mul_transpose_add_complCols k hkp.le
        hQlast.mem_orthogonalGroup
      have hcross := Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
        hUprev hUlast hUplast hsumlast
      have hprojector : Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q (n + 1)) * (Matrix.topCols k hkp.le (Q (n + 1)))ᵀ -
            Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ) ≤ η := by
        rw [Matrix.spectralNorm_sub_rev]
        exact hcross.trans_le (hdrift n le_rfl)
      have hnear : Matrix.spectralNorm
          (Matrix.topCols k hkp.le (Q (n + 1)) * (Matrix.topCols k hkp.le (Q (n + 1)))ᵀ -
            Wpre * Wpreᵀ) ≤ ε + η := by
        have h := (projector_distance_triangle _ _ Wpre).trans
          (add_le_add hprojector hdist_pre)
        linarith
      obtain ⟨hfloor, W, hW, hrange, hdist⟩ := signal_amplification hk hkp hQlast hWpre
        hreg (hgap (n + 1) le_rfl) (htail (n + 1) le_rfl) (hE (n + 1) le_rfl) hnear
      refine ⟨W, hW, ?_, hdist, ?_⟩
      · have h := hrange.trans (matrix_range_mul_eq (M (n + 1) + E (n + 1)) hrange_pre)
        simpa only [Matrix.reverseProd_succ, Matrix.mul_assoc] using h
      · intro z
        have hmem :
            (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).toEuclideanLin z ∈
              LinearMap.range Wpre.toEuclideanLin := by
          rw [hrange_pre]
          exact ⟨z, rfl⟩
        have hblock := frame_image_lower_bound hk (M (n + 1) + E (n + 1)) hWpre hfloor hmem
        have hprev := mul_le_mul_of_nonneg_left (hstretch_pre z) (signal_floor_pos hreg).le
        rw [Matrix.reverseProd_succ, Matrix.mul_assoc, euclidean_mul_apply,
          pow_succ', mul_assoc]
        exact hprev.trans hblock

/-- The coefficientwise signal product floor implies the source's actual
smallest-singular-value product bound. -/
theorem signal_product_singularValue_lower {p k : ℕ} (hk : 0 < k)
    (P : Matrix (Fin p) (Fin p) ℝ) (W₀ : Matrix (Fin p) (Fin k) ℝ) (f : ℝ) (L : ℕ)
    (hstretch : ∀ z : EuclideanSpace ℝ (Fin k), f ^ L * ‖z‖ ≤ ‖(P * W₀).toEuclideanLin z‖) :
    f ^ L ≤ (P * W₀).singularValue (k - 1) :=
  singularValue_lower_of_norm_apply hk (P * W₀) hstretch

/-- The two co-moving frames in Theorem 20 exist jointly, starting as orthogonal
complements. Their true product ranges give the terminal signal approximation
and trailing-space inclusion, together with the complementary geometric bounds. -/
theorem two_frame_product_bounds {p k : ℕ} (hk : 0 < k) (hkp : k < p)
    (M Q E : ℕ → Matrix (Fin p) (Fin p) ℝ) (d : ℕ → Fin p → ℝ)
    {δ noise Λ ε η : ℝ} (hreg : AmplificationRegime δ noise Λ ε η) (n : ℕ)
    (hQ : ∀ i ≤ n, Matrix.IsAbsSortedEigendecomp (M i) (Q i) (d i))
    (hgap : ∀ i ≤ n, δ + noise ≤ (M i).singularValue (k - 1))
    (htail : ∀ i ≤ n, (M i).singularValue k = noise)
    (hE : ∀ i ≤ n, Matrix.spectralNorm (E i) ≤ Λ)
    (hdrift : ∀ i, i + 1 ≤ n → Matrix.spectralNorm
      ((Matrix.complCols k hkp.le (Q (i + 1)))ᵀ * Matrix.topCols k hkp.le (Q i)) ≤ η) :
    ∃ (N : Matrix (Fin p) (Fin (p - k)) ℝ) (W₀ W : Matrix (Fin p) (Fin k) ℝ),
      N.IsOrthonormalCols ∧ W₀.IsOrthonormalCols ∧ W.IsOrthonormalCols ∧
      W₀ᵀ * N = 0 ∧ W₀ * W₀ᵀ + N * Nᵀ = 1 ∧
      LinearMap.range W.toEuclideanLin =
        LinearMap.range (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).toEuclideanLin ∧
      Matrix.spectralNorm
        (Matrix.topCols k hkp.le (Q n) * (Matrix.topCols k hkp.le (Q n))ᵀ - W * Wᵀ) ≤ ε ∧
      Matrix.spectralNorm (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * N) ≤
        ((noise + Λ) / Real.sqrt (1 - (ε + η) ^ 2)) ^ (n + 1) ∧
      (Real.sqrt (1 - (ε + η) ^ 2) * (δ + noise) - Λ) ^ (n + 1) ≤
        (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * W₀).singularValue (k - 1) ∧
      LinearMap.range (Matrix.reverseProd (fun i ↦ M i + E i) (n + 1) * N).toEuclideanLin ≤
        LinearMap.range (Matrix.complCols k hkp.le (Q n)).toEuclideanLin := by
  have hQlast := hQ n le_rfl
  have hY := Matrix.complCols_isOrthonormalCols k hkp.le hQlast.mem_orthogonalGroup
  have hnear : Matrix.spectralNorm
      ((Matrix.topCols k hkp.le (Q n))ᵀ * Matrix.complCols k hkp.le (Q n)) ≤ ε + η := by
    rw [Matrix.topCols_transpose_mul_complCols k hkp.le hQlast.mem_orthogonalGroup,
      Matrix.spectralNorm_zero]
    exact (add_pos_of_pos_of_nonneg hreg.epsilon_pos hreg.eta_nonneg).le
  obtain ⟨N, hN, hoverlap, hNrange, hNbound⟩ :=
    backward_complement_product hk hkp M Q E d hreg n hQ hgap htail hE hdrift hY hnear
  have hNcomp := Matrix.exists_isOrthonormalCols_compl hN
  have hdim : p - (p - k) = k := by omega
  rw [hdim] at hNcomp
  obtain ⟨W₀, hW₀, hNW, hNsum⟩ := hNcomp
  have hWsum : W₀ * W₀ᵀ + N * Nᵀ = 1 := by rw [add_comm]; exact hNsum
  have hWN : W₀ᵀ * N = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose hNW
  have hQfirst := hQ 0 (Nat.zero_le n)
  have hUfirst := Matrix.topCols_isOrthonormalCols k hkp.le hQfirst.mem_orthogonalGroup
  have hcross := Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul
    hUfirst hW₀ hN hWsum
  have htranspose : Matrix.spectralNorm (Nᵀ * Matrix.topCols k hkp.le (Q 0)) =
      Matrix.spectralNorm ((Matrix.topCols k hkp.le (Q 0))ᵀ * N) := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      (Matrix.spectralNorm_transpose (Nᵀ * Matrix.topCols k hkp.le (Q 0))).symm
  have hstart : Matrix.spectralNorm
      (Matrix.topCols k hkp.le (Q 0) * (Matrix.topCols k hkp.le (Q 0))ᵀ - W₀ * W₀ᵀ) ≤ ε + η := by
    have h := hcross.trans_le (htranspose.trans_le hoverlap)
    linarith [hreg.eta_nonneg]
  obtain ⟨W, hW, hWrange, hWdist, hstretch⟩ :=
    forward_signal_product hk hkp M Q E d hreg n hQ hgap htail hE hdrift hW₀ hstart
  exact ⟨N, W₀, W, hN, hW₀, hW, hWN, hWsum, hWrange, hWdist, hNbound,
    signal_product_singularValue_lower hk _ W₀ _ (n + 1) hstretch, hNrange⟩

end

end

end Papers.arxiv_1902_03223
