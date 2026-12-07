module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Shmerkin, Han Yu, "On sets containing
   a unit distance in every direction", arXiv:1912.01523, https://arxiv.org/abs/1912.01523v3.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_01523.UpperBoxConstruction

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Exact Box-Counting Dimensions of the Planar $3 / 4$ Dipole Kakeya Construction

This module formalizes the box-counting dimension calculation from Section 4.3 of Pablo Shmerkin
and Han Yu, *On sets containing a unit distance in every direction* (`arXiv:1912.01523`, Discrete
Analysis 2021:5, DOI `10.19086/da.22058`), proving that for every unit-circle arc $E$ with
$0 < E.\mathrm{arcLen} \le \pi / 2$, the compact limit set $F(E) = \mathrm{arcLimitSet}\, E$ has
both upper and lower box-counting dimensions equal to $3 / 4$, and deducing the exact upper and
lower box-counting dimensions $3 / 4$ for `upperBoxBaseSet` and `upperBoxDipoleSet`, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1912_01523.upperBoxDim_arcLimitSet`,
  `Papers.arxiv_1912_01523.lowerBoxDim_arcLimitSet`: exact evaluations
  $\overline{\dim}_{\mathrm{B}}(F(E)) = \underline{\dim}_{\mathrm{B}}(F(E)) = 3 / 4$ for any arc
  $E$ with $0 < E.\mathrm{arcLen} \le \pi / 2$.
- `Papers.arxiv_1912_01523.upperBoxDim_upperBoxBaseSet`,
  `Papers.arxiv_1912_01523.lowerBoxDim_upperBoxBaseSet`: exact evaluations
  $\overline{\dim}_{\mathrm{B}}(F) = \underline{\dim}_{\mathrm{B}}(F) = 3 / 4$ for the base union
  $F = F(E_0) \cup F(E_1) \cup F(E_2)$.
- `Papers.arxiv_1912_01523.upperBoxDim_upperBoxDipoleSet`,
  `Papers.arxiv_1912_01523.lowerBoxDim_upperBoxDipoleSet`: exact evaluations
  $\overline{\dim}_{\mathrm{B}}(K) = \underline{\dim}_{\mathrm{B}}(K) = 3 / 4$ for the planar
  dipole Kakeya set $K = F \cup R_{\pi / 2}(F) \in \mathcal{DK}_2$.

## Source correspondence

- Section 1 (, part 3 remark and ) and Section 4.3 (`A construction
  with upper box dimension equal to 3/4`, lines 520–533 of `shmerkin2021.tex`).

## Formalization Notes

None.
-/

public section

open Bornology Filter Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_1912_01523

private abbrev ESpace2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Chord Identities, Path Slicing, and Tangent-Cantor Approximation -/

section TangentCantorApproximation

private lemma rotPiHalf_circlePoint (θ : ℝ) :
    rotPiHalf (circlePoint θ) = circlePoint (θ + Real.pi / 2) := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma norm_rotPiHalf_circlePoint (θ : ℝ) : ‖rotPiHalf (circlePoint θ)‖ = 1 := by
  rw [rotPiHalf_circlePoint, norm_circlePoint]

private lemma norm_rotPiHalf_circlePoint_sub_le (θ φ : ℝ) :
    ‖rotPiHalf (circlePoint θ) - rotPiHalf (circlePoint φ)‖ ≤ |θ - φ| := by
  rw [← dist_eq_norm, isometry_rotPiHalf.dist_eq]
  exact dist_circlePoint_le θ φ

private lemma inner_rotPiHalf_circlePoint (φ₀ φ₁ : ℝ) :
    ⟪rotPiHalf (circlePoint φ₀), circlePoint φ₁⟫_ℝ = Real.sin (φ₁ - φ₀) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change ⟪(rotPiHalf (circlePoint φ₀)).ofLp 0, (circlePoint φ₁).ofLp 0⟫_ℝ +
    ⟪(rotPiHalf (circlePoint φ₀)).ofLp 1, (circlePoint φ₁).ofLp 1⟫_ℝ = Real.sin (φ₁ - φ₀)
  simp only [rotPiHalf_apply_zero, rotPiHalf_apply_one, circlePoint_apply_zero,
    circlePoint_apply_one, RCLike.inner_apply, conj_trivial, Real.sin_sub]
  ring

private lemma inner_rotPiHalf_circlePoint_self (φ : ℝ) :
    ⟪rotPiHalf (circlePoint φ), circlePoint φ⟫_ℝ = 0 := by
  rw [inner_rotPiHalf_circlePoint, sub_self, Real.sin_zero]

private lemma circlePoint_sub_circlePoint (φ₁ φ₂ : ℝ) :
    circlePoint φ₁ - circlePoint φ₂ =
      (2 * Real.sin ((φ₁ - φ₂) / 2)) • rotPiHalf (circlePoint ((φ₁ + φ₂) / 2)) := by
  let μ := (φ₁ + φ₂) / 2
  let δ := (φ₁ - φ₂) / 2
  have h1 : φ₁ = μ + δ := by dsimp [μ, δ]; ring
  have h2 : φ₂ = μ - δ := by dsimp [μ, δ]; ring
  ext i
  fin_cases i
  · change (circlePoint φ₁).ofLp 0 - (circlePoint φ₂).ofLp 0 =
      2 * Real.sin δ * (rotPiHalf (circlePoint μ)).ofLp 0
    simp only [circlePoint_apply_zero, circlePoint_apply_one, rotPiHalf_apply_zero]
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  · change (circlePoint φ₁).ofLp 1 - (circlePoint φ₂).ofLp 1 =
      2 * Real.sin δ * (rotPiHalf (circlePoint μ)).ofLp 1
    simp only [circlePoint_apply_zero, circlePoint_apply_one, rotPiHalf_apply_one]
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

private def childSign (i : Fin 4) : ℝ :=
  if i.val < 2 then -1 else 1

private noncomputable def childTangentAngle (B : UnitArc) (i : Fin 4) : ℝ :=
  B.startAngle + (if i.val < 2 then 3 else 5) * B.arcLen / 8

private lemma abs_childSign (i : Fin 4) : |childSign i| = 1 := by
  fin_cases i <;> simp [childSign]

private lemma childTangentAngle_mem_Icc {B : UnitArc} (hB : 0 ≤ B.arcLen) (i : Fin 4) :
    childTangentAngle B i ∈ Set.Icc B.startAngle (B.startAngle + B.arcLen) := by
  fin_cases i <;>
  · simp only [childTangentAngle, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith

private lemma child_midpoint_sub_midpoint (B : UnitArc) (i : Fin 4) :
    (B.child i).midpoint - B.midpoint =
      (childSign i * (2 * Real.sin (B.arcLen / 8))) •
        rotPiHalf (circlePoint (childTangentAngle B i)) := by
  have hq1 : B.quarterPoint1 - B.midpoint =
      ((-1 : ℝ) * (2 * Real.sin (B.arcLen / 8))) •
        rotPiHalf (circlePoint (B.startAngle + 3 * B.arcLen / 8)) := by
    rw [UnitArc.quarterPoint1_def, UnitArc.midpoint_def, add_sub_add_left_eq_sub,
      circlePoint_sub_circlePoint,
      show (B.startAngle + B.arcLen / 4 - (B.startAngle + B.arcLen / 2)) / 2 =
        -(B.arcLen / 8) by ring,
      show (B.startAngle + B.arcLen / 4 + (B.startAngle + B.arcLen / 2)) / 2 =
        B.startAngle + 3 * B.arcLen / 8 by ring,
      Real.sin_neg]
    congr 1
    ring
  have hq2 : B.quarterPoint2 - B.midpoint =
      ((1 : ℝ) * (2 * Real.sin (B.arcLen / 8))) •
        rotPiHalf (circlePoint (B.startAngle + 5 * B.arcLen / 8)) := by
    rw [UnitArc.quarterPoint2_def, UnitArc.midpoint_def, add_sub_add_left_eq_sub,
      circlePoint_sub_circlePoint,
      show (B.startAngle + 3 * B.arcLen / 4 - (B.startAngle + B.arcLen / 2)) / 2 =
        B.arcLen / 8 by ring,
      show (B.startAngle + 3 * B.arcLen / 4 + (B.startAngle + B.arcLen / 2)) / 2 =
        B.startAngle + 5 * B.arcLen / 8 by ring,
      one_mul]
  fin_cases i
  · simpa [childSign, childTangentAngle] using hq1
  · simpa [childSign, childTangentAngle] using hq1
  · simpa [childSign, childTangentAngle] using hq2
  · simpa [childSign, childTangentAngle] using hq2

private lemma two_mul_abs_sin_div_eight_le {η : ℝ} (hη : 0 ≤ η) :
    2 * |Real.sin (η / 8)| ≤ η / 4 := by
  have h := Real.abs_sin_le_abs (x := η / 8)
  have habs : |η / 8| = η / 8 := abs_of_nonneg (by positivity)
  rw [habs] at h
  linarith

private lemma dist_child_midpoint_le {B : UnitArc} (hB : 0 ≤ B.arcLen) (i : Fin 4) :
    dist (B.child i).midpoint B.midpoint ≤ B.arcLen / 4 := by
  rw [dist_eq_norm, child_midpoint_sub_midpoint, norm_smul, norm_rotPiHalf_circlePoint, mul_one,
    Real.norm_eq_abs, abs_mul, abs_childSign, one_mul, abs_mul, abs_of_pos zero_lt_two]
  exact two_mul_abs_sin_div_eight_le hB

private lemma dist_descendant_midpoint_le :
    ∀ (r : ℕ) {B : UnitArc}, 0 ≤ B.arcLen → ∀ τ : Fin r → Fin 4,
      dist (B.descendant r τ).midpoint B.midpoint ≤ B.arcLen / 3
  | 0, B, hB, _ => by
    rw [UnitArc.descendant_zero, dist_self]
    positivity
  | r + 1, B, hB, τ => by
    rw [UnitArc.descendant_succ]
    have hc : 0 ≤ (B.child (τ 0)).arcLen := by
      rw [UnitArc.child_arcLen]
      positivity
    have h1 := dist_descendant_midpoint_le r hc (Fin.tail τ)
    rw [UnitArc.child_arcLen] at h1
    have h2 := dist_child_midpoint_le hB (τ 0)
    linarith [dist_triangle ((B.child (τ 0)).descendant r (Fin.tail τ)).midpoint
      (B.child (τ 0)).midpoint B.midpoint]

private def takePath {k : ℕ} (m : ℕ) (hm : m ≤ k) (σ : Fin k → Fin 4) : Fin m → Fin 4 :=
  fun i ↦ σ ⟨i.val, i.isLt.trans_le hm⟩

private def dropPath {k : ℕ} (m r : ℕ) (hmr : m + r = k) (σ : Fin k → Fin 4) : Fin r → Fin 4 :=
  fun i ↦ σ ⟨m + i.val, by omega⟩

private lemma descendant_eq_descendant_drop :
    ∀ (m : ℕ) {r k : ℕ} (hmr : m + r = k) (E : UnitArc) (σ : Fin k → Fin 4),
      E.descendant k σ =
        (E.descendant m (takePath m (by omega) σ)).descendant r (dropPath m r hmr σ)
  | 0, r, k, hmr, E, σ => by
    rw [zero_add] at hmr
    subst hmr
    rw [UnitArc.descendant_zero]
    congr 1
    ext ⟨i, hi⟩
    simp [dropPath]
  | m + 1, _, 0, hmr, _, _ => by omega
  | m + 1, r, k + 1, hmr, E, σ => by
    have hmr' : m + r = k := by omega
    rw [UnitArc.descendant_succ, UnitArc.descendant_succ]
    have h0 : takePath (m + 1) (by omega) σ 0 = σ 0 := rfl
    have htail : Fin.tail (takePath (m + 1) (by omega) σ) =
        takePath m (by omega) (Fin.tail σ) := by
      ext i
      rfl
    have hdrop : dropPath (m + 1) r hmr σ = dropPath m r hmr' (Fin.tail σ) := by
      funext ⟨i, hi⟩
      simp only [dropPath, Fin.tail]
      refine congrArg σ (Fin.ext ?_)
      change m + 1 + i = (m + i) + 1
      omega
    rw [h0, htail, hdrop]
    exact descendant_eq_descendant_drop m hmr' (E.child (σ 0)) (Fin.tail σ)

private lemma descendant_quarterPoint1_eq_snoc_midpoint (B : UnitArc) (t : ℕ)
    (τ : Fin t → Fin 4) :
    (B.descendant t τ).quarterPoint1 = (B.descendant (t + 1) (Fin.snoc τ 0)).midpoint := by
  rw [UnitArc.descendant_succ_last, Fin.init_snoc, Fin.snoc_last, UnitArc.child_zero_midpoint]

private lemma descendant_quarterPoint2_eq_snoc_midpoint (B : UnitArc) (t : ℕ)
    (τ : Fin t → Fin 4) :
    (B.descendant t τ).quarterPoint2 = (B.descendant (t + 1) (Fin.snoc τ 2)).midpoint := by
  rw [UnitArc.descendant_succ_last, Fin.init_snoc, Fin.snoc_last, UnitArc.child_two_midpoint]

private lemma dist_arcTreePoints_midpoint_le {B : UnitArc} (hB : 0 ≤ B.arcLen) {x : ESpace2}
    (hx : x ∈ arcTreePoints B) :
    dist x B.midpoint ≤ B.arcLen / 3 := by
  rw [arcTreePoints_def] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨t, τ, rfl | rfl⟩
  · rw [descendant_quarterPoint1_eq_snoc_midpoint]
    exact dist_descendant_midpoint_le (t + 1) hB (Fin.snoc τ 0)
  · rw [descendant_quarterPoint2_eq_snoc_midpoint]
    exact dist_descendant_midpoint_le (t + 1) hB (Fin.snoc τ 2)

private noncomputable def cantorOffset (η : ℝ) : ∀ r : ℕ, (Fin r → Bool) → ℝ
  | 0, _ => 0
  | r + 1, w =>
      (if w 0 then 1 else -1) * (2 * Real.sin (η / 8)) + cantorOffset (η / 4) r (Fin.tail w)

private def pathSigns {r : ℕ} (τ : Fin r → Fin 4) : Fin r → Bool :=
  fun s ↦ decide (2 ≤ (τ s).val)

private lemma decide_two_le_eq_childSign (j : Fin 4) :
    (if decide (2 ≤ j.val) then (1 : ℝ) else -1) = childSign j := by
  fin_cases j <;> simp [childSign]

private lemma abs_cantorOffset_le :
    ∀ (r : ℕ) {η : ℝ}, 0 ≤ η → ∀ w : Fin r → Bool, |cantorOffset η r w| ≤ η / 3
  | 0, η, hη, _ => by
    simp only [cantorOffset, abs_zero]
    positivity
  | r + 1, η, hη, w => by
    simp only [cantorOffset]
    have h1 : |(if w 0 then (1 : ℝ) else -1) * (2 * Real.sin (η / 8))| ≤ η / 4 := by
      rw [abs_mul, show |(if w 0 then (1 : ℝ) else -1)| = 1 by cases w 0 <;> simp, one_mul,
        abs_mul, abs_of_pos zero_lt_two]
      exact two_mul_abs_sin_div_eight_le hη
    have h2 := abs_cantorOffset_le r (by positivity : 0 ≤ η / 4) (Fin.tail w)
    linarith [abs_add_le ((if w 0 then (1 : ℝ) else -1) * (2 * Real.sin (η / 8)))
      (cantorOffset (η / 4) r (Fin.tail w))]

private lemma child_interval_subset {B : UnitArc} (hB : 0 ≤ B.arcLen) (i : Fin 4) :
    Set.Icc (B.child i).startAngle ((B.child i).startAngle + (B.child i).arcLen) ⊆
      Set.Icc B.startAngle (B.startAngle + B.arcLen) := by
  intro φ hφ
  have hb := UnitArc.descendant_startAngle_bounds hB 1 (fun _ ↦ i)
  simp only [UnitArc.descendant_succ, UnitArc.descendant_zero] at hb
  exact ⟨hb.1.trans hφ.1, hφ.2.trans hb.2⟩

private lemma norm_descendant_midpoint_sub_cantorOffset_le :
    ∀ (r : ℕ) {B : UnitArc} (_ : 0 ≤ B.arcLen) {φ_ref M : ℝ}
      (_ : ∀ φ ∈ Set.Icc B.startAngle (B.startAngle + B.arcLen), |φ - φ_ref| ≤ M)
      (τ : Fin r → Fin 4),
      ‖(B.descendant r τ).midpoint -
          (B.midpoint +
            cantorOffset B.arcLen r (pathSigns τ) • rotPiHalf (circlePoint φ_ref))‖ ≤
        M * B.arcLen / 3
  | 0, B, hB, φ_ref, M, hM, _ => by
    have hM0 : 0 ≤ M :=
      (abs_nonneg _).trans (hM B.startAngle ⟨le_rfl, by linarith⟩)
    simp only [UnitArc.descendant_zero, cantorOffset, zero_smul, add_zero, sub_self, norm_zero]
    positivity
  | r + 1, B, hB, φ_ref, M, hM, τ => by
    let i := τ 0
    let v := rotPiHalf (circlePoint φ_ref)
    have hc_len : 0 ≤ (B.child i).arcLen := by
      rw [UnitArc.child_arcLen]
      positivity
    have hc_M : ∀ φ ∈ Set.Icc (B.child i).startAngle
        ((B.child i).startAngle + (B.child i).arcLen), |φ - φ_ref| ≤ M :=
      fun φ hφ ↦ hM φ (child_interval_subset hB i hφ)
    have ih := norm_descendant_midpoint_sub_cantorOffset_le r hc_len hc_M (Fin.tail τ)
    rw [UnitArc.child_arcLen] at ih
    have hsgn : (if pathSigns τ 0 then (1 : ℝ) else -1) = childSign i :=
      decide_two_le_eq_childSign i
    have htail : Fin.tail (pathSigns τ) = pathSigns (Fin.tail τ) := by
      ext s
      rfl
    have hdecomp :
        (B.descendant (r + 1) τ).midpoint -
            (B.midpoint + cantorOffset B.arcLen (r + 1) (pathSigns τ) • v) =
          (((B.child i).descendant r (Fin.tail τ)).midpoint -
              ((B.child i).midpoint + cantorOffset (B.arcLen / 4) r (pathSigns (Fin.tail τ)) • v)) +
            (((B.child i).midpoint - B.midpoint) -
              (childSign i * (2 * Real.sin (B.arcLen / 8))) • v) := by
      rw [UnitArc.descendant_succ]
      simp only [cantorOffset, hsgn, htail, add_smul]
      abel
    have hstep :
        ‖((B.child i).midpoint - B.midpoint) -
            (childSign i * (2 * Real.sin (B.arcLen / 8))) • v‖ ≤ M * B.arcLen / 4 := by
      rw [child_midpoint_sub_midpoint, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_childSign, one_mul, abs_mul, abs_of_pos zero_lt_two]
      have hsin := two_mul_abs_sin_div_eight_le hB
      have hang : ‖rotPiHalf (circlePoint (childTangentAngle B i)) - v‖ ≤ M :=
        (norm_rotPiHalf_circlePoint_sub_le _ _).trans
          (hM (childTangentAngle B i) (childTangentAngle_mem_Icc hB i))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hang
      nlinarith [norm_nonneg (rotPiHalf (circlePoint (childTangentAngle B i)) - v)]
    rw [hdecomp]
    linarith [norm_add_le
      (((B.child i).descendant r (Fin.tail τ)).midpoint -
        ((B.child i).midpoint + cantorOffset (B.arcLen / 4) r (pathSigns (Fin.tail τ)) • v))
      (((B.child i).midpoint - B.midpoint) -
        (childSign i * (2 * Real.sin (B.arcLen / 8))) • v)]

private noncomputable def cantorCenter (B : UnitArc) (r : ℕ) (w : Fin r → Bool) : ESpace2 :=
  B.midpoint +
    cantorOffset B.arcLen r w • rotPiHalf (circlePoint (B.startAngle + B.arcLen / 2))

private lemma dist_descendant_midpoint_cantorCenter_le {B : UnitArc} (hB : 0 ≤ B.arcLen)
    (r : ℕ) (τ : Fin r → Fin 4) :
    dist (B.descendant r τ).midpoint (cantorCenter B r (pathSigns τ)) ≤ B.arcLen ^ 2 / 6 := by
  rw [dist_eq_norm, cantorCenter]
  have h := norm_descendant_midpoint_sub_cantorOffset_le r hB
    (φ_ref := B.startAngle + B.arcLen / 2) (M := B.arcLen / 2)
    (fun φ hφ ↦ abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩) τ
  linarith [show (B.arcLen / 2) * B.arcLen / 3 = B.arcLen ^ 2 / 6 by ring]

end TangentCantorApproximation

/-! ### 2. Upper Box-Counting Dimension Bound $\overline{\dim}_{\mathrm{B}}(F(E)) \le 3 / 4$ -/

section UpperBound

private lemma nat_le_four_pow : ∀ n : ℕ, n ≤ 4 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by omega)
    have ih := nat_le_four_pow n
    calc
      n + 1 ≤ 4 ^ n + 1 := by omega
      _ ≤ 4 ^ (n + 1) := by rw [pow_succ]; omega

private lemma exists_four_pow_ge (R : ℝ) : ∃ N : ℕ, R ≤ (4 : ℝ) ^ N := by
  refine ⟨⌈R⌉₊, (Nat.le_ceil R).trans ?_⟩
  exact_mod_cast nat_le_four_pow ⌈R⌉₊

private lemma sum_two_mul_four_pow_le :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, 2 * 4 ^ j) ≤ 2 * 4 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_two_mul_four_pow_le m
    omega

private lemma sum_two_pow_range_succ_le :
    ∀ n : ℕ, (∑ r ∈ Finset.range (n + 1), 2 ^ r) ≤ 2 * 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_two_pow_range_succ_le n
    omega

private noncomputable def levelPoints (E : UnitArc) (j : ℕ) : Finset ESpace2 := by
  classical
  exact Finset.univ.biUnion fun σ : Fin j → Fin 4 ↦
    {(E.descendant j σ).quarterPoint1, (E.descendant j σ).quarterPoint2}

private lemma card_levelPoints_le (E : UnitArc) (j : ℕ) :
    (levelPoints E j).card ≤ 2 * 4 ^ j := by
  classical
  dsimp only [levelPoints]
  refine (Finset.card_biUnion_le.trans ?_)
  have hpair : ∀ σ : Fin j → Fin 4,
      ({(E.descendant j σ).quarterPoint1, (E.descendant j σ).quarterPoint2} :
        Finset ESpace2).card ≤ 2 :=
    fun σ ↦ (Finset.card_insert_le _ _).trans (by simp)
  refine (Finset.sum_le_sum fun σ _ ↦ hpair σ).trans ?_
  simp [mul_comm]

private noncomputable def cantorCenters (B : UnitArc) (n : ℕ) : Finset ESpace2 := by
  classical
  exact (Finset.range (n + 1)).biUnion fun r ↦ Finset.univ.image (cantorCenter B r)

private lemma card_cantorCenters_le (B : UnitArc) (n : ℕ) :
    (cantorCenters B n).card ≤ 2 * 2 ^ n := by
  classical
  dsimp only [cantorCenters]
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans (sum_two_pow_range_succ_le n)
  exact Finset.card_image_le.trans (by simp)

private lemma mem_cantorCenters (B : UnitArc) {n r : ℕ} (hr : r ≤ n) (w : Fin r → Bool) :
    cantorCenter B r w ∈ cantorCenters B n := by
  classical
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
    Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩

private lemma le_of_pow_four_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) :
    a ≤ b := by
  by_contra! hlt
  have hpow : b ^ 4 < a ^ 4 := pow_lt_pow_left₀ hlt hb (by omega)
  linarith

private lemma hasBoxScaling_arcTreePoints {E : UnitArc} (h0 : 0 ≤ E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) :
    Metric.HasBoxScaling 64 (3 / 4) (arcTreePoints E) := by
  classical
  have hbdd : Bornology.IsBounded (arcTreePoints E) :=
    (isCompact_arcLimitSet E h0).isBounded.subset
      (by rw [arcLimitSet_def]; exact subset_closure)
  refine ⟨hbdd, fun ε hε0 hε1 ↦ ?_⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  have hε_le_one : (ε : ℝ) ≤ 1 := hε1
  let R : ℝ := 8 / (ε : ℝ)
  have hR_ge : 8 ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ hε_pos]
    linarith
  have hex : ∃ N : ℕ, R ≤ (4 : ℝ) ^ N := exists_four_pow_ge R
  let k : ℕ := Nat.find hex
  have hk_ge : R ≤ (4 : ℝ) ^ k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hk_ge
    linarith
  have hk_lt : (4 : ℝ) ^ (k - 1) < R :=
    not_le.mp (Nat.find_min hex (by omega : k - 1 < k))
  have hk_le : (4 : ℝ) ^ k ≤ 32 * (ε : ℝ)⁻¹ := by
    have hpow : (4 : ℝ) ^ k = 4 * (4 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    dsimp only [R] at hk_lt
    rw [div_eq_mul_inv] at hk_lt
    linarith
  have hrad_le_half : 4 / (4 : ℝ) ^ k ≤ (ε : ℝ) / 2 := by
    dsimp only [R] at hk_ge
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    rw [div_le_iff₀ hε_pos] at hk_ge
    rw [div_le_div_iff₀ h4pos zero_lt_two]
    linarith
  let m : ℕ := k / 2
  have hm_le : m ≤ k := Nat.div_le_self k 2
  let D_early : Finset ESpace2 := (Finset.range m).biUnion (levelPoints E)
  let D_late : Finset ESpace2 :=
    Finset.univ.biUnion fun σ₀ : Fin m → Fin 4 ↦
      cantorCenters (E.descendant m σ₀) (k - m)
  let D : Finset ESpace2 := D_early ∪ D_late
  have hE_two : E.arcLen ≤ 2 := hle.trans (by linarith [Real.pi_lt_four])
  have hcov_pts : ∀ z ∈ arcTreePoints E, ∃ q ∈ D, dist z q ≤ (ε : ℝ) / 2 := by
    rw [arcTreePoints_def]
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨j, σ, hzσ⟩
    by_cases hjm : j < m
    · refine ⟨z, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjm,
        Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, ?_⟩⟩), ?_⟩
      · simpa using hzσ
      · rw [dist_self]
        positivity
    · have hmj : m ≤ j := Nat.le_of_not_lt hjm
      let σ₀ : Fin m → Fin 4 := takePath m hmj σ
      let B : UnitArc := E.descendant m σ₀
      let t : ℕ := j - m
      have hmt : m + t = j := by omega
      let τ : Fin t → Fin 4 := dropPath m t hmt σ
      have hdesc : E.descendant j σ = B.descendant t τ :=
        descendant_eq_descendant_drop m hmt E σ
      rw [hdesc] at hzσ
      have hB_nonneg : 0 ≤ B.arcLen := by
        rw [UnitArc.descendant_arcLen]
        positivity
      have hB_le : B.arcLen ≤ 2 / (4 : ℝ) ^ m := by
        rw [UnitArc.descendant_arcLen]
        exact div_le_div_of_nonneg_right hE_two (by positivity)
      have h4k_le : (4 : ℝ) ^ k ≤ 4 * (4 : ℝ) ^ (2 * m) := by
        have hk2m : k ≤ 2 * m + 1 := by omega
        calc
          (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (2 * m + 1) :=
            pow_le_pow_right₀ (by norm_num) hk2m
          _ = 4 * (4 : ℝ) ^ (2 * m) := by rw [pow_succ']
      have hB_sq : B.arcLen ^ 2 / 6 ≤ (8 / 3) / (4 : ℝ) ^ k := by
        have hsq : B.arcLen ^ 2 ≤ 4 / (4 : ℝ) ^ (2 * m) := by
          have h1 : B.arcLen ^ 2 ≤ (2 / (4 : ℝ) ^ m) ^ 2 :=
            pow_le_pow_left₀ hB_nonneg hB_le 2
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul, mul_comm m 2] at h1
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have h4mpos : (0 : ℝ) < (4 : ℝ) ^ (2 * m) := by positivity
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 6) h4pos]
        rw [le_div_iff₀ h4mpos] at hsq
        nlinarith
      by_cases htk : t < k - m
      · have hmid : ∃ τ' : Fin (t + 1) → Fin 4, z = (B.descendant (t + 1) τ').midpoint := by
          rcases hzσ with rfl | rfl
          · exact ⟨Fin.snoc τ 0, descendant_quarterPoint1_eq_snoc_midpoint B t τ⟩
          · exact ⟨Fin.snoc τ 2, descendant_quarterPoint2_eq_snoc_midpoint B t τ⟩
        rcases hmid with ⟨τ', rfl⟩
        refine ⟨cantorCenter B (t + 1) (pathSigns τ'),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ σ₀,
            mem_cantorCenters B (by omega : t + 1 ≤ k - m) (pathSigns τ')⟩), ?_⟩
        have hd := dist_descendant_midpoint_cantorCenter_le hB_nonneg (t + 1) τ'
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        have h83 : (8 / 3 : ℝ) / (4 : ℝ) ^ k ≤ 4 / (4 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (by norm_num) h4pos.le
        linarith
      · have hkt : k - m ≤ t := Nat.le_of_not_lt htk
        let τ₀ : Fin (k - m) → Fin 4 := takePath (k - m) hkt τ
        have hkt_add : (k - m) + (t - (k - m)) = t := by omega
        let τ₁ : Fin (t - (k - m)) → Fin 4 := dropPath (k - m) (t - (k - m)) hkt_add τ
        have hdesc2 : B.descendant t τ = (B.descendant (k - m) τ₀).descendant (t - (k - m)) τ₁ :=
          descendant_eq_descendant_drop (k - m) hkt_add B τ
        rw [hdesc2] at hzσ
        have hz_tree : z ∈ arcTreePoints (B.descendant (k - m) τ₀) := by
          rw [arcTreePoints_def]
          exact Set.mem_iUnion₂.mpr ⟨t - (k - m), τ₁, hzσ⟩
        have hsub_nonneg : 0 ≤ (B.descendant (k - m) τ₀).arcLen := by
          rw [UnitArc.descendant_arcLen]
          positivity
        have hd1 : dist z (B.descendant (k - m) τ₀).midpoint ≤ (2 / 3) / (4 : ℝ) ^ k := by
          have h := dist_arcTreePoints_midpoint_le hsub_nonneg hz_tree
          have hlen_eq : (B.descendant (k - m) τ₀).arcLen = E.arcLen / (4 : ℝ) ^ k := by
            rw [UnitArc.descendant_arcLen, UnitArc.descendant_arcLen, div_div, ← pow_add,
              Nat.add_sub_of_le hm_le]
          rw [hlen_eq] at h
          have h2 : E.arcLen / (4 : ℝ) ^ k / 3 ≤ (2 / 3) / (4 : ℝ) ^ k := by
            rw [div_right_comm]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          exact h.trans h2
        have hd2 := dist_descendant_midpoint_cantorCenter_le hB_nonneg (k - m) τ₀
        refine ⟨cantorCenter B (k - m) (pathSigns τ₀),
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ₀, Finset.mem_univ σ₀,
            mem_cantorCenters B le_rfl (pathSigns τ₀)⟩), ?_⟩
        have htri := dist_triangle z (B.descendant (k - m) τ₀).midpoint
          (cantorCenter B (k - m) (pathSigns τ₀))
        have h10 : (2 / 3 : ℝ) / (4 : ℝ) ^ k + (8 / 3) / (4 : ℝ) ^ k ≤ 4 / (4 : ℝ) ^ k := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
  have hD_card : D.card ≤ 4 * 2 ^ (k + m) := by
    have hearly : D_early.card ≤ 2 * 4 ^ m :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun j _ ↦ card_levelPoints_le E j).trans (sum_two_mul_four_pow_le m))
    have hlate : D_late.card ≤ 4 ^ m * (2 * 2 ^ (k - m)) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_sum fun σ₀ _ ↦
        card_cantorCenters_le (E.descendant m σ₀) (k - m)).trans ?_
      simp
    have h4m : 4 ^ m * 2 ^ (k - m) = 2 ^ (k + m) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add,
        show 2 * m + (k - m) = k + m by omega]
    have h1 : 1 ≤ 2 ^ (k - m) := Nat.one_le_pow (k - m) 2 (by omega)
    have hu : D.card ≤ D_early.card + D_late.card := Finset.card_union_le _ _
    nlinarith
  have hisCov : Metric.IsCover (ε / 2) (arcTreePoints E) (D : Set ESpace2) := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro z hz
    obtain ⟨q, hq, hzq⟩ := hcov_pts z hz
    exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_coe.mpr hq,
      Metric.mem_closedBall.mpr (by simpa using hzq)⟩
  have hcov_nat : Metric.coveringNumber ε (arcTreePoints E) ≤ D.card := by
    have h2 : 2 * (ε / 2) = ε := mul_div_cancel₀ ε two_ne_zero
    calc
      Metric.coveringNumber ε (arcTreePoints E)
        = Metric.coveringNumber (2 * (ε / 2)) (arcTreePoints E) := by rw [h2]
      _ ≤ Metric.externalCoveringNumber (ε / 2) (arcTreePoints E) :=
        Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ (D : Set ESpace2).encard := hisCov.externalCoveringNumber_le_encard
      _ = D.card := Set.encard_coe_eq_coe_finsetCard D
  have hcard_rpow : (D.card : ℝ≥0) ≤ 64 * ε⁻¹ ^ ((3 / 4 : ℝ≥0) : ℝ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hpow4 : ((2 : ℝ) ^ (k + m)) ^ 4 ≤ (16 * ((ε : ℝ)⁻¹) ^ (3 / 4 : ℝ)) ^ 4 := by
      have hkm : 4 * (k + m) ≤ 6 * k := by omega
      have hlhs : ((2 : ℝ) ^ (k + m)) ^ 4 ≤ ((4 : ℝ) ^ k) ^ 3 := by
        rw [← pow_mul, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by omega)
      have hcube : ((4 : ℝ) ^ k) ^ 3 ≤ 32 ^ 3 * ((ε : ℝ)⁻¹) ^ 3 := by
        have h := pow_le_pow_left₀ (by positivity) hk_le 3
        rwa [mul_pow] at h
      have hrhs : (16 * ((ε : ℝ)⁻¹) ^ (3 / 4 : ℝ)) ^ 4 = 16 ^ 4 * ((ε : ℝ)⁻¹) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (((ε : ℝ)⁻¹) ^ (3 / 4 : ℝ)) 4,
          ← Real.rpow_mul (by positivity), show (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) by norm_num,
          Real.rpow_natCast]
      rw [hrhs]
      have h32 : (32 : ℝ) ^ 3 ≤ (16 : ℝ) ^ 4 := by norm_num
      have hinv_pos : 0 ≤ ((ε : ℝ)⁻¹) ^ 3 := by positivity
      nlinarith
    have hbase := le_of_pow_four_le (by positivity) hpow4
    have hd_real : (D.card : ℝ) ≤ 4 * (2 : ℝ) ^ (k + m) := by exact_mod_cast hD_card
    linarith
  have hcov_enn : (Metric.coveringNumber ε (arcTreePoints E) : ℝ≥0∞) ≤ (D.card : ℝ≥0∞) := by
    simpa using ENat.toENNReal_mono hcov_nat
  exact hcov_enn.trans (by simpa using ENNReal.coe_le_coe.mpr hcard_rpow)

private lemma upperBoxDim_arcLimitSet_le {E : UnitArc} (h0 : 0 ≤ E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) :
    Metric.upperBoxDim (arcLimitSet E) ≤ (3 / 4 : ℝ≥0∞) := by
  rw [arcLimitSet_def, Metric.upperBoxDim_closure]
  refine (Metric.upperBoxDim_le_of_hasBoxScaling (hasBoxScaling_arcTreePoints h0 hle)).trans_eq ?_
  norm_num

end UpperBound

/-! ### 3. Lower Box-Counting Dimension Bound $3 / 4 \le \underline{\dim}_{\mathrm{B}}(F(E))$ -/

section LowerBound

private lemma dist_quarterPoints_ge {B : UnitArc} (hpos : 0 < B.arcLen)
    (hle : B.arcLen ≤ Real.pi / 2) :
    (9 / 20) * B.arcLen ≤ dist B.quarterPoint1 B.quarterPoint2 := by
  rw [UnitArc.quarterPoint1_def, UnitArc.quarterPoint2_def, dist_add_left, dist_circlePoint_eq,
    show (B.startAngle + B.arcLen / 4 - (B.startAngle + 3 * B.arcLen / 4)) / 2 =
      -(B.arcLen / 4) by ring,
    Real.sin_neg, abs_neg]
  have hx_pos : 0 < B.arcLen / 4 := by positivity
  have hx_le : B.arcLen / 4 ≤ 1 / 2 := by linarith [Real.pi_lt_four]
  have hcube := Real.sin_gt_sub_cube hx_pos
  have hx2 : (B.arcLen / 4) ^ 2 ≤ 1 / 4 := by nlinarith
  have hx3 : (B.arcLen / 4) ^ 3 ≤ (1 / 4) * (B.arcLen / 4) := by nlinarith
  have hsin_pos : 0 < Real.sin (B.arcLen / 4) := by linarith
  rw [abs_of_pos hsin_pos]
  linarith

private lemma caseA_half_separation {B : UnitArc} (hpos : 0 < B.arcLen)
    (hle : B.arcLen ≤ Real.pi / 2) {a b : Fin 4} (ha : a.val < 2) (hb : ¬ (b.val < 2))
    (r : ℕ) (τ_a τ_b : Fin r → Fin 4) :
    B.arcLen / 4 ≤
      dist ((B.child a).descendant r τ_a).midpoint ((B.child b).descendant r τ_b).midpoint := by
  have hma : (B.child a).midpoint = B.quarterPoint1 := by
    fin_cases a
    · exact B.child_zero_midpoint
    · exact B.child_one_midpoint
    · simp at ha
    · simp at ha
  have hmb : (B.child b).midpoint = B.quarterPoint2 := by
    fin_cases b
    · simp at hb
    · simp at hb
    · exact B.child_two_midpoint
    · exact B.child_three_midpoint
  have hca_len : 0 ≤ (B.child a).arcLen := by rw [UnitArc.child_arcLen]; positivity
  have hcb_len : 0 ≤ (B.child b).arcLen := by rw [UnitArc.child_arcLen]; positivity
  have hda := dist_descendant_midpoint_le r hca_len τ_a
  have hdb := dist_descendant_midpoint_le r hcb_len τ_b
  rw [UnitArc.child_arcLen, hma] at hda
  rw [UnitArc.child_arcLen, hmb] at hdb
  have hq := dist_quarterPoints_ge hpos hle
  have htri1 := dist_triangle B.quarterPoint1
    ((B.child a).descendant r τ_a).midpoint B.quarterPoint2
  have htri2 := dist_triangle ((B.child a).descendant r τ_a).midpoint
    ((B.child b).descendant r τ_b).midpoint B.quarterPoint2
  rw [dist_comm B.quarterPoint1 ((B.child a).descendant r τ_a).midpoint] at htri1
  linarith

private lemma child_angle_diff_childTangentAngle_le {B₀ : UnitArc} (h0 : 0 ≤ B₀.arcLen)
    (i₀ : Fin 4) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (B₀.child i₀).startAngle
      ((B₀.child i₀).startAngle + (B₀.child i₀).arcLen)) :
    |φ - childTangentAngle B₀ i₀| ≤ 3 * B₀.arcLen / 8 := by
  rw [UnitArc.child_startAngle, UnitArc.child_arcLen] at hφ
  dsimp only [childTangentAngle]
  fin_cases i₀ <;>
  · dsimp only [Fin.val_zero, Fin.val_one, Fin.isValue] at hφ ⊢
    push_cast at hφ ⊢
    exact abs_le.mpr ⟨by linarith [hφ.1, h0], by linarith [hφ.2, h0]⟩

private lemma sibling_midpoint_separation {B₀ B₁ : UnitArc} {η₁ : ℝ}
    (hpos : 0 < η₁) (hle : η₁ ≤ Real.pi / 8)
    (hmid : B₁.midpoint = B₀.midpoint) (hlen₀ : B₀.arcLen = η₁) (hlen₁ : B₁.arcLen = η₁)
    (hstart : B₁.startAngle = B₀.startAngle + η₁)
    (s : ℕ) (τ₀ τ₁ : Fin (s + 1) → Fin 4) :
    (1 / 32) * η₁ ^ 2 ≤
      dist (B₀.descendant (s + 1) τ₀).midpoint (B₁.descendant (s + 1) τ₁).midpoint := by
  let i₀ := τ₀ 0
  let i₁ := τ₁ 0
  let φ₀ := childTangentAngle B₀ i₀
  let φ₁ := childTangentAngle B₁ i₁
  let p := B₀.midpoint
  have hB₀_nonneg : 0 ≤ B₀.arcLen := hlen₀ ▸ hpos.le
  have hB₁_nonneg : 0 ≤ B₁.arcLen := hlen₁ ▸ hpos.le
  have hD₀_nonneg : 0 ≤ (B₀.child i₀).arcLen := by rw [UnitArc.child_arcLen]; positivity
  have hD₁_nonneg : 0 ≤ (B₁.child i₁).arcLen := by rw [UnitArc.child_arcLen]; positivity
  let c₀ : ℝ := childSign i₀ * (2 * Real.sin (η₁ / 8)) +
    cantorOffset (η₁ / 4) s (pathSigns (Fin.tail τ₀))
  let c₁ : ℝ := childSign i₁ * (2 * Real.sin (η₁ / 8)) +
    cantorOffset (η₁ / 4) s (pathSigns (Fin.tail τ₁))
  let q₀ := (B₀.descendant (s + 1) τ₀).midpoint
  let q₁ := (B₁.descendant (s + 1) τ₁).midpoint
  let err₀ := q₀ - (p + c₀ • rotPiHalf (circlePoint φ₀))
  let err₁ := q₁ - (p + c₁ • rotPiHalf (circlePoint φ₁))
  have herr₀ : ‖err₀‖ ≤ η₁ ^ 2 / 32 := by
    have heq : err₀ = ((B₀.child i₀).descendant s (Fin.tail τ₀)).midpoint -
        ((B₀.child i₀).midpoint +
          cantorOffset (η₁ / 4) s (pathSigns (Fin.tail τ₀)) • rotPiHalf (circlePoint φ₀)) := by
      have hm₀ := child_midpoint_sub_midpoint B₀ i₀
      rw [hlen₀] at hm₀
      dsimp only [err₀, q₀, p, c₀, φ₀]
      rw [UnitArc.descendant_succ, add_smul, sub_eq_iff_eq_add.mp hm₀]
      abel
    rw [heq]
    have hb := norm_descendant_midpoint_sub_cantorOffset_le s hD₀_nonneg
      (φ_ref := φ₀) (M := 3 * η₁ / 8)
      (fun φ hφ ↦ hlen₀ ▸ child_angle_diff_childTangentAngle_le hB₀_nonneg i₀ hφ) (Fin.tail τ₀)
    rw [UnitArc.child_arcLen, hlen₀] at hb
    linarith [show (3 * η₁ / 8) * (η₁ / 4) / 3 = η₁ ^ 2 / 32 by ring]
  have herr₁ : ‖err₁‖ ≤ η₁ ^ 2 / 32 := by
    have heq : err₁ = ((B₁.child i₁).descendant s (Fin.tail τ₁)).midpoint -
        ((B₁.child i₁).midpoint +
          cantorOffset (η₁ / 4) s (pathSigns (Fin.tail τ₁)) • rotPiHalf (circlePoint φ₁)) := by
      have hm₁ := child_midpoint_sub_midpoint B₁ i₁
      rw [hlen₁, hmid] at hm₁
      dsimp only [err₁, q₁, p, c₁, φ₁]
      rw [UnitArc.descendant_succ, add_smul, sub_eq_iff_eq_add.mp hm₁]
      abel
    rw [heq]
    have hb := norm_descendant_midpoint_sub_cantorOffset_le s hD₁_nonneg
      (φ_ref := φ₁) (M := 3 * η₁ / 8)
      (fun φ hφ ↦ hlen₁ ▸ child_angle_diff_childTangentAngle_le hB₁_nonneg i₁ hφ) (Fin.tail τ₁)
    rw [UnitArc.child_arcLen, hlen₁] at hb
    linarith [show (3 * η₁ / 8) * (η₁ / 4) / 3 = η₁ ^ 2 / 32 by ring]
  have hc₀_ge : (3 / 20) * η₁ ≤ |c₀| := by
    have hη_half : η₁ ≤ 1 / 2 := by linarith [Real.pi_lt_four]
    have hx_pos : 0 < η₁ / 8 := by positivity
    have hcube := Real.sin_gt_sub_cube hx_pos
    have hx2 : (η₁ / 8) ^ 2 ≤ 1 / 256 := by nlinarith
    have hx3 : (η₁ / 8) ^ 3 ≤ (1 / 256) * (η₁ / 8) := by nlinarith
    have hsin_ge : (6 / 25) * η₁ ≤ 2 * Real.sin (η₁ / 8) := by linarith
    have hmain : |childSign i₀ * (2 * Real.sin (η₁ / 8))| = 2 * Real.sin (η₁ / 8) := by
      rw [abs_mul, abs_childSign, one_mul, abs_of_pos (by linarith)]
    have htail_le := abs_cantorOffset_le s (by positivity : 0 ≤ η₁ / 4) (pathSigns (Fin.tail τ₀))
    have hrev := abs_sub_abs_le_abs_sub (childSign i₀ * (2 * Real.sin (η₁ / 8)))
      (-cantorOffset (η₁ / 4) s (pathSigns (Fin.tail τ₀)))
    rw [sub_neg_eq_add, abs_neg, hmain] at hrev
    linarith
  have hφ_bounds : 3 * η₁ / 4 ≤ φ₁ - φ₀ ∧ φ₁ - φ₀ ≤ 5 * η₁ / 4 := by
    dsimp only [φ₀, φ₁, childTangentAngle]
    rw [hstart, hlen₀, hlen₁]
    split_ifs <;> constructor <;> linarith
  have hsin_φ : (27 / 40) * η₁ ≤ Real.sin (φ₁ - φ₀) := by
    have hδ_pos : 0 < φ₁ - φ₀ := by linarith [hφ_bounds.1]
    have hδ_le : φ₁ - φ₀ ≤ 5 / 8 := by linarith [hφ_bounds.2, Real.pi_lt_four]
    have hcube := Real.sin_gt_sub_cube hδ_pos
    have hδ3 : (φ₁ - φ₀) ^ 3 / 6 ≤ (1 / 10) * (φ₁ - φ₀) := by
      have hsq : (φ₁ - φ₀) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hδ_le 2
      nlinarith
    linarith [hφ_bounds.1]
  let u₁ := circlePoint φ₁
  have hdiff_eq : q₀ - q₁ =
      c₀ • rotPiHalf (circlePoint φ₀) - c₁ • rotPiHalf (circlePoint φ₁) + (err₀ - err₁) := by
    dsimp only [err₀, err₁]
    abel
  have hinner_eq : ⟪q₀ - q₁, u₁⟫_ℝ = c₀ * Real.sin (φ₁ - φ₀) + ⟪err₀ - err₁, u₁⟫_ℝ := by
    rw [hdiff_eq, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial, inner_rotPiHalf_circlePoint, inner_rotPiHalf_circlePoint_self]
    ring
  have hcs_main : |⟪q₀ - q₁, u₁⟫_ℝ| ≤ dist q₀ q₁ := by
    rw [dist_eq_norm]
    simpa [u₁, norm_circlePoint] using abs_real_inner_le_norm (q₀ - q₁) u₁
  have hcs_err : |⟪err₀ - err₁, u₁⟫_ℝ| ≤ η₁ ^ 2 / 16 := by
    have h1 : |⟪err₀ - err₁, u₁⟫_ℝ| ≤ ‖err₀ - err₁‖ := by
      simpa [u₁, norm_circlePoint] using abs_real_inner_le_norm (err₀ - err₁) u₁
    linarith [norm_sub_le err₀ err₁]
  have hprod_ge : (81 / 800) * η₁ ^ 2 ≤ |c₀ * Real.sin (φ₁ - φ₀)| := by
    have hsin_pos : 0 < Real.sin (φ₁ - φ₀) := by linarith
    rw [abs_mul, abs_of_pos hsin_pos]
    nlinarith
  have hrev := abs_sub_abs_le_abs_sub (c₀ * Real.sin (φ₁ - φ₀)) (-⟪err₀ - err₁, u₁⟫_ℝ)
  rw [sub_neg_eq_add, abs_neg, ← hinner_eq] at hrev
  change (1 / 32) * η₁ ^ 2 ≤ dist q₀ q₁
  linarith [sq_nonneg η₁]

private lemma caseB_pair_separation {B : UnitArc} (hpos : 0 < B.arcLen)
    (hle : B.arcLen ≤ Real.pi / 2) {a b : Fin 4}
    (hab : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3))
    (s : ℕ) (τ_a τ_b : Fin (s + 1) → Fin 4) :
    B.arcLen ^ 2 / 512 ≤
      dist ((B.child a).descendant (s + 1) τ_a).midpoint
        ((B.child b).descendant (s + 1) τ_b).midpoint := by
  have hη₁_pos : 0 < B.arcLen / 4 := by positivity
  have hη₁_le : B.arcLen / 4 ≤ Real.pi / 8 := by linarith
  have hbound : (1 / 32) * (B.arcLen / 4) ^ 2 ≤
      dist ((B.child a).descendant (s + 1) τ_a).midpoint
        ((B.child b).descendant (s + 1) τ_b).midpoint := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sibling_midpoint_separation hη₁_pos hη₁_le
        (by rw [B.child_one_midpoint, B.child_zero_midpoint])
        (B.child_arcLen 0) (B.child_arcLen 1)
        (by simp only [B.child_one, B.child_zero]) s τ_a τ_b
    · exact sibling_midpoint_separation hη₁_pos hη₁_le
        (by rw [B.child_three_midpoint, B.child_two_midpoint])
        (B.child_arcLen 2) (B.child_arcLen 3)
        (by simp only [B.child_three, B.child_two]; ring) s τ_a τ_b
  linarith [show (1 / 32 : ℝ) * (B.arcLen / 4) ^ 2 = B.arcLen ^ 2 / 512 by ring]

private lemma caseB_all_pairs {B : UnitArc} (hpos : 0 < B.arcLen)
    (hle : B.arcLen ≤ Real.pi / 2) {a b : Fin 4} (hne : a ≠ b)
    (hsame : a.val < 2 ↔ b.val < 2) (s : ℕ) (τ_a τ_b : Fin (s + 1) → Fin 4) :
    B.arcLen ^ 2 / 512 ≤
      dist ((B.child a).descendant (s + 1) τ_a).midpoint
        ((B.child b).descendant (s + 1) τ_b).midpoint := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact caseB_pair_separation hpos hle (Or.inl ⟨rfl, rfl⟩) s τ_a τ_b
  · simp at hsame
  · simp at hsame
  · rw [dist_comm]
    exact caseB_pair_separation hpos hle (Or.inl ⟨rfl, rfl⟩) s τ_b τ_a
  · exact absurd rfl hne
  · simp at hsame
  · simp at hsame
  · simp at hsame
  · simp at hsame
  · exact absurd rfl hne
  · exact caseB_pair_separation hpos hle (Or.inr ⟨rfl, rfl⟩) s τ_a τ_b
  · simp at hsame
  · simp at hsame
  · rw [dist_comm]
    exact caseB_pair_separation hpos hle (Or.inr ⟨rfl, rfl⟩) s τ_b τ_a
  · exact absurd rfl hne

private abbrev LowerIdx (k : ℕ) := (Fin (k / 2) → Fin 4) × (Fin (k - k / 2) → Bool)

private def embedPath {k : ℕ} (p : LowerIdx k) (i : Fin k) : Fin 4 :=
  if h : i.val < k / 2 then p.1 ⟨i.val, h⟩
  else if p.2 ⟨i.val - k / 2, by omega⟩ then 2 else 0

private lemma embedPath_injective (k : ℕ) : Function.Injective (@embedPath k) := by
  intro p q hpq
  refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
  · have hi : j < k := lt_of_lt_of_le hj (Nat.div_le_self k 2)
    have h := congrFun hpq ⟨j, hi⟩
    simpa [embedPath, hj] using h
  · have hi : k / 2 + j < k := by omega
    have h := congrFun hpq ⟨k / 2 + j, hi⟩
    have hnot : ¬ (k / 2 + j < k / 2) := by omega
    simp only [embedPath, hnot, ↓reduceDIte, Nat.add_sub_cancel_left] at h
    cases hp : p.2 ⟨j, hj⟩ <;> cases hq : q.2 ⟨j, hj⟩ <;> simp_all

private noncomputable def separatedPoint (E : UnitArc) {k : ℕ} (p : LowerIdx k) : ESpace2 :=
  (E.descendant k (embedPath p)).quarterPoint1

private lemma separatedPoint_mem_arcLimitSet (E : UnitArc) {k : ℕ} (p : LowerIdx k) :
    separatedPoint E p ∈ arcLimitSet E := by
  rw [arcLimitSet_def]
  refine subset_closure ?_
  rw [arcTreePoints_def]
  exact Set.mem_iUnion₂.mpr ⟨k, embedPath p, by simp [separatedPoint]⟩

private lemma snoc_apply_of_lt {k : ℕ} (σ : Fin k → Fin 4) (c : Fin 4) {j : ℕ} (hj : j < k)
    {hjk : j < k + 1} :
    (Fin.snoc (α := fun _ ↦ Fin 4) σ c) ⟨j, hjk⟩ = σ ⟨j, hj⟩ := by
  simp [Fin.snoc, hj]

private lemma dist_separatedPoint_ge {E : UnitArc} (hpos : 0 < E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) {k : ℕ} {p q : LowerIdx k} (hpq : p ≠ q) :
    E.arcLen ^ 2 / (600 * (4 : ℝ) ^ k) ≤ dist (separatedPoint E p) (separatedPoint E q) := by
  classical
  let σ := embedPath p
  let σ' := embedPath q
  have hσ_ne : σ ≠ σ' := fun h ↦ hpq (embedPath_injective k h)
  have hex : ∃ n : ℕ, ∃ hn : n < k, σ ⟨n, hn⟩ ≠ σ' ⟨n, hn⟩ := by
    obtain ⟨⟨n, hn⟩, hne⟩ := Function.ne_iff.mp hσ_ne
    exact ⟨n, hn, hne⟩
  let n : ℕ := Nat.find hex
  obtain ⟨hn, hne_n⟩ := Nat.find_spec hex
  have heq_lt : ∀ j < n, ∀ hj : j < k, σ ⟨j, hj⟩ = σ' ⟨j, hj⟩ := by
    intro j hjn hj
    by_contra hne_j
    exact Nat.find_min hex hjn ⟨hj, hne_j⟩
  let σ_ext : Fin (k + 1) → Fin 4 := Fin.snoc σ 0
  let σ'_ext : Fin (k + 1) → Fin 4 := Fin.snoc σ' 0
  have hpt_p : separatedPoint E p = (E.descendant (k + 1) σ_ext).midpoint :=
    descendant_quarterPoint1_eq_snoc_midpoint E k σ
  have hpt_q : separatedPoint E q = (E.descendant (k + 1) σ'_ext).midpoint :=
    descendant_quarterPoint1_eq_snoc_midpoint E k σ'
  have hn_le : n ≤ k + 1 := by omega
  have hn1_le : n + 1 ≤ k + 1 := by omega
  have htake_eq : takePath n hn_le σ_ext = takePath n hn_le σ'_ext := by
    ext ⟨j, hj⟩
    have hjk : j < k := lt_trans hj hn
    dsimp only [takePath, σ_ext, σ'_ext]
    rw [snoc_apply_of_lt σ 0 hjk, snoc_apply_of_lt σ' 0 hjk, heq_lt j hj hjk]
  let B : UnitArc := E.descendant n (takePath n hn_le σ_ext)
  have hB_pos : 0 < B.arcLen := by
    rw [UnitArc.descendant_arcLen]
    positivity
  have hB_le : B.arcLen ≤ E.arcLen := by
    rw [UnitArc.descendant_arcLen]
    exact div_le_self hpos.le (one_le_pow₀ (by norm_num))
  have hB_pi : B.arcLen ≤ Real.pi / 2 := hB_le.trans hle
  let a : Fin 4 := σ ⟨n, hn⟩
  let b : Fin 4 := σ' ⟨n, hn⟩
  have hchild_p : E.descendant (n + 1) (takePath (n + 1) hn1_le σ_ext) = B.child a := by
    rw [UnitArc.descendant_succ_last]
    have hinit : Fin.init (takePath (n + 1) hn1_le σ_ext) = takePath n hn_le σ_ext := by
      ext ⟨j, hj⟩
      rfl
    have hlast : takePath (n + 1) hn1_le σ_ext (Fin.last n) = a :=
      snoc_apply_of_lt σ 0 hn
    rw [hinit, hlast]
  have hchild_q : E.descendant (n + 1) (takePath (n + 1) hn1_le σ'_ext) = B.child b := by
    rw [UnitArc.descendant_succ_last]
    have hinit : Fin.init (takePath (n + 1) hn1_le σ'_ext) = takePath n hn_le σ_ext := by
      rw [htake_eq]
      ext ⟨j, hj⟩
      rfl
    have hlast : takePath (n + 1) hn1_le σ'_ext (Fin.last n) = b :=
      snoc_apply_of_lt σ' 0 hn
    rw [hinit, hlast]
  let s : ℕ := k - 1 - n
  have hmr : (n + 1) + (s + 1) = k + 1 := by omega
  let τ_a : Fin (s + 1) → Fin 4 := dropPath (n + 1) (s + 1) hmr σ_ext
  let τ_b : Fin (s + 1) → Fin 4 := dropPath (n + 1) (s + 1) hmr σ'_ext
  have hdesc_p : E.descendant (k + 1) σ_ext = (B.child a).descendant (s + 1) τ_a := by
    rw [descendant_eq_descendant_drop (n + 1) hmr E σ_ext, hchild_p]
  have hdesc_q : E.descendant (k + 1) σ'_ext = (B.child b).descendant (s + 1) τ_b := by
    rw [descendant_eq_descendant_drop (n + 1) hmr E σ'_ext, hchild_q]
  rw [hpt_p, hpt_q, hdesc_p, hdesc_q]
  by_cases hsame : a.val < 2 ↔ b.val < 2
  · have hn_half : n < k / 2 := by
      by_contra hge
      have hne_ab : a ≠ b := hne_n
      have ha_late : a = (if p.2 ⟨n - k / 2, by omega⟩ then 2 else 0) := by
        simp [a, σ, embedPath, hge]
      have hb_late : b = (if q.2 ⟨n - k / 2, by omega⟩ then 2 else 0) := by
        simp [b, σ', embedPath, hge]
      rw [ha_late, hb_late] at hne_ab hsame
      cases hp2 : p.2 ⟨n - k / 2, by omega⟩ <;> cases hq2 : q.2 ⟨n - k / 2, by omega⟩ <;>
        simp [hp2, hq2] at hne_ab hsame
    have h2n_le : 2 * n ≤ k := by omega
    have hB_sep := caseB_all_pairs hB_pos hB_pi hne_n hsame s τ_a τ_b
    refine le_trans ?_ hB_sep
    have hlen_sq : B.arcLen ^ 2 / 512 = E.arcLen ^ 2 / (512 * (4 : ℝ) ^ (2 * n)) := by
      rw [UnitArc.descendant_arcLen, div_pow, div_div, ← pow_mul, mul_comm n 2, mul_comm _ 512]
    rw [hlen_sq]
    have hpow_le : (4 : ℝ) ^ (2 * n) ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) h2n_le
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · have hA_sep : B.arcLen / 4 ≤
        dist ((B.child a).descendant (s + 1) τ_a).midpoint
          ((B.child b).descendant (s + 1) τ_b).midpoint := by
      by_cases ha : a.val < 2
      · have hb : ¬ (b.val < 2) := fun hb ↦ hsame ⟨fun _ ↦ hb, fun _ ↦ ha⟩
        exact caseA_half_separation hB_pos hB_pi ha hb (s + 1) τ_a τ_b
      · have hb : b.val < 2 := by
          by_contra hnb
          exact hsame ⟨fun h ↦ absurd h ha, fun h ↦ absurd h hnb⟩
        rw [dist_comm]
        exact caseA_half_separation hB_pos hB_pi hb ha (s + 1) τ_b τ_a
    refine le_trans ?_ hA_sep
    rw [UnitArc.descendant_arcLen, div_div]
    have hE2 : E.arcLen ≤ 2 := hle.trans (by linarith [Real.pi_lt_four])
    have hsq_le : E.arcLen ^ 2 ≤ 2 * E.arcLen := by nlinarith
    have hpow_le : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hn.le
    have h1 : E.arcLen ^ 2 / (600 * (4 : ℝ) ^ k) ≤ (2 * E.arcLen) / (8 * (4 : ℝ) ^ n) := by
      have hpos1 : (0 : ℝ) < 600 * (4 : ℝ) ^ k := by positivity
      have hpos2 : (0 : ℝ) < 8 * (4 : ℝ) ^ n := by positivity
      rw [div_le_div_iff₀ hpos1 hpos2]
      nlinarith
    exact h1.trans_eq (by ring)

private lemma separatedPoint_injective {E : UnitArc} (hpos : 0 < E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) (k : ℕ) :
    Function.Injective (separatedPoint E (k := k)) := by
  intro p q hpq
  by_contra hne
  have hd := dist_separatedPoint_ge hpos hle hne
  rw [hpq, dist_self] at hd
  have hpos_lhs : 0 < E.arcLen ^ 2 / (600 * (4 : ℝ) ^ k) := by positivity
  linarith

private lemma card_lowerIdx (k : ℕ) : Fintype.card (LowerIdx k) = 2 ^ (k + k / 2) := by
  simp only [LowerIdx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  congr 1
  have hle : k / 2 ≤ k := Nat.div_le_self k 2
  omega

private lemma three_fourths_le_lowerBoxDim_arcLimitSet {E : UnitArc} (hpos : 0 < E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) :
    (3 / 4 : ℝ≥0∞) ≤ Metric.lowerBoxDim (arcLimitSet E) := by
  classical
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
  by_contra! hs_lt
  have hs_nn : s < (3 / 4 : ℝ≥0) := ENNReal.coe_lt_coe.mp (hs_lt.trans_eq (by norm_num))
  have hs_real : (s : ℝ) < 3 / 4 := by exact_mod_cast hs_nn
  let η_exp : ℝ := 3 - 4 * (s : ℝ)
  have hη_pos : 0 < η_exp := by dsimp only [η_exp]; linarith
  let c_E : ℝ := E.arcLen ^ 2 / 600
  have hc_E_pos : 0 < c_E := by positivity
  let c₁ : ℝ := c_E / 12
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := c₁ ^ 3 / 4
  have hc₂_pos : 0 < c₂ := by positivity
  let B_thr : ℝ := max 64 (((((C : ℝ) + 1) ^ 4 + c₂) / c₂) ^ (η_exp⁻¹))
  have hB_pos : 0 < B_thr := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let δ_real : ℝ := min (c_E / 192) (1 / B_thr)
  have hδ_pos : 0 < δ_real := lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε0, hεδ, hcov⟩ := hC.2 (Real.toNNReal_pos.mpr hδ_pos)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := hε0
  have hε_le_δ : (ε : ℝ) ≤ δ_real :=
    (NNReal.coe_le_coe.mpr hεδ).trans_eq (Real.coe_toNNReal _ hδ_pos.le)
  have hε_le_c : (ε : ℝ) ≤ c_E / 192 := hε_le_δ.trans (min_le_left _ _)
  have hε_le_B : (ε : ℝ) ≤ 1 / B_thr := hε_le_δ.trans (min_le_right _ _)
  have hB_le_inv : B_thr ≤ (ε : ℝ)⁻¹ := by
    rw [le_inv_comm₀ hB_pos hε_pos, ← one_div]
    exact hε_le_B
  let R : ℝ := c_E / (3 * (ε : ℝ))
  have hR_ge : 64 ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hex : ∃ N : ℕ, R ≤ (4 : ℝ) ^ N := exists_four_pow_ge R
  let k : ℕ := Nat.find hex
  have hk_ge : R ≤ (4 : ℝ) ^ k := Nat.find_spec hex
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at hk_ge <;> linarith
  let k' : ℕ := k - 1
  have hk_succ : k = k' + 1 := by omega
  have hk'_lt : (4 : ℝ) ^ k' < R :=
    not_le.mp (Nat.find_min hex (by omega : k' < k))
  have hsep_strict : 2 * (ε : ℝ) < c_E / (4 : ℝ) ^ k' := by
    dsimp only [R] at hk'_lt
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k' := by positivity
    rw [lt_div_iff₀ (by positivity)] at hk'_lt
    rw [lt_div_iff₀ h4pos]
    nlinarith
  let S : Finset ESpace2 := Finset.univ.image (separatedPoint E (k := k'))
  have hS_sub : (S : Set ESpace2) ⊆ arcLimitSet E := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, _, rfl⟩
    exact separatedPoint_mem_arcLimitSet E p
  have hS_card : S.card = 2 ^ (k' + k' / 2) := by
    rw [Finset.card_image_of_injective _ (separatedPoint_injective hpos hle k'),
      Finset.card_univ, card_lowerIdx]
  have hS_sep : Metric.IsSeparated ((2 * ε : ℝ≥0) : ℝ≥0∞) (S : Set ESpace2) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q, _, rfl⟩
    have hpq : p ≠ q := fun h ↦ hxy (congrArg _ h)
    have hd : 2 * (ε : ℝ) < dist (separatedPoint E p) (separatedPoint E q) :=
      hsep_strict.trans_le (by
        dsimp only [c_E]
        rw [div_div]
        exact dist_separatedPoint_ge hpos hle hpq)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hd
  have hpack_nat : (S.card : ℕ∞) ≤ Metric.coveringNumber ε (arcLimitSet E) := calc
    (S.card : ℕ∞) = (S : Set ESpace2).encard := (Set.encard_coe_eq_coe_finsetCard S).symm
    _ ≤ Metric.packingNumber (2 * ε) (arcLimitSet E) :=
      hS_sep.encard_le_packingNumber hS_sub
    _ ≤ Metric.externalCoveringNumber ε (arcLimitSet E) :=
      Metric.packingNumber_two_mul_le_externalCoveringNumber ε (arcLimitSet E)
    _ ≤ Metric.coveringNumber ε (arcLimitSet E) :=
      Metric.externalCoveringNumber_le_coveringNumber ε (arcLimitSet E)
  have hcard_enn : ((2 ^ (k' + k' / 2) : ℕ) : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) := by
    have h1 : ((S.card : ℕ) : ℝ≥0∞) ≤ (Metric.coveringNumber ε (arcLimitSet E) : ℝ≥0∞) := by
      simpa using ENat.toENNReal_mono hpack_nat
    rw [hS_card] at h1
    exact h1.trans hcov
  have hcard_real : ((2 : ℝ) ^ (k' + k' / 2)) ≤ ((C : ℝ) + 1) * ((ε : ℝ)⁻¹) ^ (s : ℝ) := by
    have hnn : ((2 ^ (k' + k' / 2) : ℕ) : ℝ≥0) ≤ C * ε⁻¹ ^ (s : ℝ) :=
      ENNReal.coe_le_coe.mp (by simpa using hcard_enn)
    have hr : ((2 : ℝ) ^ (k' + k' / 2)) ≤ (C : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ) := by
      exact_mod_cast hnn
    have hpos_rpow : 0 ≤ ((ε : ℝ)⁻¹) ^ (s : ℝ) := by positivity
    linarith
  have hpow4_upper :
      ((2 : ℝ) ^ (k' + k' / 2)) ^ 4 ≤ ((C : ℝ) + 1) ^ 4 * ((ε : ℝ)⁻¹) ^ (4 * (s : ℝ)) := by
    have h := pow_le_pow_left₀ (by positivity) hcard_real 4
    rwa [mul_pow, ← Real.rpow_natCast (((ε : ℝ)⁻¹) ^ (s : ℝ)) 4,
      ← Real.rpow_mul (by positivity), mul_comm (s : ℝ) (4 : ℕ), Nat.cast_ofNat] at h
  have h4k'_ge : c₁ * (ε : ℝ)⁻¹ ≤ (4 : ℝ) ^ k' := by
    have h4k : R ≤ 4 * (4 : ℝ) ^ k' := by
      rwa [hk_succ, pow_succ'] at hk_ge
    dsimp only [c₁, R] at h4k ⊢
    rw [div_mul_eq_div_div] at h4k
    linarith [show c_E / 3 / (ε : ℝ) = (c_E / 3) * (ε : ℝ)⁻¹ by rw [div_eq_mul_inv]]
  have hpow4_lower : c₂ * ((ε : ℝ)⁻¹) ^ (3 : ℝ) ≤ ((2 : ℝ) ^ (k' + k' / 2)) ^ 4 := by
    have hk'_ineq : 6 * k' ≤ 4 * (k' + k' / 2) + 2 := by omega
    have h2pow : ((4 : ℝ) ^ k') ^ 3 ≤ 4 * ((2 : ℝ) ^ (k' + k' / 2)) ^ 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have hcube : c₁ ^ 3 * ((ε : ℝ)⁻¹) ^ 3 ≤ ((4 : ℝ) ^ k') ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) h4k'_ge 3
      rwa [mul_pow] at h
    rw [Real.rpow_ofNat]
    dsimp only [c₂]
    linarith
  have hcomb : c₂ * ((ε : ℝ)⁻¹) ^ (3 : ℝ) ≤ ((C : ℝ) + 1) ^ 4 * ((ε : ℝ)⁻¹) ^ (4 * (s : ℝ)) :=
    hpow4_lower.trans hpow4_upper
  have hrpow_split :
      ((ε : ℝ)⁻¹) ^ (3 : ℝ) = ((ε : ℝ)⁻¹) ^ (4 * (s : ℝ)) * ((ε : ℝ)⁻¹) ^ η_exp := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    dsimp only [η_exp]
    ring
  rw [hrpow_split, ← mul_assoc, mul_right_comm c₂] at hcomb
  have h4s_pos : 0 < ((ε : ℝ)⁻¹) ^ (4 * (s : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  have hη_upper : c₂ * ((ε : ℝ)⁻¹) ^ η_exp ≤ ((C : ℝ) + 1) ^ 4 :=
    le_of_mul_le_mul_right hcomb h4s_pos
  have hη_lower : ((C : ℝ) + 1) ^ 4 + c₂ ≤ c₂ * ((ε : ℝ)⁻¹) ^ η_exp := by
    have hB2 : ((((C : ℝ) + 1) ^ 4 + c₂) / c₂) ^ (η_exp⁻¹) ≤ (ε : ℝ)⁻¹ :=
      (le_max_right _ _).trans hB_le_inv
    have hr := Real.rpow_le_rpow (by positivity) hB2 hη_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one,
      div_le_iff₀ hc₂_pos, mul_comm] at hr
    exact hr
  linarith

end LowerBound

/-! ### 4. Exact Box-Counting Dimensions of $F(E)$, $F$, and $K$ -/

section MainDimensions

/-- For any unit-circle arc $E$ with $0 < E.\mathrm{arcLen} \le \pi / 2$, the compact limit set
$F(E)$ has upper box-counting dimension $3 / 4$. -/
theorem upperBoxDim_arcLimitSet {E : UnitArc} (hpos : 0 < E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) :
    Metric.upperBoxDim (arcLimitSet E) = (3 / 4 : ℝ≥0∞) :=
  le_antisymm (upperBoxDim_arcLimitSet_le hpos.le hle)
    ((three_fourths_le_lowerBoxDim_arcLimitSet hpos hle).trans
      (Metric.lowerBoxDim_le_upperBoxDim _))

/-- For any unit-circle arc $E$ with $0 < E.\mathrm{arcLen} \le \pi / 2$, the compact limit set
$F(E)$ has lower box-counting dimension $3 / 4$. -/
theorem lowerBoxDim_arcLimitSet {E : UnitArc} (hpos : 0 < E.arcLen)
    (hle : E.arcLen ≤ Real.pi / 2) :
    Metric.lowerBoxDim (arcLimitSet E) = (3 / 4 : ℝ≥0∞) :=
  le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans (upperBoxDim_arcLimitSet_le hpos.le hle))
    (three_fourths_le_lowerBoxDim_arcLimitSet hpos hle)

private lemma initArc0_arcLen_pos : 0 < initArc0.arcLen := by
  rw [initArc0_def]
  positivity

private lemma initArc0_arcLen_le : initArc0.arcLen ≤ Real.pi / 2 := by
  rw [initArc0_def]

private lemma initArc1_arcLen_pos : 0 < initArc1.arcLen := by
  rw [initArc1_def, UnitArc.dual1_def, initArc0_def]
  positivity

private lemma initArc1_arcLen_le : initArc1.arcLen ≤ Real.pi / 2 := by
  rw [initArc1_def, UnitArc.dual1_def, initArc0_def]
  dsimp only
  linarith [Real.pi_pos]

private lemma initArc2_arcLen_pos : 0 < initArc2.arcLen := by
  rw [initArc2_def, UnitArc.dual2_def, initArc0_def]
  positivity

private lemma initArc2_arcLen_le : initArc2.arcLen ≤ Real.pi / 2 := by
  rw [initArc2_def, UnitArc.dual2_def, initArc0_def]
  dsimp only
  linarith [Real.pi_pos]

/-- The base union $F = F(E_0) \cup F(E_1) \cup F(E_2)$ has upper box dimension $3 / 4$. -/
theorem upperBoxDim_upperBoxBaseSet :
    Metric.upperBoxDim upperBoxBaseSet = (3 / 4 : ℝ≥0∞) := by
  rw [upperBoxBaseSet_def, upperBoxDim_union_three,
    upperBoxDim_arcLimitSet initArc0_arcLen_pos initArc0_arcLen_le,
    upperBoxDim_arcLimitSet initArc1_arcLen_pos initArc1_arcLen_le,
    upperBoxDim_arcLimitSet initArc2_arcLen_pos initArc2_arcLen_le,
    max_self, max_self]

/-- The base union $F = F(E_0) \cup F(E_1) \cup F(E_2)$ has lower box dimension $3 / 4$. -/
theorem lowerBoxDim_upperBoxBaseSet :
    Metric.lowerBoxDim upperBoxBaseSet = (3 / 4 : ℝ≥0∞) := by
  refine le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans_eq upperBoxDim_upperBoxBaseSet) ?_
  rw [← lowerBoxDim_arcLimitSet initArc0_arcLen_pos initArc0_arcLen_le, upperBoxBaseSet_def]
  exact Metric.lowerBoxDim_mono (subset_union_left.trans subset_union_left)

/-- The planar dipole Kakeya set $K = F \cup R_{\pi / 2}(F) \in \mathcal{DK}_2$ has upper box
dimension $3 / 4$. -/
theorem upperBoxDim_upperBoxDipoleSet :
    Metric.upperBoxDim upperBoxDipoleSet = (3 / 4 : ℝ≥0∞) := by
  rw [upperBoxDipoleSet_def, upperBoxDim_union,
    (isometry_rotPiHalf.biLipschitzOnWith (s := upperBoxBaseSet)).upperBoxDim_image,
    upperBoxDim_upperBoxBaseSet, max_self]

/-- The planar dipole Kakeya set $K = F \cup R_{\pi / 2}(F) \in \mathcal{DK}_2$ has lower box
dimension $3 / 4$. -/
theorem lowerBoxDim_upperBoxDipoleSet :
    Metric.lowerBoxDim upperBoxDipoleSet = (3 / 4 : ℝ≥0∞) := by
  refine le_antisymm
    ((Metric.lowerBoxDim_le_upperBoxDim _).trans_eq upperBoxDim_upperBoxDipoleSet) ?_
  rw [← lowerBoxDim_upperBoxBaseSet, upperBoxDipoleSet_def]
  exact Metric.lowerBoxDim_mono subset_union_left

end MainDimensions

end Papers.arxiv_1912_01523

end
