module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bahamou, Donald Goldfarb, "A Dynamic
   Sampling Adaptive-SGD Method for Machine Learning", arXiv:1912.13357 (v2),
   https://arxiv.org/abs/1912.13357. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1912_13357.Defs

/-!
# Witness Examples for Statement Clarifications in `arXiv:1912.13357v2`

Provides compiling Euclidean and finite-probability witness examples illustrating the statement
clarifications documented in `README.md` (`## Formalization Notes`):

1. **Section 4.5, Equation `(6)` (`main.tex:428`)**: the printed denominator `‖g‖ ‖g‖²` (omitting
   `‖g_k‖`) fails scale invariance and evaluates to `4 > p ν²` for positively collinear vectors
   `g = (1)`, `g_k = (3)` where the intended acute-angle projection residual
   `acuteAngleResidualSq g_k g` (Equations `(7)` and `(17)`) vanishes.
2. **Section 4.3, Lemma 3 (`main.tex:383-390`) & Appendix I, Theorem 1 (`main.tex:744`)**:
   illustrates why substituting the random batch gradient norm `‖∇F_S(x)‖` into the deterministic
   batch-size threshold makes the hypothesis depend on the sample realization `S`. On a 1D
   two-component finite-sum objective (`F₀(x) = 3x`, `F₁(x) = -x`, `∇F(x) = 1`, `γ = 1`,
   `G(x) = 3`, `ν = 1/2 ≤ 1/γ`, `δ = 1/2`), for every `B ≥ 36 (1 + √(8 log 2))²` the all-`true`
   outcome `ω_bad` satisfies both `0 < ν ‖g_S(ω_bad)‖ < 1` and the printed sample-size inequality
   pointwise yet violates `‖∇F(x) - g_S‖ ≤ ν ‖g_S‖` (probability `2^{-B}`), while for `B = 1`
   the event `{‖∇F(x) - g_S‖ ≤ ν ‖g_S‖}` is empty (there the batch-size bound itself fails).

## Main declarations

* `Papers.arxiv_1912_13357.eq6_literal_projection_counterexample`.
* `Papers.arxiv_1912_13357.lemma3_literal_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:1912.13357v2`):

* Section 4.5, Equation `(6)` (`main.tex:428-430`) vs Section 4.5, Equation `(7)` (`main.tex:469`),
  Appendix I, Equation `(17)` (`main.tex:841`), and Figure 1:
  `eq6_literal_projection_counterexample`.
* Section 4.3, Lemma 3 (`main.tex:383-390`) and Appendix I, Theorem 1 (`main.tex:744`):
  `lemma3_literal_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Finset InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_1912_13357

/-- **Witness for Section 4.5, Equation `(6)` (`main.tex:428`)**: for positively collinear vectors
`g = (1)` and `g_k = (3)` in `EuclideanSpace ℝ (Fin 1)`, the intended acute-angle projection
residual `acuteAngleResidualSq g_k g` (matching Equations `(7)` and `(17)`) is `0`, whereas the
printed expression `‖g_k / ‖g_k‖ - ((g_kᵀ g) / (‖g‖ ‖g‖²)) g‖²` (with `‖g‖` in place of `‖g_k‖`)
equals `4 > p * ν²` for `p = 1/2, ν = 1/2`. -/
theorem eq6_literal_projection_counterexample :
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let g_k : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (3 : ℝ)
    let p : ℝ := 1 / 2
    let ν : ℝ := 1 / 2
    acuteAngleResidualSq g_k g = 0 ∧
      p * ν ^ 2 <
        ‖(1 / ‖g_k‖) • g_k - (⟪g_k, g⟫ / (‖g‖ * ‖g‖ ^ 2)) • g‖ ^ 2 := by
  intro g g_k p ν
  have hg_norm : ‖g‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [g]
  have hgk_norm : ‖g_k‖ = 3 := by
    rw [EuclideanSpace.norm_eq]; simp [g_k]
  have hinner : ⟪g_k, g⟫ = 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, g_k, g]
  have htrue : acuteAngleResidualSq g_k g = 0 := by
    rw [acuteAngleResidualSq_def, hgk_norm, hg_norm, hinner, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one]
    simp [g_k, g]
  have hlit : ‖(1 / ‖g_k‖) • g_k - (⟪g_k, g⟫ / (‖g‖ * ‖g‖ ^ 2)) • g‖ ^ 2 = 4 := by
    rw [hgk_norm, hg_norm, hinner, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [g_k, g]
    norm_num
  refine ⟨htrue, ?_⟩
  rw [hlit]
  dsimp only [p, ν]
  norm_num

/-- **Realization-dependence witness for Section 4.3, Lemma 3 (`main.tex:383-390`) & Appendix I,
Theorem 1 (`main.tex:744`)**: on `EuclideanSpace ℝ (Fin 1)` with two affine components
`F₀(x) = 3x` and `F₁(x) = -x`, empirical average `F(x) = x` (`∇F(x) = 1`, `γ = 1`, `G(x) = 3`),
and `ν = 1/2 ≤ 1/γ`, `δ = 1/2`:
- for any `B ≥ 36 (1 + √(8 log 2))²`, on the all-`true` sample outcome `ω_bad` (which occurs with
  probability `2^{-B}`), the printed random-denominator hypotheses `0 < ν ‖g_S(ω_bad)‖ = 1/2 < 1`
  and `B ≥ (G / (‖g_S(ω_bad)‖ ν))² (1 + √(8 log(1/δ)))²` hold pointwise while
  `‖∇F(x) - g_S(ω_bad)‖ = 2 > 1/2 = ν ‖g_S(ω_bad)‖`;
- for `B = 1` (where the sample-size lower bound fails), the relative-error event
  `{ω | ‖∇F(x) - g_S(ω)‖ ≤ ν ‖g_S(ω)‖}` has probability `0 < 1 - δ`.
This illustrates the random-denominator ill-posedness of substituting `‖∇F_S(x)‖` for the
deterministic `‖∇F(x)‖` in the batch-size lower bound (it does not claim to violate the `1 - δ`
tail bound for large `B`). -/
theorem lemma3_literal_counterexample :
    let g_true : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let g_comp : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦
      WithLp.toLp 2 fun _ ↦ if b then (-1 : ℝ) else 3
    let G : ℝ := 3
    let ν : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    (∀ b : Bool, ‖g_comp b‖ ≤ G) ∧
      ((1 / 2 : ℝ) • g_comp false + (1 / 2 : ℝ) • g_comp true = g_true) ∧
      (∀ B : ℕ, 0 < B →
        let g_S : (Fin B → Bool) → EuclideanSpace ℝ (Fin 1) :=
          fun ω ↦ (1 / (B : ℝ)) • ∑ j : Fin B, g_comp (ω j)
        let ω_bad : Fin B → Bool := fun _ ↦ true
        0 < ν * ‖g_S ω_bad‖ ∧ ν * ‖g_S ω_bad‖ < 1 ∧
          (36 * (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B : ℝ) →
            (G / (‖g_S ω_bad‖ * ν)) ^ 2 * (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B : ℝ)) ∧
          ν * ‖g_S ω_bad‖ < ‖g_true - g_S ω_bad‖) ∧
      (let μ1 : Measure (Fin 1 → Bool) :=
         (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ false) +
           (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ true)
       let g_S1 : (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
         fun ω ↦ (1 / (1 : ℝ)) • ∑ j : Fin 1, g_comp (ω j)
       μ1.real {ω | ‖g_true - g_S1 ω‖ ≤ ν * ‖g_S1 ω‖} = 0 ∧
         μ1.real {ω | ‖g_true - g_S1 ω‖ ≤ ν * ‖g_S1 ω‖} < 1 - δ) := by
  intro g_true g_comp G ν δ
  have hcomp_bdd : ∀ b : Bool, ‖g_comp b‖ ≤ G := by
    intro b; cases b <;> rw [EuclideanSpace.norm_eq] <;> simp [g_comp, G]
  have hmean : (1 / 2 : ℝ) • g_comp false + (1 / 2 : ℝ) • g_comp true = g_true := by
    ext i; simp [g_comp, g_true]; norm_num
  refine ⟨hcomp_bdd, hmean, fun B hB ↦ ?_, ?_⟩
  · intro g_S ω_bad
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hgS_bad : g_S ω_bad = g_comp true := by
      dsimp only [g_S, ω_bad]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, one_div_mul_cancel hB_ne, one_smul]
    have hnorm_bad : ‖g_S ω_bad‖ = 1 := by
      rw [hgS_bad, EuclideanSpace.norm_eq]; simp [g_comp]
    have hdiff_bad : ‖g_true - g_S ω_bad‖ = 2 := by
      rw [hgS_bad, EuclideanSpace.norm_eq]; simp [g_true, g_comp]; norm_num
    refine ⟨?_, ?_, fun hB_large ↦ ?_, ?_⟩
    · rw [hnorm_bad]; dsimp only [ν]; norm_num
    · rw [hnorm_bad]; dsimp only [ν]; norm_num
    · rw [hnorm_bad]
      have h36 : (G / (1 * ν)) ^ 2 = 36 := by dsimp only [G, ν]; norm_num
      rwa [h36]
    · rw [hnorm_bad, hdiff_bad]; dsimp only [ν]; norm_num
  · intro μ1 g_S1
    have hempty : {ω : Fin 1 → Bool | ‖g_true - g_S1 ω‖ ≤ ν * ‖g_S1 ω‖} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rcases Bool.eq_false_or_eq_true (ω 0) with ht | hf
      · have hg1 : g_S1 ω = g_comp true := by
          simp [g_S1, ht]
        have hn : ‖g_S1 ω‖ = 1 := by rw [hg1, EuclideanSpace.norm_eq]; simp [g_comp]
        have hd : ‖g_true - g_S1 ω‖ = 2 := by
          rw [hg1, EuclideanSpace.norm_eq]; simp [g_true, g_comp]; norm_num
        rw [hn, hd]; dsimp only [ν]; norm_num
      · have hg1 : g_S1 ω = g_comp false := by
          simp [g_S1, hf]
        have hn : ‖g_S1 ω‖ = 3 := by rw [hg1, EuclideanSpace.norm_eq]; simp [g_comp]
        have hd_sq : ‖g_true - g_S1 ω‖ ^ 2 = 4 := by
          rw [hg1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          simp [g_true, g_comp]
          norm_num
        have hd : ‖g_true - g_S1 ω‖ = 2 := by nlinarith [norm_nonneg (g_true - g_S1 ω)]
        rw [hn, hd]; dsimp only [ν]; norm_num
    rw [hempty, measureReal_empty]
    refine ⟨rfl, ?_⟩
    dsimp only [δ]
    norm_num

end Papers.arxiv_1912_13357
