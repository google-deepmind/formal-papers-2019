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
public import Papers.arxiv_1912_13357.SelfConcordantStep
public import Papers.arxiv_1912_13357.Concentration

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Nesterov
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# High-Probability Convergence Rates, Multi-Step Trajectories, and Failure-Probability Schedules

Formalizes the algorithmic trajectories, probabilistic convergence guarantees, and asymptotic
failure-probability analysis from Achraf Bahamou and Donald Goldfarb, *A Dynamic Sampling
Adaptive-SGD Method for Machine Learning* (`arXiv:1912.13357v2`):

1. **Algorithmic trajectories** (`batchSetUpdate`, `adaptiveSGDTrajectory`, `adaAdamTrajectory`,
   `adaMomentumTrajectory`): multi-step iterate sequences for Algorithms 1, 2, 3, and 4.
2. **Contraction rates** (`theorem1Rate`, `alphaStep`, `theorem2Rate`): positivity and strict
   contraction bounds `0 < ρ < 1` under standing regularity assumptions.
3. **Theorem 1** (`theorem1_one_step_prob`, `theorem1_multi_step_prob`): high-probability linear
   optimality-gap contraction with rate `1 - m (1 - ν)² (1 - ε) / (2 (1 + ν²) M (1 + γ / √m))`,
   one-step probability `(1 - p) (1 - δ)`, and filtration-adapted `k`-step probability
   `((1 - p) (1 - δ))^k`.
4. **Lemma 4 and Theorem 2** (`lemma4_part1`, `lemma4_part2`, `theorem2_one_step_prob`,
   `theorem2_multi_step_prob`): Markov-based acute-angle and conditioned-on-`g_k` Hessian
   curvature guarantees, per-step expected-type decrease with probability `(1 - p)²`, and
   filtration-adapted `k`-step linear convergence with probability `(1 - p)^{2k}` and rate
   `1 - m (1 - ν²) (1 - ε) / (M (1 + γ / √m))`.
5. **Decreasing failure-probability schedules** (`invSqSchedule`,
   `prod_one_sub_invSqSchedule_sq`, `tendsto_prod_one_sub_invSqSchedule_sq`,
   `exp_neg_four_tsum_le_prod_one_sub_sq`): telescoping product `((N + 1) / (2 N))² → 1 / 4`
   for `p_k = 1 / (k + 1)²` and strictly positive asymptotic lower bound `exp(-4 ∑' k, p_k)` for
   any summable schedule `0 ≤ p_k ≤ 1 / 2`.
6. **Intended-domain non-vacuity** (`nonVacuity_quadratic_witness`): joint satisfiability of all
   standing assumptions on a 2D finite-sum strongly convex standard self-concordant objective.

## Main declarations

* `Papers.arxiv_1912_13357.batchSetUpdate`, `adaptiveSGDTrajectory`, `adaAdamTrajectory`,
  `adaMomentumTrajectory`.
* `Papers.arxiv_1912_13357.theorem1Rate`, `alphaStep`, `theorem2Rate`.
* `Papers.arxiv_1912_13357.theorem1_one_step_prob`, `theorem1_multi_step_prob`.
* `Papers.arxiv_1912_13357.lemma4_part1`, `lemma4_part2`, `theorem2_one_step_prob`,
  `theorem2_multi_step_prob`.
* `Papers.arxiv_1912_13357.invSqSchedule`, `prod_one_sub_invSqSchedule_sq`,
  `tendsto_prod_one_sub_invSqSchedule_sq`, `exp_neg_four_tsum_le_prod_one_sub_sq`.
* `Papers.arxiv_1912_13357.nonVacuity_quadratic_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:1912.13357v2`):

* Section 4.6, Algorithm 1 (`main.tex:502-515`): `batchSetUpdate`.
* Section 4.7, Algorithm 2 (`main.tex:522-535`): `adaptiveSGDTrajectory`.
* Section 4.3, Theorem 1 (`main.tex:405-412`, proof Appendix I `main.tex:733-818`):
  `theorem1Rate`, `theorem1_one_step_prob`, `theorem1_multi_step_prob`.
* Section 4.8, Lemma 4 (`main.tex:543-555`, proof Appendix I `main.tex:820-871`):
  `alphaStep`, `lemma4_part1`, `lemma4_part2`.
* Section 4.8, Theorem 2 (`main.tex:559-567`, proof Appendix I `main.tex:873-897`):
  `theorem2Rate`, `theorem2_one_step_prob`, `theorem2_multi_step_prob`.
* Section 4.8 & Appendix I, Decreasing `p` (`main.tex:569`, `main.tex:899-906`): `invSqSchedule`,
  `prod_one_sub_invSqSchedule_sq`, `tendsto_prod_one_sub_invSqSchedule_sq`,
  `exp_neg_four_tsum_le_prod_one_sub_sq`.
* Appendix J.1 Algorithm 3 & Appendix J.2 Algorithm 4: `adaAdamTrajectory`, `adaMomentumTrajectory`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_1912_13357

/-! ### 1. Multi-step trajectories for Algorithms 1–4 -/

section AlgorithmicTrajectories

/-- Algorithm 1 (Section 4.6) sample-set update: if `|S_k| < N_{k+1}`, adjoin the
newly drawn batch `A_{k+1}` to `S_k`; otherwise keep `S_k`. -/
@[expose] noncomputable def batchSetUpdate {α : Type*} [DecidableEq α] (S_k A_next : Finset α)
    (N_next : ℝ) : Finset α :=
  if (S_k.card : ℝ) < N_next then S_k ∪ A_next else S_k

theorem batchSetUpdate_def {α : Type*} [DecidableEq α] (S_k A_next : Finset α)
    (N_next : ℝ) :
    batchSetUpdate S_k A_next N_next =
      if (S_k.card : ℝ) < N_next then S_k ∪ A_next else S_k := rfl

theorem subset_batchSetUpdate {α : Type*} [DecidableEq α] (S_k A_next : Finset α)
    (N_next : ℝ) :
    S_k ⊆ batchSetUpdate S_k A_next N_next := by
  rw [batchSetUpdate_def]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl S_k

theorem batchSetUpdate_eq_self_of_le {α : Type*} [DecidableEq α] {S_k A_next : Finset α}
    {N_next : ℝ} (h : N_next ≤ (S_k.card : ℝ)) :
    batchSetUpdate S_k A_next N_next = S_k := by
  simp [batchSetUpdate_def, not_lt.mpr h]

section TrajectoryRecurrences

variable {ι Ω : Type*} [Fintype ι]

/-- Multi-step iterate trajectory generated by Algorithm 2 (Section 4.7). -/
@[expose] noncomputable def adaptiveSGDTrajectory (F : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι)
    (H_seq : ℕ → Ω → Matrix ι ι ℝ) (ε : ℝ) : ℕ → Ω → EuclideanSpace ℝ ι
  | 0, _ => x₀
  | k + 1, ω =>
    let x_k := adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω
    adaptiveSGDStep x_k (g_seq k ω) (gradient F x_k) (H_seq k ω) ε

@[simp]
theorem adaptiveSGDTrajectory_zero (F : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι)
    (H_seq : ℕ → Ω → Matrix ι ι ℝ) (ε : ℝ) (ω : Ω) :
    adaptiveSGDTrajectory F x₀ g_seq H_seq ε 0 ω = x₀ := rfl

theorem adaptiveSGDTrajectory_succ (F : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι)
    (H_seq : ℕ → Ω → Matrix ι ι ℝ) (ε : ℝ) (k : ℕ) (ω : Ω) :
    adaptiveSGDTrajectory F x₀ g_seq H_seq ε (k + 1) ω =
      adaptiveSGDStep (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω)
        (g_seq k ω) (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω))
        (H_seq k ω) ε := rfl

/-- Multi-step state trajectory `(x_k, m̃_k, ṽ_k)` generated by Ada-ADAM
(Algorithm 3, Appendix J.1). -/
@[expose] noncomputable def adaAdamTrajectory (β₁ β₂ ε' ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) :
    ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (x₀, 0, 0)
  | k + 1, ω =>
    let st := adaAdamTrajectory β₁ β₂ ε' ε x₀ g_seq H_seq k ω
    adaAdamStep β₁ β₂ ε' ε k st.1 (g_seq k ω) st.2.1 st.2.2 (H_seq k ω)

@[simp]
theorem adaAdamTrajectory_zero (β₁ β₂ ε' ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) :
    adaAdamTrajectory β₁ β₂ ε' ε x₀ g_seq H_seq 0 ω = (x₀, 0, 0) := rfl

theorem adaAdamTrajectory_succ (β₁ β₂ ε' ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    adaAdamTrajectory β₁ β₂ ε' ε x₀ g_seq H_seq (k + 1) ω =
      let st := adaAdamTrajectory β₁ β₂ ε' ε x₀ g_seq H_seq k ω
      adaAdamStep β₁ β₂ ε' ε k st.1 (g_seq k ω) st.2.1 st.2.2 (H_seq k ω) := rfl

/-- Multi-step state trajectory `(x_k, v_k)` generated by Ada-SGD with momentum
(Algorithm 4, Appendix J.2). -/
@[expose] noncomputable def adaMomentumTrajectory (β₁ ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) :
    ℕ → Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _ => (x₀, 0)
  | k + 1, ω =>
    let st := adaMomentumTrajectory β₁ ε x₀ g_seq H_seq k ω
    adaMomentumStep β₁ ε st.1 (g_seq k ω) st.2 (H_seq k ω)

@[simp]
theorem adaMomentumTrajectory_zero (β₁ ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) (ω : Ω) :
    adaMomentumTrajectory β₁ ε x₀ g_seq H_seq 0 ω = (x₀, 0) := rfl

theorem adaMomentumTrajectory_succ (β₁ ε : ℝ) (x₀ : EuclideanSpace ℝ ι)
    (g_seq : ℕ → Ω → EuclideanSpace ℝ ι) (H_seq : ℕ → Ω → Matrix ι ι ℝ) (k : ℕ) (ω : Ω) :
    adaMomentumTrajectory β₁ ε x₀ g_seq H_seq (k + 1) ω =
      let st := adaMomentumTrajectory β₁ ε x₀ g_seq H_seq k ω
      adaMomentumStep β₁ ε st.1 (g_seq k ω) st.2 (H_seq k ω) := rfl

end TrajectoryRecurrences

end AlgorithmicTrajectories

/-! ### 2. Contraction factors for Theorems 1 and 2 -/

section ContractionRates

/-- Linear optimality-gap contraction factor `ρ` in Theorem 1 (Section 4.3). -/
@[expose] noncomputable def theorem1Rate (m M γ ν ε : ℝ) : ℝ :=
  1 - (m * (1 - ν) ^ 2 * (1 - ε)) / (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m))

theorem theorem1Rate_def (m M γ ν ε : ℝ) :
    theorem1Rate m M γ ν ε =
      1 - (m * (1 - ν) ^ 2 * (1 - ε)) / (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m)) := rfl

theorem theorem1Rate_lt_one {m M γ ν ε : ℝ} (hm : 0 < m) (hM : 0 < M) (hγ : 0 < γ)
    (hν₁ : ν < 1) (hε₁ : ε < 1) :
    theorem1Rate m M γ ν ε < 1 := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν₁
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hpos :
      0 < (m * (1 - ν) ^ 2 * (1 - ε)) / (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m)) := by
    positivity
  rw [theorem1Rate_def]
  linarith

theorem theorem1Rate_pos {m M γ ν ε : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₀ : 0 < ε) :
    0 < theorem1Rate m M γ ν ε := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hnum_le : m * (1 - ν) ^ 2 * (1 - ε) ≤ m * 1 * 1 := by
    have h1 : (1 - ν) ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 - ε ≤ 1 := by linarith
    have h12 : (1 - ν) ^ 2 * (1 - ε) ≤ 1 := by nlinarith [sq_nonneg (1 - ν)]
    nlinarith [hm]
  have hden_ge : 2 * M ≤ 2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m) := by
    have h1 : 1 ≤ 1 + ν ^ 2 := by nlinarith
    have h2 : 1 ≤ 1 + γ / Real.sqrt m := by linarith [div_pos hγ hsqrt]
    have h12 : 1 ≤ (1 + ν ^ 2) * (1 + γ / Real.sqrt m) := by nlinarith
    nlinarith [hM]
  have hfrac_lt :
      (m * (1 - ν) ^ 2 * (1 - ε)) / (2 * (1 + ν ^ 2) * M * (1 + γ / Real.sqrt m)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [theorem1Rate_def]
  linarith

/-- Effective step-size coefficient `α = (1 - ν²)(1 - ε) / (M (1 + γ / √m))` in Lemma 4
(Section 4.8). -/
@[expose] noncomputable def alphaStep (m M γ ν ε : ℝ) : ℝ :=
  ((1 - ν ^ 2) * (1 - ε)) / (M * (1 + γ / Real.sqrt m))

theorem alphaStep_def (m M γ ν ε : ℝ) :
    alphaStep m M γ ν ε = ((1 - ν ^ 2) * (1 - ε)) / (M * (1 + γ / Real.sqrt m)) := rfl

theorem alphaStep_pos {m M γ ν ε : ℝ} (hm : 0 < m) (hM : 0 < M) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₁ : ε < 1) :
    0 < alphaStep m M γ ν ε := by
  have h1ν : 0 < 1 - ν ^ 2 := by nlinarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε₁
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  rw [alphaStep_def]
  positivity

/-- Linear optimality-gap contraction factor `ρ = 1 - m α` in Theorem 2 (Section 4.8). -/
@[expose] noncomputable def theorem2Rate (m M γ ν ε : ℝ) : ℝ :=
  1 - m * alphaStep m M γ ν ε

theorem theorem2Rate_def (m M γ ν ε : ℝ) :
    theorem2Rate m M γ ν ε = 1 - m * alphaStep m M γ ν ε := rfl

theorem theorem2Rate_eq (m M γ ν ε : ℝ) :
    theorem2Rate m M γ ν ε =
      1 - (m * (1 - ν ^ 2) * (1 - ε)) / (M * (1 + γ / Real.sqrt m)) := by
  rw [theorem2Rate_def, alphaStep_def]
  ring

theorem theorem2Rate_lt_one {m M γ ν ε : ℝ} (hm : 0 < m) (hM : 0 < M) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₁ : ε < 1) :
    theorem2Rate m M γ ν ε < 1 := by
  rw [theorem2Rate_def]
  linarith [mul_pos hm (alphaStep_pos hm hM hγ hν₀ hν₁ hε₁)]

theorem theorem2Rate_pos {m M γ ν ε : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hγ : 0 < γ)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 < theorem2Rate m M γ ν ε := by
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  have hsqrt : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hnum_le : m * (1 - ν ^ 2) * (1 - ε) ≤ m := by
    have h1 : 1 - ν ^ 2 ≤ 1 := by nlinarith
    have h2 : 1 - ε ≤ 1 := by linarith
    have h12 : (1 - ν ^ 2) * (1 - ε) ≤ 1 := by nlinarith [sq_nonneg ν]
    nlinarith [hm]
  have hden_gt : M < M * (1 + γ / Real.sqrt m) := by
    have h1 : 1 < 1 + γ / Real.sqrt m := by linarith [div_pos hγ hsqrt]
    nlinarith [hM]
  have hfrac_lt :
      (m * (1 - ν ^ 2) * (1 - ε)) / (M * (1 + γ / Real.sqrt m)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [theorem2Rate_eq]
  linarith

end ContractionRates

/-! ### 3. Theorem 1: One-step and multi-step probabilistic convergence -/

section Theorem1Probabilistic

private lemma indepFun_measureReal_inter_preimage_ge {Ω β β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace β']
    {μ : Measure Ω} {f : Ω → β} {g : Ω → β'}
    (hind : IndepFun f g μ) {S : Set β} {T : Set β'}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hE₁ : q₁ ≤ μ.real (f ⁻¹' S)) (hE₂ : q₂ ≤ μ.real (g ⁻¹' T)) :
    q₁ * q₂ ≤ μ.real (f ⁻¹' S ∩ g ⁻¹' T) := by
  have hinter : μ.real (f ⁻¹' S ∩ g ⁻¹' T) = μ.real (f ⁻¹' S) * μ.real (g ⁻¹' T) := by
    simp only [Measure.real, hind.measure_inter_preimage_eq_mul S T hS hT, ENNReal.toReal_mul]
  rw [hinter]
  exact mul_le_mul hE₁ hE₂ hq₂ measureReal_nonneg

private lemma continuous_fin_sum_apply {β E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset β) :
    Continuous (fun v : β → E ↦ ∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (continuous_apply a).add ih

private lemma measurable_comp_prod {Ω α β γ : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α × β → γ} {g : Ω → α} {h : Ω → β}
    (hf : Measurable f) (hg : Measurable[m] g) (hh : Measurable[m] h) :
    Measurable[m] (fun ω ↦ f (g ω, h ω)) :=
  hf.comp (hg.prodMk hh)

private lemma measurableSet_le_of_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    MeasurableSet[m] {ω | f ω ≤ g ω} :=
  measurableSet_le hf hg

private lemma biInter_range_succ {Ω : Type*} (E : ℕ → Set Ω) (j : ℕ) :
    (⋂ l ∈ Finset.range (j + 1), E l) = (⋂ l ∈ Finset.range j, E l) ∩ E j := by
  ext ω
  simp only [mem_iInter, Finset.mem_range, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun l hl ↦ h l (Nat.lt_succ_of_lt hl), h j (Nat.lt_succ_self j)⟩,
    fun ⟨h1, h2⟩ l hl ↦ (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (h1 l) (fun h ↦ h ▸ h2)⟩

/-- Measurability of the acute-angle projection residual squared `(g_k, g) ↦ ...`. -/
private lemma measurable_acuteAngleResidualSq {ι : Type*} [Fintype ι] :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      acuteAngleResidualSq p.1 p.2) := by
  change Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
    ‖(1 / ‖p.1‖) • p.1 - (inner ℝ p.1 p.2 / (‖p.1‖ * ‖p.2‖ ^ 2)) • p.2‖ ^ 2)
  have h1 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (1 / ‖p.1‖) • p.1) :=
    (measurable_const.div measurable_fst.norm).smul measurable_fst
  have h2 : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (inner ℝ p.1 p.2 / (‖p.1‖ * ‖p.2‖ ^ 2)) • p.2) :=
    (continuous_inner.measurable.div
      (measurable_fst.norm.mul (measurable_snd.norm.pow_const 2))).smul measurable_snd
  exact (h1.sub h2).norm.pow_const 2

private lemma continuous_gradient_of_contDiff {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 F) :
    Continuous (gradient F) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    (hf.fderiv_right (m := 1) (by norm_num)).continuous

private lemma continuous_subLocalGradNorm {ι : Type*} [Fintype ι] :
    Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ subLocalGradNorm p.1 p.2) := by
  have hofLp : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp) :=
    PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)
  have hmul : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦ p.1 *ᵥ p.2.ofLp) := by
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      ∑ j : ι, p.1 i j * p.2.ofLp j)
    exact (continuous_fin_sum_apply Finset.univ).comp <| continuous_pi fun j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp (hofLp.comp continuous_snd))
  have hdot : Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)) := by
    change Continuous (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι ↦
      ∑ i : ι, p.2.ofLp i * (p.1 *ᵥ p.2.ofLp) i)
    exact (continuous_fin_sum_apply Finset.univ).comp <| continuous_pi fun i ↦
      ((continuous_apply i).comp (hofLp.comp continuous_snd)).mul
        ((continuous_apply i).comp hmul)
  exact Real.continuous_sqrt.comp hdot

private lemma continuous_localGradNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 F) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ localGradNorm F p.1 p.2) :=
  continuous_subLocalGradNorm.comp
    (((continuous_hessianMat hf).comp continuous_fst).prodMk continuous_snd)

private lemma measurable_adaptiveSGDStep {ι : Type*} [Fintype ι] (ε : ℝ) :
    Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ adaptiveSGDStep q.1.1.1 q.1.1.2 q.1.2 q.2 ε) := by
  have hx : Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ q.1.1.1) := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hgk : Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ q.1.1.2) := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hg : Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ q.1.2) := measurable_snd.comp measurable_fst
  have hH : Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ q.2) := measurable_snd
  have hρ : Measurable (fun q : ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) ×
      Matrix ι ι ℝ ↦ gradInner q.1.1.2 q.1.2) :=
    continuous_inner.measurable.comp (hgk.prodMk hg)
  have hδeps : Measurable (fun q :
      ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) × Matrix ι ι ℝ ↦
      penalizedCurvature (subLocalGradNorm q.2 q.1.1.2) ε) :=
    (continuous_subLocalGradNorm.measurable.comp (hH.prodMk hgk)).div measurable_const
  exact hx.add ((hρ.div ((hρ.add hδeps).mul hδeps)).smul hgk.neg)

private lemma measurable_adaptiveSGDTrajectory {ι Ω : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 F) (x₀ : EuclideanSpace ℝ ι)
    {g_seq : ℕ → Ω → EuclideanSpace ℝ ι} {H_seq : ℕ → Ω → Matrix ι ι ℝ} {ε : ℝ}
    {m_hist : ℕ → MeasurableSpace Ω}
    (hm_mono : ∀ j, m_hist j ≤ m_hist (j + 1))
    (hg_meas : ∀ j, Measurable[m_hist (j + 1)] (g_seq j))
    (hH_meas : ∀ j, Measurable[m_hist (j + 1)] (H_seq j)) :
    ∀ k, Measurable[m_hist k] (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ j ih =>
    have hx_m : Measurable[m_hist (j + 1)] (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j) :=
      ih.mono (hm_mono j) le_rfl
    have hgF_m : Measurable[m_hist (j + 1)]
        (fun ω ↦ gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) :=
      (continuous_gradient_of_contDiff hf).measurable.comp hx_m
    exact (measurable_adaptiveSGDStep ε).comp
      (((hx_m.prodMk (hg_meas j)).prodMk hgF_m).prodMk (hH_meas j))

/-- Conditional Markov inequality on an `m`-measurable conditioning event `G` with an `m`-measurable
random threshold `A`: if `0 ≤ X` everywhere, `X` is integrable, `0 < A` on `G`, and
`μ[X | m] ≤ᵐ[μ] fun ω ↦ p * A ω`, then `(1 - p) * μ.real G ≤ μ.real (G ∩ {ω | X ω ≤ A ω})`. -/
private lemma cond_markov_inter_ge {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Set Ω} (hG : MeasurableSet[m] G)
    {X A : Ω → ℝ}
    (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    (hA_m : Measurable[m] A) (hA_pos : ∀ ω ∈ G, 0 < A ω)
    {p : ℝ} (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1)
    (hcond : μ[X | m] ≤ᵐ[μ] fun ω ↦ p * A ω) :
    (1 - p) * μ.real G ≤ μ.real (G ∩ {ω | X ω ≤ A ω}) := by
  have hA_mΩ : Measurable A := hA_m.mono hm le_rfl
  let E : Set Ω := {ω | X ω ≤ A ω}
  have hE_null : NullMeasurableSet E μ :=
    nullMeasurableSet_le hX_int.aemeasurable hA_mΩ.aemeasurable
  let G_n : ℕ → Set Ω := fun n ↦ G ∩ {ω | ((n : ℝ) + 1)⁻¹ ≤ A ω}
  have hGn_meas (n : ℕ) : MeasurableSet[m] (G_n n) :=
    hG.inter (measurableSet_le_of_measurable measurable_const hA_m)
  have hGn_mono : Monotone G_n := by
    intro n₁ n₂ hle ω hω
    have hinv : ((n₂ : ℝ) + 1)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact ⟨hω.1, hinv.trans hω.2⟩
  have hGn_union : (⋃ n : ℕ, G_n n) = G := by
    ext ω
    simp only [mem_iUnion, G_n, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨_, hωG, _⟩ ↦ hωG, fun hωG ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hA_pos ω hωG)
    exact ⟨n, hωG, by simpa [one_div] using hn.le⟩
  have hGn_bound (n : ℕ) : (1 - p) * μ.real (G_n n) ≤ μ.real (G_n n ∩ E) := by
    have hGn_mΩ : MeasurableSet (G_n n) := hm _ (hGn_meas n)
    let w : Ω → ℝ := (G_n n).indicator (fun ω ↦ (A ω)⁻¹)
    have hw_sm : StronglyMeasurable[m] w :=
      (hA_m.inv.stronglyMeasurable).indicator (hGn_meas n)
    have hw_nonneg (ω : Ω) : 0 ≤ w ω := by
      by_cases hω : ω ∈ G_n n
      · simp only [w, Set.indicator_of_mem hω, inv_nonneg]
        exact (hA_pos ω hω.1).le
      · simp [w, Set.indicator_of_notMem hω]
    have hw_bdd (ω : Ω) : ‖w ω‖ ≤ (n : ℝ) + 1 := by
      by_cases hω : ω ∈ G_n n
      · simp only [w, Set.indicator_of_mem hω, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (hA_pos ω hω.1).le)]
        simpa [inv_inv] using inv_anti₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) hω.2
      · simp only [w, Set.indicator_of_notMem hω, norm_zero]; positivity
    have hwX_int : Integrable (fun ω ↦ w ω * X ω) μ :=
      hX_int.bdd_mul (hw_sm.mono hm).aestronglyMeasurable (Eventually.of_forall hw_bdd)
    have h_ind_le (ω : Ω) : (G_n n ∩ Eᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ≤ w ω * X ω := by
      by_cases hω : ω ∈ G_n n ∩ Eᶜ
      · rw [Set.indicator_of_mem hω]
        have hlt : A ω < X ω := not_le.mp hω.2
        simp only [w, Set.indicator_of_mem hω.1]
        rw [inv_mul_eq_div, one_le_div (hA_pos ω hω.1.1)]
        exact hlt.le
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (hw_nonneg ω) (hX_nonneg ω)
    have h_ind_int : Integrable ((G_n n ∩ Eᶜ).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator₀ (hGn_mΩ.nullMeasurableSet.inter hE_null.compl)
    have h_int_wX : ∫ ω, w ω * X ω ∂μ ≤ p * μ.real (G_n n) := by
      have h_pull := condExp_stronglyMeasurable_mul_of_bound hm hw_sm hX_int ((n : ℝ) + 1)
        (Eventually.of_forall hw_bdd)
      have h_ae_le : (fun ω ↦ w ω * (μ[X | m]) ω) ≤ᵐ[μ]
          (fun ω ↦ (G_n n).indicator (fun _ ↦ p) ω) := by
        filter_upwards [hcond] with ω hω
        by_cases hmem : ω ∈ G_n n
        · simp only [w, Set.indicator_of_mem hmem]
          have hAω : 0 < A ω := hA_pos ω hmem.1
          calc
            (A ω)⁻¹ * (μ[X | m]) ω ≤ (A ω)⁻¹ * (p * A ω) :=
              mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr hAω.le)
            _ = p := by field_simp [hAω.ne']
        · simp [w, Set.indicator_of_notMem hmem]
      calc
        ∫ ω, w ω * X ω ∂μ = ∫ ω, (μ[fun ω' ↦ w ω' * X ω' | m]) ω ∂μ := (integral_condExp hm).symm
        _ = ∫ ω, w ω * (μ[X | m]) ω ∂μ := integral_congr_ae h_pull
        _ ≤ ∫ ω, (G_n n).indicator (fun _ ↦ p) ω ∂μ :=
            integral_mono_ae
              (integrable_condExp.bdd_mul (hw_sm.mono hm).aestronglyMeasurable
                (Eventually.of_forall hw_bdd))
              ((integrable_const p).indicator hGn_mΩ) h_ae_le
        _ = p * μ.real (G_n n) := by
            rw [integral_indicator_const p hGn_mΩ, smul_eq_mul, mul_comm]
    have h_compl_le : μ.real (G_n n ∩ Eᶜ) ≤ p * μ.real (G_n n) := by
      have h_eq : ∫ ω, (G_n n ∩ Eᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (G_n n ∩ Eᶜ) := by
        rw [integral_indicator₀ (hGn_mΩ.nullMeasurableSet.inter hE_null.compl),
          setIntegral_const, smul_eq_mul, mul_one]
      calc
        μ.real (G_n n ∩ Eᶜ) = ∫ ω, (G_n n ∩ Eᶜ).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := h_eq.symm
        _ ≤ ∫ ω, w ω * X ω ∂μ := integral_mono h_ind_int hwX_int h_ind_le
        _ ≤ p * μ.real (G_n n) := h_int_wX
    have h_split : μ (G_n n ∩ E) + μ (G_n n ∩ Eᶜ) = μ (G_n n) := by
      simpa only [Set.sdiff_eq] using measure_inter_add_sdiff₀ (G_n n) hE_null
    have h_split_real : μ.real (G_n n ∩ E) + μ.real (G_n n ∩ Eᶜ) = μ.real (G_n n) := by
      simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        h_split]
    linarith [_hp₀, _hp₁]
  have h_tendsto_G : Tendsto (fun n ↦ μ.real (G_n n)) atTop (nhds (μ.real G)) := by
    have h1 : Tendsto (fun n ↦ μ (G_n n)) atTop (nhds (μ (⋃ n : ℕ, G_n n))) :=
      @tendsto_measure_iUnion_atTop Ω ℕ mΩ μ G_n _ _ hGn_mono
    rw [hGn_union] at h1
    exact (ENNReal.tendsto_toReal (measure_ne_top μ G)).comp h1
  exact le_of_tendsto (tendsto_const_nhds.mul h_tendsto_G) <| Eventually.of_forall fun n ↦
    (hGn_bound n).trans (measureReal_mono (Set.inter_subset_inter_left E Set.inter_subset_left))

/-- Two-stage conditional Markov chain rule: given an `m_k`-measurable past good event `G`, an
`m_k`-conditional acute-angle bound (threshold `ν²`) and an `m_g`-conditional Hessian curvature
bound (threshold `ε² δ_k(ω)⁴` with `m_k ≤ m_g`), the joint good event has probability at least
`(1 - p)² * μ.real G`. -/
private lemma prob_good_inter_cond_markov {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {m_k m_g mΩ : MeasurableSpace Ω}
    (hm_kg : m_k ≤ m_g) (hm_g : m_g ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M ν ε p : ℝ}
    (hf : ContDiff ℝ 2 F) (hreg : HasHessianRegularity F m M)
    {G : Set Ω} (hG : MeasurableSet[m_k] G)
    {x_k g_k : Ω → EuclideanSpace ℝ ι} {H_k : Ω → Matrix ι ι ℝ}
    (hx_meas : Measurable[m_k] x_k) (hg_meas : Measurable[m_g] g_k)
    (hν₀ : 0 < ν) (hε₀ : 0 < ε) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hint_g : Integrable (fun ω ↦ acuteAngleResidualSq (g_k ω) (gradient F (x_k ω))) μ)
    (hcond_g : μ[fun ω ↦ acuteAngleResidualSq (g_k ω) (gradient F (x_k ω)) | m_k] ≤ᵐ[μ]
      fun _ ↦ p * ν ^ 2)
    (hint_H : Integrable (fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F (x_k ω) (g_k ω) ^ 2) ^ 2) μ)
    (hcond_H : μ[fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F (x_k ω) (g_k ω) ^ 2) ^ 2 | m_g] ≤ᵐ[μ]
      fun ω ↦ p * (ε ^ 2 * localGradNorm F (x_k ω) (g_k ω) ^ 4))
    (hgk_ne : ∀ ω ∈ G, g_k ω ≠ 0) :
    (1 - p) ^ 2 * μ.real G ≤ μ.real (G ∩
      ({ω | acuteAngleResidualSq (g_k ω) (gradient F (x_k ω)) ≤ ν ^ 2} ∩
       {ω | (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F (x_k ω) (g_k ω) ^ 2) ^ 2 ≤
         ε ^ 2 * localGradNorm F (x_k ω) (g_k ω) ^ 4})) := by
  let E_g : Set Ω := {ω | acuteAngleResidualSq (g_k ω) (gradient F (x_k ω)) ≤ ν ^ 2}
  let E_H : Set Ω := {ω |
    (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F (x_k ω) (g_k ω) ^ 2) ^ 2 ≤
      ε ^ 2 * localGradNorm F (x_k ω) (g_k ω) ^ 4}
  have h1 : (1 - p) * μ.real G ≤ μ.real (G ∩ E_g) :=
    cond_markov_inter_ge (hm_kg.trans hm_g) hG (fun ω ↦ acuteAngleResidualSq_nonneg _ _) hint_g
      measurable_const (fun _ _ ↦ sq_pos_of_pos hν₀) hp₀ hp₁ hcond_g
  have hx_mg : Measurable[m_g] x_k := hx_meas.mono hm_kg le_rfl
  have hgrad_mg : Measurable[m_g] (fun ω ↦ gradient F (x_k ω)) :=
    (continuous_gradient_of_contDiff hf).measurable.comp hx_mg
  have hGEg_mg : MeasurableSet[m_g] (G ∩ E_g) :=
    (hm_kg _ hG).inter (measurableSet_le_of_measurable
      (measurable_comp_prod measurable_acuteAngleResidualSq hg_meas hgrad_mg) measurable_const)
  have hA_m : Measurable[m_g] (fun ω ↦ ε ^ 2 * localGradNorm F (x_k ω) (g_k ω) ^ 4) :=
    measurable_const.mul ((measurable_comp_prod (continuous_localGradNorm hf).measurable
      hx_mg hg_meas).pow_const 4)
  have hA_pos : ∀ ω ∈ G ∩ E_g, 0 < ε ^ 2 * localGradNorm F (x_k ω) (g_k ω) ^ 4 := by
    intro ω hω
    have hδ_pos : 0 < localGradNorm F (x_k ω) (g_k ω) := by
      rw [localGradNorm_def]
      exact (hessianLocalNorm_pos_iff (posDef_hessianMat_of_regularity hf hreg (x_k ω))
        (g_k ω)).mpr (hgk_ne ω hω.1)
    exact mul_pos (sq_pos_of_pos hε₀) (pow_pos hδ_pos 4)
  have h2 : (1 - p) * μ.real (G ∩ E_g) ≤ μ.real ((G ∩ E_g) ∩ E_H) :=
    cond_markov_inter_ge hm_g hGEg_mg (fun _ ↦ sq_nonneg _) hint_H hA_m hA_pos hp₀ hp₁ hcond_H
  rw [Set.inter_assoc] at h2
  calc
    (1 - p) ^ 2 * μ.real G = (1 - p) * ((1 - p) * μ.real G) := by ring
    _ ≤ (1 - p) * μ.real (G ∩ E_g) := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp₁)
    _ ≤ μ.real (G ∩ (E_g ∩ E_H)) := h2

/-- **Theorem 1 (One-step high-probability contraction)** (Section 4.3, Theorem 1; proof in
Appendix I, `main.tex:405-412`, `main.tex:733-818`): under Assumptions 1–4, if independent
gradient and Hessian batches `S_k` and `X_k` satisfy the sample-size bounds of Lemmas 2 and 3
at `x_k`, then with probability at least `(1 - p) * (1 - δ)`,
`F(x_{k+1}) - F(x^*) ≤ theorem1Rate m M γ ν ε * (F(x_k) - F(x^*))`. -/
theorem theorem1_one_step_prob {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε p δ : ℝ} {B_g B_h : ℕ}
    (hB_g : 0 < B_g) (hB_h : 0 < B_h)
    (hf : Optimization.IsSelfConcordant F 1)
    (hreg : HasHessianRegularity F m M)
    {xstar x_k : EuclideanSpace ℝ ι}
    (hxstar : IsMinOn F Set.univ xstar)
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {g_sample : Fin B_g → Ω → EuclideanSpace ℝ ι}
    {H_sample : Fin B_h → Ω → Matrix ι ι ℝ}
    (h_ind_batches : IndepFun (fun ω j ↦ g_sample j ω) (fun ω j ↦ H_sample j ω) μ)
    (hg_indep : iIndepFun g_sample μ) (hg_meas : ∀ j, AEMeasurable (g_sample j) μ)
    {G : ℝ} (hG : 0 < G) (hg_bound : ∀ j, ∀ᵐ ω ∂μ, ‖g_sample j ω‖ ≤ G)
    (hg_mean : ∀ j, ∫ ω, g_sample j ω ∂μ = gradient F x_k)
    (ht_small : (ν / (1 + ν)) * ‖gradient F x_k‖ < 2 * G)
    (hBg_size :
      4 * (G / ((ν / (1 + ν)) * ‖gradient F x_k‖)) ^ 2 *
        (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B_g : ℝ))
    (hH_indep : iIndepFun H_sample μ) (hH_meas : ∀ j, AEMeasurable (H_sample j) μ)
    (hH_symm : ∀ j, ∀ᵐ ω ∂μ, (H_sample j ω).IsSymm)
    (hH_bound : ∀ j, ∀ᵐ ω ∂μ,
      (0 : Matrix ι ι ℝ) ≤ H_sample j ω ∧ H_sample j ω ≤ M • (1 : Matrix ι ι ℝ))
    (hH_mean : ∀ j, ∫ ω, H_sample j ω ∂μ = hessianMat F x_k)
    (hBh_size :
      16 * conditionNumber m M ^ 2 * Real.log (2 * (Fintype.card ι : ℝ) / p) / ε ^ 2 ≤
        (B_h : ℝ)) :
    (1 - p) * (1 - δ) ≤ μ.real {ω |
      let g_k := (1 / (B_g : ℝ)) • ∑ j : Fin B_g, g_sample j ω
      let H_k := (1 / (B_h : ℝ)) • ∑ j : Fin B_h, H_sample j ω
      F (adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε) - F xstar ≤
        theorem1Rate m M γ ν ε * (F x_k - F xstar)} := by
  have hm : 0 < m := hreg.1
  have hmM : m ≤ M := hreg.2.1
  have hM : 0 < M := lt_of_lt_of_le hm hmM
  by_cases hg0 : gradient F x_k = 0
  · have hpl := grad_norm_sq_ge_of_hessianRegularity
      (hf.contDiff.of_le (by norm_num)) hreg hxstar x_k
    rw [hg0, norm_zero] at hpl
    have hgap0 : F x_k - F xstar = 0 :=
      le_antisymm (by nlinarith) (sub_nonneg.mpr (hxstar (Set.mem_univ x_k)))
    have hsub : Set.univ ⊆ {ω |
        let g_k := (1 / (B_g : ℝ)) • ∑ j : Fin B_g, g_sample j ω
        let H_k := (1 / (B_h : ℝ)) • ∑ j : Fin B_h, H_sample j ω
        F (adaptiveSGDStep x_k g_k (gradient F x_k) H_k ε) - F xstar ≤
          theorem1Rate m M γ ν ε * (F x_k - F xstar)} := fun ω _ ↦ by
      simp only [mem_ofPred_eq, hg0, adaptiveSGDStep_def, gradInner_def, inner_zero_right,
        adaptiveStepSize_def, zero_div, zero_smul, add_zero, hgap0, mul_zero, le_refl]
    have huniv_le : (1 - p) * (1 - δ) ≤ μ.real Set.univ := by
      rw [probReal_univ]
      nlinarith [hp₀, hp₁, hδ₀, hδ₁]
    exact huniv_le.trans (measureReal_mono (h₂ := measure_ne_top μ _) hsub)
  · let g_avg : (Fin B_g → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
      fun v ↦ (1 / (B_g : ℝ)) • ∑ j : Fin B_g, v j
    let H_avg : (Fin B_h → Matrix ι ι ℝ) → Matrix ι ι ℝ :=
      fun w ↦ (1 / (B_h : ℝ)) • ∑ j : Fin B_h, w j
    let S_g : Set (Fin B_g → EuclideanSpace ℝ ι) :=
      {v | ‖gradient F x_k - g_avg v‖ ≤ ν * ‖g_avg v‖}
    let S_H : Set (Fin B_h → Matrix ι ι ℝ) :=
      {w | (∀ j, (w j).IsSymm) ∧
        (∀ j, (0 : Matrix ι ι ℝ) ≤ w j ∧ w j ≤ M • (1 : Matrix ι ι ℝ)) ∧
        ‖H_avg w - hessianMat F x_k‖ ≤ ε * m}
    have hg_avg_cont : Continuous g_avg :=
      (continuous_const_smul _).comp (continuous_fin_sum_apply Finset.univ)
    have hH_avg_cont : Continuous H_avg :=
      (continuous_const_smul _).comp (continuous_fin_sum_apply Finset.univ)
    have hSg_meas : MeasurableSet S_g :=
      (isClosed_le (continuous_const.sub hg_avg_cont).norm
        (hg_avg_cont.norm.const_mul ν)).measurableSet
    have hSH_meas : MeasurableSet S_H := by
      have h1 : MeasurableSet (⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | (w j).IsSymm}) :=
        MeasurableSet.iInter fun j ↦
          (isClosed_eq (continuous_apply j).matrix_transpose (continuous_apply j)).measurableSet
      have h2 : MeasurableSet
          (⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | (0 : Matrix ι ι ℝ) ≤ w j}) :=
        MeasurableSet.iInter fun j ↦
          (isClosed_le continuous_const (continuous_apply j)).measurableSet
      have h3 : MeasurableSet
          (⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | w j ≤ M • (1 : Matrix ι ι ℝ)}) :=
        MeasurableSet.iInter fun j ↦
          (isClosed_le (continuous_apply j) continuous_const).measurableSet
      have h4 : MeasurableSet
          {w : Fin B_h → Matrix ι ι ℝ | ‖H_avg w - hessianMat F x_k‖ ≤ ε * m} :=
        (isClosed_le (hH_avg_cont.sub continuous_const).norm continuous_const).measurableSet
      have h_eq : S_H =
          (⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | (w j).IsSymm}) ∩
            ((⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | (0 : Matrix ι ι ℝ) ≤ w j}) ∩
              ((⋂ j : Fin B_h, {w : Fin B_h → Matrix ι ι ℝ | w j ≤ M • (1 : Matrix ι ι ℝ)}) ∩
                {w : Fin B_h → Matrix ι ι ℝ | ‖H_avg w - hessianMat F x_k‖ ≤ ε * m})) := by
        ext w
        simp only [S_H, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.1, fun j ↦ (h.2.1 j).1, fun j ↦ (h.2.1 j).2, h.2.2⟩,
          fun h ↦ ⟨h.1, fun j ↦ ⟨h.2.1 j, h.2.2.1 j⟩, h.2.2.2⟩⟩
      rw [h_eq]
      exact h1.inter (h2.inter (h3.inter h4))
    have hEH_ae : ∀ᵐ ω ∂μ, (∀ j, (H_sample j ω).IsSymm) ∧
        (∀ j, (0 : Matrix ι ι ℝ) ≤ H_sample j ω ∧ H_sample j ω ≤ M • (1 : Matrix ι ι ℝ)) :=
      (ae_all_iff.mpr fun j ↦ (hH_symm j).and (hH_bound j)).mono fun ω h ↦
        ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩
    have hEH_conc := hessian_subsampling_concentration hB_h hH_indep hH_meas hH_symm hH_bound
      hH_mean hm hmM (hreg.2.2 x_k) hε₀ hε₁ hp₀ hp₁ hBh_size
    have hEH_eq : μ.real ((fun ω j ↦ H_sample j ω) ⁻¹' S_H) =
        μ.real {ω | ‖H_avg (fun j ↦ H_sample j ω) - hessianMat F x_k‖ ≤ ε * m} := by
      refine measureReal_congr (Eventually.mp hEH_ae (Eventually.of_forall fun ω hω ↦ ?_))
      simp only [preimage_ofPred_eq, S_H, mem_ofPred_eq]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hω.1, hω.2, h⟩⟩
    have hEH_prob : 1 - p ≤ μ.real ((fun ω j ↦ H_sample j ω) ⁻¹' S_H) := by
      rw [hEH_eq]; exact hEH_conc
    have hEg_prob : 1 - δ ≤ μ.real ((fun ω j ↦ g_sample j ω) ⁻¹' S_g) :=
      gradient_subsampling_concentration hB_g hg_indep hg_meas hG hg_bound hg_mean hg0
        hν₀ hν₁ hδ₀ hδ₁ ht_small hBg_size
    have hinter_prob : (1 - p) * (1 - δ) ≤
        μ.real (((fun ω j ↦ g_sample j ω) ⁻¹' S_g) ∩ ((fun ω j ↦ H_sample j ω) ⁻¹' S_H)) := by
      rw [mul_comm]
      exact indepFun_measureReal_inter_preimage_ge h_ind_batches hSg_meas hSH_meas
        (by linarith) hEg_prob hEH_prob
    refine hinter_prob.trans (measureReal_mono (h₂ := measure_ne_top μ _) fun ω ⟨hg_ok, hH_ok⟩ ↦ ?_)
    simp only [preimage_ofPred_eq, S_g, S_H, g_avg, H_avg, mem_ofPred_eq] at hg_ok hH_ok ⊢
    set g_k : EuclideanSpace ℝ ι := (1 / (B_g : ℝ)) • ∑ j : Fin B_g, g_sample j ω
    set H_k : Matrix ι ι ℝ := (1 / (B_h : ℝ)) • ∑ j : Fin B_h, H_sample j ω
    have hg_k0 : g_k ≠ 0 := by
      intro hg_k_zero
      rw [hg_k_zero, norm_zero, mul_zero, norm_le_zero_iff, sub_zero] at hg_ok
      exact hg0 hg_ok
    have hB_h_pos : (0 : ℝ) < (B_h : ℝ) := Nat.cast_pos.mpr hB_h
    have hH_quad_nonneg : 0 ≤ g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) := by
      have hsum_psd : (0 : Matrix ι ι ℝ) ≤ ∑ j : Fin B_h, H_sample j ω :=
        Finset.sum_nonneg fun j _ ↦ (hH_ok.2.1 j).1
      have hpsd : (0 : Matrix ι ι ℝ) ≤ H_k :=
        Matrix.le_iff.mpr (by
          simpa [H_k, sub_zero] using (Matrix.le_iff.mp hsum_psd).smul
            (show (0 : ℝ) ≤ 1 / (B_h : ℝ) by positivity))
      simpa using Matrix.dotProduct_mulVec_le_of_loewner hpsd g_k.ofLp
    have hH_quad_upper : g_k.ofLp ⬝ᵥ (H_k *ᵥ g_k.ofLp) ≤ M * ‖g_k‖ ^ 2 := by
      have hsum_le : ∑ j : Fin B_h, H_sample j ω ≤ ∑ _j : Fin B_h, M • (1 : Matrix ι ι ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (hH_ok.2.1 j).2
      have hsum_le' : ∑ j : Fin B_h, H_sample j ω ≤ ((B_h : ℝ) * M) • (1 : Matrix ι ι ℝ) := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul] using hsum_le
      have hle_M : H_k ≤ M • (1 : Matrix ι ι ℝ) := by
        have h1 : (1 / (B_h : ℝ)) • (∑ j : Fin B_h, H_sample j ω) ≤
            (1 / (B_h : ℝ)) • (((B_h : ℝ) * M) • (1 : Matrix ι ι ℝ)) :=
          Matrix.le_iff.mpr (by
            have hsmul := (Matrix.le_iff.mp hsum_le').smul
              (show (0 : ℝ) ≤ 1 / (B_h : ℝ) by positivity)
            rwa [smul_sub] at hsmul)
        have h2 : (1 / (B_h : ℝ)) • (((B_h : ℝ) * M) • (1 : Matrix ι ι ℝ)) =
            M • (1 : Matrix ι ι ℝ) := by
          rw [smul_smul]
          congr 1
          field_simp [hB_h_pos.ne']
        exact h1.trans_eq h2
      have hquad := Matrix.dotProduct_mulVec_le_of_loewner hle_M g_k.ofLp
      have hnorm_sq : g_k.ofLp ⬝ᵥ g_k.ofLp = ‖g_k‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq]
        using hquad
    have hcurv := (delta_ratio_bounds_of_hessian_opNorm hreg hε₀ hε₁
      hH_quad_nonneg hH_ok.2.2).2
    exact one_step_opt_gap_contract_theorem1_det hf hreg hxstar hgrad_bdd hγ hν₀ hν₁ hε₁
      hg_k0 hg_ok hH_quad_upper hcurv

private lemma trajectory_gap_le_pow {ι Ω : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → ℝ} {xstar x₀ : EuclideanSpace ℝ ι}
    {g_seq : ℕ → Ω → EuclideanSpace ℝ ι} {H_seq : ℕ → Ω → Matrix ι ι ℝ}
    {ε ρ : ℝ} (hρ_nonneg : 0 ≤ ρ) (ω : Ω) (k : ℕ)
    (hstep : ∀ j < k,
      F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε (j + 1) ω) - F xstar ≤
        ρ * (F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) - F xstar)) :
    F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω) - F xstar ≤
      ρ ^ k * (F x₀ - F xstar) := by
  induction k with
  | zero => rw [adaptiveSGDTrajectory_zero]; simp
  | succ n ih =>
    have h_prev := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have h_curr := hstep n (Nat.lt_succ_self n)
    calc
      F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε (n + 1) ω) - F xstar
          ≤ ρ * (F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε n ω) - F xstar) := h_curr
      _ ≤ ρ * (ρ ^ n * (F x₀ - F xstar)) := mul_le_mul_of_nonneg_left h_prev hρ_nonneg
      _ = ρ ^ (n + 1) * (F x₀ - F xstar) := by ring

/-- **Theorem 1 (Multi-step linear convergence with probability `((1 - p)(1 - δ))^k`)**
(Section 4.3, Theorem 1; proof in Appendix I): under Assumptions 1–4, if at each iteration `j`
the gradient and Hessian batches `(g_sample j, H_sample j)` are drawn conditionally on the history
`m_hist j` via a Markov kernel `κ j` whose per-history law satisfies the independent-batch
conditions and sample-size bounds of Lemmas 2 and 3 at the current iterate `x_j(ω)`, then for
every `k`, `F(x_k) - F(x^*) ≤ theorem1Rate m M γ ν ε ^ k * (F(x_0) - F(x^*))` holds with
probability at least `((1 - p) * (1 - δ)) ^ k`. -/
theorem theorem1_multi_step_prob {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε p δ : ℝ}
    {B_g B_h : ℕ → ℕ} (hB_g : ∀ j, 0 < B_g j) (hB_h : ∀ j, 0 < B_h j)
    (hf : Optimization.IsSelfConcordant F 1)
    (hreg : HasHessianRegularity F m M)
    {xstar x₀ : EuclideanSpace ℝ ι}
    (hxstar : IsMinOn F Set.univ xstar)
    (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {m_hist : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ j, m_hist j ≤ mΩ)
    (hm_mono : ∀ j, m_hist j ≤ m_hist (j + 1))
    {g_sample : (j : ℕ) → Fin (B_g j) → Ω → EuclideanSpace ℝ ι}
    {H_sample : (j : ℕ) → Fin (B_h j) → Ω → Matrix ι ι ℝ}
    (hg_step_meas : ∀ j i, Measurable[m_hist (j + 1)] (g_sample j i))
    (hH_step_meas : ∀ j i, Measurable[m_hist (j + 1)] (H_sample j i))
    {κ : (j : ℕ) → @Kernel Ω ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ))
      (m_hist j) inferInstance}
    [∀ j, IsMarkovKernel (κ j)]
    (hκ_disint : ∀ j (A : Set Ω), MeasurableSet[m_hist j] A →
      ∀ (S : Set ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ))),
        MeasurableSet S →
        μ (A ∩ {ω | ((fun i ↦ g_sample j i ω), (fun i ↦ H_sample j i ω)) ∈ S}) =
          ∫⁻ ω in A, κ j ω S ∂μ)
    (hgrad_bdd : ∀ j ω,
      let g_seq := fun l ω' ↦ (1 / (B_g l : ℝ)) • ∑ i : Fin (B_g l), g_sample l i ω'
      let H_seq := fun l ω' ↦ (1 / (B_h l : ℝ)) • ∑ i : Fin (B_h l), H_sample l i ω'
      ‖gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)‖ ≤ γ)
    (h_ind_batches : ∀ j ω,
      IndepFun (Prod.fst : (Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ) → _)
        Prod.snd (κ j ω))
    (hg_indep : ∀ j ω,
      iIndepFun (fun i (z : (Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)) ↦
        z.1 i) (κ j ω))
    {G : ℕ → Ω → ℝ} (hG : ∀ j ω, 0 < G j ω)
    (hg_bound : ∀ j ω i, ∀ᵐ z ∂(κ j ω), ‖z.1 i‖ ≤ G j ω)
    (hg_mean : ∀ j ω i,
      let g_seq := fun l ω' ↦ (1 / (B_g l : ℝ)) • ∑ l' : Fin (B_g l), g_sample l l' ω'
      let H_seq := fun l ω' ↦ (1 / (B_h l : ℝ)) • ∑ l' : Fin (B_h l), H_sample l l' ω'
      ∫ z, z.1 i ∂(κ j ω) = gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω))
    (ht_small : ∀ j ω,
      let g_seq := fun l ω' ↦ (1 / (B_g l : ℝ)) • ∑ l' : Fin (B_g l), g_sample l l' ω'
      let H_seq := fun l ω' ↦ (1 / (B_h l : ℝ)) • ∑ l' : Fin (B_h l), H_sample l l' ω'
      (ν / (1 + ν)) * ‖gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)‖ < 2 * G j ω)
    (hBg_size : ∀ j ω,
      let g_seq := fun l ω' ↦ (1 / (B_g l : ℝ)) • ∑ l' : Fin (B_g l), g_sample l l' ω'
      let H_seq := fun l ω' ↦ (1 / (B_h l : ℝ)) • ∑ l' : Fin (B_h l), H_sample l l' ω'
      let g_j := gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)
      g_j ≠ 0 →
        4 * (G j ω / ((ν / (1 + ν)) * ‖g_j‖)) ^ 2 *
          (1 + Real.sqrt (8 * Real.log (1 / δ))) ^ 2 ≤ (B_g j : ℝ))
    (hH_indep : ∀ j ω,
      iIndepFun (fun i (z : (Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)) ↦
        z.2 i) (κ j ω))
    (hH_symm : ∀ j ω i, ∀ᵐ z ∂(κ j ω), (z.2 i).IsSymm)
    (hH_bound : ∀ j ω i, ∀ᵐ z ∂(κ j ω),
      (0 : Matrix ι ι ℝ) ≤ z.2 i ∧ z.2 i ≤ M • (1 : Matrix ι ι ℝ))
    (hH_mean : ∀ j ω i,
      let g_seq := fun l ω' ↦ (1 / (B_g l : ℝ)) • ∑ l' : Fin (B_g l), g_sample l l' ω'
      let H_seq := fun l ω' ↦ (1 / (B_h l : ℝ)) • ∑ l' : Fin (B_h l), H_sample l l' ω'
      ∫ z, z.2 i ∂(κ j ω) = hessianMat F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω))
    (hBh_size : ∀ j,
      16 * conditionNumber m M ^ 2 * Real.log (2 * (Fintype.card ι : ℝ) / p) / ε ^ 2 ≤
        (B_h j : ℝ))
    (k : ℕ) :
    let g_seq := fun j ω ↦ (1 / (B_g j : ℝ)) • ∑ i : Fin (B_g j), g_sample j i ω
    let H_seq := fun j ω ↦ (1 / (B_h j : ℝ)) • ∑ i : Fin (B_h j), H_sample j i ω
    ((1 - p) * (1 - δ)) ^ k ≤ μ.real {ω |
      F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω) - F xstar ≤
        theorem1Rate m M γ ν ε ^ k * (F x₀ - F xstar)} := by
  intro g_seq H_seq
  have hm : 0 < m := hreg.1
  have hmM : m ≤ M := hreg.2.1
  have hf2 : ContDiff ℝ 2 F := hf.contDiff.of_le (by norm_num)
  have hg_seq_meas (j : ℕ) : Measurable[m_hist (j + 1)] (g_seq j) :=
    ((continuous_const_smul (1 / (B_g j : ℝ))).comp
      (continuous_fin_sum_apply Finset.univ)).measurable.comp
      (@Measurable.of_eval Ω (Fin (B_g j)) (fun _ ↦ EuclideanSpace ℝ ι)
        (m_hist (j + 1)) _ (fun ω i ↦ g_sample j i ω) (fun i ↦ hg_step_meas j i))
  have hH_seq_meas (j : ℕ) : Measurable[m_hist (j + 1)] (H_seq j) :=
    ((continuous_const_smul (1 / (B_h j : ℝ))).comp
      (continuous_fin_sum_apply Finset.univ)).measurable.comp
      (@Measurable.of_eval Ω (Fin (B_h j)) (fun _ ↦ Matrix ι ι ℝ)
        (m_hist (j + 1)) _ (fun ω i ↦ H_sample j i ω) (fun i ↦ hH_step_meas j i))
  have hx_meas : ∀ j, Measurable[m_hist j] (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j) :=
    measurable_adaptiveSGDTrajectory hf2 x₀ hm_mono hg_seq_meas hH_seq_meas
  let E_step : ℕ → Set Ω := fun j ↦ {ω |
    let x_j := adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω
    let x_next := adaptiveSGDTrajectory F x₀ g_seq H_seq ε (j + 1) ω
    F x_next - F xstar ≤ theorem1Rate m M γ ν ε * (F x_j - F xstar)}
  have hE_meas (j : ℕ) : MeasurableSet[m_hist (j + 1)] (E_step j) := by
    have hFx_j : Measurable[m_hist (j + 1)]
        (fun ω ↦ F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) :=
      hf2.continuous.measurable.comp ((hx_meas j).mono (hm_mono j) le_rfl)
    have hFx_next : Measurable[m_hist (j + 1)]
        (fun ω ↦ F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε (j + 1) ω)) :=
      hf2.continuous.measurable.comp (hx_meas (j + 1))
    exact measurableSet_le_of_measurable
      (hFx_next.sub measurable_const) (measurable_const.mul (hFx_j.sub measurable_const))
  let G_pref : ℕ → Set Ω := fun n ↦ ⋂ j ∈ Finset.range n, E_step j
  have hG_meas : ∀ n, MeasurableSet[m_hist n] (G_pref n) := by
    intro n
    induction n with
    | zero => simp [G_pref]
    | succ j ih =>
      rw [show G_pref (j + 1) = G_pref j ∩ E_step j from biInter_range_succ E_step j]
      exact (hm_mono j _ ih).inter (hE_meas j)
  have hq_nonneg : 0 ≤ (1 - p) * (1 - δ) :=
    mul_nonneg (sub_nonneg.mpr hp₁.le) (sub_nonneg.mpr hδ₁.le)
  have h_pref_prob : ∀ n, ((1 - p) * (1 - δ)) ^ n ≤ μ.real (G_pref n) := by
    intro n
    induction n with
    | zero => simp [G_pref]
    | succ j ih =>
      rw [show G_pref (j + 1) = G_pref j ∩ E_step j from biInter_range_succ E_step j]
      let xj : Ω → EuclideanSpace ℝ ι := adaptiveSGDTrajectory F x₀ g_seq H_seq ε j
      let g_avg_fn : (Fin (B_g j) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι :=
        fun v ↦ (1 / (B_g j : ℝ)) • ∑ i : Fin (B_g j), v i
      let H_avg_fn : (Fin (B_h j) → Matrix ι ι ℝ) → Matrix ι ι ℝ :=
        fun w ↦ (1 / (B_h j : ℝ)) • ∑ i : Fin (B_h j), w i
      let S_pair : Set (EuclideanSpace ℝ ι ×
          ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ))) :=
        {p' | F (adaptiveSGDStep p'.1 (g_avg_fn p'.2.1) (gradient F p'.1) (H_avg_fn p'.2.2) ε) -
            F xstar ≤ theorem1Rate m M γ ν ε * (F p'.1 - F xstar)}
      have hS_pair_meas : MeasurableSet S_pair := by
        have hg_avg_m : Measurable (fun p' : EuclideanSpace ℝ ι ×
            ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)) ↦
            g_avg_fn p'.2.1) :=
          ((continuous_const_smul _).comp (continuous_fin_sum_apply Finset.univ)).measurable.comp
            (measurable_fst.comp measurable_snd)
        have hH_avg_m : Measurable (fun p' : EuclideanSpace ℝ ι ×
            ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)) ↦
            H_avg_fn p'.2.2) :=
          ((continuous_const_smul _).comp (continuous_fin_sum_apply Finset.univ)).measurable.comp
            (measurable_snd.comp measurable_snd)
        have hstep_m := (measurable_adaptiveSGDStep ε).comp
          (((measurable_fst.prodMk hg_avg_m).prodMk
            ((continuous_gradient_of_contDiff hf2).measurable.comp measurable_fst)).prodMk hH_avg_m)
        exact measurableSet_le
          ((hf2.continuous.measurable.comp hstep_m).sub measurable_const)
          (measurable_const.mul
            ((hf2.continuous.measurable.comp measurable_fst).sub measurable_const))
      have h_slice_lb (ω : Ω) :
          ENNReal.ofReal ((1 - p) * (1 - δ)) ≤ κ j ω (Prod.mk (xj ω) ⁻¹' S_pair) := by
        have hreal : (1 - p) * (1 - δ) ≤ (κ j ω).real (Prod.mk (xj ω) ⁻¹' S_pair) := by
          have hg_m : ∀ i : Fin (B_g j),
              AEMeasurable (fun z : (Fin (B_g j) → EuclideanSpace ℝ ι) ×
                (Fin (B_h j) → Matrix ι ι ℝ) ↦ z.1 i) (κ j ω) :=
            fun i ↦ ((continuous_apply i).comp continuous_fst).measurable.aemeasurable
          have hH_m : ∀ i : Fin (B_h j),
              AEMeasurable (fun z : (Fin (B_g j) → EuclideanSpace ℝ ι) ×
                (Fin (B_h j) → Matrix ι ι ℝ) ↦ z.2 i) (κ j ω) :=
            fun i ↦ ((continuous_apply i).comp continuous_snd).measurable.aemeasurable
          by_cases hg0 : gradient F (xj ω) = 0
          · have hpl := grad_norm_sq_ge_of_hessianRegularity hf2 hreg hxstar (xj ω)
            rw [hg0, norm_zero] at hpl
            have hgap0 : F (xj ω) - F xstar = 0 :=
              le_antisymm (by nlinarith) (sub_nonneg.mpr (hxstar (Set.mem_univ (xj ω))))
            have hsub : Set.univ ⊆ Prod.mk (xj ω) ⁻¹' S_pair := fun z _ ↦ by
              change F (adaptiveSGDStep (xj ω) (g_avg_fn z.1) (gradient F (xj ω))
                (H_avg_fn z.2) ε) - F xstar ≤ theorem1Rate m M γ ν ε * (F (xj ω) - F xstar)
              rw [hg0, adaptiveSGDStep_def, gradInner_def, inner_zero_right]
              simp only [adaptiveStepSize_def, zero_div, zero_smul, add_zero, hgap0, mul_zero,
                le_refl]
            have huniv : (1 - p) * (1 - δ) ≤ (κ j ω).real Set.univ := by
              rw [probReal_univ]; nlinarith [hp₀, hp₁, hδ₀, hδ₁]
            exact huniv.trans (measureReal_mono (h₂ := measure_ne_top _ _) hsub)
          · exact theorem1_one_step_prob (hB_g j) (hB_h j) hf hreg hxstar
              (hgrad_bdd j ω) hγ hν₀ hν₁ hε₀ hε₁ hp₀ hp₁ hδ₀ hδ₁
              (h_ind_batches j ω) (hg_indep j ω) hg_m (hG j ω) (hg_bound j ω)
              (hg_mean j ω) (ht_small j ω) (hBg_size j ω hg0)
              (hH_indep j ω) hH_m (hH_symm j ω) (hH_bound j ω)
              (hH_mean j ω) (hBh_size j)
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hreal
      have h_inter_enn : ENNReal.ofReal ((1 - p) * (1 - δ)) * μ (G_pref j) ≤
          μ (G_pref j ∩ E_step j) := by
        let Z : Ω → (Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ) :=
          fun ω ↦ ((fun i ↦ g_sample j i ω), (fun i ↦ H_sample j i ω))
        have hZ_meas : Measurable Z :=
          (Measurable.of_eval fun i ↦ (hg_step_meas j i).mono (hm_le (j + 1)) le_rfl).prodMk
            (Measurable.of_eval fun i ↦ (hH_step_meas j i).mono (hm_le (j + 1)) le_rfl)
        let φ : Ω → Ω × ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)) :=
          fun ω ↦ (ω, Z ω)
        have hφ : @Measurable Ω _ mΩ ((m_hist j).prod inferInstance) φ :=
          (measurable_id'' (hm_le j)).prodMk hZ_meas
        have : IsFiniteMeasure (μ.trim (hm_le j)) := isFiniteMeasure_trim (hm_le j)
        have : @IsFiniteMeasure _ ((m_hist j).prod inferInstance)
            (@Measure.map Ω _ mΩ ((m_hist j).prod inferInstance) φ μ) :=
          @Measure.isFiniteMeasure_map Ω
            (Ω × ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ)))
            ((m_hist j).prod inferInstance) mΩ μ _ φ
        have h_law : @Measure.map Ω _ mΩ ((m_hist j).prod inferInstance) φ μ =
            (μ.trim (hm_le j)) ⊗ₘ κ j := by
          refine @ext_of_generate_finite _ ((m_hist j).prod inferInstance) _ _
            _ (@generateFrom_prod _ _ (m_hist j) inferInstance).symm
            (@isPiSystem_prod _ _ (m_hist j) inferInstance) _ ?_ ?_
          · rintro _ ⟨A, hA, S, hS, rfl⟩
            rw [Measure.map_apply hφ (hA.prod hS), Measure.compProd_apply_prod hA hS]
            have hpre : φ ⁻¹' (A ×ˢ S) = A ∩ {ω | Z ω ∈ S} := by ext ω; simp [φ]
            rw [hpre, hκ_disint j A hA S hS]
            exact (setLIntegral_trim (hm_le j) (Kernel.measurable_coe (κ j) hS) hA).symm
          · rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ,
              Measure.compProd_apply MeasurableSet.univ]
            simp [trim_measurableSet_eq (hm_le j) MeasurableSet.univ]
        let T : Set (Ω × ((Fin (B_g j) → EuclideanSpace ℝ ι) × (Fin (B_h j) → Matrix ι ι ℝ))) :=
          (fun p' ↦ (xj p'.1, p'.2)) ⁻¹' S_pair
        have hT_meas : @MeasurableSet _ ((m_hist j).prod inferInstance) T :=
          (((hx_meas j).comp measurable_fst).prodMk measurable_snd) hS_pair_meas
        have h_set_eq : φ ⁻¹' ((G_pref j ×ˢ Set.univ) ∩ T) = G_pref j ∩ E_step j := by
          ext ω
          simp only [Set.mem_preimage, mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, φ, T,
            S_pair, E_step, mem_ofPred_eq, Z, xj, g_avg_fn, H_avg_fn, g_seq, H_seq,
            adaptiveSGDTrajectory_succ]
        have h_eval : μ (G_pref j ∩ E_step j) =
            ((μ.trim (hm_le j)) ⊗ₘ κ j) ((G_pref j ×ˢ Set.univ) ∩ T) := by
          rw [← h_law, Measure.map_apply hφ (((hG_meas j).prod MeasurableSet.univ).inter hT_meas),
            h_set_eq]
        rw [h_eval, Measure.compProd_apply (((hG_meas j).prod MeasurableSet.univ).inter hT_meas)]
        have h_sect (ω : Ω) :
            κ j ω (Prod.mk ω ⁻¹' ((G_pref j ×ˢ Set.univ) ∩ T)) =
              (G_pref j).indicator (fun ω' ↦ κ j ω' (Prod.mk (xj ω') ⁻¹' S_pair)) ω := by
          by_cases hω : ω ∈ G_pref j
          · rw [Set.indicator_of_mem hω]; congr 1; ext z; simp [T, hω]
          · rw [Set.indicator_of_notMem hω]
            have hempty : Prod.mk ω ⁻¹' ((G_pref j ×ˢ Set.univ) ∩ T) = ∅ := by ext z; simp [hω]
            rw [hempty, measure_empty]
        simp_rw [h_sect]
        calc
          ENNReal.ofReal ((1 - p) * (1 - δ)) * μ (G_pref j)
              = ENNReal.ofReal ((1 - p) * (1 - δ)) * (μ.trim (hm_le j)) (G_pref j) := by
                rw [trim_measurableSet_eq (hm_le j) (hG_meas j)]
          _ = ∫⁻ ω, (G_pref j).indicator (fun _ ↦ ENNReal.ofReal ((1 - p) * (1 - δ))) ω
                ∂(μ.trim (hm_le j)) := by rw [lintegral_indicator_const (hG_meas j)]
          _ ≤ ∫⁻ ω, (G_pref j).indicator (fun ω' ↦ κ j ω' (Prod.mk (xj ω') ⁻¹' S_pair)) ω
                ∂(μ.trim (hm_le j)) := by
                refine lintegral_mono fun ω ↦ ?_
                by_cases hω : ω ∈ G_pref j
                · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact h_slice_lb ω
                · simp [hω]
      have h_step_real :
          ((1 - p) * (1 - δ)) * μ.real (G_pref j) ≤ μ.real (G_pref j ∩ E_step j) := by
        simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_nonneg] using
          ENNReal.toReal_mono (measure_ne_top μ _) h_inter_enn
      calc
        ((1 - p) * (1 - δ)) ^ (j + 1)
            = ((1 - p) * (1 - δ)) * ((1 - p) * (1 - δ)) ^ j := by ring
        _ ≤ ((1 - p) * (1 - δ)) * μ.real (G_pref j) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ ≤ μ.real (G_pref j ∩ E_step j) := h_step_real
  have hρ_nonneg : 0 ≤ theorem1Rate m M γ ν ε :=
    (theorem1Rate_pos hm hmM hγ hν₀ hν₁ hε₀).le
  refine (h_pref_prob k).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [G_pref, E_step, mem_iInter, Finset.mem_range, mem_ofPred_eq] at hω ⊢
  exact trajectory_gap_le_pow hρ_nonneg ω k hω

end Theorem1Probabilistic

/-! ### 4. Lemma 4 and Theorem 2 -/

section Lemma4AndTheorem2

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    μ.real A ≤ μ.real B := by
  have hcongr : A =ᵐ[μ] A ∩ B := by
    filter_upwards [h] with ω hω
    exact ⟨fun hA ↦ ⟨hA, hω hA⟩, fun hAB ↦ hAB.1⟩
  calc
    μ.real A = μ.real (A ∩ B) := measureReal_congr hcongr
    _ ≤ μ.real B := measureReal_mono Set.inter_subset_right

/-- **Lemma 4, Part 1** (Section 4.8, Lemma 4; proof in Appendix I, `main.tex:543-549`,
`main.tex:835-851`): under the exact acute-angle test `exactAcuteAngleTest μ g_k g p ν` with
`g_k ω ≠ 0` a.s. and `g ≠ 0`, with probability at least `1 - p`,
`(1 - ν²) ‖g‖² ≤ (g_kᵀ g)² / ‖g_k‖²`. -/
theorem lemma4_part1 {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g_k : Ω → EuclideanSpace ℝ ι} {g : EuclideanSpace ℝ ι} {p ν : ℝ}
    (hint : Integrable (fun ω ↦ acuteAngleResidualSq (g_k ω) g) μ)
    (hg_k_ae : ∀ᵐ ω ∂μ, g_k ω ≠ 0) (hg : g ≠ 0)
    (hν : 0 < ν) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (htest : exactAcuteAngleTest μ g_k g p ν) :
    1 - p ≤ μ.real {ω |
      (1 - ν ^ 2) * ‖g‖ ^ 2 ≤ gradInner (g_k ω) g ^ 2 / ‖g_k ω‖ ^ 2} := by
  have hmarkov := markov_acuteAngle_prob hint hν hp₀ hp₁ htest
  have hae_sub : ∀ᵐ ω ∂μ, ω ∈ {ω | acuteAngleResidualSq (g_k ω) g ≤ ν ^ 2} →
      ω ∈ {ω | (1 - ν ^ 2) * ‖g‖ ^ 2 ≤ gradInner (g_k ω) g ^ 2 / ‖g_k ω‖ ^ 2} := by
    filter_upwards [hg_k_ae] with ω hgk hangle
    exact grad_alignment_of_acuteAngle_bound hgk hg hangle
  exact hmarkov.trans (measureReal_le_of_ae_imp hae_sub)

/-- **Lemma 4, Part 2** (Section 4.8, Lemma 4; proof in Appendix I, `main.tex:549-555`,
`main.tex:853-871`): under Assumptions 1–4, if the exact acute-angle test holds and the exact
Hessian sub-sampling test holds conditioned on a sub-σ-algebra `m_g` with respect to which `g_k`
is measurable (`μ[(δ̂_k² - δ_k²)² | m_g] ≤ᵐ[μ] p ε² δ_k⁴`, matching `main.tex:493, 499`), and
acute gradient alignment `0 ≤ gradInner (g_k ω) (gradient F x_k)` holds on the acute-angle good
event, then with probability at least `(1 - p)²`,
`F(x_{k+1}) ≤ F(x_k) - (α / 2) ‖∇F(x_k)‖²` where `α = alphaStep m M γ ν ε`. -/
theorem lemma4_part2 {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {m_g : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε p : ℝ}
    (hf : Optimization.IsSelfConcordant F 1)
    (hreg : HasHessianRegularity F m M)
    {x_k : EuclideanSpace ℝ ι} {g_k : Ω → EuclideanSpace ℝ ι}
    {H_k : Ω → Matrix ι ι ℝ}
    (hm_g : m_g ≤ mΩ)
    (hg_meas : Measurable[m_g] g_k)
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1)
    (hint_g : Integrable (fun ω ↦ acuteAngleResidualSq (g_k ω) (gradient F x_k)) μ)
    (htest_g : exactAcuteAngleTest μ g_k (gradient F x_k) p ν)
    (hint_H : Integrable (fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F x_k (g_k ω) ^ 2) ^ 2) μ)
    (hcond_H : μ[fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F x_k (g_k ω) ^ 2) ^ 2 | m_g] ≤ᵐ[μ]
      fun ω ↦ p * (ε ^ 2 * localGradNorm F x_k (g_k ω) ^ 4))
    (hρ_nonneg : ∀ ω, acuteAngleResidualSq (g_k ω) (gradient F x_k) ≤ ν ^ 2 →
      0 ≤ gradInner (g_k ω) (gradient F x_k))
    (hgk_ne : ∀ ω, g_k ω ≠ 0)
    (hH_upper : ∀ ω, (g_k ω).ofLp ⬝ᵥ (H_k ω *ᵥ (g_k ω).ofLp) ≤ M * ‖g_k ω‖ ^ 2) :
    (1 - p) ^ 2 ≤ μ.real {ω |
      F (adaptiveSGDStep x_k (g_k ω) (gradient F x_k) (H_k ω) ε) ≤
        F x_k - (alphaStep m M γ ν ε / 2) * ‖gradient F x_k‖ ^ 2} := by
  have hm : 0 < m := hreg.1
  have hM : 0 < M := lt_of_lt_of_le hm hreg.2.1
  have hf2 : ContDiff ℝ 2 F := hf.contDiff.of_le (by norm_num)
  have hcond_g : μ[fun ω ↦ acuteAngleResidualSq (g_k ω) (gradient F x_k) | ⊥] ≤ᵐ[μ]
      fun _ ↦ p * ν ^ 2 := by
    rw [condExp_bot]; exact Eventually.of_forall fun _ ↦ htest_g
  have hinter_prob := prob_good_inter_cond_markov (bot_le : (⊥ : MeasurableSpace Ω) ≤ m_g) hm_g
    hf2 hreg (G := Set.univ) MeasurableSet.univ (x_k := fun _ ↦ x_k) measurable_const
    hg_meas hν₀ hε₀ hp₀.le hp₁.le hint_g hcond_g hint_H hcond_H (fun ω _ ↦ hgk_ne ω)
  rw [probReal_univ, mul_one, Set.univ_inter] at hinter_prob
  refine hinter_prob.trans (measureReal_mono (h₂ := measure_ne_top μ _) fun ω ⟨hangle, herr⟩ ↦ ?_)
  rw [mem_ofPred_eq] at hangle herr ⊢
  have hcurv := (delta_ratio_bounds_of_quad_sq_error hε₀ hε₁ herr).2
  have hdec := one_step_decrease_of_curvature_bound hf hreg hgrad_bdd hγ hε₁
    (hρ_nonneg ω hangle) (hgk_ne ω) (hH_upper ω) hcurv
  by_cases hg0 : gradient F x_k = 0
  · rw [hg0] at hdec ⊢
    simp only [gradInner_def, inner_zero_right, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_div, mul_zero, sub_zero, norm_zero] at hdec ⊢
    exact hdec
  · have halign := grad_alignment_of_acuteAngle_bound (hgk_ne ω) hg0 hangle
    have hc_nonneg : 0 ≤ (1 - ε) / (2 * M * (1 + γ / Real.sqrt m)) := by positivity
    have hstep := mul_le_mul_of_nonneg_left halign hc_nonneg
    have hident : ((1 - ε) / (2 * M * (1 + γ / Real.sqrt m))) *
          ((1 - ν ^ 2) * ‖gradient F x_k‖ ^ 2) =
        (alphaStep m M γ ν ε / 2) * ‖gradient F x_k‖ ^ 2 := by
      have hden : (1 + γ / Real.sqrt m) ≠ 0 := by positivity
      rw [alphaStep_def]; field_simp [hM.ne', hden]
    linarith

/-- **Theorem 2 (One-step contraction with probability `(1 - p)²`)** (Section 4.8, Theorem 2;
proof in Appendix I, `main.tex:883-895`): combining Lemma 4 (`lemma4_part2`) with strong
convexity gives `F(x_{k+1}) - F(x^*) ≤ theorem2Rate m M γ ν ε * (F(x_k) - F(x^*))` with
probability at least `(1 - p)²`. -/
theorem theorem2_one_step_prob {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {m_g : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε p : ℝ}
    (hf : Optimization.IsSelfConcordant F 1)
    (hreg : HasHessianRegularity F m M)
    {xstar x_k : EuclideanSpace ℝ ι} {g_k : Ω → EuclideanSpace ℝ ι}
    {H_k : Ω → Matrix ι ι ℝ}
    (hm_g : m_g ≤ mΩ)
    (hg_meas : Measurable[m_g] g_k)
    (hxstar : IsMinOn F Set.univ xstar)
    (hgrad_bdd : ‖gradient F x_k‖ ≤ γ) (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1)
    (hint_g : Integrable (fun ω ↦ acuteAngleResidualSq (g_k ω) (gradient F x_k)) μ)
    (htest_g : exactAcuteAngleTest μ g_k (gradient F x_k) p ν)
    (hint_H : Integrable (fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F x_k (g_k ω) ^ 2) ^ 2) μ)
    (hcond_H : μ[fun ω ↦
      (subLocalGradNorm (H_k ω) (g_k ω) ^ 2 - localGradNorm F x_k (g_k ω) ^ 2) ^ 2 | m_g] ≤ᵐ[μ]
      fun ω ↦ p * (ε ^ 2 * localGradNorm F x_k (g_k ω) ^ 4))
    (hρ_nonneg : ∀ ω, acuteAngleResidualSq (g_k ω) (gradient F x_k) ≤ ν ^ 2 →
      0 ≤ gradInner (g_k ω) (gradient F x_k))
    (hgk_ne : ∀ ω, g_k ω ≠ 0)
    (hH_upper : ∀ ω, (g_k ω).ofLp ⬝ᵥ (H_k ω *ᵥ (g_k ω).ofLp) ≤ M * ‖g_k ω‖ ^ 2) :
    (1 - p) ^ 2 ≤ μ.real {ω |
      F (adaptiveSGDStep x_k (g_k ω) (gradient F x_k) (H_k ω) ε) - F xstar ≤
        theorem2Rate m M γ ν ε * (F x_k - F xstar)} := by
  have hL4 := lemma4_part2 hf hreg hm_g hg_meas hgrad_bdd hγ hν₀ hε₀ hε₁ hp₀ hp₁ hint_g htest_g
    hint_H hcond_H hρ_nonneg hgk_ne hH_upper
  have hpl := grad_norm_sq_ge_of_hessianRegularity
    (hf.contDiff.of_le (by norm_num)) hreg hxstar x_k
  have hM : 0 < M := lt_of_lt_of_le hreg.1 hreg.2.1
  have hα_nonneg : 0 ≤ alphaStep m M γ ν ε / 2 :=
    div_nonneg (alphaStep_pos hreg.1 hM hγ hν₀ hν₁ hε₁).le zero_le_two
  refine hL4.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [mem_ofPred_eq] at hω ⊢
  have h1 : (alphaStep m M γ ν ε / 2) * (2 * m * (F x_k - F xstar)) ≤
      (alphaStep m M γ ν ε / 2) * ‖gradient F x_k‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hpl hα_nonneg
  rw [theorem2Rate_def]
  linarith [show (alphaStep m M γ ν ε / 2) * (2 * m * (F x_k - F xstar)) =
    m * alphaStep m M γ ν ε * (F x_k - F xstar) by ring]

/-- **Theorem 2 (Multi-step linear convergence with probability `(1 - p)^{2k}`)** (Section 4.8,
Theorem 2; proof in Appendix I, `main.tex:559-567`, `main.tex:873-897`): under Assumptions 1–4,
if along a filtration `m_hist j ≤ m_hist_g j ≤ m_hist (j + 1)` the gradient estimate `g_seq j`
satisfies the conditional exact acute-angle test given `m_hist j` and the Hessian estimate
`H_seq j` satisfies the conditional exact Hessian sub-sampling test given `m_hist_g j` (with
`g_seq j` measurable w.r.t. `m_hist_g j` and `H_seq j` measurable w.r.t. `m_hist (j + 1)`), and
acute alignment `0 ≤ ⟪g_seq j ω, ∇F(x_j(ω))⟫` holds on each acute-angle good event, then for every
`k`, with probability at least `(1 - p)^{2k}`,
`F(x_k) - F(x^*) ≤ theorem2Rate m M γ ν ε ^ k * (F(x_0) - F(x^*))`. -/
theorem theorem2_multi_step_prob {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ ι → ℝ} {m M γ ν ε p : ℝ}
    (hf : Optimization.IsSelfConcordant F 1)
    (hreg : HasHessianRegularity F m M)
    {xstar x₀ : EuclideanSpace ℝ ι}
    (hxstar : IsMinOn F Set.univ xstar)
    (hγ : 0 < γ)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1)
    {g_seq : ℕ → Ω → EuclideanSpace ℝ ι} {H_seq : ℕ → Ω → Matrix ι ι ℝ}
    {m_hist m_hist_g : ℕ → MeasurableSpace Ω}
    (hm_le_g : ∀ j, m_hist j ≤ m_hist_g j)
    (hm_g_le_next : ∀ j, m_hist_g j ≤ m_hist (j + 1))
    (hm_le : ∀ j, m_hist j ≤ mΩ)
    (hg_meas : ∀ j, Measurable[m_hist_g j] (g_seq j))
    (hH_meas : ∀ j, Measurable[m_hist (j + 1)] (H_seq j))
    (hgrad_bdd : ∀ j ω,
      ‖gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)‖ ≤ γ)
    (hint_g : ∀ j, Integrable (fun ω ↦
      acuteAngleResidualSq (g_seq j ω)
        (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω))) μ)
    (hcond_g : ∀ j, μ[fun ω ↦
      acuteAngleResidualSq (g_seq j ω)
        (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) | m_hist j] ≤ᵐ[μ]
      fun _ ↦ p * ν ^ 2)
    (hint_H : ∀ j, Integrable (fun ω ↦
      (subLocalGradNorm (H_seq j ω) (g_seq j ω) ^ 2 -
        localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 2) ^ 2) μ)
    (hcond_H : ∀ j, μ[fun ω ↦
      (subLocalGradNorm (H_seq j ω) (g_seq j ω) ^ 2 -
        localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 2) ^ 2 |
        m_hist_g j] ≤ᵐ[μ]
      fun ω ↦ p * (ε ^ 2 *
        localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 4))
    (hρ_nonneg : ∀ j ω,
      acuteAngleResidualSq (g_seq j ω)
        (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) ≤ ν ^ 2 →
      0 ≤ gradInner (g_seq j ω) (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)))
    (hgk_ne : ∀ j ω, g_seq j ω ≠ 0)
    (hH_upper : ∀ j ω, (g_seq j ω).ofLp ⬝ᵥ (H_seq j ω *ᵥ (g_seq j ω).ofLp) ≤ M * ‖g_seq j ω‖ ^ 2)
    (k : ℕ) :
    (1 - p) ^ (2 * k) ≤ μ.real {ω |
      F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε k ω) - F xstar ≤
        theorem2Rate m M γ ν ε ^ k * (F x₀ - F xstar)} := by
  have hm : 0 < m := hreg.1
  have hmM : m ≤ M := hreg.2.1
  have hf2 : ContDiff ℝ 2 F := hf.contDiff.of_le (by norm_num)
  have hm_mono : ∀ j, m_hist j ≤ m_hist (j + 1) := fun j ↦ (hm_le_g j).trans (hm_g_le_next j)
  have hg_meas_next : ∀ j, Measurable[m_hist (j + 1)] (g_seq j) :=
    fun j ↦ (hg_meas j).mono (hm_g_le_next j) le_rfl
  have hx_meas : ∀ j, Measurable[m_hist j] (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j) :=
    measurable_adaptiveSGDTrajectory hf2 x₀ hm_mono hg_meas_next hH_meas
  let E_step : ℕ → Set Ω := fun j ↦
    {ω | acuteAngleResidualSq (g_seq j ω)
        (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) ≤ ν ^ 2} ∩
    {ω | (subLocalGradNorm (H_seq j ω) (g_seq j ω) ^ 2 -
        localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 2) ^ 2 ≤
      ε ^ 2 * localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 4}
  have hE_meas (j : ℕ) : MeasurableSet[m_hist (j + 1)] (E_step j) := by
    have hx_m : Measurable[m_hist (j + 1)] (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j) :=
      (hx_meas j).mono (hm_mono j) le_rfl
    have hgk_m : Measurable[m_hist (j + 1)] (g_seq j) := hg_meas_next j
    have hgrad_m : Measurable[m_hist (j + 1)]
        (fun ω ↦ gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) :=
      (continuous_gradient_of_contDiff hf2).measurable.comp hx_m
    have h1 : MeasurableSet[m_hist (j + 1)]
        {ω | acuteAngleResidualSq (g_seq j ω)
          (gradient F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω)) ≤ ν ^ 2} :=
      measurableSet_le_of_measurable
        (measurable_comp_prod measurable_acuteAngleResidualSq hgk_m hgrad_m) measurable_const
    have hδhat_m : Measurable[m_hist (j + 1)] (fun ω ↦ subLocalGradNorm (H_seq j ω) (g_seq j ω)) :=
      measurable_comp_prod continuous_subLocalGradNorm.measurable (hH_meas j) hgk_m
    have hδ_m : Measurable[m_hist (j + 1)]
        (fun ω ↦ localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω)) :=
      measurable_comp_prod (continuous_localGradNorm hf2).measurable hx_m hgk_m
    have h2 : MeasurableSet[m_hist (j + 1)]
        {ω | (subLocalGradNorm (H_seq j ω) (g_seq j ω) ^ 2 -
          localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 2) ^ 2 ≤
          ε ^ 2 *
            localGradNorm F (adaptiveSGDTrajectory F x₀ g_seq H_seq ε j ω) (g_seq j ω) ^ 4} :=
      measurableSet_le_of_measurable
        (((hδhat_m.pow_const 2).sub (hδ_m.pow_const 2)).pow_const 2)
        (measurable_const.mul (hδ_m.pow_const 4))
    exact h1.inter h2
  let G_pref : ℕ → Set Ω := fun n ↦ ⋂ j ∈ Finset.range n, E_step j
  have hG_meas : ∀ n, MeasurableSet[m_hist n] (G_pref n) := by
    intro n
    induction n with
    | zero => simp [G_pref]
    | succ j ih =>
      rw [show G_pref (j + 1) = G_pref j ∩ E_step j from biInter_range_succ E_step j]
      exact (hm_mono j _ ih).inter (hE_meas j)
  have h_pref_prob : ∀ n, (1 - p) ^ (2 * n) ≤ μ.real (G_pref n) := by
    intro n
    induction n with
    | zero => simp [G_pref]
    | succ j ih =>
      rw [show G_pref (j + 1) = G_pref j ∩ E_step j from biInter_range_succ E_step j]
      have hstep := prob_good_inter_cond_markov (hm_le_g j) ((hm_g_le_next j).trans (hm_le (j + 1)))
        hf2 hreg (hG_meas j) (hx_meas j) (hg_meas j) hν₀ hε₀ hp₀.le hp₁.le
        (hint_g j) (hcond_g j) (hint_H j) (hcond_H j) (fun ω _ ↦ hgk_ne j ω)
      have hpow : (1 - p) ^ (2 * (j + 1)) = (1 - p) ^ 2 * (1 - p) ^ (2 * j) := by
        rw [Nat.mul_add, mul_one, pow_add, mul_comm]
      rw [hpow]
      calc
        (1 - p) ^ 2 * (1 - p) ^ (2 * j)
            ≤ (1 - p) ^ 2 * μ.real (G_pref j) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ ≤ μ.real (G_pref j ∩ E_step j) := hstep
  have hrate_nonneg : 0 ≤ theorem2Rate m M γ ν ε :=
    (theorem2Rate_pos hm hmM hγ hε₀ hε₁).le
  refine (h_pref_prob k).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [G_pref, E_step, mem_iInter, Finset.mem_range, mem_inter_iff, mem_ofPred_eq] at hω ⊢
  refine trajectory_gap_le_pow hrate_nonneg ω k fun j hj ↦ ?_
  obtain ⟨hangle, herr⟩ := hω j hj
  have hcurv := (delta_ratio_bounds_of_quad_sq_error hε₀ hε₁ herr).2
  have hdet := one_step_opt_gap_contract_theorem2_det hf hreg hxstar (hgrad_bdd j ω) hγ hν₀ hν₁ hε₁
    (hρ_nonneg j ω hangle) (hgk_ne j ω) hangle (hH_upper j ω) hcurv
  simpa only [theorem2Rate_eq, adaptiveSGDTrajectory_succ] using hdet

end Lemma4AndTheorem2

/-! ### 5. Decreasing failure-probability schedules (`main.tex:569`, `899-906`) -/

section DecreasingSchedule

/-- Inverse-square failure-probability schedule `p_k = 1 / (k + 1)²` (`main.tex:903`). -/
@[expose] noncomputable def invSqSchedule (k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) ^ 2

theorem invSqSchedule_def (k : ℕ) : invSqSchedule k = 1 / ((k : ℝ) + 1) ^ 2 := rfl

private lemma one_sub_invSqSchedule_factor (k : ℕ) :
    1 - invSqSchedule k =
      (((k : ℝ) + 1 - 1) / ((k : ℝ) + 1)) * (((k : ℝ) + 1 + 1) / ((k : ℝ) + 1)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [invSqSchedule_def]
  field_simp [hk1]
  ring

/-- Exact finite telescoping product identity (`main.tex:905`): for all `N ≥ 1`,
`∏ k ∈ Finset.Ico 1 N, (1 - 1 / (k + 1)²)² = ((N + 1) / (2 N))²`. -/
theorem prod_one_sub_invSqSchedule_sq {N : ℕ} (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Ico 1 N, (1 - invSqSchedule k) ^ 2 =
      (((N : ℝ) + 1) / (2 * (N : ℝ))) ^ 2 := by
  have h_unsquared :
      ∏ k ∈ Finset.Ico 1 N, (1 - invSqSchedule k) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm, ih, one_sub_invSqSchedule_factor m]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm_ne, hm1_ne]
      ring
  rw [Finset.prod_pow, h_unsquared]

/-- Asymptotic limit `∏_{k=1}^{N-1} (1 - 1 / (k + 1)²)² → 1 / 4` as `N → ∞`
(`main.tex:905`). -/
theorem tendsto_prod_one_sub_invSqSchedule_sq :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Ico 1 N, (1 - invSqSchedule k) ^ 2)
      atTop (nhds (1 / 4 : ℝ)) := by
  have h_ev : (fun N : ℕ ↦ ∏ k ∈ Finset.Ico 1 N, (1 - invSqSchedule k) ^ 2) =ᶠ[atTop]
      (fun N : ℕ ↦ (((N : ℝ) + 1) / (2 * (N : ℝ))) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact prod_one_sub_invSqSchedule_sq hN
  rw [tendsto_congr' h_ev]
  have h_div : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / 2 + 1 / (2 * (N : ℝ))) atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ) / 2)).add h_div
  have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) / (2 * (N : ℝ))) atTop (nhds (1 / 2 : ℝ)) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN_ne]
  convert h2.pow 2 using 1
  norm_num

/-- For any summable failure-probability schedule `0 ≤ p_k ≤ 1 / 2`, every finite cumulative
success probability `∏_{k < N} (1 - p_k)²` is bounded below by the strictly positive constant
`exp(-4 ∑' k, p_k)` (`main.tex:569`, `main.tex:899-903`). -/
theorem exp_neg_four_tsum_le_prod_one_sub_sq {p : ℕ → ℝ}
    (hp₀ : ∀ k, 0 ≤ p k) (hp_half : ∀ k, p k ≤ 1 / 2)
    (hp_sum : Summable p) (N : ℕ) :
    Real.exp (-4 * ∑' k : ℕ, p k) ≤ ∏ k ∈ Finset.range N, (1 - p k) ^ 2 := by
  have h_each (k : ℕ) : Real.exp (-4 * p k) ≤ (1 - p k) ^ 2 := by
    have h1 : Real.exp (-2 * p k) ≤ 1 - p k := by
      have hpos : 0 < 1 - p k := by linarith [hp_half k]
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv, inv_eq_one_div, div_sub_one hpos.ne'] at hlog
      have hdiv : p k / (1 - p k) ≤ 2 * p k := by
        rw [div_le_iff₀ hpos]
        nlinarith [hp₀ k, hp_half k]
      have hlog_ge : -2 * p k ≤ Real.log (1 - p k) := by
        have hsub : 1 - (1 - p k) = p k := by ring
        rw [hsub] at hlog
        linarith
      calc
        Real.exp (-2 * p k) ≤ Real.exp (Real.log (1 - p k)) := Real.exp_le_exp.mpr hlog_ge
        _ = 1 - p k := Real.exp_log hpos
    have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) h1 2
    rw [← Real.exp_nat_mul] at hsq
    refine (le_of_eq ?_).trans hsq
    congr 1
    push_cast
    ring
  have h_sum_le : ∑ k ∈ Finset.range N, p k ≤ ∑' k : ℕ, p k :=
    hp_sum.sum_le_tsum (Finset.range N) (fun k _ ↦ hp₀ k)
  calc
    Real.exp (-4 * ∑' k : ℕ, p k)
        ≤ Real.exp (-4 * ∑ k ∈ Finset.range N, p k) :=
          Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (∑ k ∈ Finset.range N, (-4 * p k)) := by
          rw [← Finset.mul_sum]
    _ = ∏ k ∈ Finset.range N, Real.exp (-4 * p k) :=
          Real.exp_sum (Finset.range N) (fun k ↦ -4 * p k)
    _ ≤ ∏ k ∈ Finset.range N, (1 - p k) ^ 2 :=
          Finset.prod_le_prod₀ (fun k _ ↦ Real.exp_nonneg _) (fun k _ ↦ h_each k)

end DecreasingSchedule

/-! ### 6. Intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- Joint satisfiability of all standing regularity assumptions (`HasHessianRegularity`,
`HasSampledHessianRegularity`, `Optimization.IsSelfConcordant F 1`, `IsMinOn F Set.univ 0`) and
strict contraction (`0 < theorem1Rate < 1`, `0 < theorem2Rate < 1`) on the 2D finite-sum strongly
convex quadratic objective `Optimization.halfNormSq2D`. -/
theorem nonVacuity_quadratic_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := Optimization.halfNormSq2D
    let Fᵢ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ Optimization.halfNormSq2D x
    let xstar : EuclideanSpace ℝ (Fin 2) := 0
    HasHessianRegularity F 1 1 ∧
      HasSampledHessianRegularity Fᵢ 1 ∧
      Optimization.IsSelfConcordant F 1 ∧
      IsMinOn F Set.univ xstar ∧
      0 < theorem1Rate 1 1 2 (1 / 2) (1 / 2) ∧
      theorem1Rate 1 1 2 (1 / 2) (1 / 2) < 1 ∧
      0 < theorem2Rate 1 1 2 (1 / 2) (1 / 2) ∧
      theorem2Rate 1 1 2 (1 / 2) (1 / 2) < 1 := by
  intro F Fᵢ xstar
  have hreg : HasHessianRegularity F 1 1 := by
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    rw [Optimization.hessianMat_halfNormSq2D, one_smul]
    exact ⟨le_rfl, le_rfl⟩
  have hsamp : HasSampledHessianRegularity Fᵢ 1 := by
    refine ⟨zero_le_one, fun S x ↦ ?_⟩
    rw [subHessianMat_def]
    simp only [Fᵢ, Optimization.hessianMat_halfNormSq2D, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_smul]
    by_cases hS : S.card = 0
    · simp only [hS, CharP.cast_eq_zero, mul_zero, zero_smul, le_refl, true_and]
      exact Matrix.le_iff.mpr (by simpa using Matrix.PosSemidef.one)
    · have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
      rw [one_div_mul_cancel hcard, one_smul]
      exact ⟨Matrix.le_iff.mpr (by simpa using Matrix.PosSemidef.one), le_rfl⟩
  have hmin : IsMinOn F Set.univ xstar := fun x _ ↦ by
    change Optimization.halfNormSq2D 0 ≤ Optimization.halfNormSq2D x
    rw [Optimization.halfNormSq2D_def, Optimization.halfNormSq2D_def]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  exact ⟨hreg, hsamp, Optimization.isSelfConcordant_halfNormSq2D_one, hmin,
    theorem1Rate_pos zero_lt_one le_rfl (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    theorem1Rate_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num),
    theorem2Rate_pos zero_lt_one le_rfl (by norm_num) (by norm_num) (by norm_num),
    theorem2Rate_lt_one (γ := 2) (ν := 1 / 2) (ε := 1 / 2)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuityWitness

end Papers.arxiv_1912_13357
