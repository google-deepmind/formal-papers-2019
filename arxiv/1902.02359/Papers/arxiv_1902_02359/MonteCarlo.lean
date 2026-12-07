module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammam Qassim, Joel J. Wallman, Joseph
   Emerson, "Clifford recompilation for faster classical simulation of quantum circuits",
   arXiv:1902.02359, https://arxiv.org/abs/1902.02359, DOI:
   https://doi.org/10.22331/q-2019-08-05-170. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1902_02359.Recompilation
public import CslibFrontier.Probability.Product
public import CslibFrontier.Foundations.Quantum.Measurement

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Monte Carlo Sparsification, Adaptive Sampling, and Amplitude Estimation (`arXiv:1902.02359`)

This module formalizes:
* **Algorithm 1** (Section 2, `main.tex:317-366`):
  unbiasedness (Eq. (13)), $L^2$ error variance, Markov concentration bound, and
  sample-size guarantee $k \ge (2\|a\|_1/\epsilon)^2 \implies \Pr[\cdots] \le 1/4$.
* **Algorithm 2** (Section 2, `main.tex:367-421`):
  collinear state merging (Eq. (15)), a formal counterexample to the literal
  $\|b\|_1$-scaled output formula at `main.tex:389`, and the sharp repaired Algorithm 2 with
  trajectory-dependent scaling $\|a'\|_1 = \prod_i \|a'_i\|_1$ (`main.tex:409-413`).
* **Section 4 Amplitude and Probability Estimation** (`main.tex:553-574`):
  unbiasedness $\mathbb{E}[\langle x \mid z \rangle] = \langle x \mid \psi \rangle$, complex
  Hoeffding concentration via `Cslib.Probability.HasBoundedDifferences`, sample complexity
  $k = O(\|a\|_1^2 \epsilon^{-2} \log(4/\delta))$, and the probability error reduction with
  $c = \sqrt{2} - 1$ (`main.tex:569-571`).

## Main definitions

* `DecomposedCircuit`, `DecomposedCircuit.trajPMF`, `DecomposedCircuit.alg1Sample` — probabilistic
  semantics of Algorithm 1 on `Cslib.Probability.PMF.pi`.
* `iidPMF`, `sampleAvg` — $k$-sample i.i.d. product distribution and empirical state average.
* `AdaptiveStep`, `AdaptiveProtocol`, `AdaptiveProtocol.trajPMF`,
  `AdaptiveProtocol.repairedSample` — adaptive trajectory sampling for Algorithm 2.

## Main results

* `alg1_expectation_eq_target` — Eq. (13) (`main.tex:359-361`).
* `alg1_markov_bound` & `alg1_quarter_prob` — Markov concentration (`main.tex:363-366`).
* `collinearMerge_eq_and_l1_le` — collinear merging Eq. (15) (`main.tex:398-406`).
* `alg2_literal_scaling_biased_counterexample` — counterexample to literal `main.tex:389`.
* `alg2_repaired_expectation_eq_target`, `alg2_repaired_delta_le`, `alg2_repaired_markov_bound` —
  repaired Algorithm 2 unbiasedness and concentration (`main.tex:409-413`).
* `alg1_amplitude_expectation_eq`, `alg1_amplitude_hoeffding`, `alg1_amplitude_sample_complexity`,
  `amplitude_to_prob_error` — Section 4 amplitude & probability estimation (`main.tex:558-571`).
-/

public section

noncomputable section

open Complex Finset Matrix Cslib.Probability Cslib.Probability.PMF Cslib.Quantum
open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_1902_02359

open InformationTheory.Coding

/-! ### 1. General Finite-`PMF` State-Vector Expectation, MSE, and Markov Bound -/

/-- Unit-modulus complex phase $c / |c|$ for $c \neq 0$, and $1$ for $c = 0$. -/
def unitPhase (c : ℂ) : ℂ :=
  if c = 0 then 1 else c / (‖c‖ : ℂ)

theorem norm_unitPhase (c : ℂ) : ‖unitPhase c‖ = 1 := by
  unfold unitPhase
  split_ifs with hc
  · simp
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
      div_self (norm_ne_zero_iff.mpr hc)]

theorem mul_unitPhase_eq (c : ℂ) : (‖c‖ : ℂ) * unitPhase c = c := by
  unfold unitPhase
  split_ifs with hc
  · simp [hc]
  · have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    exact mul_div_cancel₀ c hne

/-- $k$-fold i.i.d. product distribution over `Fin k → α` via `Cslib.Probability.PMF.pi`. -/
def iidPMF {α : Type*} [Fintype α] (p : PMF α) (k : ℕ) : PMF (Fin k → α) :=
  Cslib.Probability.PMF.pi (fun _ : Fin k ↦ p)

/-- Empirical average $\ket{\tilde{\psi}} = k^{-1} \sum_{r=1}^k \ket{z_r}$ of $k$ random states. -/
def sampleAvg {n k : ℕ} {α : Type*} (z : α → QubitState n) (xs : Fin k → α) : QubitState n :=
  ((k : ℂ)⁻¹) • ∑ r : Fin k, z (xs r)

/-- Expectation of a state-valued random variable under a finite `PMF`. -/
def stateExpect {n : ℕ} {α : Type*} [Fintype α] (p : PMF α) (z : α → QubitState n) :
    QubitState n :=
  ∑ a : α, ((p a).toReal : ℂ) • z a

private lemma applyMatrix_vec_sum {n : ℕ} {ι : Type*} (A : QubitMatrix n) (s : Finset ι)
    (v : ι → QubitState n) :
    applyMatrix A (∑ i ∈ s, v i) = ∑ i ∈ s, applyMatrix A (v i) := by
  classical
  induction s using Finset.induction with
  | empty => ext x; simp [applyMatrix_ofLp]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, applyMatrix_vec_add, ih]

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum : ∑' a : α, p a = 1 := p.tsum_coe
  have hsum : ∑ a : α, p a = 1 := by rwa [tsum_fintype] at htsum
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

private lemma sum_iid_inner_cross_eq_zero {n k : ℕ} {α : Type*} [Fintype α] (p : PMF α)
    (v : α → QubitState n) (hmean : ∑ a : α, ((p a).toReal : ℂ) • v a = 0)
    {r s : Fin k} (hrs : r ≠ s) :
    ∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) * @inner ℂ _ _ (v (xs r)) (v (xs s)) = 0 := by
  classical
  have hind : ∀ xs : Fin k → α,
      ((iidPMF p k xs).toReal : ℂ) = ∏ i : Fin k, ((p (xs i)).toReal : ℂ) := by
    intro xs
    rw [iidPMF, pi_apply, ENNReal.toReal_prod, Complex.ofReal_prod]
  simp_rw [hind]
  -- Split off coordinate `s`:
  let e : (Fin k → α) ≃ α × ({i : Fin k // i ≠ s} → α) :=
    { toFun := fun xs ↦ (xs s, fun i ↦ xs i.1)
      invFun := fun q i ↦ if h : i = s then q.1 else q.2 ⟨i, h⟩
      left_inv := fun xs ↦ funext fun i ↦ by by_cases h : i = s <;> simp [h]
      right_inv := fun q ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  rw [Fintype.sum_equiv e _
    (fun q : α × ({i : Fin k // i ≠ s} → α) ↦
      ((p q.1).toReal : ℂ) * (∏ i : {i : Fin k // i ≠ s}, ((p (q.2 i)).toReal : ℂ)) *
        @inner ℂ _ _ (v (q.2 ⟨r, hrs⟩)) (v q.1))
    (fun xs ↦ by
      simp only [e, Equiv.coe_fn_mk]
      have hprod : (∏ i : Fin k, ((p (xs i)).toReal : ℂ)) =
          ((p (xs s)).toReal : ℂ) * ∏ i : {i : Fin k // i ≠ s}, ((p (xs i.1)).toReal : ℂ) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
        congr 1
        refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hprod])]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  have hfac : (∑ a : α, ((p a).toReal : ℂ) *
      (∏ i : {i : Fin k // i ≠ s}, ((p (rest i)).toReal : ℂ)) *
      @inner ℂ _ _ (v (rest ⟨r, hrs⟩)) (v a)) =
      (∏ i : {i : Fin k // i ≠ s}, ((p (rest i)).toReal : ℂ)) *
        @inner ℂ _ _ (v (rest ⟨r, hrs⟩)) (∑ a : α, ((p a).toReal : ℂ) • v a) := by
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_smul_right]; ring
  rw [hfac, hmean, inner_zero_right, mul_zero]

private lemma sum_iid_eval {k : ℕ} {α : Type*} [Fintype α] (p : PMF α) (r : Fin k) (f : α → ℝ) :
    ∑ xs : Fin k → α, (iidPMF p k xs).toReal * f (xs r) = ∑ a : α, (p a).toReal * f a := by
  classical
  have hind : ∀ xs : Fin k → α, (iidPMF p k xs).toReal = ∏ i : Fin k, (p (xs i)).toReal := by
    intro xs; rw [iidPMF, pi_apply, ENNReal.toReal_prod]
  simp_rw [hind]
  let e : (Fin k → α) ≃ α × ({i : Fin k // i ≠ r} → α) :=
    { toFun := fun xs ↦ (xs r, fun i ↦ xs i.1)
      invFun := fun q i ↦ if h : i = r then q.1 else q.2 ⟨i, h⟩
      left_inv := fun xs ↦ funext fun i ↦ by by_cases h : i = r <;> simp [h]
      right_inv := fun q ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
  rw [Fintype.sum_equiv e _
    (fun q : α × ({i : Fin k // i ≠ r} → α) ↦
      ((p q.1).toReal * f q.1) * ∏ i : {i : Fin k // i ≠ r}, (p (q.2 i)).toReal)
    (fun xs ↦ by
      simp only [e, Equiv.coe_fn_mk]
      have hprod : (∏ i : Fin k, (p (xs i)).toReal) =
          (p (xs r)).toReal * ∏ i : {i : Fin k // i ≠ r}, (p (xs i.1)).toReal := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        congr 1
        refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hprod]; ring)]
  have hrest :
      (∑ g : {i : Fin k // i ≠ r} → α, ∏ i : {i : Fin k // i ≠ r}, (p (g i)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin k // i ≠ r}) (a : α) ↦ (p a).toReal)]
    simp [sum_pmf_toReal_eq_one]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hrest, mul_one]

/-- Exact mean-squared error of the $k$-sample i.i.d. state average. -/
theorem iid_sampleAvg_mse_eq {n k : ℕ} {α : Type*} [Fintype α] (p : PMF α) (z : α → QubitState n)
    (hk : 0 < k) :
    ∑ xs : Fin k → α, (iidPMF p k xs).toReal *
        ‖sampleAvg z xs - stateExpect p z‖ ^ 2 =
      ((k : ℝ)⁻¹) * ((∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖stateExpect p z‖ ^ 2) := by
  classical
  set μ := stateExpect p z
  let v : α → QubitState n := fun a ↦ z a - μ
  have hv_mean : ∑ a : α, ((p a).toReal : ℂ) • v a = 0 := by
    simp only [v, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    have h1 : (∑ a : α, ((p a).toReal : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, sum_pmf_toReal_eq_one, Complex.ofReal_one]
    rw [h1, one_smul]; exact sub_self _
  have hdiff : ∀ xs : Fin k → α,
      sampleAvg z xs - μ = ((k : ℂ)⁻¹) • ∑ r : Fin k, v (xs r) := by
    intro xs
    have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hnsmul : ((k : ℂ)⁻¹) • (k • μ) = μ := by
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hkC, one_smul]
    simp only [sampleAvg, v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, hnsmul]
  have hinner_re_self : ∀ w : QubitState n, (@inner ℂ _ _ w w).re = ‖w‖ ^ 2 := fun w ↦ by
    rw [PiLp.inner_apply, Complex.re_sum, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnorm_sq : ∀ xs : Fin k → α,
      ‖sampleAvg z xs - μ‖ ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ *
          (∑ r : Fin k, ∑ s : Fin k, (@inner ℂ _ _ (v (xs r)) (v (xs s))).re) := by
    intro xs
    rw [hdiff xs, norm_smul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
    congr 1
    rw [← hinner_re_self, inner_sum]
    simp only [sum_inner, Complex.re_sum]
    rw [Finset.sum_comm]
  have hsum_re : (∑ xs : Fin k → α, (iidPMF p k xs).toReal *
      ∑ r : Fin k, ∑ s : Fin k, (@inner ℂ _ _ (v (xs r)) (v (xs s))).re) =
      ∑ r : Fin k, ∑ s : Fin k,
        (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
          @inner ℂ _ _ (v (xs r)) (v (xs s))).re := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun xs _ ↦ ?_
    simp [Complex.mul_re]
  have hdiag : ∀ r : Fin k,
      (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
        @inner ℂ _ _ (v (xs r)) (v (xs r))).re =
        (∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖μ‖ ^ 2 := by
    intro r
    have hre : (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
        @inner ℂ _ _ (v (xs r)) (v (xs r))).re =
        ∑ xs : Fin k → α, (iidPMF p k xs).toReal * ‖v (xs r)‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun xs _ ↦ ?_
      rw [Complex.re_ofReal_mul, hinner_re_self]
    rw [hre, sum_iid_eval p r (fun a ↦ ‖v a‖ ^ 2)]
    have hexpand : ∀ a : α, ‖v a‖ ^ 2 = ‖z a‖ ^ 2 - 2 * (@inner ℂ _ _ (z a) μ).re + ‖μ‖ ^ 2 := by
      intro a
      rw [← hinner_re_self (v a)]
      simp only [v, inner_sub_left, inner_sub_right, Complex.sub_re, hinner_re_self]
      have hsymm : (@inner ℂ _ _ μ (z a)).re = (@inner ℂ _ _ (z a) μ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      linarith
    simp_rw [hexpand, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
    have hcross : (∑ a : α, (p a).toReal * (2 * (@inner ℂ _ _ (z a) μ).re)) = 2 * ‖μ‖ ^ 2 := by
      have h1 : (∑ a : α, (p a).toReal * (@inner ℂ _ _ (z a) μ).re) = ‖μ‖ ^ 2 := by
        have h2 : (∑ a : α, ((p a).toReal : ℂ) * @inner ℂ _ _ (z a) μ) =
            @inner ℂ _ _ μ μ := by
          simp only [μ, stateExpect, sum_inner, inner_smul_left, Complex.conj_ofReal]
        have h3 := congrArg Complex.re h2
        rw [Complex.re_sum, hinner_re_self] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [Complex.mul_re]
      calc
        ∑ a : α, (p a).toReal * (2 * (@inner ℂ _ _ (z a) μ).re)
            = 2 * ∑ a : α, (p a).toReal * (@inner ℂ _ _ (z a) μ).re := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = 2 * ‖μ‖ ^ 2 := by rw [h1]
    rw [hcross]; ring
  have hinner_sum : (∑ r : Fin k, ∑ s : Fin k,
      (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
        @inner ℂ _ _ (v (xs r)) (v (xs s))).re) =
      (k : ℝ) * ((∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖μ‖ ^ 2) := by
    calc
      ∑ r : Fin k, ∑ s : Fin k,
          (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
            @inner ℂ _ _ (v (xs r)) (v (xs s))).re
          = ∑ r : Fin k,
              (∑ xs : Fin k → α, ((iidPMF p k xs).toReal : ℂ) *
                @inner ℂ _ _ (v (xs r)) (v (xs r))).re := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_eq_single r]
              · intro s _ hsr
                rw [sum_iid_inner_cross_eq_zero p v hv_mean hsr.symm, Complex.zero_re]
              · intro h; exact (h (Finset.mem_univ r)).elim
      _ = ∑ _r : Fin k, ((∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖μ‖ ^ 2) := by
            refine Finset.sum_congr rfl fun r _ ↦ hdiag r
      _ = (k : ℝ) * ((∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖μ‖ ^ 2) := by
            simp; ring
  simp_rw [hnorm_sq, ← mul_assoc]
  have hpull : (∑ xs : Fin k → α,
      (iidPMF p k xs).toReal * ((k : ℝ) ^ 2)⁻¹ *
        ∑ r : Fin k, ∑ s : Fin k, (@inner ℂ _ _ (v (xs r)) (v (xs s))).re) =
      ((k : ℝ) ^ 2)⁻¹ * ∑ xs : Fin k → α, (iidPMF p k xs).toReal *
        ∑ r : Fin k, ∑ s : Fin k, (@inner ℂ _ _ (v (xs r)) (v (xs s))).re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xs _ ↦ by ring
  rw [hpull, hsum_re, hinner_sum]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hkR]

/-- Markov concentration inequality for the $k$-sample average of bounded-norm random states. -/
theorem iid_sampleAvg_markov {n k : ℕ} {α : Type*} [Fintype α] (p : PMF α)
    (z : α → QubitState n) {B ε : ℝ} (hbound : ∀ a ∈ p.support, ‖z a‖ ≤ B)
    (hk : 0 < k) (hε : 0 < ε) :
    ((iidPMF p k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg z xs - stateExpect p z‖}).toReal ≤
      (B ^ 2 / (k : ℝ)) / ε ^ 2 := by
  classical
  have hmse := iid_sampleAvg_mse_eq p z hk
  have hsecond : ∑ a : α, (p a).toReal * ‖z a‖ ^ 2 ≤ B ^ 2 := by
    calc
      ∑ a : α, (p a).toReal * ‖z a‖ ^ 2
          ≤ ∑ a : α, (p a).toReal * B ^ 2 := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            by_cases ha : a ∈ p.support
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact pow_le_pow_left₀ (norm_nonneg _) (hbound a ha) 2
            · rw [PMF.mem_support_iff, not_not] at ha
              simp [ha]
      _ = (∑ a : α, (p a).toReal) * B ^ 2 := by rw [Finset.sum_mul]
      _ = B ^ 2 := by rw [sum_pmf_toReal_eq_one, one_mul]
  have hmarkov : ε ^ 2 *
      ((iidPMF p k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg z xs - stateExpect p z‖}).toReal ≤
      ∑ xs : Fin k → α, (iidPMF p k xs).toReal *
        ‖sampleAvg z xs - stateExpect p z‖ ^ 2 := by
    rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ ↦ ?_
    split_ifs with h
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hle : ε ^ 2 *
      ((iidPMF p k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg z xs - stateExpect p z‖}).toReal ≤
      B ^ 2 / (k : ℝ) := by
    calc
      ε ^ 2 * ((iidPMF p k).toOuterMeasure _).toReal
          ≤ ((k : ℝ)⁻¹) * ((∑ a : α, (p a).toReal * ‖z a‖ ^ 2) - ‖stateExpect p z‖ ^ 2) :=
            hmarkov.trans_eq hmse
      _ ≤ ((k : ℝ)⁻¹) * B ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg k))
            linarith [sq_nonneg ‖stateExpect p z‖]
      _ = B ^ 2 / (k : ℝ) := by ring
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  exact hle

/-! ### 2. Algorithm 1 (Section 2, `main.tex:317-366`) -/

/-- Apply a sequence of matrices $U_{m-1} \cdots U_0$ to a state vector $\ket{\phi}$. -/
def applyMatrixSeq {n : ℕ} : ∀ {m : ℕ}, (Fin m → QubitMatrix n) → QubitState n → QubitState n
  | 0, _, φ => φ
  | _ + 1, U, φ =>
      applyMatrix (U (Fin.last _)) (applyMatrixSeq (fun i ↦ U i.castSucc) φ)

/-- A recompiled circuit of $m$ non-Clifford gates with Clifford decompositions and unit-norm
initial state $\ket{\phi}$, serving as input to Algorithms 1 and 2 (`main.tex:322, 372`). -/
structure DecomposedCircuit (n m : ℕ) where
  /-- Non-Clifford gates $U'_0, \dots, U'_{m-1}$. -/
  gate : Fin m → QubitMatrix n
  /-- Given Clifford decomposition $U'_i = \sum_j b_{ij} V'_{ij}$ for each gate. -/
  decomp : ∀ i : Fin m, CliffordDecomp n (gate i)
  /-- Positive $\ell^1$-norm $\|b_i\|_1 > 0$ at each gate so $p_i(j) = |b_{ij}| / \|b_i\|_1$ is
  a probability distribution. -/
  l1Pos : ∀ i : Fin m, 0 < (decomp i).l1Norm
  /-- Initial stabilizer (or unit-norm) state $\ket{\phi}$. -/
  init : QubitState n
  /-- Normalization $\|\ket{\phi}\| = 1$. -/
  norm_init : ‖init‖ = 1

/-- Total product $\ell^1$-norm $\|b\|_1 = \prod_{i=1}^m \|b_i\|_1$ (`main.tex:356`). -/
def DecomposedCircuit.totalL1Norm {n m : ℕ} (dc : DecomposedCircuit n m) : ℝ :=
  ∏ i : Fin m, (dc.decomp i).l1Norm

theorem DecomposedCircuit.totalL1Norm_eq {n m : ℕ} (dc : DecomposedCircuit n m) :
    dc.totalL1Norm = ∏ i : Fin m, (dc.decomp i).l1Norm := by rfl

theorem DecomposedCircuit.totalL1Norm_pos {n m : ℕ} (dc : DecomposedCircuit n m) :
    0 < dc.totalL1Norm :=
  Finset.prod_pos fun i _ ↦ dc.l1Pos i

/-- Target output state $\ket{\psi} = U'_{m-1} \cdots U'_0 \ket{\phi}$. -/
def DecomposedCircuit.targetState {n m : ℕ} (dc : DecomposedCircuit n m) : QubitState n :=
  applyMatrixSeq dc.gate dc.init

/-- Trajectory space $\prod_{i=1}^m \mathrm{Fin}(r_i)$ of Algorithm 1. -/
abbrev DecomposedCircuit.Traj {n m : ℕ} (dc : DecomposedCircuit n m) : Type :=
  ∀ i : Fin m, Fin (dc.decomp i).terms

/-- Single-step sampling distribution $p_i(j) = |b_{ij}| / \|b_i\|_1$ (`main.tex:329`). -/
def DecomposedCircuit.stepPMF {n m : ℕ} (dc : DecomposedCircuit n m) (i : Fin m) :
    PMF (Fin (dc.decomp i).terms) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (‖(dc.decomp i).coeff j‖ / (dc.decomp i).l1Norm)) <| by
    have hpos := dc.l1Pos i
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (norm_nonneg _) hpos.le),
      ← Finset.sum_div, ← CliffordDecomp.l1Norm_eq, div_self hpos.ne', ENNReal.ofReal_one]

theorem DecomposedCircuit.stepPMF_toReal {n m : ℕ} (dc : DecomposedCircuit n m) (i : Fin m)
    (j : Fin (dc.decomp i).terms) :
    (dc.stepPMF i j).toReal = ‖(dc.decomp i).coeff j‖ / (dc.decomp i).l1Norm := by
  simp only [stepPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (dc.l1Pos i).le)

/-- Product trajectory distribution of Algorithm 1 via `Cslib.Probability.PMF.pi`. -/
def DecomposedCircuit.trajPMF {n m : ℕ} (dc : DecomposedCircuit n m) : PMF dc.Traj :=
  Cslib.Probability.PMF.pi dc.stepPMF

/-- Random output state $\ket{z} = \|b\|_1 \omega V'_{m,\tau_m} \cdots V'_{1,\tau_1} \ket{\phi}$
of **Algorithm 1** (Section 2, `main.tex:337`). -/
def DecomposedCircuit.alg1Sample {n m : ℕ} (dc : DecomposedCircuit n m) (τ : dc.Traj) :
    QubitState n :=
  ((dc.totalL1Norm : ℂ) * ∏ i : Fin m, unitPhase ((dc.decomp i).coeff (τ i))) •
    applyMatrixSeq (fun i ↦ ((dc.decomp i).gate (τ i) : QubitMatrix n)) dc.init

theorem DecomposedCircuit.norm_alg1Sample {n m : ℕ} (dc : DecomposedCircuit n m) (τ : dc.Traj) :
    ‖dc.alg1Sample τ‖ = dc.totalL1Norm := by
  have hseq : ∀ {k : ℕ} (V : Fin k → CliffordGroup n) (φ : QubitState n),
      ‖applyMatrixSeq (fun i ↦ (V i : QubitMatrix n)) φ‖ = ‖φ‖ := by
    intro k
    induction k with
    | zero => intro _ φ; rfl
    | succ k ih =>
      intro V φ
      simp only [applyMatrixSeq, ← applyUnitary_eq_applyMatrix, norm_applyUnitary]
      exact ih (fun i ↦ V i.castSucc) φ
  rw [alg1Sample, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg dc.totalL1Norm_pos.le, norm_prod]
  simp only [norm_unitPhase, Finset.prod_const_one, mul_one,
    hseq (fun i ↦ (dc.decomp i).gate (τ i)) dc.init, dc.norm_init, mul_one]

/-- Eq. (13) (`main.tex:359-361`): the output $\ket{z}$ of **Algorithm 1**
is an exact unbiased estimator of the circuit output state $\ket{\psi}$. -/
theorem alg1_expectation_eq_target {n m : ℕ} (dc : DecomposedCircuit n m) :
    stateExpect dc.trajPMF dc.alg1Sample = dc.targetState := by
  induction m with
  | zero =>
    unfold stateExpect DecomposedCircuit.targetState DecomposedCircuit.alg1Sample
      DecomposedCircuit.totalL1Norm DecomposedCircuit.trajPMF
    have huniv : (Finset.univ : Finset dc.Traj) = {fun i ↦ Fin.elim0 i} := by
      ext τ; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    simp [pi_apply, applyMatrixSeq]
  | succ m ih =>
    let dc0 : DecomposedCircuit n m :=
      { gate := fun i ↦ dc.gate i.castSucc
        decomp := fun i ↦ dc.decomp i.castSucc
        l1Pos := fun i ↦ dc.l1Pos i.castSucc
        init := dc.init
        norm_init := dc.norm_init }
    let e : dc.Traj ≃ dc0.Traj × Fin (dc.decomp (Fin.last m)).terms :=
      { toFun := fun τ ↦ (fun i ↦ τ i.castSucc, τ (Fin.last m))
        invFun := fun q ↦ Fin.snoc q.1 q.2
        left_inv := fun τ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
        right_inv := fun q ↦ Prod.ext (funext fun i ↦ by simp [Fin.snoc_castSucc])
          (by simp [Fin.snoc_last]) }
    have hsplit : stateExpect dc.trajPMF dc.alg1Sample =
        applyMatrix (dc.gate (Fin.last m)) (stateExpect dc0.trajPMF dc0.alg1Sample) := by
      unfold stateExpect
      rw [Fintype.sum_equiv e _
        (fun q : dc0.Traj × Fin (dc.decomp (Fin.last m)).terms ↦
          ((dc.decomp (Fin.last m)).coeff q.2) •
            applyMatrix ((dc.decomp (Fin.last m)).gate q.2 : QubitMatrix n)
              (((dc0.trajPMF q.1).toReal : ℂ) • dc0.alg1Sample q.1))
        (fun τ ↦ by
          change (((dc.trajPMF τ).toReal : ℂ)) • dc.alg1Sample τ =
            ((dc.decomp (Fin.last m)).coeff (τ (Fin.last m))) •
              applyMatrix ((dc.decomp (Fin.last m)).gate (τ (Fin.last m)) : QubitMatrix n)
                (((dc0.trajPMF (fun i ↦ τ i.castSucc)).toReal : ℂ) •
                  dc0.alg1Sample (fun i ↦ τ i.castSucc))
          simp only [DecomposedCircuit.alg1Sample, DecomposedCircuit.totalL1Norm,
            DecomposedCircuit.trajPMF, pi_apply, Fin.prod_univ_castSucc, ENNReal.toReal_mul,
            Complex.ofReal_mul, DecomposedCircuit.stepPMF_toReal, applyMatrixSeq,
            applyMatrix_vec_smul, smul_smul]
          congr 1
          have hlast_pos : ((dc.decomp (Fin.last m)).l1Norm : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (dc.l1Pos (Fin.last m)).ne'
          have hcoeff : ((‖(dc.decomp (Fin.last m)).coeff (τ (Fin.last m))‖ /
              (dc.decomp (Fin.last m)).l1Norm : ℝ) : ℂ) *
              ((dc.decomp (Fin.last m)).l1Norm : ℂ) *
              unitPhase ((dc.decomp (Fin.last m)).coeff (τ (Fin.last m))) =
              (dc.decomp (Fin.last m)).coeff (τ (Fin.last m)) := by
            push_cast
            rw [div_mul_cancel₀ _ hlast_pos, mul_unitPhase_eq]
          have hdc0 : (∏ x : Fin m, (dc0.stepPMF x (τ x.castSucc))) =
              ∏ x : Fin m, dc.stepPMF x.castSucc (τ x.castSucc) := rfl
          rw [hdc0]
          calc
            (((∏ x : Fin m, dc.stepPMF x.castSucc (τ x.castSucc)).toReal : ℂ) *
                ((‖(dc.decomp (Fin.last m)).coeff (τ (Fin.last m))‖ /
                  (dc.decomp (Fin.last m)).l1Norm : ℝ) : ℂ)) *
              ((((∏ x : Fin m, (dc.decomp x.castSucc).l1Norm : ℝ) : ℂ) *
                  ((dc.decomp (Fin.last m)).l1Norm : ℂ)) *
                ((∏ x : Fin m, unitPhase ((dc.decomp x.castSucc).coeff (τ x.castSucc))) *
                  unitPhase ((dc.decomp (Fin.last m)).coeff (τ (Fin.last m)))))
                = (((‖(dc.decomp (Fin.last m)).coeff (τ (Fin.last m))‖ /
                    (dc.decomp (Fin.last m)).l1Norm : ℝ) : ℂ) *
                    ((dc.decomp (Fin.last m)).l1Norm : ℂ) *
                    unitPhase ((dc.decomp (Fin.last m)).coeff (τ (Fin.last m)))) *
                  (((∏ x : Fin m, dc.stepPMF x.castSucc (τ x.castSucc)).toReal : ℂ) *
                    (((∏ x : Fin m, (dc.decomp x.castSucc).l1Norm : ℝ) : ℂ) *
                      ∏ x : Fin m, unitPhase ((dc.decomp x.castSucc).coeff (τ x.castSucc)))) := by
                    ring
            _ = _ := by rw [hcoeff])]
      rw [Fintype.sum_prod_type_right]
      conv_rhs => rw [(dc.decomp (Fin.last m)).eq_sum]
      rw [applyMatrix_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [applyMatrix_smul, applyMatrix_vec_sum, Finset.smul_sum]
    rw [hsplit, ih dc0]
    rfl

/-- Markov concentration bound for **Algorithm 1** (`main.tex:363-365`):
$\Pr[\|\ket{\tilde{\psi}} - \ket{\psi}\| \ge \epsilon] \le \frac{\|a\|_1^2 / k}{\epsilon^2}$. -/
theorem alg1_markov_bound {n m k : ℕ} (dc : DecomposedCircuit n m) (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) :
    ((iidPMF dc.trajPMF k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg dc.alg1Sample xs - dc.targetState‖}).toReal ≤
      (dc.totalL1Norm ^ 2 / (k : ℝ)) / ε ^ 2 := by
  rw [← alg1_expectation_eq_target dc]
  exact iid_sampleAvg_markov dc.trajPMF dc.alg1Sample
    (fun τ _ ↦ (dc.norm_alg1Sample τ).le) hk hε

/-- Sample-size guarantee (`main.tex:366`): taking $k \ge (2 \|a\|_1 / \epsilon)^2$ ensures
$\Pr[\|\ket{\tilde{\psi}} - \ket{\psi}\| \ge \epsilon] \le 1/4$. -/
theorem alg1_quarter_prob {n m k : ℕ} (dc : DecomposedCircuit n m) (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) (hsize : (2 * dc.totalL1Norm / ε) ^ 2 ≤ (k : ℝ)) :
    ((iidPMF dc.trajPMF k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg dc.alg1Sample xs - dc.targetState‖}).toReal ≤ 1 / 4 := by
  refine (alg1_markov_bound dc hk hε).trans ?_
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [div_le_iff₀ hε2, div_le_iff₀ hkpos]
  have h1 : 4 * dc.totalL1Norm ^ 2 / ε ^ 2 ≤ (k : ℝ) := by
    have : (2 * dc.totalL1Norm / ε) ^ 2 = 4 * dc.totalL1Norm ^ 2 / ε ^ 2 := by ring
    linarith
  have h2 := (div_le_iff₀ hε2).mp h1
  linarith

/-! ### 3. Algorithm 2: Collinear Merging, Counterexample,
  and Repaired Bound (`main.tex:367-421`) -/

/-- Collinear merging lemma (Eq. (15), `main.tex:398-406`): collecting collinear
terms $V'_{ij}\ket{u} = \omega_j \ket{w_{g(j)}}$ ($|\omega_j| = 1$) into bins $l$ produces
collected coefficients $a'_l = \sum_{g(j)=l} b_j \omega_j$ with $\|a'\|_1 \le \|b\|_1$. -/
theorem collinearMerge_eq_and_l1_le {n l : ℕ} (U : QubitMatrix n) (d : CliffordDecomp n U)
    (u : QubitState n) (group : Fin d.terms → Fin l) (rep : Fin l → QubitState n)
    (phase : Fin d.terms → ℂ) (hphase : ∀ j, ‖phase j‖ = 1)
    (hcol : ∀ j, applyUnitary (d.gate j).1 u = phase j • rep (group j)) :
    let a' : Fin l → ℂ := fun t ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ group j = t),
      d.coeff j * phase j
    applyMatrix U u = ∑ t : Fin l, a' t • rep t ∧
      (∑ t : Fin l, ‖a' t‖) ≤ d.l1Norm := by
  classical
  dsimp only
  constructor
  · conv_lhs => rw [d.eq_sum]
    rw [applyMatrix_sum]
    have hterms : (∑ j : Fin d.terms, applyMatrix (d.coeff j • (d.gate j : QubitMatrix n)) u) =
        ∑ j : Fin d.terms, (d.coeff j * phase j) • rep (group j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [applyMatrix_smul, ← applyUnitary_eq_applyMatrix, hcol j, smul_smul]
    rw [hterms, ← Finset.sum_fiberwise_of_maps_to (g := group) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  · calc
      ∑ t : Fin l, ‖∑ j ∈ Finset.univ.filter (fun j ↦ group j = t), d.coeff j * phase j‖
          ≤ ∑ t : Fin l, ∑ j ∈ Finset.univ.filter (fun j ↦ group j = t),
              ‖d.coeff j * phase j‖ :=
            Finset.sum_le_sum fun t _ ↦ norm_sum_le _ _
      _ = ∑ j : Fin d.terms, ‖d.coeff j * phase j‖ :=
            Finset.sum_fiberwise_of_maps_to (g := group) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _) _
      _ = d.l1Norm := by
            rw [CliffordDecomp.l1Norm_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, hphase j, mul_one]

/-- **Counterexample to literal Algorithm 2 output scaling (`main.tex:389`)**:
On $n = 1, m = 1$ with $U'_1 = e^{i\frac{\pi}{8} Z_0}$ expanded via the optimal 2-term Clifford
decomposition (`main.tex:487`) and initial state $\ket{\phi} = \ket{0}$, collinear merging
collapses both terms onto $\ket{0}$ with $\|a'_1\|_1 = 1 < \|b_1\|_1 = \cos(\pi/8) +
(\sqrt{2}-1)\sin(\pi/8)$. Consequently the literal scaling $\ket{z}_{\mathrm{lit}} =
\|b\|_1 w U_C U_H \ket{s}$ of `main.tex:389` is biased: $\mathbb{E}[\ket{z}_{\mathrm{lit}}] \neq
\ket{\psi}$ (and indeed $\|\mathbb{E}[\ket{z}_{\mathrm{lit}}]\| > 1 = \|\ket{\psi}\|$). -/
theorem alg2_literal_scaling_biased_counterexample :
    let θ : ℝ := Real.pi / 8
    let P : PauliOp (Fin 1) := pauliZAt 0
    let b0 : ℂ := ((Real.cos θ - Real.sin θ : ℝ) : ℂ)
    let b1 : ℂ := ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ)
    let normB : ℝ := ‖b0‖ + ‖b1‖
    let ψ : QubitState 1 := applyMatrix (pauliExp θ P) (zeroState 1)
    let a'0 : ℂ := b0 + b1 * Complex.exp (Complex.I * (Real.pi / 4 : ℝ))
    let zLit : QubitState 1 := ((normB : ℂ) * unitPhase a'0) • zeroState 1
    pauliExp θ P = b0 • (1 : QubitMatrix 1) + b1 • pauliExp (Real.pi / 4) P ∧
      applyMatrix (pauliExp θ P) (zeroState 1) = a'0 • zeroState 1 ∧
      ‖a'0‖ = 1 ∧ 1 < normB ∧ zLit ≠ ψ := by
  intro θ P b0 b1 normB ψ a'0 zLit
  have hP : IsHermitianPauli P := isHermitianPauli_pauliZAt 0
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 4 := by simp only [θ]; linarith [Real.pi_pos]
  have hcos_gt_sin : Real.sin θ < Real.cos θ := by
    rw [← Real.cos_pi_div_two_sub]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith
    · linarith
    · linarith
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hdecomp : pauliExp θ P = b0 • (1 : QubitMatrix 1) + b1 • pauliExp (Real.pi / 4) P := by
    rw [pauliExp_eq_cos_add_sin θ hP, pauliExp_eq_cos_add_sin (Real.pi / 4) hP,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hmul : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    ext u v
    simp only [b0, b1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hmulC : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = 1 := by exact_mod_cast hmul
    linear_combination ((Real.sin θ : ℂ) * (1 : QubitMatrix 1) u v +
      Complex.I * (Real.sin θ : ℂ) * P.toMatrix u v) * hmulC.symm
  have hZ0 : applyMatrix P.toMatrix (zeroState 1) = zeroState 1 := by
    rw [zeroState_eq_compBasis, applyMatrix_pauli_compBasis]
    simp [P, pauliZAt_eq]
  have hExp0 : ∀ α : ℝ, applyMatrix (pauliExp α P) (zeroState 1) =
      Complex.exp (Complex.I * (α : ℂ)) • zeroState 1 := by
    intro α
    rw [pauliExp_eq_cos_add_sin α hP, applyMatrix_add, applyMatrix_smul, applyMatrix_one,
      applyMatrix_smul, hZ0, ← add_smul]
    congr 1
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hψ_eq : applyMatrix (pauliExp θ P) (zeroState 1) = a'0 • zeroState 1 := by
    rw [hdecomp, applyMatrix_add, applyMatrix_smul, applyMatrix_one, applyMatrix_smul,
      hExp0 (Real.pi / 4), smul_smul, ← add_smul]
  have ha'0_eq : a'0 = Complex.exp (Complex.I * (θ : ℂ)) := by
    have h1 := hψ_eq.symm.trans (hExp0 θ)
    have h2 := congrArg (fun v : QubitState 1 ↦ v.ofLp 0) h1
    simpa [zeroState_eq_compBasis, compBasis_ofLp] using h2
  have ha'0_norm : ‖a'0‖ = 1 := by
    rw [ha'0_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnormB_eq : normB = Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
    have h0 : 0 ≤ Real.cos θ - Real.sin θ := sub_nonneg.mpr hcos_gt_sin.le
    have h1 : 0 ≤ Real.sqrt 2 * Real.sin θ := mul_nonneg (Real.sqrt_nonneg 2) hsin_pos.le
    simp only [normB, b0, b1, Complex.norm_real, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    ring
  have hnormB_gt : 1 < normB := by
    rw [hnormB_eq]
    have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq_gt : 1 < (Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hdiff : (Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ) ^ 2 - 1 =
          2 * (Real.sqrt 2 - 1) * Real.sin θ * (Real.cos θ - Real.sin θ) := by
        nlinarith [hsc, hsq2]
      have hpos : 0 < 2 * (Real.sqrt 2 - 1) * Real.sin θ * (Real.cos θ - Real.sin θ) := by
        have h1 : 0 < Real.sqrt 2 - 1 := sub_pos.mpr hsqrt2_gt
        have h2 : 0 < Real.cos θ - Real.sin θ := sub_pos.mpr hcos_gt_sin
        positivity
      linarith
    have hnn : 0 ≤ Real.cos θ + (Real.sqrt 2 - 1) * Real.sin θ := by
      have hcos_nn : 0 ≤ Real.cos θ := by linarith
      nlinarith
    nlinarith
  refine ⟨hdecomp, hψ_eq, ha'0_norm, hnormB_gt, ?_⟩
  intro heq
  have hnorm_eq := congrArg (‖·‖) heq
  have hz_norm : ‖zLit‖ = normB := by
    have hnb0 : 0 ≤ normB := by linarith
    simp only [zLit, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnb0,
      norm_unitPhase, zeroState_eq_compBasis, norm_compBasis, mul_one]
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [show ψ = a'0 • zeroState 1 from hψ_eq, norm_smul, ha'0_norm,
      zeroState_eq_compBasis, norm_compBasis, mul_one]
  rw [hz_norm, hψ_norm] at hnorm_eq
  linarith

/-- One adaptive step at a fixed current unit-norm state `u`: collinear merging produces `r`
(possibly zero-weighted) unit-norm successor states `nextState` with combined coefficients `coeff`
satisfying `0 < ∑ l, |coeff l| ≤ l1Bound`. -/
structure AdaptiveStep (n : ℕ) (U : QubitMatrix n) (l1Bound : ℝ) (r : ℕ) (u : QubitState n) where
  /-- Collected complex coefficients $a'_{il}$. -/
  coeff : Fin r → ℂ
  /-- Representative unit-norm states $\ket{u_{il}}$. -/
  nextState : Fin r → QubitState n
  /-- Normalization $\|\ket{u_{il}}\| = 1$. -/
  norm_next : ∀ l, ‖nextState l‖ = 1
  /-- Exact adaptive expansion $U'_i \ket{u} = \sum_l a'_{il} \ket{u_{il}}$ (`main.tex:402`). -/
  eq_sum : applyMatrix U u = ∑ l : Fin r, coeff l • nextState l
  /-- Positive adaptive $\ell^1$-norm $\|a'_i\|_1 > 0$. -/
  l1Pos : 0 < ∑ l : Fin r, ‖coeff l‖
  /-- Collinear contraction $\|a'_i\|_1 \le \|a_i\|_1$ (`main.tex:406`). -/
  l1Le : (∑ l : Fin r, ‖coeff l‖) ≤ l1Bound

/-- Adaptive $\ell^1$-norm $\|a'_i\|_1 = \sum_l |a'_{il}|$ of a single adaptive step. -/
def AdaptiveStep.l1Norm {n r : ℕ} {U : QubitMatrix n} {B : ℝ} {u : QubitState n}
    (st : AdaptiveStep n U B r u) : ℝ :=
  ∑ l : Fin r, ‖st.coeff l‖

theorem AdaptiveStep.l1Norm_eq {n r : ℕ} {U : QubitMatrix n} {B : ℝ} {u : QubitState n}
    (st : AdaptiveStep n U B r u) : st.l1Norm = ∑ l : Fin r, ‖st.coeff l‖ := by rfl

/-- Single-step adaptive sampling distribution
$p'_i(l) = |a'_{il}| / \|a'_i\|_1$ (`main.tex:381`). -/
def AdaptiveStep.pmf {n r : ℕ} {U : QubitMatrix n} {B : ℝ} {u : QubitState n}
    (st : AdaptiveStep n U B r u) : PMF (Fin r) :=
  PMF.ofFintype (fun l ↦ ENNReal.ofReal (‖st.coeff l‖ / st.l1Norm)) <| by
    have hpos := st.l1Pos
    unfold AdaptiveStep.l1Norm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ ↦ div_nonneg (norm_nonneg _) hpos.le),
      ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]

theorem AdaptiveStep.pmf_toReal {n r : ℕ} {U : QubitMatrix n} {B : ℝ} {u : QubitState n}
    (st : AdaptiveStep n U B r u) (l : Fin r) :
    (st.pmf l).toReal = ‖st.coeff l‖ / st.l1Norm := by
  simp only [pmf, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) st.l1Pos.le)

/-- Inductive specification of an $m$-step **Algorithm 2** adaptive Monte Carlo protocol
(`main.tex:367-413`), tracking the target circuit, nominal product 1-norm $\|a\|_1$, and adaptive
branching transitions. -/
inductive AdaptiveProtocol (n : ℕ) : ℕ → Type
  | nil (init : QubitState n) (hinit : ‖init‖ = 1) : AdaptiveProtocol n 0
  | snoc {m : ℕ} (prev : AdaptiveProtocol n m) (U : QubitMatrix n)
      (l1Bound : ℝ) (hl1Pos : 0 < l1Bound) (r : ℕ)
      (step : ∀ (u : QubitState n), ‖u‖ = 1 → AdaptiveStep n U l1Bound r u) :
      AdaptiveProtocol n (m + 1)

/-- Trajectory index type of an `AdaptiveProtocol`. -/
abbrev AdaptiveProtocol.Traj {n : ℕ} : ∀ {m : ℕ}, AdaptiveProtocol n m → Type
  | 0, .nil _ _ => Unit
  | _ + 1, .snoc prev _ _ _ r _ => prev.Traj × Fin r

instance AdaptiveProtocol.fintypeTraj {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), Fintype ap.Traj
  | 0, .nil _ _ => inferInstanceAs (Fintype Unit)
  | _ + 1, .snoc prev _ _ _ r _ =>
    let _ := prev.fintypeTraj
    inferInstanceAs (Fintype (prev.Traj × Fin r))

/-- Target output state $\ket{\psi}$ of an `AdaptiveProtocol`. -/
def AdaptiveProtocol.targetState {n : ℕ} : ∀ {m : ℕ}, AdaptiveProtocol n m → QubitState n
  | 0, .nil init _ => init
  | _ + 1, .snoc prev U _ _ _ _ => applyMatrix U prev.targetState

/-- Initial state $\ket{\phi}$ of an `AdaptiveProtocol`. -/
def AdaptiveProtocol.initState {n : ℕ} : ∀ {m : ℕ}, AdaptiveProtocol n m → QubitState n
  | 0, .nil init _ => init
  | _ + 1, .snoc prev _ _ _ _ _ => prev.initState

theorem AdaptiveProtocol.initState_nil {n : ℕ} (init : QubitState n) (hinit : ‖init‖ = 1) :
    (AdaptiveProtocol.nil init hinit).initState = init := by
  rfl

theorem AdaptiveProtocol.initState_snoc {n m : ℕ} (prev : AdaptiveProtocol n m) (U : QubitMatrix n)
    (l1Bound : ℝ) (hl1Pos : 0 < l1Bound) (r : ℕ)
    (step : ∀ (u : QubitState n), ‖u‖ = 1 → AdaptiveStep n U l1Bound r u) :
    (AdaptiveProtocol.snoc prev U l1Bound hl1Pos r step).initState = prev.initState := by
  rfl

/-- Nominal (non-adaptive) product $\ell^1$-norm $\|a\|_1 = \prod_i \|a_i\|_1$. -/
def AdaptiveProtocol.nominalL1Norm {n : ℕ} : ∀ {m : ℕ}, AdaptiveProtocol n m → ℝ
  | 0, .nil _ _ => 1
  | _ + 1, .snoc prev _ l1Bound _ _ _ => prev.nominalL1Norm * l1Bound

theorem AdaptiveProtocol.nominalL1Norm_pos {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), 0 < ap.nominalL1Norm
  | 0, .nil _ _ => zero_lt_one
  | _ + 1, .snoc prev _ _ hl1 _ _ => mul_pos prev.nominalL1Norm_pos hl1

/-- Unit-norm stabilizer state reached along adaptive trajectory `τ`. -/
def AdaptiveProtocol.trajUnitState {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), ap.Traj → {u : QubitState n // ‖u‖ = 1}
  | 0, .nil init hinit => fun _ ↦ ⟨init, hinit⟩
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦
    let u := prev.trajUnitState τ.1
    ⟨(step u.1 u.2).nextState τ.2, (step u.1 u.2).norm_next τ.2⟩

/-- Accumulated complex phase $\omega(\tau)$ along adaptive trajectory `τ` (`main.tex:385`). -/
def AdaptiveProtocol.trajPhase {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), ap.Traj → ℂ
  | 0, .nil _ _ => fun _ ↦ 1
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦
    let u := prev.trajUnitState τ.1
    prev.trajPhase τ.1 * unitPhase ((step u.1 u.2).coeff τ.2)

theorem AdaptiveProtocol.norm_trajPhase {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m) (τ : ap.Traj), ‖ap.trajPhase τ‖ = 1
  | 0, .nil _ _ => fun _ ↦ by simp [trajPhase]
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦ by
    simp only [trajPhase, norm_mul, prev.norm_trajPhase τ.1, norm_unitPhase, one_mul]

/-- Trajectory-dependent $\ell^1$-norm
$\|a'(\tau)\|_1 = \prod_i \|a'_i\|_1$ (`main.tex:410-412`). -/
def AdaptiveProtocol.trajL1Norm {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), ap.Traj → ℝ
  | 0, .nil _ _ => fun _ ↦ 1
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦
    let u := prev.trajUnitState τ.1
    prev.trajL1Norm τ.1 * (step u.1 u.2).l1Norm

theorem AdaptiveProtocol.trajL1Norm_nil {n : ℕ} (init : QubitState n) (hinit : ‖init‖ = 1)
    (τ : (AdaptiveProtocol.nil init hinit).Traj) :
    (AdaptiveProtocol.nil init hinit).trajL1Norm τ = 1 := by
  rfl

theorem AdaptiveProtocol.trajL1Norm_snoc {n m : ℕ} (prev : AdaptiveProtocol n m)
    (U : QubitMatrix n) (l1Bound : ℝ) (hl1Pos : 0 < l1Bound) (r : ℕ)
    (step : ∀ (u : QubitState n), ‖u‖ = 1 → AdaptiveStep n U l1Bound r u)
    (τ : (AdaptiveProtocol.snoc prev U l1Bound hl1Pos r step).Traj) :
    (AdaptiveProtocol.snoc prev U l1Bound hl1Pos r step).trajL1Norm τ =
      prev.trajL1Norm τ.1 *
        (step (prev.trajUnitState τ.1).1 (prev.trajUnitState τ.1).2).l1Norm := by
  rfl

theorem AdaptiveProtocol.trajL1Norm_pos {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m) (τ : ap.Traj), 0 < ap.trajL1Norm τ
  | 0, .nil _ _ => fun _ ↦ by unfold trajL1Norm; exact zero_lt_one
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦ by
    unfold trajL1Norm
    let u := prev.trajUnitState τ.1
    exact mul_pos (prev.trajL1Norm_pos τ.1) (step u.1 u.2).l1Pos

theorem AdaptiveProtocol.trajL1Norm_le_nominal {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m) (τ : ap.Traj), ap.trajL1Norm τ ≤ ap.nominalL1Norm
  | 0, .nil _ _ => fun _ ↦ by unfold trajL1Norm nominalL1Norm; exact le_rfl
  | _ + 1, .snoc prev _ _ _ _ step => fun τ ↦ by
    unfold trajL1Norm nominalL1Norm
    let u := prev.trajUnitState τ.1
    exact mul_le_mul (prev.trajL1Norm_le_nominal τ.1) (step u.1 u.2).l1Le
      (step u.1 u.2).l1Pos.le prev.nominalL1Norm_pos.le

/-- Adaptive trajectory distribution constructed via `PMF.bind`. -/
def AdaptiveProtocol.trajPMF {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m), PMF ap.Traj
  | 0, .nil _ _ => PMF.pure ()
  | _ + 1, .snoc prev _ _ _ _ step =>
    prev.trajPMF.bind fun τ₀ ↦
      let u := prev.trajUnitState τ₀
      (step u.1 u.2).pmf.map (τ₀, ·)

/-- **Repaired Algorithm 2** output state
$\ket{z(\tau)} = \|a'(\tau)\|_1 \omega(\tau) \ket{u(\tau)}$
using the trajectory-dependent scaling $\|a'(\tau)\|_1$ (`main.tex:409-413`). -/
def AdaptiveProtocol.repairedSample {n m : ℕ} (ap : AdaptiveProtocol n m) (τ : ap.Traj) :
    QubitState n :=
  ((ap.trajL1Norm τ : ℂ) * ap.trajPhase τ) • (ap.trajUnitState τ).1

theorem AdaptiveProtocol.norm_repairedSample {n m : ℕ} (ap : AdaptiveProtocol n m) (τ : ap.Traj) :
    ‖ap.repairedSample τ‖ = ap.trajL1Norm τ := by
  rw [repairedSample, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (ap.trajL1Norm_pos τ).le, ap.norm_trajPhase τ, (ap.trajUnitState τ).2,
    mul_one, mul_one]

/-- Worst-case trajectory norm $\Delta = \max_{\tau} \|a'(\tau)\|_1$ (`main.tex:412`). -/
def AdaptiveProtocol.delta {n m : ℕ} (ap : AdaptiveProtocol n m) : ℝ :=
  Finset.univ.sup'
    (by
      obtain ⟨τ, _⟩ := ap.trajPMF.support_nonempty
      exact ⟨τ, Finset.mem_univ τ⟩)
    ap.trajL1Norm

/-- Eq. (`main.tex:412`): $\Delta = \max_{\text{trajectories}} \|a'\|_1 \le \|a\|_1$ and
$\|a'(\tau)\|_1 \le \Delta$ for every trajectory $\tau$. -/
theorem alg2_repaired_delta_le {n m : ℕ} (ap : AdaptiveProtocol n m) :
    0 ≤ ap.delta ∧ (∀ τ : ap.Traj, ap.trajL1Norm τ ≤ ap.delta) ∧
      ap.delta ≤ ap.nominalL1Norm := by
  have hle : ∀ τ : ap.Traj, ap.trajL1Norm τ ≤ ap.delta := fun τ ↦ by
    unfold AdaptiveProtocol.delta
    exact Finset.le_sup' ap.trajL1Norm (Finset.mem_univ τ)
  obtain ⟨τ₀, _⟩ := ap.trajPMF.support_nonempty
  refine ⟨(ap.trajL1Norm_pos τ₀).le.trans (hle τ₀), hle, ?_⟩
  unfold AdaptiveProtocol.delta
  exact Finset.sup'_le _ _ fun τ _ ↦ ap.trajL1Norm_le_nominal τ

/-- **Repaired Algorithm 2 Unbiasedness** (`main.tex:409`):
with trajectory-dependent scaling $\|a'(\tau)\|_1$, $\mathbb{E}[\ket{z}] = \ket{\psi}$. -/
theorem alg2_repaired_expectation_eq_target {n : ℕ} :
    ∀ {m : ℕ} (ap : AdaptiveProtocol n m),
      stateExpect ap.trajPMF ap.repairedSample = ap.targetState
  | 0, .nil init _ => by
    unfold stateExpect AdaptiveProtocol.repairedSample AdaptiveProtocol.trajPMF
      AdaptiveProtocol.targetState AdaptiveProtocol.trajL1Norm AdaptiveProtocol.trajPhase
      AdaptiveProtocol.trajUnitState
    simp
  | _ + 1, .snoc prev U l1Bound hl1 r step => by
    let _ := prev.fintypeTraj
    have hpmf : ∀ (τ₀ : prev.Traj) (l : Fin r),
        ((AdaptiveProtocol.snoc prev U l1Bound hl1 r step).trajPMF (τ₀, l)).toReal =
          (prev.trajPMF τ₀).toReal *
            ((step (prev.trajUnitState τ₀).1 (prev.trajUnitState τ₀).2).pmf l).toReal := by
      intro τ₀ l
      change ((prev.trajPMF.bind fun τ' ↦
        (step (prev.trajUnitState τ').1 (prev.trajUnitState τ').2).pmf.map (τ', ·)) (τ₀,
          l)).toReal = _
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single τ₀]
      · simp only [PMF.map_apply, tsum_fintype, Prod.mk.injEq, true_and]
        rw [Finset.sum_eq_single l]
        · simp [ENNReal.toReal_mul]
        · intro l' _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ l)).elim
      · intro τ' _ hne
        simp only [PMF.map_apply, tsum_fintype, Prod.mk.injEq, hne.symm, false_and, ↓reduceIte,
          Finset.sum_const_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ τ₀)).elim
    unfold stateExpect
    change ∑ a : prev.Traj × Fin r,
      (((AdaptiveProtocol.snoc prev U l1Bound hl1 r step).trajPMF a).toReal : ℂ) •
        (AdaptiveProtocol.snoc prev U l1Bound hl1 r step).repairedSample a = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ τ₀ : prev.Traj,
        (∑ l : Fin r,
          (((AdaptiveProtocol.snoc prev U l1Bound hl1 r step).trajPMF (τ₀, l)).toReal : ℂ) •
            (AdaptiveProtocol.snoc prev U l1Bound hl1 r step).repairedSample (τ₀, l)) =
          applyMatrix U (((prev.trajPMF τ₀).toReal : ℂ) • prev.repairedSample τ₀) := by
      intro τ₀
      let u := prev.trajUnitState τ₀
      let st := step u.1 u.2
      rw [applyMatrix_vec_smul, AdaptiveProtocol.repairedSample, applyMatrix_vec_smul,
        st.eq_sum, smul_sum, smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hpmf τ₀ l]
      simp only [AdaptiveProtocol.repairedSample, AdaptiveProtocol.trajL1Norm,
        AdaptiveProtocol.trajPhase, AdaptiveProtocol.trajUnitState, smul_smul, Complex.ofReal_mul]
      congr 1
      have hpos : (st.l1Norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr st.l1Pos.ne'
      have hst : ((st.pmf l).toReal : ℂ) * (st.l1Norm : ℂ) * unitPhase (st.coeff l) =
          st.coeff l := by
        rw [st.pmf_toReal l]; push_cast
        rw [div_mul_cancel₀ _ hpos, mul_unitPhase_eq]
      calc
        ((prev.trajPMF τ₀).toReal : ℂ) * ((st.pmf l).toReal : ℂ) *
            ((prev.trajL1Norm τ₀ : ℂ) * (st.l1Norm : ℂ) *
              (prev.trajPhase τ₀ * unitPhase (st.coeff l)))
            = ((prev.trajPMF τ₀).toReal : ℂ) *
                ((prev.trajL1Norm τ₀ : ℂ) * prev.trajPhase τ₀ *
                  (((st.pmf l).toReal : ℂ) * (st.l1Norm : ℂ) * unitPhase (st.coeff l))) := by ring
        _ = ((prev.trajPMF τ₀).toReal : ℂ) *
              ((prev.trajL1Norm τ₀ : ℂ) * prev.trajPhase τ₀ * st.coeff l) := by rw [hst]
    simp_rw [hinner]
    rw [← applyMatrix_vec_sum]
    change applyMatrix U (stateExpect prev.trajPMF prev.repairedSample) =
      applyMatrix U prev.targetState
    rw [alg2_repaired_expectation_eq_target prev]

/-- **Repaired Algorithm 2 Markov Concentration** (`main.tex:410-413`):
$\Pr[\|\ket{\tilde{\psi}} - \ket{\psi}\| \ge \epsilon] \le \frac{\Delta^2 / k}{\epsilon^2}
\le \frac{\|a\|_1^2 / k}{\epsilon^2}$. -/
theorem alg2_repaired_markov_bound {n m k : ℕ} (ap : AdaptiveProtocol n m) (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) :
    ((iidPMF ap.trajPMF k).toOuterMeasure
        {xs | ε ≤ ‖sampleAvg ap.repairedSample xs - ap.targetState‖}).toReal ≤
      (ap.delta ^ 2 / (k : ℝ)) / ε ^ 2 ∧
      (ap.delta ^ 2 / (k : ℝ)) / ε ^ 2 ≤ (ap.nominalL1Norm ^ 2 / (k : ℝ)) / ε ^ 2 := by
  have ⟨hδ0, hleδ, hδnom⟩ := alg2_repaired_delta_le ap
  constructor
  · rw [← alg2_repaired_expectation_eq_target ap]
    exact iid_sampleAvg_markov ap.trajPMF ap.repairedSample
      (fun τ _ ↦ (ap.norm_repairedSample τ).le.trans (hleδ τ)) hk hε
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg k)
    exact pow_le_pow_left₀ hδ0 hδnom 2

/-! ### 4. Section 4: Amplitude & Probability Estimation (`main.tex:553-574`) -/

/-- Amplitude unbiasedness (`main.tex:558`):
$\mathbb{E}[\langle x \mid z \rangle] = \langle x \mid \psi \rangle$. -/
theorem alg1_amplitude_expectation_eq {n m : ℕ} (dc : DecomposedCircuit n m)
    (x : Fin n → ZMod 2) :
    ∑ τ : dc.Traj, ((dc.trajPMF τ).toReal : ℂ) *
        @inner ℂ _ _ (compBasis x) (dc.alg1Sample τ) =
      @inner ℂ _ _ (compBasis x) dc.targetState := by
  rw [← alg1_expectation_eq_target dc, stateExpect, inner_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [inner_smul_right]

private lemma hoeffding_bernoulli_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u) ≤ Real.exp (u ^ 2 / 8) := by
  by_cases h0 : p = 0
  · subst h0; simp only [sub_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  by_cases h1 : p = 1
  · subst h1; simp only [sub_self, zero_mul, Real.exp_zero, one_mul, zero_add]
    exact Real.one_le_exp (by positivity)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hdenom_pos : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := fun t ↦ by positivity
  let h : ℝ → ℝ := fun t ↦ Real.log (1 - p + p * Real.exp t) - p * t - t ^ 2 / 8
  let h' : ℝ → ℝ := fun t ↦ p * Real.exp t / (1 - p + p * Real.exp t) - p - t / 4
  have hderiv1 : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have hd1 : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have hd2 : HasDerivAt (fun x ↦ Real.log (1 - p + p * Real.exp x))
        (p * Real.exp t / (1 - p + p * Real.exp t)) t :=
      hd1.log (hdenom_pos t).ne'
    have hd3 : HasDerivAt (fun x ↦ p * x) p t := by simpa using (hasDerivAt_id t).const_mul p
    have hd4 : HasDerivAt (fun x ↦ x ^ 2 / 8) (t / 4) t := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa [show (2 * t) / 8 = t / 4 by ring] using hsq.div_const 8
    exact (hd2.sub hd3).sub hd4
  have hderiv2 : ∀ t : ℝ, HasDerivAt h'
      (p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2 - 1 / 4) t := by
    intro t
    have hnum : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (hdenom_pos t).ne'
    have hq' : HasDerivAt (fun x ↦ p * Real.exp x / (1 - p + p * Real.exp x))
        (p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2) t := by
      convert hq using 1; ring
    have hlin : HasDerivAt (fun x ↦ x / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    convert (hq'.sub_const p).sub hlin using 1
  have hderiv2_nonpos : ∀ t : ℝ, deriv h' t ≤ 0 := by
    intro t
    rw [(hderiv2 t).deriv]
    have hden2 : 0 < (1 - p + p * Real.exp t) ^ 2 := sq_pos_of_pos (hdenom_pos t)
    have hnum_le : p * (1 - p) * Real.exp t ≤ (1 - p + p * Real.exp t) ^ 2 / 4 := by
      have hsq : 0 ≤ (1 - p - p * Real.exp t) ^ 2 := sq_nonneg _
      nlinarith
    rw [sub_nonpos, div_le_iff₀ hden2]
    linarith
  have h'_anti : Antitone h' :=
    antitone_of_deriv_nonpos (fun t ↦ (hderiv2 t).differentiableAt) hderiv2_nonpos
  have h'0 : h' 0 = 0 := by simp [h']
  have h0_eq : h 0 = 0 := by simp [h]
  have h_le : h u ≤ 0 := by
    rcases le_total 0 u with hu | hu
    · have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun t _ ↦ (hderiv1 t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv1 t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hderiv1 t).deriv]
            have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
            simpa [h'0] using h'_anti ht0)
      simpa [h0_eq] using hanti (Set.mem_Ici.mpr le_rfl) hu hu
    · have hmono : MonotoneOn h (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun t _ ↦ (hderiv1 t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hderiv1 t).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ by
            rw [(hderiv1 t).deriv]
            have ht0 : t ≤ 0 := le_of_lt (by simpa using ht)
            simpa [h'0] using h'_anti ht0)
      simpa [h0_eq] using hmono hu (Set.mem_Iic.mpr le_rfl) hu
  have hlog_le : Real.log (1 - p + p * Real.exp u) ≤ p * u + u ^ 2 / 8 := by
    dsimp only [h] at h_le; linarith
  have hexp_le : 1 - p + p * Real.exp u ≤ Real.exp (p * u + u ^ 2 / 8) := by
    rw [← Real.exp_log (hdenom_pos u)]
    exact Real.exp_le_exp.mpr hlog_le
  calc
    (1 - p) * Real.exp (-p * u) + p * Real.exp ((1 - p) * u)
        = (1 - p + p * Real.exp u) * Real.exp (-p * u) := by
            rw [add_mul, mul_assoc, ← Real.exp_add]
            congr 2; congr 1; ring
    _ ≤ Real.exp (p * u + u ^ 2 / 8) * Real.exp (-p * u) :=
          mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
    _ = Real.exp (u ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

private lemma hoeffding_bounded_mgf {α : Type*} [Fintype α] (p : PMF α) (X : α → ℝ) {B : ℝ}
    (hB : 0 < B) (hX : ∀ a, |X a| ≤ B) (t : ℝ) :
    let μ := ∑ a : α, (p a).toReal * X a
    ∑ a : α, (p a).toReal * Real.exp (t * (X a - μ)) ≤ Real.exp (t ^ 2 * B ^ 2 / 2) := by
  intro μ
  have hpt : ∀ a : α, Real.exp (t * X a) ≤
      ((B - X a) / (2 * B)) * Real.exp (t * (-B)) +
      ((B + X a) / (2 * B)) * Real.exp (t * B) := by
    intro a
    have hab := abs_le.mp (hX a)
    have hw1 : 0 ≤ (B - X a) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hw2 : 0 ≤ (B + X a) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hwsum : (B - X a) / (2 * B) + (B + X a) / (2 * B) = 1 := by field_simp [hB.ne']; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (t * (-B))) (Set.mem_univ (t * B)) hw1 hw2 hwsum
    have harg : (B - X a) / (2 * B) * (t * (-B)) + (B + X a) / (2 * B) * (t * B) = t * X a := by
      field_simp [hB.ne']; ring
    simpa only [smul_eq_mul, harg] using hconv
  have hsum_le : ∑ a : α, (p a).toReal * Real.exp (t * X a) ≤
      ((B - μ) / (2 * B)) * Real.exp (t * (-B)) +
      ((B + μ) / (2 * B)) * Real.exp (t * B) := by
    calc
      ∑ a : α, (p a).toReal * Real.exp (t * X a)
          ≤ ∑ a : α, (p a).toReal *
              (((B - X a) / (2 * B)) * Real.exp (t * (-B)) +
                ((B + X a) / (2 * B)) * Real.exp (t * B)) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg
      _ = ((B - μ) / (2 * B)) * Real.exp (t * (-B)) +
            ((B + μ) / (2 * B)) * Real.exp (t * B) := by
            have h1 : ∑ a : α, (p a).toReal = 1 := sum_pmf_toReal_eq_one p
            have hsub : ∑ a : α, (p a).toReal * ((B - X a) / (2 * B)) = (B - μ) / (2 * B) := by
              have : ∀ a : α, (p a).toReal * ((B - X a) / (2 * B)) =
                  ((p a).toReal * B - (p a).toReal * X a) / (2 * B) := fun a ↦ by ring
              simp_rw [this, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
                one_mul]
              rfl
            have hadd : ∑ a : α, (p a).toReal * ((B + X a) / (2 * B)) = (B + μ) / (2 * B) := by
              have : ∀ a : α, (p a).toReal * ((B + X a) / (2 * B)) =
                  ((p a).toReal * B + (p a).toReal * X a) / (2 * B) := fun a ↦ by ring
              simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, h1,
                one_mul]
              rfl
            simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsub, hadd]
  have hμ_le : |μ| ≤ B := by
    calc |μ| = |∑ a : α, (p a).toReal * X a| := rfl
      _ ≤ ∑ a : α, |(p a).toReal * X a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, (p a).toReal * B := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hX a) ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
  let q : ℝ := (B + μ) / (2 * B)
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hμ_le).1]) (by positivity)
  have hq1 : q ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(abs_le.mp hμ_le).2]
  have h1mq : 1 - q = (B - μ) / (2 * B) := by simp only [q]; field_simp [hB.ne']; ring
  have hmul := mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg (-t * μ))
  have hlhs : (∑ a : α, (p a).toReal * Real.exp (t * X a)) * Real.exp (-t * μ) =
      ∑ a : α, (p a).toReal * Real.exp (t * (X a - μ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hrhs : (((B - μ) / (2 * B)) * Real.exp (t * (-B)) +
      ((B + μ) / (2 * B)) * Real.exp (t * B)) * Real.exp (-t * μ) =
      (1 - q) * Real.exp (-q * (2 * t * B)) + q * Real.exp ((1 - q) * (2 * t * B)) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← h1mq]
    have hq_def : (B + μ) / (2 * B) = q := rfl
    rw [hq_def]
    congr 2
    · congr 1; simp only [q]; field_simp [hB.ne']; ring
    · congr 1; simp only [q]; field_simp [hB.ne']; ring
  rw [hlhs, hrhs] at hmul
  refine hmul.trans ?_
  have hbern := hoeffding_bernoulli_mgf hq0 hq1 (2 * t * B)
  have hsq : (2 * t * B) ^ 2 / 8 = t ^ 2 * B ^ 2 / 2 := by ring
  rwa [hsq] at hbern

private lemma iid_hoeffding_real {α : Type*} [Fintype α] (p : PMF α) (X : α → ℝ) {B ε : ℝ}
    (hB : 0 < B) (hX : ∀ a, |X a| ≤ B) {k : ℕ} (hk : 0 < k) (hε : 0 ≤ ε) :
    let μ := ∑ a : α, (p a).toReal * X a
    ((iidPMF p k).toOuterMeasure
        {xs | ε ≤ |(∑ r : Fin k, X (xs r)) / (k : ℝ) - μ|}).toReal ≤
      2 * Real.exp (-(k : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
  classical
  intro μ
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hupper : ∀ (Y : α → ℝ), (∀ a, |Y a| ≤ B) →
      let μY := ∑ a : α, (p a).toReal * Y a
      ((iidPMF p k).toOuterMeasure
          {xs | μY + ε ≤ (∑ r : Fin k, Y (xs r)) / (k : ℝ)}).toReal ≤
        Real.exp (-(k : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
    intro Y hY μY
    let t : ℝ := ε / B ^ 2
    have ht0 : 0 ≤ t := div_nonneg hε (sq_nonneg B)
    have hmgf_prod : ∑ xs : Fin k → α, (iidPMF p k xs).toReal *
        Real.exp (t * ∑ r : Fin k, (Y (xs r) - μY)) ≤
        Real.exp ((k : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
      have hfactor : ∀ xs : Fin k → α,
          (iidPMF p k xs).toReal * Real.exp (t * ∑ r : Fin k, (Y (xs r) - μY)) =
            ∏ r : Fin k, ((p (xs r)).toReal * Real.exp (t * (Y (xs r) - μY))) := by
        intro xs
        rw [iidPMF, pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum,
          Finset.prod_mul_distrib]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (a : α) ↦ (p a).toReal * Real.exp (t * (Y a - μY)))]
      calc
        ∏ _r : Fin k, ∑ a : α, (p a).toReal * Real.exp (t * (Y a - μY))
            = (∑ a : α, (p a).toReal * Real.exp (t * (Y a - μY))) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Real.exp (t ^ 2 * B ^ 2 / 2)) ^ k :=
              pow_le_pow_left₀
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
                (hoeffding_bounded_mgf p Y hB hY t) k
        _ = Real.exp ((k : ℝ) * (t ^ 2 * B ^ 2 / 2)) := by
              rw [← Real.exp_nat_mul]
    have hmarkov : Real.exp (t * ((k : ℝ) * ε)) *
        ((iidPMF p k).toOuterMeasure
          {xs | μY + ε ≤ (∑ r : Fin k, Y (xs r)) / (k : ℝ)}).toReal ≤
        ∑ xs : Fin k → α, (iidPMF p k xs).toReal *
          Real.exp (t * ∑ r : Fin k, (Y (xs r) - μY)) := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun xs _ ↦ ?_
      split_ifs with h
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
        have hsum_ge : (k : ℝ) * ε ≤ ∑ r : Fin k, (Y (xs r) - μY) := by
          have h1 := (le_div_iff₀ hkpos).mp h
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          linarith
        exact mul_le_mul_of_nonneg_left hsum_ge ht0
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
    have hbound := hmarkov.trans hmgf_prod
    have hpos_exp : 0 < Real.exp (t * ((k : ℝ) * ε)) := Real.exp_pos _
    rw [← le_div_iff₀' hpos_exp, ← Real.exp_sub] at hbound
    refine hbound.trans_eq ?_
    congr 1; simp only [t]; field_simp [hB.ne']; ring
  have h1 := hupper X hX
  have h2 := hupper (fun a ↦ -X a) (fun a ↦ by simpa using hX a)
  have hneg_mean : (∑ a : α, (p a).toReal * (-X a)) = -μ := by
    simp only [mul_neg, Finset.sum_neg_distrib]; rfl
  have hlow_set : {xs : Fin k → α | (∑ r : Fin k, X (xs r)) / (k : ℝ) ≤ μ - ε} =
      {xs : Fin k → α | (∑ a : α, (p a).toReal * (-X a)) + ε ≤
        (∑ r : Fin k, -X (xs r)) / (k : ℝ)} := by
    ext xs
    simp only [Set.mem_ofPred_eq, hneg_mean, Finset.sum_neg_distrib, neg_div]
    constructor <;> intro h <;> linarith
  have hsplit := toOuterMeasure_abs_sub_ge_toReal_le (iidPMF p k)
    (fun xs ↦ (∑ r : Fin k, X (xs r)) / (k : ℝ)) μ ε
  rw [hlow_set] at hsplit
  linarith

/-- Complex Hoeffding inequality for $k$-sample amplitude estimation (`main.tex:561-565`):
$\Pr[|\langle x \mid \psi \rangle - \langle x \mid \tilde{\psi} \rangle| \ge \epsilon] \le
4 \exp(-k \epsilon^2 / (4 \|a\|_1^2))$. -/
theorem alg1_amplitude_hoeffding {n m k : ℕ} (dc : DecomposedCircuit n m)
    (x : Fin n → ZMod 2) (hk : 0 < k) {ε : ℝ} (hε : 0 ≤ ε) :
    ((iidPMF dc.trajPMF k).toOuterMeasure
        {xs | ε ≤ ‖@inner ℂ _ _ (compBasis x) dc.targetState -
          @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖}).toReal ≤
      4 * Real.exp (-(k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2)) := by
  classical
  set B := dc.totalL1Norm
  have hBpos : 0 < B := dc.totalL1Norm_pos
  let amp : dc.Traj → ℂ := fun τ ↦ @inner ℂ _ _ (compBasis x) (dc.alg1Sample τ)
  have hamp_le : ∀ τ, ‖amp τ‖ ≤ B := fun τ ↦ by
    calc ‖@inner ℂ _ _ (compBasis x) (dc.alg1Sample τ)‖
        ≤ ‖compBasis x‖ * ‖dc.alg1Sample τ‖ := norm_inner_le_norm _ _
      _ = B := by rw [norm_compBasis, one_mul, dc.norm_alg1Sample τ]
  set μ := @inner ℂ _ _ (compBasis x) dc.targetState
  have hmeanRe : (∑ τ : dc.Traj, (dc.trajPMF τ).toReal * (amp τ).re) = μ.re := by
    have h1 := congrArg Complex.re (alg1_amplitude_expectation_eq dc x)
    rw [Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun τ _ ↦ by simp [amp, Complex.mul_re]
  have hmeanIm : (∑ τ : dc.Traj, (dc.trajPMF τ).toReal * (amp τ).im) = μ.im := by
    have h1 := congrArg Complex.im (alg1_amplitude_expectation_eq dc x)
    rw [Complex.im_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun τ _ ↦ by simp [amp, Complex.mul_im]
  let fRe : (Fin k → dc.Traj) → ℝ := fun xs ↦ (∑ r : Fin k, (amp (xs r)).re) / (k : ℝ)
  let fIm : (Fin k → dc.Traj) → ℝ := fun xs ↦ (∑ r : Fin k, (amp (xs r)).im) / (k : ℝ)
  have havg_re : ∀ xs, (@inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)).re = fRe xs := by
    intro xs
    simp only [sampleAvg, inner_smul_right, inner_sum, fRe, amp]
    have hcast : ((k : ℂ)⁻¹) = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum, inv_mul_eq_div]
  have havg_im : ∀ xs, (@inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)).im = fIm xs := by
    intro xs
    simp only [sampleAvg, inner_smul_right, inner_sum, fIm, amp]
    have hcast : ((k : ℂ)⁻¹) = (((k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.im_ofReal_mul, Complex.im_sum, inv_mul_eq_div]
  have hsub : {xs : Fin k → dc.Traj |
      ε ≤ ‖μ - @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖} ⊆
      {xs | ε / Real.sqrt 2 ≤ |fRe xs - μ.re|} ∪ {xs | ε / Real.sqrt 2 ≤ |fIm xs - μ.im|} := by
    intro xs hxs
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hxs ⊢
    by_contra hboth
    push Not at hboth
    have hnorm2 : ‖μ - @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖ ^ 2 =
        (fRe xs - μ.re) ^ 2 + (fIm xs - μ.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        havg_re xs, havg_im xs]
      ring
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr2 : (fRe xs - μ.re) ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs (fRe xs - μ.re)]
      exact pow_lt_pow_left₀ hboth.1 (abs_nonneg _) (by norm_num)
    have hi2 : (fIm xs - μ.im) ^ 2 < (ε / Real.sqrt 2) ^ 2 := by
      rw [← sq_abs (fIm xs - μ.im)]
      exact pow_lt_pow_left₀ hboth.2 (abs_nonneg _) (by norm_num)
    have hsum_lt : (fRe xs - μ.re) ^ 2 + (fIm xs - μ.im) ^ 2 < ε ^ 2 := by
      have hhalf : (ε / Real.sqrt 2) ^ 2 = ε ^ 2 / 2 := by rw [div_pow, hsq2]
      linarith
    have hge : ε ^ 2 ≤ ‖μ - @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖ ^ 2 :=
      pow_le_pow_left₀ hε hxs 2
    linarith
  have hunion : ((iidPMF dc.trajPMF k).toOuterMeasure
      {xs | ε ≤ ‖μ - @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖}).toReal ≤
      ((iidPMF dc.trajPMF k).toOuterMeasure {xs | ε / Real.sqrt 2 ≤ |fRe xs - μ.re|}).toReal +
      ((iidPMF dc.trajPMF k).toOuterMeasure {xs | ε / Real.sqrt 2 ≤ |fIm xs - μ.im|}).toReal := by
    have h1 := MeasureTheory.OuterMeasure.mono (iidPMF dc.trajPMF k).toOuterMeasure hsub
    have h2 := MeasureTheory.measure_union_le (μ := (iidPMF dc.trajPMF k).toOuterMeasure)
      {xs | ε / Real.sqrt 2 ≤ |fRe xs - μ.re|} {xs | ε / Real.sqrt 2 ≤ |fIm xs - μ.im|}
    have h3 := h1.trans h2
    have hne1 := toOuterMeasure_ne_top (iidPMF dc.trajPMF k)
      {xs | ε / Real.sqrt 2 ≤ |fRe xs - μ.re|}
    have hne2 := toOuterMeasure_ne_top (iidPMF dc.trajPMF k)
      {xs | ε / Real.sqrt 2 ≤ |fIm xs - μ.im|}
    rw [← ENNReal.toReal_add hne1 hne2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h3
  have hεs : 0 ≤ ε / Real.sqrt 2 := div_nonneg hε (Real.sqrt_nonneg 2)
  have hbRe := iid_hoeffding_real dc.trajPMF (fun τ ↦ (amp τ).re) hBpos
    (fun τ ↦ (Complex.abs_re_le_norm _).trans (hamp_le τ)) hk hεs
  have hbIm := iid_hoeffding_real dc.trajPMF (fun τ ↦ (amp τ).im) hBpos
    (fun τ ↦ (Complex.abs_im_le_norm _).trans (hamp_le τ)) hk hεs
  dsimp only at hbRe hbIm
  rw [hmeanRe] at hbRe
  rw [hmeanIm] at hbIm
  have hexp_eq : -(k : ℝ) * (ε / Real.sqrt 2) ^ 2 / (2 * B ^ 2) =
      -(k : ℝ) * ε ^ 2 / (4 * B ^ 2) := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hsq2]; ring
  rw [hexp_eq] at hbRe hbIm
  linarith

/-- Sample-complexity guarantee for amplitude estimation (`main.tex:563-565`):
taking $k \ge \frac{4 \|a\|_1^2}{\epsilon^2} \log(4/\delta)$ ensures
$\Pr[|\langle x \mid \psi \rangle -
  \langle x \mid \tilde{\psi} \rangle| \ge \epsilon] \le \delta$. -/
theorem alg1_amplitude_sample_complexity {n m k : ℕ} (dc : DecomposedCircuit n m)
    (x : Fin n → ZMod 2) (hk : 0 < k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hsize : (4 * dc.totalL1Norm ^ 2 / ε ^ 2) * Real.log (4 / δ) ≤ (k : ℝ)) :
    ((iidPMF dc.trajPMF k).toOuterMeasure
        {xs | ε ≤ ‖@inner ℂ _ _ (compBasis x) dc.targetState -
          @inner ℂ _ _ (compBasis x) (sampleAvg dc.alg1Sample xs)‖}).toReal ≤ δ := by
  refine (alg1_amplitude_hoeffding dc x hk hε.le).trans ?_
  have hB2 : 0 < 4 * dc.totalL1Norm ^ 2 := by positivity [dc.totalL1Norm_pos]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hlog : Real.log (4 / δ) ≤ (k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2) := by
    rw [le_div_iff₀ hB2]
    have h1 := mul_le_mul_of_nonneg_right hsize hε2.le
    have h2 : (4 * dc.totalL1Norm ^ 2 / ε ^ 2) * Real.log (4 / δ) * ε ^ 2 =
        Real.log (4 / δ) * (4 * dc.totalL1Norm ^ 2) := by
      field_simp [hε2.ne']
    linarith
  have hexp : Real.exp (-(k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2)) ≤ δ / 4 := by
    have hneg : -(k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2) ≤ Real.log (δ / 4) := by
      have hlog_inv : Real.log (δ / 4) = -Real.log (4 / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      have : -(k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2) =
          -((k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2)) := by ring
      linarith
    calc
      Real.exp (-(k : ℝ) * ε ^ 2 / (4 * dc.totalL1Norm ^ 2))
          ≤ Real.exp (Real.log (δ / 4)) := Real.exp_le_exp.mpr hneg
      _ = δ / 4 := Real.exp_log (by positivity)
  linarith

/-- Probability estimation error reduction (`main.tex:569-571`), connected directly to
`Cslib.Quantum.measureProb`: if $\|\ket{\psi}\| = 1$, $0 \le \epsilon \le 1$, and
$|\langle x \mid \tilde{\psi} \rangle - \langle x \mid \psi \rangle| \le (\sqrt{2} - 1)\epsilon$,
then $\bigl| |\langle x \mid \tilde{\psi} \rangle|^2 - |\langle x \mid \psi \rangle|^2 \bigr|
\le \epsilon$. -/
theorem amplitude_to_prob_error {n : ℕ} (ψ ψTilde : QubitState n) (hψ : ‖ψ‖ = 1)
    (x : Fin n → ZMod 2) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hamp : ‖@inner ℂ _ _ (compBasis x) ψTilde - @inner ℂ _ _ (compBasis x) ψ‖ ≤
      (Real.sqrt 2 - 1) * ε) :
    |Cslib.Quantum.measureProb ψTilde {x} - Cslib.Quantum.measureProb ψ {x}| ≤ ε ∧
      |‖@inner ℂ _ _ (compBasis x) ψTilde‖ ^ 2 - ‖@inner ℂ _ _ (compBasis x) ψ‖ ^ 2| ≤ ε := by
  have hmeas : ∀ φ : QubitState n,
      Cslib.Quantum.measureProb φ {x} = ‖@inner ℂ _ _ (compBasis x) φ‖ ^ 2 := by
    intro φ
    simp only [Cslib.Quantum.measureProb, Finset.sum_singleton, inner_compBasis]
  set a := ‖@inner ℂ _ _ (compBasis x) ψ‖
  set b := ‖@inner ℂ _ _ (compBasis x) ψTilde‖
  set d := ‖@inner ℂ _ _ (compBasis x) ψTilde - @inner ℂ _ _ (compBasis x) ψ‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha1 : a ≤ 1 := by
    calc a ≤ ‖compBasis x‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [norm_compBasis, hψ, mul_one]
  have hba : |b - a| ≤ d := abs_norm_sub_norm_le _ _
  have hb_le : b ≤ a + d := by linarith [(abs_le.mp hba).2]
  have hsqrt2_gt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hd_le : d ≤ (Real.sqrt 2 - 1) * ε := hamp
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound : |b ^ 2 - a ^ 2| ≤ ε := by
    have hfac : |b ^ 2 - a ^ 2| = |b - a| * (b + a) := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul,
        abs_of_nonneg (add_nonneg hb0 ha0)]
    rw [hfac]
    have h1 : |b - a| * (b + a) ≤ d * (2 + d) := by
      refine mul_le_mul hba (by linarith) (add_nonneg hb0 ha0) hd_nonneg
    have h2 : d * (2 + d) ≤ ((Real.sqrt 2 - 1) * ε) * (2 + (Real.sqrt 2 - 1) * ε) := by
      have h0 : 0 ≤ (Real.sqrt 2 - 1) * ε := mul_nonneg (by linarith) hε0
      exact mul_le_mul hd_le (by linarith) (by linarith) h0
    have h3 : ((Real.sqrt 2 - 1) * ε) * (2 + (Real.sqrt 2 - 1) * ε) ≤
        ((Real.sqrt 2 - 1) * ε) * (Real.sqrt 2 + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hε0)
      nlinarith
    have h4 : ((Real.sqrt 2 - 1) * ε) * (Real.sqrt 2 + 1) = ε := by
      nlinarith [hsq2]
    linarith
  rw [hmeas ψTilde, hmeas ψ]
  exact ⟨hbound, hbound⟩

end Papers.arxiv_1902_02359
