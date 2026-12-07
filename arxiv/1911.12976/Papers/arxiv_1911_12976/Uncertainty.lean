module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melkior Ornik, Ufuk Topcu, "Learning and
   Planning for Time-Varying MDPs Using Maximum Likelihood Estimation", JMLR 22 (2021), Paper
   20-006 (arXiv:1911.12976v1, revised 2021-02-08, https://arxiv.org/abs/1911.12976). Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_1911_12976.UncertaintyDefs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.KreinMilman
import Papers.arxiv_1911_12976.CCMLE

/-!
# Estimate Uncertainty, Solution Polytopes, Vertex Attainment, and Time-Invariant Bounds

Formalization of Section 4 of *Learning and Planning for Time-Varying MDPs Using
Maximum Likelihood Estimation* (`arXiv:1911.12976v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.convex_isCCMLEFeasible`,
  `Papers.arxiv_1911_12976.isCCMLE_eq_on_observed`,
  `Papers.arxiv_1911_12976.ccmle_unique_on_visits`,
  `Papers.arxiv_1911_12976.isExtendedCCMLE_eq_on_observed`,
  `Papers.arxiv_1911_12976.isAugmentedCCMLE_eq_on_observed`: convexity of the CCMLE feasible set
  and uniqueness of observed transition probabilities across all CCMLE, extended CCMLE, and
  augmented CCMLE solutions (Lemma 6).
- `Papers.arxiv_1911_12976.isCCMLE_iff_eq_observed`,
  `Papers.arxiv_1911_12976.isExtendedCCMLE_iff_eq_observed`,
  `Papers.arxiv_1911_12976.isAugmentedCCMLE_iff_eq_observed`,
  `Papers.arxiv_1911_12976.isCompactPolyhedron_ccmleSet`,
  `Papers.arxiv_1911_12976.isPolytope_ccmleSet`,
  `Papers.arxiv_1911_12976.isCompactPolyhedron_ccmleSlicePolytope`,
  `Papers.arxiv_1911_12976.isPolytope_ccmleSlicePolytope`,
  `Papers.arxiv_1911_12976.isCompactPolyhedron_augmentedSlicePolytope`,
  `Papers.arxiv_1911_12976.isPolytope_augmentedSlicePolytope`: affine characterizations and
  compact convex polyhedron / polytope structure of CCMLE solution sets and slices (Eq. (5) and
  Theorem 7).
- `Papers.arxiv_1911_12976.ccmleUncertainty_nonneg`,
  `Papers.arxiv_1911_12976.ccmleUncertainty_le_sqrt_two`,
  `Papers.arxiv_1911_12976.diam_polytope_eq_extremePoints`,
  `Papers.arxiv_1911_12976.sSup_dist_polytope_eq_extremePoints`,
  `Papers.arxiv_1911_12976.ccmleSensitivity_eq_extremePoints`,
  `Papers.arxiv_1911_12976.ccmleUncertainty_eq_extremePoints`: simplex diameter upper bound
  `U^t ≤ √2` and extreme-point (vertex) reduction of `ccmleSensitivity` and `ccmleUncertainty`
  (Remark 9).
- `Papers.arxiv_1911_12976.ccmleUncertainty_zero_drift_bounds`: two-sided uncertainty bounds
  `√(1 - 1 / |S|) / (1 + #(s,a)) ≤ U^t_{σ,α}(s,a) ≤ √2 / (1 + #(s,a))` under zero drift
  (Theorem 10).
- `Papers.arxiv_1911_12976.exists_nonvacuous_uncertainty_drift_fin_two`: intended-domain
  non-vacuity witness on `Fin 2` with `0 < visitCount` and `0 < ε₀`.

## Source correspondence

- Section 4 (`\label{unc}`, `main.tex:252-308`) and Appendix A (`main.tex:858-896`):
  Lemma 6, Theorem 7, Eq. (5),
  Definition 8, Remark 9, and Theorem 10.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

/-! ### Lemma 6: Convexity of Feasibility and Uniqueness on Observed Transitions -/

section ObservedUniqueness

variable {S A : Type*}

/-- The set of feasible CCMLE transition tables on `Fin T` is convex in `S → A → S → Fin T → ℝ`.
-/
theorem convex_isCCMLEFeasible [Fintype S] (ε : ℕ → ℝ) (T : ℕ) :
    Convex ℝ {Ptilde : S → A → S → Fin T → ℝ | IsCCMLEFeasible ε T Ptilde} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  refine isCCMLEFeasible_iff.mpr ⟨fun s a' s' t ↦ ?_, fun s a' t ↦ ?_, fun s a' s' t ht ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hP₁.nonneg s a' s' t)) (mul_nonneg hb (hP₂.nonneg s a' s' t))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hP₁.sum_eq_one, hP₂.sum_eq_one, mul_one, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show (a * P₁ s a' s' ⟨t + 1, ht⟩ + b * P₂ s a' s' ⟨t + 1, ht⟩) -
        (a * P₁ s a' s' ⟨t, Nat.lt_of_succ_lt ht⟩ + b * P₂ s a' s' ⟨t, Nat.lt_of_succ_lt ht⟩) =
      a * (P₁ s a' s' ⟨t + 1, ht⟩ - P₁ s a' s' ⟨t, Nat.lt_of_succ_lt ht⟩) +
        b * (P₂ s a' s' ⟨t + 1, ht⟩ - P₂ s a' s' ⟨t, Nat.lt_of_succ_lt ht⟩) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left (hP₁.drift s a' s' t ht) ha,
      mul_le_mul_of_nonneg_left (hP₂.drift s a' s' t ht) hb,
      show a * ε t + b * ε t = ε t by rw [← add_mul, hab, one_mul]]

private lemma neg_log_midpoint_le_and_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log ((a + b) / 2) ≤ (-Real.log a + -Real.log b) / 2 ∧
      (-Real.log ((a + b) / 2) = (-Real.log a + -Real.log b) / 2 → a = b) := by
  have hsq : a * b ≤ ((a + b) / 2) ^ (2 : ℕ) := by nlinarith [sq_nonneg (a - b)]
  have h2 : (2 : ℝ) * Real.log ((a + b) / 2) = Real.log (((a + b) / 2) ^ (2 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hle : Real.log a + Real.log b ≤ 2 * Real.log ((a + b) / 2) := by
    rw [← Real.log_mul ha.ne' hb.ne', h2]; exact Real.log_le_log (mul_pos ha hb) hsq
  refine ⟨by linarith, fun heq ↦ ?_⟩
  by_contra hne
  have hlt : Real.log a + Real.log b < 2 * Real.log ((a + b) / 2) := by
    rw [← Real.log_mul ha.ne' hb.ne', h2]
    exact Real.log_lt_log (mul_pos ha hb) (by nlinarith [sq_pos_iff.mpr (sub_ne_zero.mpr hne)])
  linarith

private lemma sum_ennreal_neg_log_of_pos_unc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∑ i ∈ s, -ENNReal.log (ENNReal.ofReal (f i))) =
      ((∑ i ∈ s, -Real.log (f i) : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.log_ofReal_of_pos (hf a (by simp)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), EReal.coe_add, EReal.coe_neg]

private lemma eq_of_sum_neg_log_midpoint_opt {ι : Type*} [Fintype ι] (f₁ f₂ : ι → ℝ)
    (hf₁ : ∀ i, 0 < f₁ i) (hf₂ : ∀ i, 0 < f₂ i)
    (h₁₂ : ∑ i : ι, -Real.log (f₁ i) = ∑ i : ι, -Real.log (f₂ i))
    (hopt : ∑ i : ι, -Real.log (f₁ i) ≤ ∑ i : ι, -Real.log ((f₁ i + f₂ i) / 2)) :
    ∀ i : ι, f₁ i = f₂ i := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      -Real.log ((f₁ i + f₂ i) / 2) ≤ (-Real.log (f₁ i) + -Real.log (f₂ i)) / 2 :=
    fun i _ ↦ (neg_log_midpoint_le_and_eq (hf₁ i) (hf₂ i)).1
  have hsum_rhs : ∑ i : ι, (-Real.log (f₁ i) + -Real.log (f₂ i)) / 2 =
      ∑ i : ι, -Real.log (f₁ i) := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, ← h₁₂]; ring
  have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp
    (le_antisymm (Finset.sum_le_sum hterm) (hsum_rhs ▸ hopt))
  exact fun i ↦ (neg_log_midpoint_le_and_eq (hf₁ i) (hf₂ i)).2 (hall i (Finset.mem_univ i))

/-- **Lemma 6**: Any two CCMLEs at horizon `T` assign the exact same transition
probabilities to every observed step `(σ t, α t, σ (t + 1), t)`. -/
theorem isCCMLE_eq_on_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₁ P₂ : S → A → S → Fin T → ℝ}
    (hP₁ : IsCCMLE σ α ε T P₁) (hP₂ : IsCCMLE σ α ε T P₂) :
    ∀ t : Fin T, P₁ (σ t.1) (α t.1) (σ (t.1 + 1)) t = P₂ (σ t.1) (α t.1) (σ (t.1 + 1)) t := by
  intro t₀
  have _ : Nonempty S := ⟨σ t₀.1⟩
  have hpos₁ := (hP₁.pos_observed hε).2; have hpos₂ := (hP₂.pos_observed hε).2
  let M : S → A → S → Fin T → ℝ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂
  have hMfeas : IsCCMLEFeasible ε T M :=
    convex_isCCMLEFeasible ε T (isCCMLE_iff.mp hP₁).1 (isCCMLE_iff.mp hP₂).1
      (by norm_num) (by norm_num) (by norm_num)
  have hMval : ∀ t : Fin T, M (σ t.1) (α t.1) (σ (t.1 + 1)) t =
      (P₁ (σ t.1) (α t.1) (σ (t.1 + 1)) t + P₂ (σ t.1) (α t.1) (σ (t.1 + 1)) t) / 2 := fun t ↦ by
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hposM : ∀ t : Fin T, 0 < M (σ t.1) (α t.1) (σ (t.1 + 1)) t := fun t ↦ by
    rw [hMval t]; linarith [hpos₁ t, hpos₂ t]
  have h12 : negLogLikelihood σ α T P₁ = negLogLikelihood σ α T P₂ :=
    le_antisymm ((isCCMLE_iff.mp hP₁).2 P₂ (isCCMLE_iff.mp hP₂).1)
      ((isCCMLE_iff.mp hP₂).2 P₁ (isCCMLE_iff.mp hP₁).1)
  have hopt : negLogLikelihood σ α T P₁ ≤ negLogLikelihood σ α T M :=
    (isCCMLE_iff.mp hP₁).2 M hMfeas
  rw [negLogLikelihood_def, negLogLikelihood_def,
    sum_ennreal_neg_log_of_pos_unc Finset.univ _ (fun t _ ↦ hpos₁ t),
    sum_ennreal_neg_log_of_pos_unc Finset.univ _ (fun t _ ↦ hpos₂ t), EReal.coe_eq_coe_iff] at h12
  rw [negLogLikelihood_def, negLogLikelihood_def,
    sum_ennreal_neg_log_of_pos_unc Finset.univ _ (fun t _ ↦ hpos₁ t),
    sum_ennreal_neg_log_of_pos_unc Finset.univ _ (fun t _ ↦ hposM t), EReal.coe_le_coe_iff] at hopt
  simp only [hMval] at hopt
  exact eq_of_sum_neg_log_midpoint_opt _ _ hpos₁ hpos₂ h12 hopt t₀

/-- Direct state-action visit wording of **Lemma 6**: at every time `t < T`
where `(s, a)` was visited (`σ t = s` and `α t = a`), all CCMLEs agree on
`P̃(s, a, σ (t + 1), t)`. -/
theorem ccmle_unique_on_visits [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₁ P₂ : S → A → S → Fin T → ℝ}
    (hP₁ : IsCCMLE σ α ε T P₁) (hP₂ : IsCCMLE σ α ε T P₂)
    {s : S} {a : A} {t : Fin T} (hs : σ t.1 = s) (ha : α t.1 = a) :
    P₁ s a (σ (t.1 + 1)) t = P₂ s a (σ (t.1 + 1)) t := by
  have h := isCCMLE_eq_on_observed hε hP₁ hP₂ t; rwa [hs, ha] at h

/-- Any two extended CCMLEs at horizon `T` agree on all observed transitions `t < T`. -/
theorem isExtendedCCMLE_eq_on_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₁ P₂ : S → A → S → Fin (T + 1) → ℝ}
    (hP₁ : IsExtendedCCMLE σ α ε T P₁) (hP₂ : IsExtendedCCMLE σ α ε T P₂) :
    ∀ t : Fin T,
      P₁ (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc =
        P₂ (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc := fun t ↦ by
  have _ : Nonempty S := ⟨σ t.1⟩
  simpa only [restrictFinSucc_apply] using
    isCCMLE_eq_on_observed hε (hP₁.restrict hε) (hP₂.restrict hε) t

/-- Any two augmented CCMLEs at `(s, a, s')` agree on both all observed transitions `τ < T` and
the hypothetical transition `(s, a, s')` at time `T`. -/
theorem isAugmentedCCMLE_eq_on_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {s : S} {a : A} {s' : S}
    {P₁ P₂ : S → A → S → Fin (T + 1) → ℝ}
    (hP₁ : IsAugmentedCCMLE σ α ε T s a s' P₁) (hP₂ : IsAugmentedCCMLE σ α ε T s a s' P₂) :
    (∀ τ : Fin T,
      P₁ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc =
        P₂ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) ∧
      P₁ s a s' (Fin.last T) = P₂ s a s' (Fin.last T) := by
  have _ : Nonempty S := ⟨s⟩
  obtain ⟨_, hpos₁, hlast₁⟩ := hP₁.pos_observed hε
  obtain ⟨_, hpos₂, hlast₂⟩ := hP₂.pos_observed hε
  let M : S → A → S → Fin (T + 1) → ℝ := (1 / 2 : ℝ) • P₁ + (1 / 2 : ℝ) • P₂
  have hMfeas : IsCCMLEFeasible ε (T + 1) M :=
    convex_isCCMLEFeasible ε (T + 1) (isAugmentedCCMLE_iff.mp hP₁).1
      (isAugmentedCCMLE_iff.mp hP₂).1 (by norm_num) (by norm_num) (by norm_num)
  let f₁ : Fin T ⊕ Unit → ℝ :=
    Sum.elim (fun τ ↦ P₁ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) (fun _ ↦ P₁ s a s' (Fin.last T))
  let f₂ : Fin T ⊕ Unit → ℝ :=
    Sum.elim (fun τ ↦ P₂ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) (fun _ ↦ P₂ s a s' (Fin.last T))
  have hf₁ : ∀ i, 0 < f₁ i := fun i ↦ by rcases i with τ | ⟨⟩ <;> [exact hpos₁ τ; exact hlast₁]
  have hf₂ : ∀ i, 0 < f₂ i := fun i ↦ by rcases i with τ | ⟨⟩ <;> [exact hpos₂ τ; exact hlast₂]
  have haug_coe : ∀ (P : S → A → S → Fin (T + 1) → ℝ)
      (hpre : ∀ τ : Fin T, 0 < P (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)
      (hl : 0 < P s a s' (Fin.last T)),
      augmentedNegLogLikelihood σ α T s a s' P =
        ((∑ i : Fin T ⊕ Unit, -Real.log (Sum.elim
          (fun τ ↦ P (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)
          (fun _ ↦ P s a s' (Fin.last T)) i) : ℝ) : EReal) := fun P hpre hl ↦ by
    rw [augmentedNegLogLikelihood_def,
      sum_ennreal_neg_log_of_pos_unc Finset.univ _ fun τ _ ↦ hpre τ,
      ENNReal.log_ofReal_of_pos hl, ← EReal.coe_neg, ← EReal.coe_add, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit)]; rfl
  have hMpre : ∀ τ : Fin T, 0 < M (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc := fun τ ↦ by
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hpos₁ τ, hpos₂ τ]
  have hMlast : 0 < M s a s' (Fin.last T) := by
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hlast₁, hlast₂]
  have h12 : augmentedNegLogLikelihood σ α T s a s' P₁ =
      augmentedNegLogLikelihood σ α T s a s' P₂ :=
    le_antisymm ((isAugmentedCCMLE_iff.mp hP₁).2 P₂ (isAugmentedCCMLE_iff.mp hP₂).1)
      ((isAugmentedCCMLE_iff.mp hP₂).2 P₁ (isAugmentedCCMLE_iff.mp hP₁).1)
  have hopt : augmentedNegLogLikelihood σ α T s a s' P₁ ≤
      augmentedNegLogLikelihood σ α T s a s' M := (isAugmentedCCMLE_iff.mp hP₁).2 M hMfeas
  rw [haug_coe P₁ hpos₁ hlast₁, haug_coe P₂ hpos₂ hlast₂, EReal.coe_eq_coe_iff] at h12
  rw [haug_coe P₁ hpos₁ hlast₁, haug_coe M hMpre hMlast, EReal.coe_le_coe_iff] at hopt
  have hM_elim : (∑ i : Fin T ⊕ Unit, -Real.log (Sum.elim
      (fun τ ↦ M (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)
      (fun _ ↦ M s a s' (Fin.last T)) i)) =
      ∑ i : Fin T ⊕ Unit, -Real.log ((f₁ i + f₂ i) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases i with τ | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, f₁, f₂, M, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;> ring_nf
  rw [hM_elim] at hopt
  have heq := eq_of_sum_neg_log_midpoint_opt f₁ f₂ hf₁ hf₂ h12 hopt
  exact ⟨fun τ ↦ heq (Sum.inl τ), heq (Sum.inr ())⟩

end ObservedUniqueness

/-! ### Eq. (5) & Theorem 7: Affine Characterization and Polytope Structure -/

section PolytopeTheorem

variable {S A : Type*}

/-- **Eq. (5)**: Fix any reference CCMLE `P₀`. Another table `P̃` is a CCMLE
iff it is feasible and agrees with `P₀` on every observed transition `(σ t, α t, σ (t + 1), t)`. -/
theorem isCCMLE_iff_eq_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₀ : S → A → S → Fin T → ℝ}
    (hP₀ : IsCCMLE σ α ε T P₀) (Ptilde : S → A → S → Fin T → ℝ) :
    IsCCMLE σ α ε T Ptilde ↔
      IsCCMLEFeasible ε T Ptilde ∧
        ∀ t : Fin T,
          Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t = P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t := by
  refine ⟨fun hP ↦ ⟨(isCCMLE_iff.mp hP).1, isCCMLE_eq_on_observed hε hP hP₀⟩,
    fun ⟨hfeas, heq⟩ ↦ isCCMLE_iff.mpr ⟨hfeas, fun Q hQ ↦ ?_⟩⟩
  rw [show negLogLikelihood σ α T Ptilde = negLogLikelihood σ α T P₀ from by
    rw [negLogLikelihood_def, negLogLikelihood_def]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [heq t]]
  exact (isCCMLE_iff.mp hP₀).2 Q hQ

/-- Extended-table counterpart of **Eq. (5)**: `P̃` on `Fin (T + 1)` is an extended CCMLE iff it
is extended feasible and agrees with a reference extended CCMLE `P₀` at all observed `t < T`. -/
theorem isExtendedCCMLE_iff_eq_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₀ : S → A → S → Fin (T + 1) → ℝ}
    (hP₀ : IsExtendedCCMLE σ α ε T P₀) (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    IsExtendedCCMLE σ α ε T Ptilde ↔
      IsCCMLEExtendedFeasible ε T Ptilde ∧
        ∀ t : Fin T,
          Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc =
            P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc := by
  refine ⟨fun hP ↦ ⟨(isExtendedCCMLE_iff.mp hP).1, isExtendedCCMLE_eq_on_observed hε hP hP₀⟩,
    fun ⟨hfeas, heq⟩ ↦ isExtendedCCMLE_iff.mpr ⟨hfeas, fun Q hQ ↦ ?_⟩⟩
  rw [show negLogLikelihood σ α T (restrictFinSucc T Ptilde) =
      negLogLikelihood σ α T (restrictFinSucc T P₀) from by
    rw [negLogLikelihood_def, negLogLikelihood_def]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [restrictFinSucc_apply, heq t]]
  exact (isExtendedCCMLE_iff.mp hP₀).2 Q hQ

/-- Augmented-table counterpart of **Eq. (5)**: `P̃` is an augmented CCMLE at `(s, a, s')` iff it
is feasible on `Fin (T + 1)` and agrees with a reference augmented CCMLE `P₀` on all `τ < T` and
on `(s, a, s', Fin.last T)`. -/
theorem isAugmentedCCMLE_iff_eq_observed [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {s : S} {a : A} {s' : S}
    {P₀ : S → A → S → Fin (T + 1) → ℝ}
    (hP₀ : IsAugmentedCCMLE σ α ε T s a s' P₀) (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    IsAugmentedCCMLE σ α ε T s a s' Ptilde ↔
      IsCCMLEFeasible ε (T + 1) Ptilde ∧
        (∀ τ : Fin T,
          Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc =
            P₀ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) ∧
        Ptilde s a s' (Fin.last T) = P₀ s a s' (Fin.last T) := by
  refine ⟨fun hP ↦ ⟨(isAugmentedCCMLE_iff.mp hP).1, isAugmentedCCMLE_eq_on_observed hε hP hP₀⟩,
    fun ⟨hfeas, heq, hlast⟩ ↦ isAugmentedCCMLE_iff.mpr ⟨hfeas, fun Q hQ ↦ ?_⟩⟩
  rw [show augmentedNegLogLikelihood σ α T s a s' Ptilde =
      augmentedNegLogLikelihood σ α T s a s' P₀ from by
    rw [augmentedNegLogLikelihood_def, augmentedNegLogLikelihood_def, hlast]
    congr 1; exact Finset.sum_congr rfl fun τ _ ↦ by rw [heq τ]]
  exact (isAugmentedCCMLE_iff.mp hP₀).2 Q hQ

private def leConstAffine {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : E →L[ℝ] ℝ) (c : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := l x - c
  linear := l.toLinearMap
  map_vadd' p v := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := l.continuous.sub continuous_const

private lemma isConvexPolyhedron_setOf_forall_le {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite ι]
    (l : ι → (E →L[ℝ] ℝ)) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i, l i x ≤ c i} := by
  rw [show {x : E | ∀ i, l i x ≤ c i} = {x : E | ∀ i, leConstAffine (l i) (c i) x ≤ 0} from by
    ext x; exact forall_congr' fun i ↦ sub_nonpos.symm]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

private lemma isConvexPolyhedron_setOf_forall_eq {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [Finite ι]
    (l : ι → (E →L[ℝ] ℝ)) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ i, l i x = c i} := by
  rw [show {x : E | ∀ i, l i x = c i} =
      {x : E | ∀ i, l i x ≤ c i} ∩ {x : E | ∀ i, (-l i) x ≤ -(c i)} from by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, neg_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ neg_le_neg (h i).ge⟩,
      fun ⟨h₁, h₂⟩ i ↦ le_antisymm (h₁ i) (neg_le_neg_iff.mp (h₂ i))⟩]
  exact (isConvexPolyhedron_setOf_forall_le l c).inter
    (isConvexPolyhedron_setOf_forall_le (fun i ↦ -l i) (fun i ↦ -c i))

private def tableCoordCLM {S A : Type*} (K : ℕ) (s : S) (a : A) (s' : S) (t : Fin K) :
    (S → A → S → Fin K → ℝ) →L[ℝ] ℝ where
  toFun P := P s a s' t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp]
private lemma tableCoordCLM_apply {S A : Type*} (K : ℕ) (s : S) (a : A) (s' : S) (t : Fin K)
    (P : S → A → S → Fin K → ℝ) :
    tableCoordCLM K s a s' t P = P s a s' t := rfl

private lemma isConvexPolyhedron_isCCMLEFeasible [Fintype S] [Finite A] (ε : ℕ → ℝ) (K : ℕ) :
    TauCeti.IsConvexPolyhedron
      {Ptilde : S → A → S → Fin K → ℝ | IsCCMLEFeasible ε K Ptilde} := by
  let E := S → A → S → Fin K → ℝ
  let c₀ : S × A × S × Fin K → (E →L[ℝ] ℝ) := fun p ↦ -tableCoordCLM K p.1 p.2.1 p.2.2.1 p.2.2.2
  let c₁ : S × A × Fin K → (E →L[ℝ] ℝ) := fun p ↦ ∑ s' : S, tableCoordCLM K p.1 p.2.1 s' p.2.2
  let d : S × A × S × Fin (K - 1) → (E →L[ℝ] ℝ) := fun p ↦
    tableCoordCLM K p.1 p.2.1 p.2.2.1 ⟨p.2.2.2.1 + 1, by omega⟩ -
      tableCoordCLM K p.1 p.2.1 p.2.2.1 ⟨p.2.2.2.1, by omega⟩
  have hc₀ : ∀ p (P : E), c₀ p P = -P p.1 p.2.1 p.2.2.1 p.2.2.2 := fun _ _ ↦ rfl
  have hc₁ : ∀ p (P : E), c₁ p P = ∑ s' : S, P p.1 p.2.1 s' p.2.2 := fun p P ↦ by
    dsimp only [c₁]; simp only [FunLike.coe_sum, Finset.sum_apply]; rfl
  have hd : ∀ p (P : E), d p P =
      P p.1 p.2.1 p.2.2.1 ⟨p.2.2.2.1 + 1, by omega⟩ -
        P p.1 p.2.1 p.2.2.1 ⟨p.2.2.2.1, by omega⟩ := fun _ _ ↦ rfl
  have hnd : ∀ p (P : E), (-d p) P = -(d p P) := fun _ _ ↦ rfl
  have hnonneg : {P : E | ∀ s a s' (t : Fin K), 0 ≤ P s a s' t} =
      {P : E | ∀ p, c₀ p P ≤ 0} := by
    ext P; simp only [Set.mem_ofPred_eq, hc₀, neg_nonpos]
    exact ⟨fun h p ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2, fun h s a s' t ↦ h (s, a, s', t)⟩
  have hsum : {P : E | ∀ s a (t : Fin K), ∑ s' : S, P s a s' t = 1} =
      {P : E | ∀ p, c₁ p P = 1} := by
    ext P; simp only [Set.mem_ofPred_eq, hc₁]
    exact ⟨fun h p ↦ h p.1 p.2.1 p.2.2, fun h s a t ↦ h (s, a, t)⟩
  have hdrift : {P : E | ∀ s a s' (t : ℕ) (ht : t + 1 < K),
        |P s a s' ⟨t + 1, ht⟩ - P s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t} =
      {P : E | ∀ p, d p P ≤ ε p.2.2.2.1} ∩ {P : E | ∀ p, (-d p) P ≤ ε p.2.2.2.1} := by
    ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, abs_le, hnd, hd, neg_sub]
    refine ⟨fun h ↦ ⟨fun p ↦ (h p.1 p.2.1 p.2.2.1 p.2.2.2.1 (by omega)).2,
        fun p ↦ by linarith [(h p.1 p.2.1 p.2.2.1 p.2.2.2.1 (by omega)).1]⟩,
      fun ⟨h₁, h₂⟩ s a s' t ht ↦ ?_⟩
    have hp₁ := h₁ (s, a, s', ⟨t, by omega⟩)
    have hp₂ := h₂ (s, a, s', ⟨t, by omega⟩)
    dsimp only at hp₁ hp₂
    exact ⟨by linarith, hp₁⟩
  rw [show {Ptilde : E | IsCCMLEFeasible ε K Ptilde} =
      {P : E | ∀ s a s' (t : Fin K), 0 ≤ P s a s' t} ∩
        ({P : E | ∀ s a (t : Fin K), ∑ s' : S, P s a s' t = 1} ∩
          {P : E | ∀ s a s' (t : ℕ) (ht : t + 1 < K),
            |P s a s' ⟨t + 1, ht⟩ - P s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t}) from by
    ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isCCMLEFeasible_iff]]
  rw [hnonneg, hsum, hdrift]
  exact (isConvexPolyhedron_setOf_forall_le c₀ 0).inter
    ((isConvexPolyhedron_setOf_forall_eq c₁ 1).inter
      ((isConvexPolyhedron_setOf_forall_le d (fun p ↦ ε p.2.2.2.1)).inter
        (isConvexPolyhedron_setOf_forall_le (fun p ↦ -d p) (fun p ↦ ε p.2.2.2.1))))

/-- **Theorem 7**: Under `[Fintype S] [Finite A] [Nonempty S]` and `ε ≥ 0`,
`ccmleSet σ α ε T` is a compact convex polyhedron in `S → A → S → Fin T → ℝ`. -/
theorem isCompactPolyhedron_ccmleSet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    Convex.IsCompactPolyhedron (ccmleSet σ α ε T) := by
  have _ : Fintype A := Fintype.ofFinite A
  obtain ⟨P₀, hP₀⟩ := exists_isCCMLE (S := S) (A := A) σ α hε T
  have heq : ccmleSet σ α ε T =
      {Ptilde : S → A → S → Fin T → ℝ | IsCCMLEFeasible ε T Ptilde} ∩
        {Ptilde : S → A → S → Fin T → ℝ | ∀ t : Fin T,
          Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t = P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t} := by
    ext P; simp only [mem_ccmleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact isCCMLE_iff_eq_observed hε hP₀ P
  have hpoly : TauCeti.IsConvexPolyhedron (ccmleSet σ α ε T) := by
    rw [heq]
    exact (isConvexPolyhedron_isCCMLEFeasible ε T).inter (isConvexPolyhedron_setOf_forall_eq
      (fun t : Fin T ↦ tableCoordCLM T (σ t.1) (α t.1) (σ (t.1 + 1)) t)
      (fun t : Fin T ↦ P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t))
  exact ⟨⟨P₀, mem_ccmleSet_iff.mpr hP₀⟩,
    (isCompact_isCCMLEFeasible (S := S) (A := A) ε T).of_isClosed_subset hpoly.isClosed
      (fun _ hP ↦ (isCCMLE_iff.mp (mem_ccmleSet_iff.mp hP)).1), hpoly⟩

/-- **Theorem 7**: `ccmleSet σ α ε T` is a convex polytope. -/
theorem isPolytope_ccmleSet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    Convex.IsPolytope (ccmleSet σ α ε T) := by
  have _ : Fintype A := Fintype.ofFinite A
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_ccmleSet σ α hε T)).2

/-- The set of extended CCMLEs on `Fin (T + 1)` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_extendedCCMLESet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    Convex.IsCompactPolyhedron {Ptilde : S → A → S → Fin (T + 1) → ℝ |
      IsExtendedCCMLE σ α ε T Ptilde} := by
  have _ : Fintype A := Fintype.ofFinite A
  obtain ⟨P₀, hP₀⟩ := exists_isExtendedCCMLE (S := S) (A := A) σ α hε T
  have heq : {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsExtendedCCMLE σ α ε T Ptilde} =
      {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsCCMLEFeasible ε (T + 1) Ptilde} ∩
        {Ptilde : S → A → S → Fin (T + 1) → ℝ | ∀ t : Fin T,
          Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc =
            P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc} := by
    ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    simpa only [isCCMLEExtendedFeasible_iff] using isExtendedCCMLE_iff_eq_observed hε hP₀ P
  have hpoly : TauCeti.IsConvexPolyhedron
      {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsExtendedCCMLE σ α ε T Ptilde} := by
    rw [heq]
    exact (isConvexPolyhedron_isCCMLEFeasible ε (T + 1)).inter (isConvexPolyhedron_setOf_forall_eq
      (fun t : Fin T ↦ tableCoordCLM (T + 1) (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc)
      (fun t : Fin T ↦ P₀ (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc))
  exact ⟨⟨P₀, hP₀⟩,
    (isCompact_isCCMLEFeasible (S := S) (A := A) ε (T + 1)).of_isClosed_subset hpoly.isClosed
      (fun _ hP ↦ isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hP).1), hpoly⟩

/-- The set of extended CCMLEs on `Fin (T + 1)` is a convex polytope. -/
theorem isPolytope_extendedCCMLESet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    Convex.IsPolytope {Ptilde : S → A → S → Fin (T + 1) → ℝ |
      IsExtendedCCMLE σ α ε T Ptilde} := by
  have _ : Fintype A := Fintype.ofFinite A
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_extendedCCMLESet σ α hε T)).2

/-- The set of augmented CCMLEs at `(s, a, s')` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_augmentedCCMLESet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) (s : S) (a : A) (s' : S) :
    Convex.IsCompactPolyhedron {Ptilde : S → A → S → Fin (T + 1) → ℝ |
      IsAugmentedCCMLE σ α ε T s a s' Ptilde} := by
  have _ : Fintype A := Fintype.ofFinite A
  obtain ⟨P₀, hP₀⟩ := exists_isAugmentedCCMLE (S := S) (A := A) σ α hε T s a s'
  have heq : {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsAugmentedCCMLE σ α ε T s a s' Ptilde} =
      {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsCCMLEFeasible ε (T + 1) Ptilde} ∩
        {Ptilde : S → A → S → Fin (T + 1) → ℝ | ∀ i : Fin T ⊕ Unit,
          Sum.elim (fun τ ↦ tableCoordCLM (T + 1) (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)
            (fun _ ↦ tableCoordCLM (T + 1) s a s' (Fin.last T)) i Ptilde =
          Sum.elim (fun τ ↦ P₀ (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc)
            (fun _ ↦ P₀ s a s' (Fin.last T)) i} := by
    ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [isAugmentedCCMLE_iff_eq_observed hε hP₀ P]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂⟩ i ↦ ?_,
      fun h ↦ ⟨fun τ ↦ by simpa using h (Sum.inl τ), by simpa using h (Sum.inr ())⟩⟩
    rcases i with τ | ⟨⟩
    · simpa using h₁ τ
    · simpa using h₂
  have hpoly : TauCeti.IsConvexPolyhedron
      {Ptilde : S → A → S → Fin (T + 1) → ℝ | IsAugmentedCCMLE σ α ε T s a s' Ptilde} := by
    rw [heq]
    exact (isConvexPolyhedron_isCCMLEFeasible ε (T + 1)).inter
      (isConvexPolyhedron_setOf_forall_eq _ _)
  exact ⟨⟨P₀, hP₀⟩,
    (isCompact_isCCMLEFeasible (S := S) (A := A) ε (T + 1)).of_isClosed_subset hpoly.isClosed
      (fun _ hP ↦ (isAugmentedCCMLE_iff.mp hP).1), hpoly⟩

/-- The set of augmented CCMLEs at `(s, a, s')` is a convex polytope. -/
theorem isPolytope_augmentedCCMLESet [Fintype S] [Finite A] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) (s : S) (a : A) (s' : S) :
    Convex.IsPolytope {Ptilde : S → A → S → Fin (T + 1) → ℝ |
      IsAugmentedCCMLE σ α ε T s a s' Ptilde} := by
  have _ : Fintype A := Fintype.ofFinite A
  exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_augmentedCCMLESet σ α hε T s a s')).2

/-- When `S` is nonempty and `ε ≥ 0`, every slice set `ccmleSlicePolytope σ α ε T s a t` is
nonempty. -/
theorem ccmleSlicePolytope_nonempty [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    (ccmleSlicePolytope σ α ε T s a t).Nonempty :=
  let ⟨P₀, hP₀⟩ := exists_isExtendedCCMLE σ α hε T
  ⟨WithLp.toLp 2 (fun s' ↦ P₀ s a s' t), mem_ccmleSlicePolytope_iff.mpr ⟨P₀, hP₀, rfl⟩⟩

/-- When `S` is nonempty and `ε ≥ 0`, every augmented slice set `augmentedSlicePolytope` is
nonempty. -/
theorem augmentedSlicePolytope_nonempty [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (s' : S) (t : Fin (T + 1)) :
    (augmentedSlicePolytope σ α ε T s a s' t).Nonempty :=
  let ⟨P₀, hP₀⟩ := exists_isAugmentedCCMLE σ α hε T s a s'
  ⟨WithLp.toLp 2 (fun s'' ↦ P₀ s a s'' t), mem_augmentedSlicePolytope_iff.mpr ⟨P₀, hP₀, rfl⟩⟩

private def sliceCoordCLM {S : Type*} (K : ℕ) (s' : S) (t : Fin K) :
    (S → Fin K → ℝ) →L[ℝ] ℝ where
  toFun q := q s' t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp]
private lemma sliceCoordCLM_apply {S : Type*} (K : ℕ) (s' : S) (t : Fin K) (q : S → Fin K → ℝ) :
    sliceCoordCLM K s' t q = q s' t := rfl

private def sliceFeasible [Fintype S] (ε : ℕ → ℝ) (K : ℕ) (q : S → Fin K → ℝ) : Prop :=
  (∀ s' (t : Fin K), 0 ≤ q s' t) ∧ (∀ (t : Fin K), ∑ s' : S, q s' t = 1) ∧
    ∀ s' (t : ℕ) (ht : t + 1 < K), |q s' ⟨t + 1, ht⟩ - q s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t

private lemma isCompactPolyhedron_sliceFeasible_inter [Fintype S] {ε : ℕ → ℝ} {K : ℕ}
    {ι : Type*} [Finite ι] (l : ι → ((S → Fin K → ℝ) →L[ℝ] ℝ)) (c : ι → ℝ)
    {q₀ : S → Fin K → ℝ} (hq₀ : sliceFeasible ε K q₀ ∧ ∀ i, l i q₀ = c i) :
    Convex.IsCompactPolyhedron
      ({q : S → Fin K → ℝ | sliceFeasible ε K q} ∩ {q : S → Fin K → ℝ | ∀ i, l i q = c i}) := by
  let W := S → Fin K → ℝ
  let c₀ : S × Fin K → (W →L[ℝ] ℝ) := fun p ↦ -sliceCoordCLM K p.1 p.2
  let c₁ : Fin K → (W →L[ℝ] ℝ) := fun t ↦ ∑ s' : S, sliceCoordCLM K s' t
  let d : S × Fin (K - 1) → (W →L[ℝ] ℝ) := fun p ↦
    sliceCoordCLM K p.1 ⟨p.2.1 + 1, by omega⟩ - sliceCoordCLM K p.1 ⟨p.2.1, by omega⟩
  have hd : ∀ p (q : W), d p q =
      q p.1 ⟨p.2.1 + 1, by omega⟩ - q p.1 ⟨p.2.1, by omega⟩ := fun _ _ ↦ rfl
  have hnd : ∀ p (q : W), (-d p) q = -(d p q) := fun _ _ ↦ rfl
  have hpolyF : TauCeti.IsConvexPolyhedron {q : W | sliceFeasible ε K q} := by
    rw [show {q : W | sliceFeasible ε K q} =
        {q : W | ∀ p, c₀ p q ≤ 0} ∩ ({q : W | ∀ t, c₁ t q = 1} ∩
          ({q : W | ∀ p, d p q ≤ ε p.2.1} ∩ {q : W | ∀ p, (-d p) q ≤ ε p.2.1})) from by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sliceFeasible, c₀, c₁, neg_apply,
        FunLike.coe_sum, Finset.sum_apply, neg_nonpos, abs_le, hnd, hd, neg_sub]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun p ↦ h1 p.1 p.2, h2, fun p ↦ (h3 p.1 p.2.1 (by omega)).2,
          fun p ↦ by linarith [(h3 p.1 p.2.1 (by omega)).1]⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun s' t ↦ h1 (s', t), h2, fun s' t ht ↦ ?_⟩⟩
      have hp₃ := h3 (s', ⟨t, by omega⟩)
      have hp₄ := h4 (s', ⟨t, by omega⟩)
      dsimp only at hp₃ hp₄
      exact ⟨by linarith, hp₃⟩]
    exact (isConvexPolyhedron_setOf_forall_le c₀ 0).inter
      ((isConvexPolyhedron_setOf_forall_eq c₁ 1).inter
        ((isConvexPolyhedron_setOf_forall_le d (fun p ↦ ε p.2.1)).inter
          (isConvexPolyhedron_setOf_forall_le (fun p ↦ -d p) (fun p ↦ ε p.2.1))))
  have hpoly := hpolyF.inter (isConvexPolyhedron_setOf_forall_eq l c)
  have hsubIcc : {q : W | sliceFeasible ε K q} ∩ {q : W | ∀ i, l i q = c i} ⊆
      Set.Icc (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) := by
    rintro q ⟨hq, _⟩
    refine ⟨fun s' t ↦ hq.1 s' t, fun s' t ↦ ?_⟩
    rw [← hq.2.1 t]
    exact Finset.single_le_sum (fun x _ ↦ hq.1 x t) (Finset.mem_univ s')
  exact ⟨⟨q₀, hq₀⟩, isCompact_Icc.of_isClosed_subset hpoly.isClosed hsubIcc, hpoly⟩

private def sliceProjLinear {S : Type*} (K : ℕ) (t : Fin K) :
    (S → Fin K → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun q := WithLp.toLp 2 (fun s' ↦ q s' t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma sliceProjLinear_apply {S : Type*} (K : ℕ) (t : Fin K) (q : S → Fin K → ℝ) :
    sliceProjLinear K t q = WithLp.toLp 2 (fun s' ↦ q s' t) := rfl

private lemma isCCMLEFeasible_update_slice [Fintype S] [DecidableEq S] [DecidableEq A]
    {ε : ℕ → ℝ} {K : ℕ} {P₀ : S → A → S → Fin K → ℝ} (hP₀ : IsCCMLEFeasible ε K P₀)
    {s : S} {a : A} {q : S → Fin K → ℝ} (hq : sliceFeasible ε K q) :
    IsCCMLEFeasible ε K (fun s₁ a₁ s' τ ↦ if s₁ = s ∧ a₁ = a then q s' τ else P₀ s₁ a₁ s' τ) :=
  isCCMLEFeasible_iff.mpr ⟨fun s₁ a₁ s' τ ↦ by
      split_ifs; exacts [hq.1 s' τ, hP₀.nonneg s₁ a₁ s' τ],
    fun s₁ a₁ τ ↦ by by_cases h : s₁ = s ∧ a₁ = a <;> simp [h, hq.2.1 τ, hP₀.sum_eq_one],
    fun s₁ a₁ s' τ hτ ↦ by
      by_cases h : s₁ = s ∧ a₁ = a
      · simpa [h] using hq.2.2 s' τ hτ
      · simp only [h, ↓reduceIte]; exact hP₀.drift s₁ a₁ s' τ hτ⟩

/-- Every slice set `ccmleSlicePolytope σ α ε T s a t` in `EuclideanSpace ℝ S` is a convex
polytope (without requiring `[Fintype A]`, by decoupling across `(s, a)`). -/
theorem isPolytope_ccmleSlicePolytope [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    Convex.IsPolytope (ccmleSlicePolytope σ α ε T s a t) := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_isExtendedCCMLE σ α hε T
  have hP₀_feas := isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hP₀).1
  let I := {τ : Fin T // σ τ.1 = s ∧ α τ.1 = a}
  let l : I → ((S → Fin (T + 1) → ℝ) →L[ℝ] ℝ) :=
    fun τ ↦ sliceCoordCLM (T + 1) (σ (τ.1.1 + 1)) τ.1.castSucc
  let c : I → ℝ := fun τ ↦ P₀ s a (σ (τ.1.1 + 1)) τ.1.castSucc
  let S₀ : Set (S → Fin (T + 1) → ℝ) :=
    {q | sliceFeasible ε (T + 1) q} ∩ {q | ∀ i : I, l i q = c i}
  have hS₀_poly : Convex.IsPolytope S₀ :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_sliceFeasible_inter l c
        ⟨⟨hP₀_feas.nonneg s a, hP₀_feas.sum_eq_one s a, hP₀_feas.drift s a⟩, fun _ ↦ rfl⟩)).2
  have himg : ccmleSlicePolytope σ α ε T s a t = sliceProjLinear (T + 1) t '' S₀ := by
    ext x; rw [mem_ccmleSlicePolytope_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨Ptilde, hPtilde, rfl⟩
      have hfeas := isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hPtilde).1
      refine ⟨Ptilde s a, ⟨⟨hfeas.nonneg s a, hfeas.sum_eq_one s a, hfeas.drift s a⟩, ?_⟩, rfl⟩
      rintro ⟨τ, hsτ, haτ⟩
      simpa [l, c, hsτ, haτ] using isExtendedCCMLE_eq_on_observed hε hPtilde hP₀ τ
    · rintro ⟨q, ⟨hq_feas, hq_eq⟩, rfl⟩
      let Ptilde : S → A → S → Fin (T + 1) → ℝ :=
        fun s₁ a₁ s'' τ ↦ if s₁ = s ∧ a₁ = a then q s'' τ else P₀ s₁ a₁ s'' τ
      refine ⟨Ptilde, (isExtendedCCMLE_iff_eq_observed hε hP₀ Ptilde).mpr ⟨?_, fun τ ↦ ?_⟩, ?_⟩
      · exact isCCMLEExtendedFeasible_iff.mpr (isCCMLEFeasible_update_slice hP₀_feas hq_feas)
      · dsimp only [Ptilde]
        by_cases hτ : σ τ.1 = s ∧ α τ.1 = a
        · simpa [hτ, l, c, hτ.1, hτ.2] using hq_eq ⟨τ, hτ⟩
        · simp [hτ]
      · simp [Ptilde]
  rw [himg]
  exact hS₀_poly.image_linearMap (sliceProjLinear (T + 1) t)

/-- Every slice set `ccmleSlicePolytope σ α ε T s a t` is a compact convex polyhedron. -/
theorem isCompactPolyhedron_ccmleSlicePolytope [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    Convex.IsCompactPolyhedron (ccmleSlicePolytope σ α ε T s a t) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨ccmleSlicePolytope_nonempty σ α hε T s a t,
      isPolytope_ccmleSlicePolytope σ α hε T s a t⟩

/-- Every augmented slice set `augmentedSlicePolytope σ α ε T s a s' t` in `EuclideanSpace ℝ S`
is a convex polytope. -/
theorem isPolytope_augmentedSlicePolytope [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (s' : S) (t : Fin (T + 1)) :
    Convex.IsPolytope (augmentedSlicePolytope σ α ε T s a s' t) := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_isAugmentedCCMLE σ α hε T s a s'
  have hP₀_feas := (isAugmentedCCMLE_iff.mp hP₀).1
  let I := {τ : Fin T // σ τ.1 = s ∧ α τ.1 = a} ⊕ Unit
  let l : I → ((S → Fin (T + 1) → ℝ) →L[ℝ] ℝ) :=
    Sum.elim (fun τ ↦ sliceCoordCLM (T + 1) (σ (τ.1.1 + 1)) τ.1.castSucc)
      (fun _ ↦ sliceCoordCLM (T + 1) s' (Fin.last T))
  let c : I → ℝ :=
    Sum.elim (fun τ ↦ P₀ s a (σ (τ.1.1 + 1)) τ.1.castSucc) (fun _ ↦ P₀ s a s' (Fin.last T))
  let S₀ : Set (S → Fin (T + 1) → ℝ) :=
    {q | sliceFeasible ε (T + 1) q} ∩ {q | ∀ i : I, l i q = c i}
  have hS₀_poly : Convex.IsPolytope S₀ :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_sliceFeasible_inter l c
        ⟨⟨hP₀_feas.nonneg s a, hP₀_feas.sum_eq_one s a, hP₀_feas.drift s a⟩,
          fun i ↦ by rcases i with τ | ⟨⟩ <;> rfl⟩)).2
  have himg : augmentedSlicePolytope σ α ε T s a s' t = sliceProjLinear (T + 1) t '' S₀ := by
    ext y; rw [mem_augmentedSlicePolytope_iff, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨Ptilde, hPtilde, rfl⟩
      have hfeas := (isAugmentedCCMLE_iff.mp hPtilde).1
      have heq := isAugmentedCCMLE_eq_on_observed hε hPtilde hP₀
      refine ⟨Ptilde s a, ⟨⟨hfeas.nonneg s a, hfeas.sum_eq_one s a, hfeas.drift s a⟩, ?_⟩, rfl⟩
      rintro (⟨τ, hsτ, haτ⟩ | ⟨⟩)
      · simpa [l, c, hsτ, haτ] using heq.1 τ
      · simpa [l, c] using heq.2
    · rintro ⟨q, ⟨hq_feas, hq_eq⟩, rfl⟩
      let Ptilde : S → A → S → Fin (T + 1) → ℝ :=
        fun s₁ a₁ s'' τ ↦ if s₁ = s ∧ a₁ = a then q s'' τ else P₀ s₁ a₁ s'' τ
      refine ⟨Ptilde, (isAugmentedCCMLE_iff_eq_observed hε hP₀ Ptilde).mpr
        ⟨isCCMLEFeasible_update_slice hP₀_feas hq_feas, fun τ ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [Ptilde]
        by_cases hτ : σ τ.1 = s ∧ α τ.1 = a
        · simpa [hτ, l, c, hτ.1, hτ.2] using hq_eq (Sum.inl ⟨τ, hτ⟩)
        · simp [hτ]
      · simpa [Ptilde, l, c] using hq_eq (Sum.inr ())
      · simp [Ptilde]
  rw [himg]
  exact hS₀_poly.image_linearMap (sliceProjLinear (T + 1) t)

/-- Every augmented slice set `augmentedSlicePolytope σ α ε T s a s' t` is a compact convex
polyhedron. -/
theorem isCompactPolyhedron_augmentedSlicePolytope [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (s' : S) (t : Fin (T + 1)) :
    Convex.IsCompactPolyhedron (augmentedSlicePolytope σ α ε T s a s' t) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨augmentedSlicePolytope_nonempty σ α hε T s a s' t,
      isPolytope_augmentedSlicePolytope σ α hε T s a s' t⟩

end PolytopeTheorem

/-! ### Simplex Diameter Bound (`U^t ≤ √2`) and Remark 9 (Vertex Characterization) -/

section SimplexAndRemark7

variable {S A : Type*}

/-- Every vector in `ccmleSlicePolytope` lies in the probability simplex over `S`. -/
theorem mem_ccmleSlicePolytope_simplex [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    {T : ℕ} {s : S} {a : A} {t : Fin (T + 1)} {x : EuclideanSpace ℝ S}
    (hx : x ∈ ccmleSlicePolytope σ α ε T s a t) :
    (∀ s' : S, 0 ≤ x s') ∧ ∑ s' : S, x s' = 1 := by
  obtain ⟨Ptilde, hPtilde, rfl⟩ := mem_ccmleSlicePolytope_iff.mp hx
  have hfeas := isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hPtilde).1
  exact ⟨fun s' ↦ hfeas.nonneg s a s' t, hfeas.sum_eq_one s a t⟩

/-- Every vector in `augmentedSlicePolytope` lies in the probability simplex over `S`. -/
theorem mem_augmentedSlicePolytope_simplex [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    {T : ℕ} {s : S} {a : A} {s' : S} {t : Fin (T + 1)} {y : EuclideanSpace ℝ S}
    (hy : y ∈ augmentedSlicePolytope σ α ε T s a s' t) :
    (∀ s'' : S, 0 ≤ y s'') ∧ ∑ s'' : S, y s'' = 1 := by
  obtain ⟨Ptilde, hPtilde, rfl⟩ := mem_augmentedSlicePolytope_iff.mp hy
  have hfeas := (isAugmentedCCMLE_iff.mp hPtilde).1
  exact ⟨fun s'' ↦ hfeas.nonneg s a s'' t, hfeas.sum_eq_one s a t⟩

/-- Any two probability vectors on `S` in `EuclideanSpace ℝ S` have Euclidean distance at most
`√2`. -/
theorem dist_le_sqrt_two_of_simplex [Fintype S] {x y : EuclideanSpace ℝ S}
    (hx0 : ∀ s' : S, 0 ≤ x s') (hx1 : ∑ s' : S, x s' = 1)
    (hy0 : ∀ s' : S, 0 ≤ y s') (hy1 : ∑ s' : S, y s' = 1) :
    dist x y ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ s' : S, dist (x s') (y s') ^ 2
      ≤ ∑ s' : S, (x s' + y s') := Finset.sum_le_sum fun s' _ ↦ by
        have hxle : x s' ≤ 1 := hx1 ▸ Finset.single_le_sum (fun z _ ↦ hx0 z) (Finset.mem_univ s')
        have hyle : y s' ≤ 1 := hy1 ▸ Finset.single_le_sum (fun z _ ↦ hy0 z) (Finset.mem_univ s')
        rw [Real.dist_eq, sq_abs]; nlinarith [hx0 s', hy0 s']
    _ = (∑ s' : S, x s') + ∑ s' : S, y s' := Finset.sum_add_distrib
    _ = 2 := by rw [hx1, hy1]; norm_num

/-- Estimate uncertainty `ccmleUncertainty σ α ε T s a t` is always nonnegative. -/
theorem ccmleUncertainty_nonneg [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    0 ≤ ccmleUncertainty σ α ε T s a t := by
  rw [ccmleUncertainty_def]; exact le_max_of_le_right Metric.diam_nonneg

/-- Simplex diameter bound (`main.tex:297`): `ccmleUncertainty σ α ε T s a t ≤ √2`. -/
theorem ccmleUncertainty_le_sqrt_two [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleUncertainty σ α ε T s a t ≤ Real.sqrt 2 := by
  have hdiam : Metric.diam (ccmleSlicePolytope σ α ε T s a t) ≤ Real.sqrt 2 :=
    Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2) fun x hx y hy ↦
      dist_le_sqrt_two_of_simplex (mem_ccmleSlicePolytope_simplex hx).1
        (mem_ccmleSlicePolytope_simplex hx).2 (mem_ccmleSlicePolytope_simplex hy).1
        (mem_ccmleSlicePolytope_simplex hy).2
  have hsens : ccmleSensitivity σ α ε T s a t ≤ Real.sqrt 2 := by
    rw [ccmleSensitivity_def]
    set D : Set ℝ := {r : ℝ | ∃ s' : S, ∃ x ∈ ccmleSlicePolytope σ α ε T s a t,
      ∃ y ∈ augmentedSlicePolytope σ α ε T s a s' t, r = dist x y}
    by_cases hne : D.Nonempty
    · refine csSup_le hne ?_
      rintro r ⟨s', x, hx, y, hy, rfl⟩
      exact dist_le_sqrt_two_of_simplex (mem_ccmleSlicePolytope_simplex hx).1
        (mem_ccmleSlicePolytope_simplex hx).2 (mem_augmentedSlicePolytope_simplex hy).1
        (mem_augmentedSlicePolytope_simplex hy).2
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact Real.sqrt_nonneg 2
  rw [ccmleUncertainty_def]; exact max_le hsens hdiam

section PolytopeExtrema

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a nonempty convex polytope `P`, the distance to any point `y` attains its maximum on `P`
at an extreme point (vertex) of `P`. -/
theorem exists_extremePoint_forall_dist_le {P : Set E} (hPne : P.Nonempty)
    (hP : Convex.IsPolytope P) (y : E) :
    ∃ u ∈ P.extremePoints ℝ, ∀ x ∈ P, dist x y ≤ dist u y := by
  classical
  have hEne : (P.extremePoints ℝ).Nonempty := IsCompact.extremePoints_nonempty hP.isCompact hPne
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hVne : V.Nonempty := hEne.mono fun v hv ↦ hP.extremePoints_finite.mem_toFinset.mpr hv
  obtain ⟨u, huV, humax⟩ := V.exists_max_image (fun v ↦ dist v y) hVne
  refine ⟨u, hP.extremePoints_finite.mem_toFinset.mp huV, fun x hx ↦ ?_⟩
  have hxconv : x ∈ convexHull ℝ (V : Set E) := by
    rwa [hP.extremePoints_finite.coe_toFinset, ← hP.convexHull_extremePoints]
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxconv
  have hdiff : (∑ v ∈ V, w v • v) - y = ∑ v ∈ V, w v • (v - y) := by
    calc (∑ v ∈ V, w v • v) - y
        = (∑ v ∈ V, w v • v) - (∑ v ∈ V, w v) • y := by rw [hw1, one_smul]
      _ = ∑ v ∈ V, (w v • v - w v • y) := by rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      _ = ∑ v ∈ V, w v • (v - y) := Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
  calc dist (∑ v ∈ V, w v • v) y
      = ‖∑ v ∈ V, w v • (v - y)‖ := by rw [dist_eq_norm, hdiff]
    _ ≤ ∑ v ∈ V, ‖w v • (v - y)‖ := norm_sum_le V _
    _ = ∑ v ∈ V, w v * dist v y := Finset.sum_congr rfl fun v hv ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw0 v hv), dist_eq_norm]
    _ ≤ ∑ v ∈ V, w v * dist u y :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (humax v hv) (hw0 v hv)
    _ = dist u y := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The cross-set supremum distance between two nonempty convex polytopes `P` and `Q` equals the
supremum over pairs of extreme points and is attained at a pair of extreme points. -/
theorem sSup_dist_polytope_eq_extremePoints {P Q : Set E}
    (hPne : P.Nonempty) (hP : Convex.IsPolytope P)
    (hQne : Q.Nonempty) (hQ : Convex.IsPolytope Q) :
    sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ Q, r = dist x y} =
        sSup {r : ℝ | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ, r = dist u v} ∧
      ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ,
        sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ Q, r = dist x y} = dist u v := by
  classical
  let V : Finset E := hP.extremePoints_finite.toFinset
  let W : Finset E := hQ.extremePoints_finite.toFinset
  have hVne : V.Nonempty := (IsCompact.extremePoints_nonempty hP.isCompact hPne).mono
    fun x hx ↦ hP.extremePoints_finite.mem_toFinset.mpr hx
  have hWne : W.Nonempty := (IsCompact.extremePoints_nonempty hQ.isCompact hQne).mono
    fun y hy ↦ hQ.extremePoints_finite.mem_toFinset.mpr hy
  obtain ⟨⟨u₀, v₀⟩, huv₀, hmax⟩ :=
    (V ×ˢ W).exists_max_image (fun p ↦ dist p.1 p.2) (hVne.product hWne)
  have hu₀ : u₀ ∈ P.extremePoints ℝ :=
    hP.extremePoints_finite.mem_toFinset.mp (mem_product.mp huv₀).1
  have hv₀ : v₀ ∈ Q.extremePoints ℝ :=
    hQ.extremePoints_finite.mem_toFinset.mp (mem_product.mp huv₀).2
  have hub_pts : ∀ x ∈ P, ∀ y ∈ Q, dist x y ≤ dist u₀ v₀ := fun x hx y hy ↦ by
    obtain ⟨u, hu, hux⟩ := exists_extremePoint_forall_dist_le hPne hP y
    obtain ⟨v, hv, hvy⟩ := exists_extremePoint_forall_dist_le hQne hQ u
    have huv_mem : (u, v) ∈ V ×ˢ W := mem_product.mpr
      ⟨hP.extremePoints_finite.mem_toFinset.mpr hu, hQ.extremePoints_finite.mem_toFinset.mpr hv⟩
    calc dist x y ≤ dist u y := hux x hx
      _ = dist y u := dist_comm u y
      _ ≤ dist v u := hvy y hy
      _ = dist u v := dist_comm v u
      _ ≤ dist u₀ v₀ := hmax (u, v) huv_mem
  have hbdd1 : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ Q, r = dist x y} := ⟨dist u₀ v₀, fun r hr ↦ by
    rcases hr with ⟨x, hx, y, hy, rfl⟩; exact hub_pts x hx y hy⟩
  have hbdd2 : BddAbove {r : ℝ | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ, r = dist u v} :=
    ⟨dist u₀ v₀, fun r hr ↦ by
      rcases hr with ⟨u, hu, v, hv, rfl⟩
      exact hub_pts u (extremePoints_subset hu) v (extremePoints_subset hv)⟩
  have hS1 : sSup {r : ℝ | ∃ x ∈ P, ∃ y ∈ Q, r = dist x y} = dist u₀ v₀ :=
    le_antisymm (csSup_le ⟨dist u₀ v₀, u₀, extremePoints_subset hu₀, v₀,
        extremePoints_subset hv₀, rfl⟩ fun r hr ↦ by
          rcases hr with ⟨x, hx, y, hy, rfl⟩; exact hub_pts x hx y hy)
      (le_csSup hbdd1 ⟨u₀, extremePoints_subset hu₀, v₀, extremePoints_subset hv₀, rfl⟩)
  have hS2 : sSup {r : ℝ | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ Q.extremePoints ℝ, r = dist u v} =
      dist u₀ v₀ :=
    le_antisymm (csSup_le ⟨dist u₀ v₀, u₀, hu₀, v₀, hv₀, rfl⟩ fun r hr ↦ by
        rcases hr with ⟨u, hu, v, hv, rfl⟩
        exact hub_pts u (extremePoints_subset hu) v (extremePoints_subset hv))
      (le_csSup hbdd2 ⟨u₀, hu₀, v₀, hv₀, rfl⟩)
  exact ⟨hS1.trans hS2.symm, u₀, hu₀, v₀, hv₀, hS1⟩

/-- **Remark 9 (`main.tex:299-301`)**: The diameter of a nonempty convex polytope `P` equals the
supremum of distances between pairs of extreme points of `P`, and is attained at a pair of extreme
points. -/
theorem diam_polytope_eq_extremePoints {P : Set E} (hPne : P.Nonempty) (hP : Convex.IsPolytope P) :
    Metric.diam P =
        sSup {r : ℝ | ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, r = dist u v} ∧
      ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ P.extremePoints ℝ, Metric.diam P = dist u v := by
  obtain ⟨heq, u, hu, v, hv, hsup⟩ := sSup_dist_polytope_eq_extremePoints hPne hP hPne hP
  have hbdd : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ P, r = dist x y} :=
    ⟨Metric.diam P, fun r hr ↦ by
      rcases hr with ⟨x, hx, y, hy, rfl⟩; exact Metric.dist_le_diam_of_mem hP.isBounded hx hy⟩
  have hle : Metric.diam P ≤ dist u v :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ by
      rw [← hsup]; exact le_csSup hbdd ⟨x, hx, y, hy, rfl⟩
  have hge : dist u v ≤ Metric.diam P :=
    Metric.dist_le_diam_of_mem hP.isBounded (extremePoints_subset hu) (extremePoints_subset hv)
  have hdiam : Metric.diam P = dist u v := le_antisymm hle hge
  exact ⟨hdiam.trans (hsup.symm.trans heq), u, hu, v, hv, hdiam⟩

end PolytopeExtrema

/-- **Remark 9 (`main.tex:299-301`)**: `ccmleSensitivity` reduces to pairwise distances between
vertices of `ccmleSlicePolytope` and vertices of the `|S|` polytopes `augmentedSlicePolytope`,
and attains its value at a pair of vertices. -/
theorem ccmleSensitivity_eq_extremePoints [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleSensitivity σ α ε T s a t =
        sSup {r : ℝ | ∃ s' : S, ∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
          ∃ v ∈ (augmentedSlicePolytope σ α ε T s a s' t).extremePoints ℝ, r = dist u v} ∧
      ∃ s' : S, ∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
        ∃ v ∈ (augmentedSlicePolytope σ α ε T s a s' t).extremePoints ℝ,
          ccmleSensitivity σ α ε T s a t = dist u v := by
  let P := ccmleSlicePolytope σ α ε T s a t
  let Q : S → Set (EuclideanSpace ℝ S) := fun s' ↦ augmentedSlicePolytope σ α ε T s a s' t
  have hPne := ccmleSlicePolytope_nonempty σ α hε T s a t
  have hPpoly := isPolytope_ccmleSlicePolytope σ α hε T s a t
  have hex : ∀ s' : S, ∃ u ∈ P.extremePoints ℝ, ∃ v ∈ (Q s').extremePoints ℝ,
      ∀ x ∈ P, ∀ y ∈ Q s', dist x y ≤ dist u v := fun s' ↦ by
    obtain ⟨_, u, hu, v, hv, hsup⟩ := sSup_dist_polytope_eq_extremePoints hPne hPpoly
      (augmentedSlicePolytope_nonempty σ α hε T s a s' t)
      (isPolytope_augmentedSlicePolytope σ α hε T s a s' t)
    have hbdd : BddAbove {r : ℝ | ∃ x ∈ P, ∃ y ∈ Q s', r = dist x y} :=
      ⟨Real.sqrt 2, fun r hr ↦ by
        rcases hr with ⟨x', hx', y', hy', rfl⟩
        exact dist_le_sqrt_two_of_simplex (mem_ccmleSlicePolytope_simplex hx').1
          (mem_ccmleSlicePolytope_simplex hx').2 (mem_augmentedSlicePolytope_simplex hy').1
          (mem_augmentedSlicePolytope_simplex hy').2⟩
    refine ⟨u, hu, v, hv, fun x hx y hy ↦ ?_⟩
    rw [← hsup]
    exact le_csSup hbdd ⟨x, hx, y, hy, rfl⟩
  choose u hu v hv hub using hex
  obtain ⟨s₀, -, hs₀_max⟩ := Finset.univ.exists_max_image (fun s' ↦ dist (u s') (v s'))
    Finset.univ_nonempty
  have hbound : ∀ s' x, x ∈ P → ∀ y ∈ Q s', dist x y ≤ dist (u s₀) (v s₀) :=
    fun s' x hx y hy ↦ (hub s' x hx y hy).trans (hs₀_max s' (Finset.mem_univ s'))
  have hsens : ccmleSensitivity σ α ε T s a t = dist (u s₀) (v s₀) := by
    rw [ccmleSensitivity_def]
    refine le_antisymm (csSup_le ⟨dist (u s₀) (v s₀), s₀, u s₀, extremePoints_subset (hu s₀),
        v s₀, extremePoints_subset (hv s₀), rfl⟩ fun r hr ↦ ?_)
      (le_csSup ⟨dist (u s₀) (v s₀), fun r hr ↦ ?_⟩ ⟨s₀, u s₀, extremePoints_subset (hu s₀),
        v s₀, extremePoints_subset (hv s₀), rfl⟩)
    · rcases hr with ⟨s', x, hx, y, hy, rfl⟩; exact hbound s' x hx y hy
    · rcases hr with ⟨s', x, hx, y, hy, rfl⟩; exact hbound s' x hx y hy
  have hvert : sSup {r : ℝ | ∃ s' : S, ∃ u ∈ P.extremePoints ℝ,
      ∃ v ∈ (Q s').extremePoints ℝ, r = dist u v} = dist (u s₀) (v s₀) := by
    refine le_antisymm (csSup_le ⟨dist (u s₀) (v s₀), s₀, u s₀, hu s₀, v s₀, hv s₀, rfl⟩
        fun r hr ↦ ?_)
      (le_csSup ⟨dist (u s₀) (v s₀), fun r hr ↦ ?_⟩ ⟨s₀, u s₀, hu s₀, v s₀, hv s₀, rfl⟩)
    · rcases hr with ⟨s', u', hu', v', hv', rfl⟩
      exact hbound s' u' (extremePoints_subset hu') v' (extremePoints_subset hv')
    · rcases hr with ⟨s', u', hu', v', hv', rfl⟩
      exact hbound s' u' (extremePoints_subset hu') v' (extremePoints_subset hv')
  exact ⟨hsens.trans hvert.symm, s₀, u s₀, hu s₀, v s₀, hv s₀, hsens⟩

/-- **Remark 9 (`main.tex:299-301`)**: `ccmleUncertainty σ α ε T s a t` equals the maximum of
pairwise vertex distances over `1 + |S|` polytopes and is attained at a pair of vertices. -/
theorem ccmleUncertainty_eq_extremePoints [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleUncertainty σ α ε T s a t =
        max (sSup {r : ℝ | ∃ s' : S, ∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
              ∃ v ∈ (augmentedSlicePolytope σ α ε T s a s' t).extremePoints ℝ, r = dist u v})
          (sSup {r : ℝ | ∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
              ∃ v ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ, r = dist u v}) ∧
      ((∃ s' : S, ∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
          ∃ v ∈ (augmentedSlicePolytope σ α ε T s a s' t).extremePoints ℝ,
            ccmleUncertainty σ α ε T s a t = dist u v) ∨
        (∃ u ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
          ∃ v ∈ (ccmleSlicePolytope σ α ε T s a t).extremePoints ℝ,
            ccmleUncertainty σ α ε T s a t = dist u v)) := by
  obtain ⟨hsens_eq, s₀, u₁, hu₁, v₁, hv₁, hsens_att⟩ :=
    ccmleSensitivity_eq_extremePoints σ α hε T s a t
  obtain ⟨hdiam_eq, u₂, hu₂, v₂, hv₂, hdiam_att⟩ :=
    diam_polytope_eq_extremePoints (ccmleSlicePolytope_nonempty σ α hε T s a t)
      (isPolytope_ccmleSlicePolytope σ α hε T s a t)
  rw [ccmleUncertainty_def]
  refine ⟨by rw [hsens_eq, hdiam_eq], ?_⟩
  rcases le_total (ccmleSensitivity σ α ε T s a t)
      (Metric.diam (ccmleSlicePolytope σ α ε T s a t)) with hle | hge
  · right; exact ⟨u₂, hu₂, v₂, hv₂, by rw [max_eq_right hle, hdiam_att]⟩
  · left; exact ⟨s₀, u₁, hu₁, v₁, hv₁, by rw [max_eq_left hge, hsens_att]⟩

end SimplexAndRemark7

/-! ### Theorem 10: Uncertainty Bounds in the Time-Invariant Regime (`ε_t = 0`) -/

section ZeroDriftUncertainty

variable {S A : Type*}

private lemma ccmleUncertainty_zero_drift_subsingleton [Fintype S] [Subsingleton S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleUncertainty σ α ε T s a t = 0 := by
  let u : EuclideanSpace ℝ S := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hP_sub : ∀ x ∈ ccmleSlicePolytope σ α ε T s a t, x = u := fun x hx ↦ by
    have hx1 := (mem_ccmleSlicePolytope_simplex hx).2
    rw [Fintype.sum_subsingleton _ s] at hx1
    ext s'; simp [u, Subsingleton.elim s' s, hx1]
  have hQ_sub : ∀ s' y, y ∈ augmentedSlicePolytope σ α ε T s a s' t → y = u := fun s' y hy ↦ by
    have hy1 := (mem_augmentedSlicePolytope_simplex hy).2
    rw [Fintype.sum_subsingleton _ s] at hy1
    ext s''; simp [u, Subsingleton.elim s'' s, hy1]
  have hdiam0 : Metric.diam (ccmleSlicePolytope σ α ε T s a t) = 0 :=
    le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy ↦ by
      rw [hP_sub x hx, hP_sub y hy, dist_self]) Metric.diam_nonneg
  have hsens0 : ccmleSensitivity σ α ε T s a t = 0 := by
    rw [ccmleSensitivity_def]
    have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ (hε k).symm.le
    obtain ⟨x₀, hx₀⟩ := ccmleSlicePolytope_nonempty σ α hε_nn T s a t
    obtain ⟨y₀, hy₀⟩ := augmentedSlicePolytope_nonempty σ α hε_nn T s a s t
    refine le_antisymm (csSup_le ⟨0, s, x₀, hx₀, y₀, hy₀, by
        rw [hP_sub x₀ hx₀, hQ_sub s y₀ hy₀, dist_self]⟩ fun r hr ↦ ?_)
      (le_csSup ⟨0, fun r hr ↦ ?_⟩ ⟨s, x₀, hx₀, y₀, hy₀, by
        rw [hP_sub x₀ hx₀, hQ_sub s y₀ hy₀, dist_self]⟩)
    · rcases hr with ⟨s', x, hx, y, hy, rfl⟩; rw [hP_sub x hx, hQ_sub s' y hy, dist_self]
    · rcases hr with ⟨s', x, hx, y, hy, rfl⟩; rw [hP_sub x hx, hQ_sub s' y hy, dist_self]
  rw [ccmleUncertainty_def, hsens0, hdiam0, max_self]

private lemma ccmleUncertainty_zero_drift_visitCount_zero [Fintype S]
    (hS2 : 2 ≤ Fintype.card S) (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0)
    (T : ℕ) (s : S) (a : A) (t : Fin (T + 1)) (hvis0 : visitCount σ α T s a = 0) :
    ccmleUncertainty σ α ε T s a t = Real.sqrt 2 := by
  classical
  have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ (hε k).symm.le
  have _ : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s₁, s₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
  let e₁ : S → ℝ := fun s' ↦ if s' = s₁ then 1 else 0
  let e₂ : S → ℝ := fun s' ↦ if s' = s₂ then 1 else 0
  have he₁_nn : ∀ s', 0 ≤ e₁ s' := fun s' ↦ by dsimp [e₁]; split_ifs <;> norm_num
  have he₂_nn : ∀ s', 0 ≤ e₂ s' := fun s' ↦ by dsimp [e₂]; split_ifs <;> norm_num
  obtain ⟨P₁, hP₁, hP₁_eq⟩ := exists_extendedCCMLE_of_zero_drift_visitCount_zero σ α hε T s a hvis0
    he₁_nn (by simp [e₁])
  obtain ⟨P₂, hP₂, hP₂_eq⟩ := exists_extendedCCMLE_of_zero_drift_visitCount_zero σ α hε T s a hvis0
    he₂_nn (by simp [e₂])
  have hx₁ : WithLp.toLp 2 e₁ ∈ ccmleSlicePolytope σ α ε T s a t :=
    mem_ccmleSlicePolytope_iff.mpr ⟨P₁, hP₁, by ext s'; simp [hP₁_eq t s']⟩
  have hx₂ : WithLp.toLp 2 e₂ ∈ ccmleSlicePolytope σ α ε T s a t :=
    mem_ccmleSlicePolytope_iff.mpr ⟨P₂, hP₂, by ext s'; simp [hP₂_eq t s']⟩
  have hdist : dist (WithLp.toLp 2 e₁) (WithLp.toLp 2 e₂) = Real.sqrt 2 := by
    rw [EuclideanSpace.dist_eq]
    have hsum : (∑ s' : S, dist ((WithLp.toLp 2 e₁) s') ((WithLp.toLp 2 e₂) s') ^ 2) = 2 := by
      have hterm : ∀ s' : S, dist ((WithLp.toLp 2 e₁) s') ((WithLp.toLp 2 e₂) s') ^ 2 =
          e₁ s' ^ 2 + e₂ s' ^ 2 := fun s' ↦ by
        change dist (e₁ s') (e₂ s') ^ 2 = e₁ s' ^ 2 + e₂ s' ^ 2
        rw [Real.dist_eq, sq_abs]
        by_cases h1 : s' = s₁ <;> by_cases h2 : s' = s₂
        · exact False.elim (hne (h1.symm.trans h2))
        · simp [e₁, e₂, h1, hne]
        · simp [e₁, e₂, h2, hne.symm]
        · simp [e₁, e₂, h1, h2]
      have hsq₁ : ∑ s' : S, e₁ s' ^ 2 = 1 := by simp [e₁]
      have hsq₂ : ∑ s' : S, e₂ s' ^ 2 = 1 := by simp [e₂]
      simp_rw [hterm, Finset.sum_add_distrib, hsq₁, hsq₂]; norm_num
    rw [hsum]
  have hdiam_ge : Real.sqrt 2 ≤ Metric.diam (ccmleSlicePolytope σ α ε T s a t) := by
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem
      (isPolytope_ccmleSlicePolytope σ α hε_nn T s a t).isBounded hx₁ hx₂
  refine le_antisymm (ccmleUncertainty_le_sqrt_two σ α ε T s a t) ?_
  rw [ccmleUncertainty_def]; exact le_max_of_le_right hdiam_ge

/-- **Theorem 10 (`\label{next}`, `main.tex:305-308`)**: Under zero drift (`ε_t = 0`), for all
`T : ℕ`, `t ≤ T`, `s : S`, and `a : A`:
`√(1 - 1 / |S|) / (1 + #(s, a)) ≤ U^t_{σ, α}(s, a) ≤ √2 / (1 + #(s, a))`. -/
theorem ccmleUncertainty_zero_drift_bounds [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0)
    (T : ℕ) (t : Fin (T + 1)) (s : S) (a : A) :
    Real.sqrt (1 - 1 / (Fintype.card S : ℝ)) / (1 + (visitCount σ α T s a : ℝ)) ≤
        ccmleUncertainty σ α ε T s a t ∧
      ccmleUncertainty σ α ε T s a t ≤
        Real.sqrt 2 / (1 + (visitCount σ α T s a : ℝ)) := by
  classical
  by_cases hS1 : Fintype.card S = 1
  · have _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp hS1.le
    rw [ccmleUncertainty_zero_drift_subsingleton σ α hε T s a t]
    exact ⟨by rw [hS1]; simp, by positivity⟩
  · have hS2 : 2 ≤ Fintype.card S := by have := Fintype.card_pos (α := S); omega
    have hcard_pos : (0 : ℝ) < Fintype.card S := by positivity
    by_cases hvis0 : visitCount σ α T s a = 0
    · rw [ccmleUncertainty_zero_drift_visitCount_zero hS2 σ α hε T s a t hvis0,
        hvis0, Nat.cast_zero, add_zero, div_one, div_one]
      refine ⟨Real.sqrt_le_sqrt ?_, le_rfl⟩
      linarith [div_nonneg zero_le_one hcard_pos.le]
    · have hvis : 0 < visitCount σ α T s a := Nat.pos_of_ne_zero hvis0
      have hε_nn : ∀ k, 0 ≤ ε k := fun k ↦ (hε k).symm.le
      let N : ℕ := visitCount σ α T s a
      let c : S → ℕ := transCount σ α T s a
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hvis
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have hsum_c : ∑ x : S, (c x : ℝ) = (N : ℝ) := by
        exact_mod_cast sum_transCount_eq_visitCount σ α T s a
      let xEmp : EuclideanSpace ℝ S := WithLp.toLp 2 (fun s'' ↦ (c s'' : ℝ) / (N : ℝ))
      let yEmp : S → EuclideanSpace ℝ S := fun s' ↦
        WithLp.toLp 2 (fun s'' ↦
          ((c s'' + if s'' = s' then 1 else 0 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      have hx_mem : ∀ x ∈ ccmleSlicePolytope σ α ε T s a t, x = xEmp := fun x hx ↦ by
        obtain ⟨Ptilde, hExt, rfl⟩ := mem_ccmleSlicePolytope_iff.mp hx
        ext s''; exact (extendedCCMLE_eq_empirical_of_zero_drift hε hExt).2 s a hvis s'' t
      have hy_mem : ∀ s' y, y ∈ augmentedSlicePolytope σ α ε T s a s' t → y = yEmp s' :=
        fun s' y hy ↦ by
          obtain ⟨Ptilde, hAug, rfl⟩ := mem_augmentedSlicePolytope_iff.mp hy
          ext s''; exact (augmentedCCMLE_eq_empirical_of_zero_drift hε hAug).2 t s''
      have hdiam0 : Metric.diam (ccmleSlicePolytope σ α ε T s a t) = 0 :=
        le_antisymm (Metric.diam_le_of_forall_dist_le le_rfl fun x hx y hy ↦ by
          rw [hx_mem x hx, hx_mem y hy, dist_self]) Metric.diam_nonneg
      have hxEmp_mem : xEmp ∈ ccmleSlicePolytope σ α ε T s a t := by
        obtain ⟨x₀, hx₀⟩ := ccmleSlicePolytope_nonempty σ α hε_nn T s a t
        rwa [hx_mem x₀ hx₀] at hx₀
      have hyEmp_mem : ∀ s' : S, yEmp s' ∈ augmentedSlicePolytope σ α ε T s a s' t := fun s' ↦ by
        obtain ⟨y₀, hy₀⟩ := augmentedSlicePolytope_nonempty σ α hε_nn T s a s' t
        rwa [hy_mem s' y₀ hy₀] at hy₀
      have hdist_eq : ∀ s' : S, dist xEmp (yEmp s') =
          Real.sqrt ((∑ s'' ∈ Finset.univ.erase s', (c s'' : ℝ) ^ 2) +
            ((N : ℝ) - (c s' : ℝ)) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1)) := fun s' ↦ by
        rw [EuclideanSpace.dist_eq]
        have hsum_sq : (∑ s'' : S, dist (xEmp s'') (yEmp s' s'') ^ 2) =
            ((∑ s'' ∈ Finset.univ.erase s', (c s'' : ℝ) ^ 2) + ((N : ℝ) - (c s' : ℝ)) ^ 2) /
              ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s')]
          have hs'_term : dist (xEmp s') (yEmp s' s') ^ 2 =
              ((N : ℝ) - (c s' : ℝ)) ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 := by
            change dist ((c s' : ℝ) / (N : ℝ))
              (((c s' + if s' = s' then 1 else 0 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 = _
            simp only [Real.dist_eq, sq_abs, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            field_simp [hN_pos.ne', hN1_pos.ne']; ring
          have her_term : ∀ s'' ∈ Finset.univ.erase s', dist (xEmp s'') (yEmp s' s'') ^ 2 =
              (c s'' : ℝ) ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) ^ 2 := fun s'' hs'' ↦ by
            have hne : s'' ≠ s' := (Finset.mem_erase.mp hs'').1
            change dist ((c s'' : ℝ) / (N : ℝ))
              (((c s'' + if s'' = s' then 1 else 0 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ^ 2 = _
            simp only [Real.dist_eq, sq_abs, hne, ↓reduceIte, add_zero, Nat.cast_add, Nat.cast_one]
            field_simp [hN_pos.ne', hN1_pos.ne']; ring
          rw [hs'_term, Finset.sum_congr rfl her_term, ← Finset.sum_div]; ring
        rw [hsum_sq, Real.sqrt_div (by positivity), Real.sqrt_sq (mul_pos hN_pos hN1_pos).le]
      have hsens_eq_max : ∀ s' : S, dist xEmp (yEmp s') ≤ ccmleSensitivity σ α ε T s a t := by
        intro s'; rw [ccmleSensitivity_def]
        refine le_csSup ⟨Real.sqrt 2, fun r hr ↦ ?_⟩
          ⟨s', xEmp, hxEmp_mem, yEmp s', hyEmp_mem s', rfl⟩
        rcases hr with ⟨s'', x, hx, y, hy, rfl⟩
        exact dist_le_sqrt_two_of_simplex (mem_ccmleSlicePolytope_simplex hx).1
          (mem_ccmleSlicePolytope_simplex hx).2 (mem_augmentedSlicePolytope_simplex hy).1
          (mem_augmentedSlicePolytope_simplex hy).2
      have hupper_pt : ∀ s' : S,
          dist xEmp (yEmp s') ≤ Real.sqrt 2 / (1 + (N : ℝ)) := fun s' ↦ by
        rw [hdist_eq s']
        have hc_le : (c s' : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast transCount_le_visitCount σ α T s a s'
        have hsum_er_sq : ∑ s'' ∈ Finset.univ.erase s', (c s'' : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans ?_
          have hle_sum : ∑ s'' ∈ Finset.univ.erase s', (c s'' : ℝ) ≤ (N : ℝ) := by
            rw [← hsum_c]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s' Finset.univ)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hle_sum 2
        have hdiff_sq : ((N : ℝ) - (c s' : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (c s')]
        have hnum : Real.sqrt ((∑ s'' ∈ Finset.univ.erase s', (c s'' : ℝ) ^ 2) +
            ((N : ℝ) - (c s' : ℝ)) ^ 2) ≤ (N : ℝ) * Real.sqrt 2 := by
          calc Real.sqrt _ ≤ Real.sqrt ((N : ℝ) ^ 2 * 2) := Real.sqrt_le_sqrt (by linarith)
            _ = (N : ℝ) * Real.sqrt 2 := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
        calc Real.sqrt _ / ((N : ℝ) * ((N : ℝ) + 1))
            ≤ ((N : ℝ) * Real.sqrt 2) / ((N : ℝ) * ((N : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (mul_pos hN_pos hN1_pos).le
          _ = Real.sqrt 2 / (1 + (N : ℝ)) := by field_simp [hN_pos.ne']; ring
      have hsens_le : ccmleSensitivity σ α ε T s a t ≤ Real.sqrt 2 / (1 + (N : ℝ)) := by
        rw [ccmleSensitivity_def]
        refine csSup_le ⟨dist xEmp (yEmp s), s, xEmp, hxEmp_mem, yEmp s, hyEmp_mem s, rfl⟩
          fun r hr ↦ ?_
        rcases hr with ⟨s', x, hx, y, hy, rfl⟩
        rw [hx_mem x hx, hy_mem s' y hy]; exact hupper_pt s'
      obtain ⟨s₀, -, hs₀_min⟩ := Finset.univ.exists_min_image c Finset.univ_nonempty
      have hc_avg : (Fintype.card S : ℝ) * (c s₀ : ℝ) ≤ (N : ℝ) := by
        have hle : ∑ x : S, (c s₀ : ℝ) ≤ ∑ x : S, (c x : ℝ) :=
          Finset.sum_le_sum fun x _ ↦ by exact_mod_cast hs₀_min x (Finset.mem_univ x)
        simpa [Finset.sum_const, nsmul_eq_mul, hsum_c] using hle
      have hcard_sub_pos : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS2
        linarith
      have her_sum : ∑ s'' ∈ Finset.univ.erase s₀, (c s'' : ℝ) = (N : ℝ) - (c s₀ : ℝ) := by
        have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ (c x : ℝ)) (Finset.mem_univ s₀)
        linarith [hsum_c]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase s₀) (f := fun x ↦ (c x : ℝ))
      rw [her_sum, Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card S), Nat.cast_one] at hcs
      have hsq_er_ge : ((N : ℝ) - (c s₀ : ℝ)) ^ 2 / ((Fintype.card S : ℝ) - 1) ≤
          ∑ s'' ∈ Finset.univ.erase s₀, (c s'' : ℝ) ^ 2 :=
        (div_le_iff₀ hcard_sub_pos).mpr (by linarith)
      have hdiff_ge : (N : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ) ≤
          (N : ℝ) - (c s₀ : ℝ) := (div_le_iff₀ hcard_pos).mpr (by linarith)
      have hlow_num : (N : ℝ) ^ 2 * (1 - 1 / (Fintype.card S : ℝ)) ≤
          (∑ s'' ∈ Finset.univ.erase s₀, (c s'' : ℝ) ^ 2) + ((N : ℝ) - (c s₀ : ℝ)) ^ 2 := by
        have hcomb :
            ((N : ℝ) - (c s₀ : ℝ)) ^ 2 * ((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) ≤
              (∑ s'' ∈ Finset.univ.erase s₀, (c s'' : ℝ) ^ 2) + ((N : ℝ) - (c s₀ : ℝ)) ^ 2 := by
          have heq :
              ((N : ℝ) - (c s₀ : ℝ)) ^ 2 * ((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) =
                ((N : ℝ) - (c s₀ : ℝ)) ^ 2 / ((Fintype.card S : ℝ) - 1) +
                  ((N : ℝ) - (c s₀ : ℝ)) ^ 2 := by field_simp [hcard_sub_pos.ne']; ring
          linarith
        have hsq_diff := pow_le_pow_left₀ (div_nonneg (mul_nonneg hN_pos.le hcard_sub_pos.le)
          hcard_pos.le) hdiff_ge 2
        have hid : ((N : ℝ) * ((Fintype.card S : ℝ) - 1) / (Fintype.card S : ℝ)) ^ 2 *
            ((Fintype.card S : ℝ) / ((Fintype.card S : ℝ) - 1)) =
            (N : ℝ) ^ 2 * (1 - 1 / (Fintype.card S : ℝ)) := by
          field_simp [hcard_pos.ne', hcard_sub_pos.ne']
        nlinarith [div_pos hcard_pos hcard_sub_pos]
      have hlower_pt : Real.sqrt (1 - 1 / (Fintype.card S : ℝ)) / (1 + (N : ℝ)) ≤
          dist xEmp (yEmp s₀) := by
        rw [hdist_eq s₀]
        have hsqrt_le : (N : ℝ) * Real.sqrt (1 - 1 / (Fintype.card S : ℝ)) ≤
            Real.sqrt ((∑ s'' ∈ Finset.univ.erase s₀, (c s'' : ℝ) ^ 2) +
              ((N : ℝ) - (c s₀ : ℝ)) ^ 2) := by
          calc (N : ℝ) * Real.sqrt (1 - 1 / (Fintype.card S : ℝ))
              = Real.sqrt ((N : ℝ) ^ 2) * Real.sqrt (1 - 1 / (Fintype.card S : ℝ)) := by
                  rw [Real.sqrt_sq hN_pos.le]
            _ = Real.sqrt ((N : ℝ) ^ 2 * (1 - 1 / (Fintype.card S : ℝ))) :=
                  (Real.sqrt_mul (sq_nonneg _) (1 - 1 / (Fintype.card S : ℝ))).symm
            _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hlow_num
        calc Real.sqrt (1 - 1 / (Fintype.card S : ℝ)) / (1 + (N : ℝ))
            = ((N : ℝ) * Real.sqrt (1 - 1 / (Fintype.card S : ℝ))) /
                ((N : ℝ) * ((N : ℝ) + 1)) := by field_simp [hN_pos.ne']; ring
          _ ≤ Real.sqrt _ / ((N : ℝ) * ((N : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hsqrt_le (mul_pos hN_pos hN1_pos).le
      rw [ccmleUncertainty_def, hdiam0]
      exact ⟨(hlower_pt.trans (hsens_eq_max s₀)).trans (le_max_left _ _),
        max_le hsens_le (by positivity)⟩

end ZeroDriftUncertainty

/-! ### Non-vacuity Witness with Positive Visits and Non-Zero Drift -/

section NonVacuity

/-- Intended-domain non-vacuity witness on `Fin 2`: with `ε_t = 1 / 4 > 0` and `T = 2` along
constant state `0`, state-action pair `(0, ())` has `visitCount = 2 > 0` and strictly positive
`Metric.diam (ccmleSlicePolytope ...)` and `ccmleUncertainty ...` at `t = Fin.last 2`. -/
theorem exists_nonvacuous_uncertainty_drift_fin_two :
    ∃ (σ : ℕ → Fin 2) (α : ℕ → Unit) (ε : ℕ → ℝ) (T : ℕ) (s : Fin 2) (a : Unit)
      (t : Fin (T + 1)),
      (∀ k, 0 < ε k) ∧ 0 < visitCount σ α T s a ∧
      0 < Metric.diam (ccmleSlicePolytope σ α ε T s a t) ∧
      0 < ccmleUncertainty σ α ε T s a t := by
  let σ : ℕ → Fin 2 := fun _ ↦ 0
  let α : ℕ → Unit := fun _ ↦ ()
  let ε : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let P₁ : Fin 2 → Unit → Fin 2 → Fin 3 → ℝ := fun _ _ s' _ ↦ if s' = 0 then 1 else 0
  let P₂ : Fin 2 → Unit → Fin 2 → Fin 3 → ℝ := fun _ _ s' τ ↦
    if τ = Fin.last 2 then (if s' = 0 then 3 / 4 else 1 / 4) else (if s' = 0 then 1 else 0)
  have hP₁_feas : IsCCMLEExtendedFeasible ε 2 P₁ :=
    isCCMLEExtendedFeasible_iff.mpr (isCCMLEFeasible_iff.mpr
      ⟨fun _ _ s' _ ↦ by dsimp [P₁]; split_ifs <;> norm_num,
       fun _ _ _ ↦ by simp [P₁], fun _ _ s' _ _ ↦ by dsimp [P₁, ε]; split_ifs <;> norm_num⟩)
  have hP₂_feas : IsCCMLEExtendedFeasible ε 2 P₂ :=
    isCCMLEExtendedFeasible_iff.mpr (isCCMLEFeasible_iff.mpr
      ⟨fun _ _ s' τ ↦ by dsimp [P₂]; split_ifs <;> norm_num,
       fun _ _ τ ↦ by dsimp [P₂]; by_cases hτ : τ = Fin.last 2 <;> simp [hτ] <;> norm_num,
       fun _ _ s' k hk ↦ by
         dsimp [P₂, ε]
         have hk01 : k = 0 ∨ k = 1 := by omega
         rcases hk01 with rfl | rfl <;> fin_cases s' <;> norm_num⟩)
  have hQ_nn : ∀ Q : Fin 2 → Unit → Fin 2 → Fin 3 → ℝ, IsCCMLEExtendedFeasible ε 2 Q →
      0 ≤ negLogLikelihood σ α 2 (restrictFinSucc 2 Q) := fun Q hQ ↦ by
    rw [negLogLikelihood_def]
    refine Finset.sum_nonneg fun τ _ ↦ ?_
    rw [restrictFinSucc_apply]
    exact EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr
      (ENNReal.ofReal_le_one.mpr ((isCCMLEExtendedFeasible_iff.mp hQ).le_one _ _ _ _)))
  have h0₁ : negLogLikelihood σ α 2 (restrictFinSucc 2 P₁) = 0 := by
    rw [negLogLikelihood_def, Fin.sum_univ_two]; simp [σ, α, P₁, restrictFinSucc_apply]
  have h0₂ : negLogLikelihood σ α 2 (restrictFinSucc 2 P₂) = 0 := by
    rw [negLogLikelihood_def, Fin.sum_univ_two]; simp [σ, α, P₂, restrictFinSucc_apply]
  have hExt₁ : IsExtendedCCMLE σ α ε 2 P₁ :=
    isExtendedCCMLE_iff.mpr ⟨hP₁_feas, fun Q hQ ↦ h0₁ ▸ hQ_nn Q hQ⟩
  have hExt₂ : IsExtendedCCMLE σ α ε 2 P₂ :=
    isExtendedCCMLE_iff.mpr ⟨hP₂_feas, fun Q hQ ↦ h0₂ ▸ hQ_nn Q hQ⟩
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun s' ↦ P₁ 0 () s' (Fin.last 2))
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun s' ↦ P₂ 0 () s' (Fin.last 2))
  have hx₁ : x₁ ∈ ccmleSlicePolytope σ α ε 2 0 () (Fin.last 2) :=
    mem_ccmleSlicePolytope_iff.mpr ⟨P₁, hExt₁, rfl⟩
  have hx₂ : x₂ ∈ ccmleSlicePolytope σ α ε 2 0 () (Fin.last 2) :=
    mem_ccmleSlicePolytope_iff.mpr ⟨P₂, hExt₂, rfl⟩
  have hdist_pos : 0 < dist x₁ x₂ := by
    rw [dist_pos]; intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp only [x₁, x₂, P₁, P₂, ↓reduceIte] at h0
    norm_num at h0
  have hdiam_pos : 0 < Metric.diam (ccmleSlicePolytope σ α ε 2 0 () (Fin.last 2)) :=
    hdist_pos.trans_le (Metric.dist_le_diam_of_mem
      (isPolytope_ccmleSlicePolytope σ α (fun _ ↦ by norm_num : ∀ k, 0 ≤ ε k)
        2 0 () (Fin.last 2)).isBounded hx₁ hx₂)
  refine ⟨σ, α, ε, 2, 0, (), Fin.last 2, fun _ ↦ by norm_num [ε], ?_, hdiam_pos,
    hdiam_pos.trans_le (by rw [ccmleUncertainty_def]; exact le_max_right _ _)⟩
  rw [visitCount_eq_card_filter]; decide

end NonVacuity

end Papers.arxiv_1911_12976

end
