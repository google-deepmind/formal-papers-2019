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

public import Papers.arxiv_1911_12976.UncertaintyDefs
import Mathlib.Topology.Order.Compact

/-!
# Change-Conscious Maximum Likelihood Estimation: Attainment, Time-Invariant Case, and Exact Drift

Properties of Change-Conscious Maximum Likelihood Estimation (CCMLE) for *Learning and Planning for
Time-Varying MDPs Using Maximum Likelihood Estimation* (`arXiv:1911.12976v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.IsLikelihoodMaximizer`,
  `Papers.arxiv_1911_12976.negLogLikelihood_eq_neg_log_pathLikelihood`,
  `Papers.arxiv_1911_12976.isCCMLE_iff_isLikelihoodMaximizer`: equivalence of path-likelihood
  maximization and negative log-likelihood minimization.
- `Papers.arxiv_1911_12976.exists_isCCMLE`, `Papers.arxiv_1911_12976.ccmleSet_nonempty`,
  `Papers.arxiv_1911_12976.exists_isExtendedCCMLE`,
  `Papers.arxiv_1911_12976.exists_isAugmentedCCMLE`: compactness, attainment, positivity on
  observed transitions, and restriction/extension bridges.
- `Papers.arxiv_1911_12976.ccmle_eq_empirical_of_zero_drift`,
  `Papers.arxiv_1911_12976.extendedCCMLE_eq_empirical_of_zero_drift`,
  `Papers.arxiv_1911_12976.augmentedCCMLE_eq_empirical_of_zero_drift`,
  `Papers.arxiv_1911_12976.exists_ccmle_ne_zero_of_visitCount_zero`: empirical transition
  frequencies under zero drift when `#(s, a) > 0`, and non-uniqueness when `#(s, a) = 0`.
- `Papers.arxiv_1911_12976.ccmle_eq_one_of_deterministic_after`,
  `Papers.arxiv_1911_12976.ae_ccmle_eq_one_of_deterministic_after`,
  `Papers.arxiv_1911_12976.IsForgetfulCCMLE`,
  `Papers.arxiv_1911_12976.forgetfulCCMLE_eq_one_of_deterministic_after`: finite-time exact
  learning `P̃^{T+1}(s, a, s', T) = 1` after `T ≥ N + 1 / ε` and forgetful-CCMLE agreement.

## Source correspondence

Section 3 (`\label{estim}`, `main.tex:191-217`, Eq. (3)–(4) `\label{ccmle}`);
Proposition 3 (`\label{gener}`, `main.tex:219-222`, proof `main.tex:680-701`); Theorem 5
(`\label{secbig}`, `main.tex:236-239`, proof `main.tex:799-856`); forgetful CCMLE (`main.tex:248`).

## Formalization notes

Proposition 3 (`\label{gener}`, `main.tex:219-222`) writes `P̃^T(s,a,s',*) = #(s,a,s') / #(s,a)`
without excluding `#(s,a) = 0`; when `#(s,a) = 0`, any probability vector on `S` is feasible and
optimal (see `exists_ccmle_ne_zero_of_visitCount_zero` and `README.md`, `## Formalization Notes`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

section LikelihoodAndAttainment

variable {S A : Type*}

private lemma neg_sum_ennreal_log_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, -ENNReal.log (ENNReal.ofReal (f i))) =
      -ENNReal.log (ENNReal.ofReal (∏ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ih (fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ENNReal.ofReal_mul (hf a (mem_insert_self a s)), ENNReal.log_mul_add,
      EReal.neg_add (Or.inr (ENNReal.log_eq_top_iff.not.mpr ENNReal.ofReal_ne_top))
        (Or.inl (ENNReal.log_eq_top_iff.not.mpr ENNReal.ofReal_ne_top)), sub_eq_add_neg]

/-- Negative log-likelihood equals `-ENNReal.log` of `pathLikelihood` on nonnegative entries. -/
theorem negLogLikelihood_eq_neg_log_pathLikelihood (σ : ℕ → S) (α : ℕ → A) (T : ℕ)
    (Ptilde : S → A → S → Fin T → ℝ)
    (hnonneg : ∀ t : Fin T, 0 ≤ Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t) :
    negLogLikelihood σ α T Ptilde =
      -ENNReal.log (ENNReal.ofReal (pathLikelihood σ α T Ptilde)) := by
  rw [negLogLikelihood_def, pathLikelihood_def]
  exact neg_sum_ennreal_log_ofReal Finset.univ _ fun t _ ↦ hnonneg t

/-- Augmented negative log-likelihood equals `-ENNReal.log` of the augmented product likelihood. -/
theorem augmentedNegLogLikelihood_eq_neg_log (σ : ℕ → S) (α : ℕ → A) (T : ℕ)
    (s : S) (a : A) (s' : S) (Ptilde : S → A → S → Fin (T + 1) → ℝ)
    (hnonneg : (∀ τ : Fin T, 0 ≤ Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) ∧
      0 ≤ Ptilde s a s' (Fin.last T)) :
    augmentedNegLogLikelihood σ α T s a s' Ptilde = -ENNReal.log (ENNReal.ofReal
      ((∏ τ : Fin T, Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) *
        Ptilde s a s' (Fin.last T))) := by
  rw [augmentedNegLogLikelihood_def, neg_sum_ennreal_log_ofReal Finset.univ _ fun τ _ ↦ hnonneg.1 τ,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun τ _ ↦ hnonneg.1 τ), ENNReal.log_mul_add,
    EReal.neg_add (Or.inr (ENNReal.log_eq_top_iff.not.mpr ENNReal.ofReal_ne_top))
      (Or.inl (ENNReal.log_eq_top_iff.not.mpr ENNReal.ofReal_ne_top)), sub_eq_add_neg]

/-- `P̃` is a constrained path-likelihood maximizer if feasible and maximizing `pathLikelihood`. -/
def IsLikelihoodMaximizer [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin T → ℝ) : Prop :=
  IsCCMLEFeasible ε T Ptilde ∧ ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
    pathLikelihood σ α T Q ≤ pathLikelihood σ α T Ptilde

lemma isLikelihoodMaximizer_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin T → ℝ) : IsLikelihoodMaximizer σ α ε T Ptilde =
      (IsCCMLEFeasible ε T Ptilde ∧ ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
        pathLikelihood σ α T Q ≤ pathLikelihood σ α T Ptilde) := by rfl

@[simp, grind =]
lemma isLikelihoodMaximizer_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin T → ℝ} : IsLikelihoodMaximizer σ α ε T Ptilde ↔
      IsCCMLEFeasible ε T Ptilde ∧ ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
        pathLikelihood σ α T Q ≤ pathLikelihood σ α T Ptilde := Iff.rfl

/-- Minimizing negative log-likelihood is equivalent to maximizing path likelihood. -/
theorem isCCMLE_iff_isLikelihoodMaximizer [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ)
    (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) :
    IsCCMLE σ α ε T Ptilde ↔ IsLikelihoodMaximizer σ α ε T Ptilde := by
  rw [isCCMLE_iff, isLikelihoodMaximizer_iff]
  refine and_congr_right fun hP ↦ forall₂_congr fun Q hQ ↦ ?_
  have hPn : 0 ≤ pathLikelihood σ α T Ptilde := by
    rw [pathLikelihood_def]; exact Finset.prod_nonneg fun t _ ↦ hP.nonneg _ _ _ t
  rw [negLogLikelihood_eq_neg_log_pathLikelihood σ α T Ptilde (fun t ↦ hP.nonneg _ _ _ t),
    negLogLikelihood_eq_neg_log_pathLikelihood σ α T Q (fun t ↦ hQ.nonneg _ _ _ t),
    EReal.neg_le_neg_iff, ENNReal.log_le_log_iff, ENNReal.ofReal_le_ofReal_iff hPn]

/-- The uniform transition table has positive path likelihood and finite negative log-likelihood. -/
theorem negLogLikelihood_uniformCCMLETable_lt_top [Fintype S] [Nonempty S]
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) :
    0 < pathLikelihood σ α T (uniformCCMLETable (S := S) (A := A) T) ∧
      negLogLikelihood σ α T (uniformCCMLETable (S := S) (A := A) T) < ⊤ := by
  have hc : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < pathLikelihood σ α T (uniformCCMLETable (S := S) (A := A) T) := by
    rw [pathLikelihood_def]; exact Finset.prod_pos fun _ _ ↦ by simp [hc]
  refine ⟨hpos, ?_⟩
  rw [negLogLikelihood_eq_neg_log_pathLikelihood σ α T _ (fun _ ↦ by simp [hc.le]),
    ENNReal.log_ofReal_of_pos hpos]; exact EReal.coe_lt_top _

/-- The set of feasible CCMLE transition tables on `Fin T` is compact in the product topology. -/
theorem isCompact_isCCMLEFeasible [Fintype S] (ε : ℕ → ℝ) (T : ℕ) :
    IsCompact {Ptilde : S → A → S → Fin T → ℝ | IsCCMLEFeasible ε T Ptilde} := by
  refine isCompact_Icc.of_isClosed_subset ?_ fun Ptilde hP ↦ ⟨hP.nonneg, hP.le_one⟩
  simp only [isCCMLEFeasible_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const))

/-- When `S` is nonempty and `ε ≥ 0`, there exists a CCMLE at horizon `T`. -/
theorem exists_isCCMLE [Fintype S] [Nonempty S] (σ : ℕ → S) (α : ℕ → A)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    ∃ Ptilde : S → A → S → Fin T → ℝ, IsCCMLE σ α ε T Ptilde := by
  have hcont : Continuous (pathLikelihood (S := S) (A := A) σ α T) := by
    rw [funext (pathLikelihood_def σ α T)]; fun_prop
  obtain ⟨Ptilde, hfeas, hmax⟩ := (isCompact_isCCMLEFeasible (S := S) (A := A) ε T).exists_isMaxOn
    ⟨uniformCCMLETable T, isCCMLEFeasible_uniformCCMLETable hε T⟩ hcont.continuousOn
  exact ⟨Ptilde, (isCCMLE_iff_isLikelihoodMaximizer σ α ε T Ptilde).mpr ⟨hfeas, fun _ hQ ↦ hmax hQ⟩⟩

/-- When `S` is nonempty and `ε ≥ 0`, `ccmleSet σ α ε T` is nonempty. -/
theorem ccmleSet_nonempty [Fintype S] [Nonempty S] (σ : ℕ → S) (α : ℕ → A)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) : (ccmleSet σ α ε T).Nonempty :=
  let ⟨Ptilde, hP⟩ := exists_isCCMLE σ α hε T; ⟨Ptilde, mem_ccmleSet_iff.mpr hP⟩

/-- Restricting an extended feasible table on `Fin (T + 1)` to `Fin T` preserves feasibility. -/
lemma IsCCMLEExtendedFeasible.restrict [Fintype S] {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ} (h : IsCCMLEExtendedFeasible ε T Ptilde) :
    IsCCMLEFeasible ε T (restrictFinSucc T Ptilde) := by
  rw [isCCMLEExtendedFeasible_iff] at h
  exact isCCMLEFeasible_iff.mpr ⟨fun _ _ _ _ ↦ by simp [restrictFinSucc_apply, h.nonneg],
    fun s a t ↦ by simp only [restrictFinSucc_apply]; exact h.sum_eq_one s a t.castSucc,
    fun s a s' t ht ↦ by simp only [restrictFinSucc_apply]; exact h.drift s a s' t (by omega)⟩

/-- Extend a `Fin T` table to `Fin (T + 1)` by repeating slice `T - 1` (or uniform if `T = 0`). -/
def extendCCMLETable [Fintype S] (T : ℕ) (P₀ : S → A → S → Fin T → ℝ) :
    S → A → S → Fin (T + 1) → ℝ :=
  match T with
  | 0 => uniformCCMLETable 1
  | k + 1 => fun s a s' t ↦
      if ht : t.1 < k + 1 then P₀ s a s' ⟨t.1, ht⟩ else P₀ s a s' ⟨k, Nat.lt_succ_self k⟩

@[simp]
lemma restrictFinSucc_extendCCMLETable [Fintype S] (T : ℕ) (P₀ : S → A → S → Fin T → ℝ) :
    restrictFinSucc T (extendCCMLETable T P₀) = P₀ := by
  ext s a s' t; rw [restrictFinSucc_apply]
  cases T with
  | zero => exact Fin.elim0 t
  | succ k =>
    dsimp only [extendCCMLETable]; rw [Fin.val_castSucc, dite_eq_left_of_eq_true (eq_true t.isLt)]

/-- Extending a feasible `Fin T` table via `extendCCMLETable` gives an extended feasible table. -/
lemma IsCCMLEFeasible.extend [Fintype S] [Nonempty S] {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) {T : ℕ}
    {P₀ : S → A → S → Fin T → ℝ} (hP₀ : IsCCMLEFeasible ε T P₀) :
    IsCCMLEExtendedFeasible ε T (extendCCMLETable T P₀) := by
  rw [isCCMLEExtendedFeasible_iff]
  cases T with
  | zero => exact isCCMLEFeasible_uniformCCMLETable hε 1
  | succ k =>
    refine isCCMLEFeasible_iff.mpr ⟨fun _ _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun s a s' t ht ↦ ?_⟩
    · dsimp only [extendCCMLETable]; split_ifs <;> exact hP₀.nonneg _ _ _ _
    · dsimp only [extendCCMLETable]; split_ifs <;> exact hP₀.sum_eq_one _ _ _
    · dsimp only [extendCCMLETable]
      by_cases hlt : t + 1 < k + 1
      · simp only [hlt, Nat.lt_of_succ_lt hlt, ↓reduceDIte]; exact hP₀.drift s a s' t hlt
      · obtain rfl : t = k := by omega
        simp [Nat.lt_succ_self t, hε t]

/-- Restricting any extended CCMLE at horizon `T` to `Fin T` gives a CCMLE at horizon `T`. -/
theorem IsExtendedCCMLE.restrict [Fintype S] [Nonempty S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (h : IsExtendedCCMLE σ α ε T Ptilde) : IsCCMLE σ α ε T (restrictFinSucc T Ptilde) := by
  rw [isExtendedCCMLE_iff] at h; refine isCCMLE_iff.mpr ⟨h.1.restrict, fun Q hQ ↦ ?_⟩
  simpa [restrictFinSucc_extendCCMLETable] using h.2 (extendCCMLETable T Q) (hQ.extend hε)

/-- Extending any CCMLE `P₀` via `extendCCMLETable` produces an extended CCMLE at horizon `T`. -/
theorem IsCCMLE.extend [Fintype S] [Nonempty S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {P₀ : S → A → S → Fin T → ℝ} (h : IsCCMLE σ α ε T P₀) :
    IsExtendedCCMLE σ α ε T (extendCCMLETable T P₀) := by
  rw [isCCMLE_iff] at h; refine isExtendedCCMLE_iff.mpr ⟨h.1.extend hε, fun Q hQ ↦ ?_⟩
  rw [restrictFinSucc_extendCCMLETable]; exact h.2 (restrictFinSucc T Q) hQ.restrict

/-- When `S` is nonempty and `ε ≥ 0`, there exists an extended CCMLE at horizon `T`. -/
theorem exists_isExtendedCCMLE [Fintype S] [Nonempty S] (σ : ℕ → S) (α : ℕ → A)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ, IsExtendedCCMLE σ α ε T Ptilde :=
  let ⟨P₀, hP₀⟩ := exists_isCCMLE σ α hε T; ⟨extendCCMLETable T P₀, hP₀.extend hε⟩

/-- Every CCMLE has finite negative log-likelihood and strictly positive observed probabilities. -/
theorem IsCCMLE.pos_observed [Fintype S] [Nonempty S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ} (h : IsCCMLE σ α ε T Ptilde) :
    negLogLikelihood σ α T Ptilde < ⊤ ∧
      ∀ t : Fin T, 0 < Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t := by
  have hMax := (isCCMLE_iff_isLikelihoodMaximizer σ α ε T Ptilde).mp h
  have hpos := (negLogLikelihood_uniformCCMLETable_lt_top σ α T).1.trans_le
    (hMax.2 (uniformCCMLETable T) (isCCMLEFeasible_uniformCCMLETable hε T))
  refine ⟨((isCCMLE_iff.mp h).2 _ (isCCMLEFeasible_uniformCCMLETable hε T)).trans_lt
    (negLogLikelihood_uniformCCMLETable_lt_top σ α T).2, fun t ↦ ?_⟩
  rw [pathLikelihood_def] at hpos; by_contra hle; push Not at hle
  exact hpos.ne' (Finset.prod_eq_zero (mem_univ t) (le_antisymm hle (hMax.1.nonneg _ _ _ t)))

/-- Every extended CCMLE has strictly positive observed transition probabilities on `Fin T`. -/
theorem IsExtendedCCMLE.pos_observed [Fintype S] [Nonempty S] {σ : ℕ → S} {α : ℕ → A}
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (h : IsExtendedCCMLE σ α ε T Ptilde) (t : Fin T) :
    0 < Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t.castSucc := by
  simpa only [restrictFinSucc_apply] using ((h.restrict hε).pos_observed hε).2 t

private lemma aug_le_iff [Fintype S] (σ : ℕ → S) (α : ℕ → A) {ε : ℕ → ℝ} (T : ℕ)
    (s : S) (a : A) (s' : S) {P Q : S → A → S → Fin (T + 1) → ℝ}
    (hP : IsCCMLEFeasible ε (T + 1) P) (hQ : IsCCMLEFeasible ε (T + 1) Q) :
    augmentedNegLogLikelihood σ α T s a s' P ≤ augmentedNegLogLikelihood σ α T s a s' Q ↔
      (∏ τ : Fin T, Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) * Q s a s' (Fin.last T) ≤
        (∏ τ : Fin T, P (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) * P s a s' (Fin.last T) := by
  rw [augmentedNegLogLikelihood_eq_neg_log σ α T s a s' P ⟨fun _ ↦ hP.nonneg _ _ _ _,
      hP.nonneg _ _ _ _⟩, augmentedNegLogLikelihood_eq_neg_log σ α T s a s' Q
      ⟨fun _ ↦ hQ.nonneg _ _ _ _, hQ.nonneg _ _ _ _⟩,
    EReal.neg_le_neg_iff, ENNReal.log_le_log_iff, ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hP.nonneg _ _ _ _) (hP.nonneg _ _ _ _))]

/-- When `S` is nonempty and `ε ≥ 0`, there exists an augmented CCMLE at horizon `T`. -/
theorem exists_isAugmentedCCMLE [Fintype S] [Nonempty S] (σ : ℕ → S) (α : ℕ → A)
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) (T : ℕ) (s : S) (a : A) (s' : S) :
    ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ, IsAugmentedCCMLE σ α ε T s a s' Ptilde := by
  obtain ⟨Ptilde, hfeas, hmax⟩ :=
    (isCompact_isCCMLEFeasible (S := S) (A := A) ε (T + 1)).exists_isMaxOn
      ⟨uniformCCMLETable (T + 1), isCCMLEFeasible_uniformCCMLETable hε (T + 1)⟩
      (by fun_prop : Continuous fun Q : S → A → S → Fin (T + 1) → ℝ ↦
        (∏ τ : Fin T, Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) *
          Q s a s' (Fin.last T)).continuousOn
  exact ⟨Ptilde, isAugmentedCCMLE_iff.mpr ⟨hfeas, fun Q hQ ↦
    (aug_le_iff σ α T s a s' hfeas hQ).mpr (hmax hQ)⟩⟩

/-- Every augmented CCMLE has finite objective and positive prefix and hypothetical transitions. -/
theorem IsAugmentedCCMLE.pos_observed [Fintype S] [Nonempty S] {σ : ℕ → S} {α : ℕ → A}
    {ε : ℕ → ℝ} (hε : ∀ t, 0 ≤ ε t) {T : ℕ} {s : S} {a : A} {s' : S}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ} (h : IsAugmentedCCMLE σ α ε T s a s' Ptilde) :
    augmentedNegLogLikelihood σ α T s a s' Ptilde < ⊤ ∧
      (∀ τ : Fin T, 0 < Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) ∧
      0 < Ptilde s a s' (Fin.last T) := by
  rw [isAugmentedCCMLE_iff] at h
  let U : S → A → S → Fin (T + 1) → ℝ := uniformCCMLETable (T + 1)
  have hU := isCCMLEFeasible_uniformCCMLETable (S := S) (A := A) hε (T + 1)
  have hc : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  have hUprod : 0 < (∏ τ : Fin T, U (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc) *
      U s a s' (Fin.last T) := mul_pos (Finset.prod_pos fun _ _ ↦ by simp [U, hc]) (by simp [U, hc])
  have hUlt : augmentedNegLogLikelihood σ α T s a s' Ptilde < ⊤ := (h.2 U hU).trans_lt (by
    rw [augmentedNegLogLikelihood_eq_neg_log σ α T s a s' U
      ⟨fun _ ↦ hU.nonneg _ _ _ _, hU.nonneg _ _ _ _⟩, ENNReal.log_ofReal_of_pos hUprod]
    exact EReal.coe_lt_top _)
  have hPprod := hUprod.trans_le ((aug_le_iff σ α T s a s' h.1 hU).mp (h.2 U hU))
  refine ⟨hUlt, fun τ ↦ ?_, ?_⟩
  · by_contra h0; push Not at h0
    have hp0 : (∏ i : Fin T, Ptilde (σ i.1) (α i.1) (σ (i.1 + 1)) i.castSucc) = 0 :=
      Finset.prod_eq_zero (mem_univ τ) (le_antisymm h0 (h.1.nonneg _ _ _ _))
    exact hPprod.ne' (by simp [hp0])
  · by_contra h0; push Not at h0
    exact hPprod.ne' (by simp [le_antisymm h0 (h.1.nonneg _ _ _ _)])

end LikelihoodAndAttainment

section ZeroDriftAndEmpirical

variable {S A : Type*}

private lemma sum_ennreal_neg_log_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, -ENNReal.log (ENNReal.ofReal (f i))) =
      ((∑ i ∈ s, -Real.log (f i) : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.log_ofReal_of_pos (hf a (by simp)),
      ih (fun i hi ↦ hf i (mem_insert_of_mem hi)), EReal.coe_add, EReal.coe_neg]

private lemma kl_term_nonneg_and_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u ≠ 0 → 0 < v) :
    0 ≤ u * Real.log (u / v) - (u - v) ∧ (u * Real.log (u / v) - (u - v) = 0 ↔ u = v) := by
  by_cases hu0 : u = 0
  · subst hu0; simp [hv, eq_comm]
  · have hu_pos := lt_of_le_of_ne hu (Ne.symm hu0); have hv_pos := huv hu0
    have hinv : Real.log (v / u) = -Real.log (u / v) := by rw [← inv_div, Real.log_inv]
    have hsimp : u * (v / u - 1) = v - u := by field_simp [hu_pos.ne']
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos))
      hu_pos.le
    rw [hinv, mul_neg, hsimp] at hm
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; simp [div_self hu_pos.ne']⟩⟩
    by_contra hne
    have hm' := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hv_pos hu_pos)
      fun hd ↦ hne ((div_eq_one_iff_eq hu_pos.ne').mp hd).symm) hu_pos
    rw [hinv, mul_neg, hsimp] at hm'; linarith

/-- Multinomial negative log-likelihood inequality: empirical frequencies `c s' / M` uniquely
minimize `∑ s', -(c s') * log (q s')` over simplex vectors `q` positive on `{s' | c s' ≠ 0}`. -/
theorem multinomial_neg_log_le [Fintype S] {q : S → ℝ} (hq0 : ∀ s', 0 ≤ q s')
    (hq1 : ∑ s' : S, q s' = 1) {c : S → ℕ} (hM : 0 < ∑ s' : S, c s')
    (hpos : ∀ s', c s' ≠ 0 → 0 < q s') :
    (∑ s' : S, -(c s' : ℝ) * Real.log ((c s' : ℝ) / (∑ x : S, c x : ℝ))) ≤
        (∑ s' : S, -(c s' : ℝ) * Real.log (q s')) ∧
      ((∑ s' : S, -(c s' : ℝ) * Real.log ((c s' : ℝ) / (∑ x : S, c x : ℝ))) =
          (∑ s' : S, -(c s' : ℝ) * Real.log (q s')) ↔
        ∀ s', q s' = (c s' : ℝ) / (∑ x : S, c x : ℝ)) := by
  set M : ℝ := ∑ x : S, (c x : ℝ)
  have hM_pos : 0 < M := by rw [show M = ((∑ x : S, c x : ℕ) : ℝ) by simp [M]]; exact_mod_cast hM
  let p : S → ℝ := fun s' ↦ (c s' : ℝ) / M
  have hp0 : ∀ s', 0 ≤ p s' := fun s' ↦ div_nonneg (Nat.cast_nonneg _) hM_pos.le
  have hp1 : ∑ s' : S, p s' = 1 := by simp only [p, ← Finset.sum_div]; exact div_self hM_pos.ne'
  have hpos_p : ∀ s', p s' ≠ 0 → 0 < q s' := fun s' hpne ↦ hpos s' fun hc0 ↦ hpne (by simp [p, hc0])
  have hterm : ∀ s', -(c s' : ℝ) * Real.log (q s') - (-(c s' : ℝ) * Real.log (p s')) =
      M * (p s' * Real.log (p s' / q s')) := fun s' ↦ by
    by_cases hc0 : c s' = 0
    · simp [p, hc0]
    · have hMp : M * p s' = (c s' : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
      rw [Real.log_div (div_ne_zero (Nat.cast_ne_zero.mpr hc0) hM_pos.ne') (hpos s' hc0).ne']
      calc -(c s' : ℝ) * Real.log (q s') - -(c s' : ℝ) * Real.log (p s')
          = (c s' : ℝ) * (Real.log (p s') - Real.log (q s')) := by ring
        _ = M * (p s' * (Real.log (p s') - Real.log (q s'))) := by rw [← hMp]; ring
  have hdiff : (∑ s' : S, -(c s' : ℝ) * Real.log (q s')) -
      (∑ s' : S, -(c s' : ℝ) * Real.log (p s')) =
      M * ∑ s' : S, (p s' * Real.log (p s' / q s') - (p s' - q s')) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hp1, hq1, sub_self, sub_zero]
  have hkl_nn : ∀ s' ∈ (Finset.univ : Finset S),
      0 ≤ p s' * Real.log (p s' / q s') - (p s' - q s') :=
    fun s' _ ↦ (kl_term_nonneg_and_eq_zero (hp0 s') (hq0 s') (hpos_p s')).1
  refine ⟨by linarith [mul_nonneg hM_pos.le (Finset.sum_nonneg hkl_nn)],
    ⟨fun heq ↦ ?_, fun heq ↦ Finset.sum_congr rfl fun s' _ ↦ by rw [heq s']⟩⟩
  have hsum0 := (mul_eq_zero.mp (by linarith : M * ∑ s' : S, _ = 0)).resolve_left hM_pos.ne'
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hkl_nn).mp hsum0
  exact fun s' ↦ ((kl_term_nonneg_and_eq_zero (hp0 s') (hq0 s') (hpos_p s')).2.mp
    (hall0 s' (Finset.mem_univ s'))).symm

/-- Under zero drift (`ε_t = 0`), every feasible CCMLE table is constant in time. -/
theorem IsCCMLEFeasible.const_of_zero_drift [Fintype S] {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0)
    {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ} (hP : IsCCMLEFeasible ε T Ptilde)
    (s : S) (a : A) (s' : S) (t₁ t₂ : Fin T) : Ptilde s a s' t₁ = Ptilde s a s' t₂ := by
  have h0 : ∀ t : Fin T, Ptilde s a s' t = Ptilde s a s' ⟨0, t.pos⟩ := by
    intro ⟨k, hk⟩; induction k with
    | zero => rfl
    | succ m ih =>
      have hd := hP.drift s a s' m hk; rw [hε m, abs_nonpos_iff, sub_eq_zero] at hd
      exact hd.trans (ih (Nat.lt_of_succ_lt hk))
  rw [h0 t₁, h0 t₂]

private lemma replace_zero_drift_feasible [Fintype S] [DecidableEq S] [DecidableEq A]
    {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0) {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (hP : IsCCMLEFeasible ε T Ptilde) (s : S) (a : A) {q : S → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x : S, q x = 1) :
    IsCCMLEFeasible ε T (fun s₁ a₁ x τ ↦ if s₁ = s ∧ a₁ = a then q x else Ptilde s₁ a₁ x τ) :=
  isCCMLEFeasible_iff.mpr ⟨fun _ _ x _ ↦ by split_ifs <;> [exact hq0 x; exact hP.nonneg _ _ _ _],
    fun s₁ a₁ _ ↦ by by_cases hsa : s₁ = s ∧ a₁ = a <;> simp [hsa, hq1, hP.sum_eq_one],
    fun s₁ a₁ x k hk ↦ by
      by_cases hsa : s₁ = s ∧ a₁ = a <;>
        [simp [hsa, hε k]; (simp only [hsa, ↓reduceIte]; exact hP.drift s₁ a₁ x k hk)]⟩

private lemma zero_drift_prefix_decomp [Fintype S] [DecidableEq S] [DecidableEq A]
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (R : Fin T → S → A → S → ℝ) (g : S → ℝ)
    (hR : ∀ τ : Fin T, σ τ.1 = s → α τ.1 = a → R τ s a (σ (τ.1 + 1)) = g (σ (τ.1 + 1)))
    (hg_pos : ∀ τ : Fin T, σ τ.1 = s → α τ.1 = a → 0 < g (σ (τ.1 + 1)))
    (hRc_pos : ∀ τ : Fin T, ¬(σ τ.1 = s ∧ α τ.1 = a) → 0 < R τ (σ τ.1) (α τ.1) (σ (τ.1 + 1))) :
    (∑ τ : Fin T, -ENNReal.log (ENNReal.ofReal (R τ (σ τ.1) (α τ.1) (σ (τ.1 + 1))))) =
      ((∑ x : S, -(transCount σ α T s a x : ℝ) * Real.log (g x) : ℝ) : EReal) +
      ((∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ ¬(σ τ.1 = s ∧ α τ.1 = a)),
        -Real.log (R τ (σ τ.1) (α τ.1) (σ (τ.1 + 1))) : ℝ) : EReal) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ : Fin T ↦ σ τ.1 = s ∧ α τ.1 = a)]
  congr 1
  · rw [Finset.sum_congr rfl (fun τ hτ ↦ by
        obtain ⟨hs, ha⟩ := (mem_filter.mp hτ).2; rw [hs, ha, hR τ hs ha] :
      ∀ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ σ τ.1 = s ∧ α τ.1 = a), _ =
        -ENNReal.log (ENNReal.ofReal (g (σ (τ.1 + 1))))),
      sum_ennreal_neg_log_of_pos _ _ (fun t ht ↦ hg_pos t (mem_filter.mp ht).2.1
        (mem_filter.mp ht).2.2)]
    congr 1
    have hpart : ∑ t ∈ (Finset.univ : Finset (Fin T)).filter (fun t ↦ σ t.1 = s ∧ α t.1 = a),
        -Real.log (g (σ (t.1 + 1))) = ∑ s' : S, ∑ t ∈ (Finset.univ : Finset (Fin T)).filter
          (fun t : Fin T ↦ σ t.1 = s ∧ α t.1 = a ∧ σ (t.1 + 1) = s'),
          -Real.log (g (σ (t.1 + 1))) := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext t
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨hs, ha⟩ ↦ ⟨σ (t.1 + 1), hs, ha, rfl⟩, fun ⟨_, hs, ha, _⟩ ↦ ⟨hs, ha⟩⟩
      · exact fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne
          ((mem_filter.mp ht₁).2.2.2.symm.trans (mem_filter.mp ht₂).2.2.2)
    rw [hpart]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have hcard : ((Finset.univ : Finset (Fin T)).filter
        (fun t : Fin T ↦ σ t.1 = s ∧ α t.1 = a ∧ σ (t.1 + 1) = s')).card =
        transCount σ α T s a s' := by
      rw [transCount_eq_card_filter]
      exact Finset.card_bij (fun (t : Fin T) _ ↦ t.1)
        (fun t ht ↦ mem_filter.mpr ⟨mem_range.mpr t.isLt, (mem_filter.mp ht).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h) fun n hn ↦ ⟨⟨n, mem_range.mp (mem_filter.mp hn).1⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hn).2⟩, rfl⟩
    rw [Finset.sum_congr rfl (fun t ht ↦ by rw [(mem_filter.mp ht).2.2.2] :
      ∀ t ∈ (Finset.univ : Finset (Fin T)).filter
        (fun t : Fin T ↦ σ t.1 = s ∧ α t.1 = a ∧ σ (t.1 + 1) = s'),
        -Real.log (g (σ (t.1 + 1))) = -Real.log (g s')),
      Finset.sum_const, hcard, nsmul_eq_mul]; ring
  · exact sum_ennreal_neg_log_of_pos _ _ fun τ hτ ↦ hRc_pos τ (mem_filter.mp hτ).2

private lemma transCount_ne_zero_imp_exists_visit (σ : ℕ → S) (α : ℕ → A) (T : ℕ)
    (s : S) (a : A) (s' : S) (hc : transCount σ α T s a s' ≠ 0) :
    ∃ t : Fin T, σ t.1 = s ∧ α t.1 = a ∧ σ (t.1 + 1) = s' := by
  classical
  rw [transCount_eq_card_filter] at hc
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  rw [Finset.mem_filter, Finset.mem_range] at hk; exact ⟨⟨k, hk.1⟩, hk.2⟩

private lemma transCount_pos_of_visit (σ : ℕ → S) (α : ℕ → A) {T : ℕ} (τ : Fin T)
    {s : S} {a : A} (hs : σ τ.1 = s) (ha : α τ.1 = a) :
    0 < transCount σ α T s a (σ (τ.1 + 1)) := by
  classical
  rw [transCount_eq_card_filter]
  exact Finset.card_pos.mpr ⟨τ.1, mem_filter.mpr ⟨mem_range.mpr τ.isLt, hs, ha, rfl⟩⟩

private lemma zero_drift_emp_of_prefix_opt [Fintype S]
    {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0) {T K : ℕ}
    {Ptilde : S → A → S → Fin K → ℝ} (hfeas : IsCCMLEFeasible ε K Ptilde)
    (idx : Fin T → Fin K) (s : S) (a : A) (t₀ : Fin K)
    (hpos_pre : ∀ τ : Fin T, 0 < Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (idx τ))
    (c : S → ℕ) (hM : 0 < ∑ x : S, c x) (hq_pos : ∀ x, c x ≠ 0 → 0 < Ptilde s a x t₀)
    (hc_visit : ∀ τ : Fin T, σ τ.1 = s → α τ.1 = a → 0 < c (σ (τ.1 + 1)))
    (extra : (S → A → S → Fin K → ℝ) → EReal)
    (hextra : ∀ (R : S → A → S → Fin K → ℝ) (g : S → ℝ),
      (∀ x, R s a x = fun _ ↦ g x) → (∀ x, c x ≠ 0 → 0 < g x) →
      ((∑ x : S, -(transCount σ α T s a x : ℝ) * Real.log (g x) : ℝ) : EReal) + extra R =
        ((∑ x : S, -(c x : ℝ) * Real.log (g x) : ℝ) : EReal))
    (hmin : ∀ Q, IsCCMLEFeasible ε K Q →
      (∑ τ : Fin T, -ENNReal.log (ENNReal.ofReal (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (idx τ)))) +
        extra Ptilde ≤
      (∑ τ : Fin T, -ENNReal.log (ENNReal.ofReal (Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (idx τ)))) +
        extra Q) :
    ∀ s'', Ptilde s a s'' t₀ = (c s'' : ℝ) / (∑ y : S, (c y : ℝ)) := by
  classical
  have hconst := hfeas.const_of_zero_drift hε
  let M : ℝ := ∑ y : S, (c y : ℝ)
  have hM_pos : 0 < M := by rw [show M = ((∑ y : S, c y : ℕ) : ℝ) by simp [M]]; exact_mod_cast hM
  let emp : S → ℝ := fun x ↦ (c x : ℝ) / M
  have hemp1 : ∑ x : S, emp x = 1 := by simp only [emp, ← Finset.sum_div]; exact div_self hM_pos.ne'
  let Q : S → A → S → Fin K → ℝ := fun s₁ a₁ x τ ↦
    if s₁ = s ∧ a₁ = a then emp x else Ptilde s₁ a₁ x τ
  have hopt := hmin Q (replace_zero_drift_feasible hε hfeas s a
    (fun _ ↦ div_nonneg (Nat.cast_nonneg _) hM_pos.le) hemp1)
  let q : S → ℝ := fun x ↦ Ptilde s a x t₀
  have hVc : (∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ ¬(σ τ.1 = s ∧ α τ.1 = a)),
      -Real.log (Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (idx τ))) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ ¬(σ τ.1 = s ∧ α τ.1 = a)),
        -Real.log (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) (idx τ)) :=
    Finset.sum_congr rfl fun τ hτ ↦ by simp [Q, (mem_filter.mp hτ).2]
  rw [zero_drift_prefix_decomp σ α T s a (fun τ s₁ a₁ x ↦ Ptilde s₁ a₁ x (idx τ)) q
      (fun τ _ _ ↦ hconst s a _ (idx τ) t₀)
      (fun τ hs ha ↦ hq_pos _ (hc_visit τ hs ha).ne') (fun τ _ ↦ hpos_pre τ),
    zero_drift_prefix_decomp σ α T s a (fun τ s₁ a₁ x ↦ Q s₁ a₁ x (idx τ)) emp
      (fun _ _ _ ↦ by simp [Q])
      (fun τ hs ha ↦ div_pos (Nat.cast_pos.mpr (hc_visit τ hs ha)) hM_pos)
      (fun τ hnot ↦ by simpa [Q, hnot] using hpos_pre τ),
    hVc, add_right_comm, add_right_comm _ _ (extra Q),
    hextra Ptilde q (fun x ↦ funext fun τ ↦ hconst s a x τ t₀) hq_pos,
    hextra Q emp (fun x ↦ funext fun _ ↦ by simp [Q])
      (fun x hx ↦ div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)) hM_pos),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_add_iff_right] at hopt
  have hmult := multinomial_neg_log_le (fun x ↦ hfeas.nonneg s a x t₀) (hfeas.sum_eq_one s a t₀)
    hM hq_pos
  exact hmult.2.mp (le_antisymm hmult.1 hopt)

/-- When `ε_t = 0` for all `t`, any CCMLE `P̃` at horizon `T` is constant in time and equals
`#(s, a, s') / #(s, a)` whenever `0 < visitCount σ α T s a`. -/
theorem ccmle_eq_empirical_of_zero_drift [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, ε t = 0) {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (hccmle : IsCCMLE σ α ε T Ptilde) :
    (∀ s a s' (t₁ t₂ : Fin T), Ptilde s a s' t₁ = Ptilde s a s' t₂) ∧
      ∀ s a, 0 < visitCount σ α T s a → ∀ s' (t : Fin T),
        Ptilde s a s' t = (transCount σ α T s a s' : ℝ) / (visitCount σ α T s a : ℝ) := by
  have hfeas := (isCCMLE_iff.mp hccmle).1; have hconst := hfeas.const_of_zero_drift hε
  refine ⟨hconst, fun s a hvis s' t₀ ↦ ?_⟩
  have hneS : Nonempty S := ⟨s⟩
  have hpos_obs := (hccmle.pos_observed fun n ↦ (hε n).symm.le).2
  have hM_eq := sum_transCount_eq_visitCount σ α T s a
  have heq := zero_drift_emp_of_prefix_opt hε hfeas (fun τ ↦ τ) s a t₀ hpos_obs
    (transCount σ α T s a) (hM_eq.symm ▸ hvis)
    (fun x hx ↦ by
      obtain ⟨τ, hs, ha, hσ'⟩ := transCount_ne_zero_imp_exists_visit σ α T s a x hx
      have hp := hpos_obs τ; rwa [hs, ha, hσ', hconst s a x τ t₀] at hp)
    (fun τ hs ha ↦ transCount_pos_of_visit σ α τ hs ha) (fun _ ↦ 0) (fun _ _ _ _ ↦ add_zero _)
    (fun Q hQ ↦ by
      simpa only [add_zero, ← negLogLikelihood_def] using (isCCMLE_iff.mp hccmle).2 Q hQ) s'
  rwa [← Nat.cast_sum, hM_eq] at heq

/-- Under zero drift (`ε_t = 0`), any extended CCMLE `P̃` on `Fin (T + 1)` is constant in time and
equals `#(s, a, s') / #(s, a)` whenever `0 < visitCount σ α T s a`. -/
theorem extendedCCMLE_eq_empirical_of_zero_drift [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ}
    (hε : ∀ t, ε t = 0) {T : ℕ} {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (hext : IsExtendedCCMLE σ α ε T Ptilde) :
    (∀ s a s' (t₁ t₂ : Fin (T + 1)), Ptilde s a s' t₁ = Ptilde s a s' t₂) ∧
      ∀ s a, 0 < visitCount σ α T s a → ∀ s' (t : Fin (T + 1)),
        Ptilde s a s' t = (transCount σ α T s a s' : ℝ) / (visitCount σ α T s a : ℝ) := by
  have hconst := (isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hext).1)
    |>.const_of_zero_drift hε
  refine ⟨hconst, fun s a hvis s' t ↦ ?_⟩
  have hneS : Nonempty S := ⟨s⟩
  let t0 : Fin T := ⟨0, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hvis⟩
  have hemp := (ccmle_eq_empirical_of_zero_drift hε
    (hext.restrict fun n ↦ (hε n).symm.le)).2 s a hvis s' t0
  rw [restrictFinSucc_apply] at hemp; rwa [hconst s a s' t t0.castSucc]

/-- Under zero drift (`ε_t = 0`), if `visitCount σ α T s a = 0`, any probability distribution `q`
on `S` is realized at `(s, a, t)` for all `t : Fin (T + 1)` by an extended CCMLE at horizon `T`. -/
theorem exists_extendedCCMLE_of_zero_drift_visitCount_zero [Fintype S] (σ : ℕ → S) (α : ℕ → A)
    {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0) (T : ℕ) (s : S) (a : A)
    (hvis0 : visitCount σ α T s a = 0) {q : S → ℝ} (hq0 : ∀ s', 0 ≤ q s')
    (hq1 : ∑ s' : S, q s' = 1) :
    ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
      IsExtendedCCMLE σ α ε T Ptilde ∧ ∀ (t : Fin (T + 1)) (s' : S), Ptilde s a s' t = q s' := by
  classical
  have hneS : Nonempty S := ⟨s⟩
  obtain ⟨P₀, hP₀⟩ := exists_isExtendedCCMLE σ α (fun n ↦ (hε n).symm.le) T
  let Ptilde : S → A → S → Fin (T + 1) → ℝ := fun s₁ a₁ s' t ↦
    if s₁ = s ∧ a₁ = a then q s' else P₀ s₁ a₁ s' t
  refine ⟨Ptilde, isExtendedCCMLE_iff.mpr ⟨isCCMLEExtendedFeasible_iff.mpr
    (replace_zero_drift_feasible hε (isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hP₀).1)
      s a hq0 hq1), fun Q hQ ↦ ?_⟩, fun _ _ ↦ by simp [Ptilde]⟩
  have hnll_eq : negLogLikelihood σ α T (restrictFinSucc T Ptilde) =
      negLogLikelihood σ α T (restrictFinSucc T P₀) := by
    rw [negLogLikelihood_def, negLogLikelihood_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hnot : ¬(σ τ.1 = s ∧ α τ.1 = a) := fun hsa ↦ by
      rw [visitCount_eq_card_filter] at hvis0
      exact (Finset.card_pos.mpr ⟨τ.1, mem_filter.mpr ⟨mem_range.mpr τ.isLt, hsa⟩⟩).ne' hvis0
    simp [restrictFinSucc_apply, Ptilde, hnot]
  rw [hnll_eq]; exact (isExtendedCCMLE_iff.mp hP₀).2 Q hQ

/-- Under zero drift (`ε_t = 0`), any augmented CCMLE `P̃` is constant in time and satisfies
`P̃(s, a, s'', t) = (#(s, a, s'') + 𝟙_{s'' = s'}) / (#(s, a) + 1)`. -/
theorem augmentedCCMLE_eq_empirical_of_zero_drift [Fintype S] [DecidableEq S]
    {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} (hε : ∀ t, ε t = 0) {T : ℕ}
    {s : S} {a : A} {s' : S} {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (haug : IsAugmentedCCMLE σ α ε T s a s' Ptilde) :
    (∀ s₁ a₁ s₂ (t₁ t₂ : Fin (T + 1)), Ptilde s₁ a₁ s₂ t₁ = Ptilde s₁ a₁ s₂ t₂) ∧
      ∀ (t : Fin (T + 1)) (s'' : S), Ptilde s a s'' t =
        ((transCount σ α T s a s'' + if s'' = s' then 1 else 0 : ℕ) : ℝ) /
          ((visitCount σ α T s a + 1 : ℕ) : ℝ) := by
  classical
  have hfeas := (isAugmentedCCMLE_iff.mp haug).1; have hconst := hfeas.const_of_zero_drift hε
  refine ⟨hconst, fun t₀ s'' ↦ ?_⟩
  have hneS : Nonempty S := ⟨s⟩
  obtain ⟨_, hpos_pre, hpos_last⟩ := haug.pos_observed fun n ↦ (hε n).symm.le
  let c : S → ℕ := fun x ↦ transCount σ α T s a x + if x = s' then 1 else 0
  have hM_eq : ∑ x : S, c x = visitCount σ α T s a + 1 := by
    simp [c, Finset.sum_add_distrib, sum_transCount_eq_visitCount, Finset.sum_ite_eq']
  have heq := zero_drift_emp_of_prefix_opt hε hfeas Fin.castSucc s a t₀ hpos_pre c
    (by omega)
    (fun x hx ↦ by
      by_cases hxs' : x = s'
      · subst hxs'; simpa [hconst s a x (Fin.last T) t₀] using hpos_last
      · obtain ⟨τ, hs, ha, hσ'⟩ := transCount_ne_zero_imp_exists_visit σ α T s a x
          (by simpa [c, hxs'] using hx)
        have hp := hpos_pre τ; rwa [hs, ha, hσ', hconst s a x τ.castSucc t₀] at hp)
    (fun τ hs ha ↦ by have := transCount_pos_of_visit σ α τ hs ha; dsimp only [c]; omega)
    (fun R ↦ -ENNReal.log (ENNReal.ofReal (R s a s' (Fin.last T))))
    (fun R g hR hg ↦ by
      have hlast : R s a s' (Fin.last T) = g s' := congrFun (hR s') (Fin.last T)
      rw [hlast, ENNReal.log_ofReal_of_pos (hg s' (by simp [c])), ← EReal.coe_neg, ← EReal.coe_add]
      congr 1; symm; trans (∑ x : S, (-(transCount σ α T s a x : ℝ) * Real.log (g x) +
          -((if x = s' then (1 : ℕ) else 0 : ℕ) : ℝ) * Real.log (g x)))
      · exact Finset.sum_congr rfl fun x _ ↦ by simp only [c, Nat.cast_add]; ring
      · rw [Finset.sum_add_distrib]; congr 1; simp [Finset.sum_ite_eq'])
    (fun Q hQ ↦ by
      simpa only [← augmentedNegLogLikelihood_def] using (isAugmentedCCMLE_iff.mp haug).2 Q hQ) s''
  rwa [← Nat.cast_sum, hM_eq] at heq

/-- Counterexample when `#(s, a) = 0`: on `S = Fin 2` and `A = Unit` under zero drift `ε = 0` at
horizon `T = 1` along `σ _ = 0`, state `(1, ())` has `visitCount = 0`, and there exist two valid
CCMLEs `P₁, P₂` assigning `1` and `0` respectively to `P̃(1, (), 0, 0)`. -/
theorem exists_ccmle_ne_zero_of_visitCount_zero :
    ∃ (σ : ℕ → Fin 2) (α : ℕ → Unit) (P₁ P₂ : Fin 2 → Unit → Fin 2 → Fin 1 → ℝ),
      visitCount σ α 1 1 () = 0 ∧ IsCCMLE σ α (fun _ ↦ 0) 1 P₁ ∧ IsCCMLE σ α (fun _ ↦ 0) 1 P₂ ∧
        P₁ 1 () 0 0 = 1 ∧ P₂ 1 () 0 0 = 0 := by
  let σ : ℕ → Fin 2 := fun _ ↦ 0; let α : ℕ → Unit := fun _ ↦ ()
  let P₁ : Fin 2 → Unit → Fin 2 → Fin 1 → ℝ := fun _ _ s' _ ↦ if s' = 0 then 1 else 0
  let P₂ : Fin 2 → Unit → Fin 2 → Fin 1 → ℝ := fun s _ s' _ ↦
    if s = 0 then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)
  have hP₁ : IsCCMLEFeasible (fun _ ↦ 0) 1 P₁ := isCCMLEFeasible_iff.mpr
    ⟨fun _ _ _ _ ↦ by dsimp only [P₁]; split_ifs <;> norm_num,
      fun _ _ _ ↦ by simp [P₁], fun _ _ _ _ hk ↦ by omega⟩
  have hP₂ : IsCCMLEFeasible (fun _ ↦ 0) 1 P₂ := isCCMLEFeasible_iff.mpr
    ⟨fun _ _ _ _ ↦ by dsimp only [P₂]; split_ifs <;> norm_num,
      fun s _ _ ↦ by fin_cases s <;> simp [P₂], fun _ _ _ _ hk ↦ by omega⟩
  have hQ_nn : ∀ Q : Fin 2 → Unit → Fin 2 → Fin 1 → ℝ, IsCCMLEFeasible (fun _ ↦ 0) 1 Q →
      0 ≤ negLogLikelihood σ α 1 Q := fun Q hQ ↦ by
    rw [negLogLikelihood_def, Fin.sum_univ_one]
    exact EReal.neg_nonneg.mpr (ENNReal.log_le_zero_iff.mpr (ENNReal.ofReal_le_one.mpr
      (hQ.le_one _ _ _ _)))
  have h0₁ : negLogLikelihood σ α 1 P₁ = 0 := by
    rw [negLogLikelihood_def, Fin.sum_univ_one]; simp [σ, α, P₁]
  have h0₂ : negLogLikelihood σ α 1 P₂ = 0 := by
    rw [negLogLikelihood_def, Fin.sum_univ_one]; simp [σ, α, P₂]
  exact ⟨σ, α, P₁, P₂, by rw [visitCount_eq_card_filter]; decide,
    isCCMLE_iff.mpr ⟨hP₁, fun Q hQ ↦ h0₁ ▸ hQ_nn Q hQ⟩,
    isCCMLE_iff.mpr ⟨hP₂, fun Q hQ ↦ h0₂ ▸ hQ_nn Q hQ⟩, by simp [P₁], by simp [P₂]⟩

end ZeroDriftAndEmpirical

section DeterministicAfterAndForgetful

variable {S A : Type*}

private lemma ptilde_drift_iter [Fintype S] {ε : ℕ → ℝ} {ε₀ : ℝ} (hε : ∀ t, ε t = ε₀)
    {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ} (hP : IsCCMLEFeasible ε T Ptilde)
    (s : S) (a : A) (s' : S) {t₀ t : ℕ} (ht₀ : t₀ ≤ t) (ht : t < T) :
    Ptilde s a s' ⟨t, ht⟩ ≤
      Ptilde s a s' ⟨t₀, Nat.lt_of_le_of_lt ht₀ ht⟩ + ((t - t₀ : ℕ) : ℝ) * ε₀ := by
  induction t, ht₀ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hkT : k < T := Nat.lt_of_succ_lt ht
    have hd := hP.drift s a s' k ht; rw [hε k] at hd
    rw [Nat.succ_sub hk, Nat.cast_succ, add_one_mul]; linarith [(abs_le.mp hd).2, ih hkT]

private lemma abs_min_sub_min_le (R x y : ℝ) : |min R x - min R y| ≤ |x - y| := by
  rw [abs_le]
  have h1 := neg_abs_le (x - y); have h2 := le_abs_self (x - y)
  have h3 := neg_abs_le (y - x); have h4 := le_abs_self (y - x); rw [abs_sub_comm] at h3 h4
  by_cases hx : R ≤ x <;> by_cases hy : R ≤ y
  · simp [min_eq_left hx, min_eq_left hy]
  · push Not at hy; simp only [min_eq_left hx, min_eq_right hy.le]; constructor <;> linarith
  · push Not at hx; simp only [min_eq_right hx.le, min_eq_left hy]; constructor <;> linarith
  · push Not at hx hy; simp only [min_eq_right hx.le, min_eq_right hy.le]; exact ⟨h1, h2⟩

private lemma exists_ramp_table [Fintype S] [DecidableEq S] [DecidableEq A]
    {ε : ℕ → ℝ} {ε₀ : ℝ} (hε_const : ∀ t, ε t = ε₀) (hε_pos : 0 < ε₀)
    {T t₀ : ℕ} (ht₀ : t₀ < T + 1) {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (hP : IsCCMLEFeasible ε (T + 1) Ptilde) (s s' : S) (a : A)
    (p₀ : S → ℝ) (hp₀_nn : ∀ x, 0 ≤ p₀ x) (hp₀_sum : ∑ x : S, p₀ x = 1)
    (hp₀_match : t₀ ≠ 0 → ∀ x, p₀ x = Ptilde s a x ⟨t₀, ht₀⟩) :
    ∃ qSlice : ℕ → S → ℝ,
      IsCCMLEFeasible ε (T + 1) (fun s₁ a₁ x τ ↦
        if s₁ = s ∧ a₁ = a ∧ t₀ ≤ τ.1 then qSlice τ.1 x else Ptilde s₁ a₁ x τ) ∧
      (∀ x, qSlice t₀ x = p₀ x) ∧
      (∀ k, qSlice k s' = min 1 (p₀ s' + ((k - t₀ : ℕ) : ℝ) * ε₀)) := by
  let R : ℝ := 1 - p₀ s'; let δ : ℕ → ℝ := fun k ↦ min R (((k - t₀ : ℕ) : ℝ) * ε₀)
  let qSlice : ℕ → S → ℝ := fun k x ↦
    if x = s' then p₀ s' + δ k else if R = 0 then 0 else p₀ x * (1 - δ k / R)
  have hR_eq : R = ∑ x ∈ Finset.univ.erase s', p₀ x := by
    have := Finset.add_sum_erase Finset.univ p₀ (Finset.mem_univ s'); dsimp only [R] at *; linarith
  have hR_nn : 0 ≤ R := hR_eq ▸ Finset.sum_nonneg fun x _ ↦ hp₀_nn x
  have hδ_t₀ : δ t₀ = 0 := by simp [δ, hR_nn]
  have hδ_step : ∀ k, t₀ ≤ k → |δ (k + 1) - δ k| ≤ ε₀ := fun k hk ↦
    (abs_min_sub_min_le R _ _).trans (by
      rw [Nat.succ_sub hk, Nat.cast_succ, show ((k - t₀ : ℕ) + 1 : ℝ) * ε₀ -
        ((k - t₀ : ℕ) : ℝ) * ε₀ = ε₀ by ring, abs_of_pos hε_pos])
  have hq_t₀ : ∀ x, qSlice t₀ x = p₀ x := fun x ↦ by
    dsimp only [qSlice]; rw [hδ_t₀]; split_ifs with hx hR0
    · subst hx; ring
    · exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp₀_nn y).mp (hR_eq.symm.trans hR0) x
        (mem_erase.mpr ⟨hx, mem_univ x⟩)).symm
    · simp
  have hq_nn : ∀ k x, 0 ≤ qSlice k x := fun k x ↦ by
    dsimp only [qSlice]; split_ifs with hx hR0
    · linarith [hp₀_nn s', show 0 ≤ δ k from le_min hR_nn (by positivity)]
    · exact le_rfl
    · exact mul_nonneg (hp₀_nn x)
        (sub_nonneg.mpr ((div_le_one (lt_of_le_of_ne hR_nn (Ne.symm hR0))).mpr (min_le_left _ _)))
  have hq_sum : ∀ k, ∑ x : S, qSlice k x = 1 := fun k ↦ by
    rw [← Finset.add_sum_erase Finset.univ (qSlice k) (Finset.mem_univ s')]
    dsimp only [qSlice]; simp only [↓reduceIte]
    by_cases hR0 : R = 0
    · have hδ0 : δ k = 0 := le_antisymm (hR0 ▸ min_le_left _ _) (le_min hR_nn (by positivity))
      rw [Finset.sum_congr rfl (fun x hx ↦ by simp [(mem_erase.mp hx).1, hR0] :
        ∀ x ∈ Finset.univ.erase s', _ = (0 : ℝ)), Finset.sum_const_zero, hδ0]
      dsimp only [R] at hR0; linarith
    · rw [Finset.sum_congr rfl (fun x hx ↦ by simp [(mem_erase.mp hx).1, hR0] :
        ∀ x ∈ Finset.univ.erase s', _ = p₀ x * (1 - δ k / R)), ← Finset.sum_mul, ← hR_eq,
        show R * (1 - δ k / R) = R - δ k by field_simp [hR0]]
      dsimp only [R]; ring
  have hq_step : ∀ k x, t₀ ≤ k → |qSlice (k + 1) x - qSlice k x| ≤ ε₀ := fun k x hk ↦ by
    dsimp only [qSlice]; split_ifs with hx hR0
    · rw [show p₀ s' + δ (k + 1) - (p₀ s' + δ k) = δ (k + 1) - δ k by ring]; exact hδ_step k hk
    · simp [hε_pos.le]
    · have hR_pos := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      have hratio : |-(p₀ x / R)| ≤ 1 := by
        rw [abs_neg, abs_of_nonneg (div_nonneg (hp₀_nn x) hR_pos.le), div_le_one hR_pos, hR_eq]
        exact Finset.single_le_sum (fun y _ ↦ hp₀_nn y) (mem_erase.mpr ⟨hx, mem_univ x⟩)
      rw [show p₀ x * (1 - δ (k + 1) / R) - p₀ x * (1 - δ k / R) =
        -(p₀ x / R) * (δ (k + 1) - δ k) by ring, abs_mul]
      exact (mul_le_mul hratio (hδ_step k hk) (abs_nonneg _) zero_le_one).trans (by ring_nf; rfl)
  refine ⟨qSlice, isCCMLEFeasible_iff.mpr ⟨fun _ _ _ _ ↦ by
      split_ifs <;> [exact hq_nn _ _; exact hP.nonneg _ _ _ _],
    fun s₁ a₁ τ ↦ by by_cases hc : s₁ = s ∧ a₁ = a ∧ t₀ ≤ τ.1 <;> simp [hc, hq_sum, hP.sum_eq_one],
    fun s₁ a₁ x k hk ↦ ?_⟩, hq_t₀, fun k ↦ ?_⟩
  · by_cases hsa : s₁ = s ∧ a₁ = a
    · obtain ⟨rfl, rfl⟩ := hsa
      by_cases hk1 : t₀ ≤ k
      · simp only [true_and, hk1, show t₀ ≤ k + 1 by omega, ↓reduceIte, hε_const k]
        exact hq_step k x hk1
      · by_cases hk2 : t₀ ≤ k + 1
        · have hkt₀ : k + 1 = t₀ := by omega
          have hval : qSlice (k + 1) x = Ptilde s₁ a₁ x ⟨k + 1, hk⟩ :=
            calc qSlice (k + 1) x = qSlice t₀ x := congrArg (qSlice · x) hkt₀
              _ = p₀ x := hq_t₀ x
              _ = Ptilde s₁ a₁ x ⟨t₀, ht₀⟩ := hp₀_match (by omega) x
              _ = Ptilde s₁ a₁ x ⟨k + 1, hk⟩ := congrArg (Ptilde s₁ a₁ x) (Fin.ext hkt₀.symm)
          simp only [true_and, hk2, hk1, ↓reduceIte, hval]; exact hP.drift s₁ a₁ x k hk
        · simp only [true_and, hk1, hk2, ↓reduceIte]; exact hP.drift s₁ a₁ x k hk
    · simp only [show ¬(s₁ = s ∧ a₁ = a ∧ t₀ ≤ k + 1) from fun h ↦ hsa ⟨h.1, h.2.1⟩,
        show ¬(s₁ = s ∧ a₁ = a ∧ t₀ ≤ k) from fun h ↦ hsa ⟨h.1, h.2.1⟩, ↓reduceIte]
      exact hP.drift s₁ a₁ x k hk
  · dsimp only [qSlice, δ]; simp only [↓reduceIte]
    rw [add_min, show p₀ s' + R = 1 by dsimp only [R]; ring]

/-- Finite-time exact recovery along a trajectory: if `ε_t = ε₀ ∈ (0, 1]` for all `t`, every
visit to `(s, a)` at time `t ∈ [N, T]` transitions deterministically to `s'`, `(σ T, α T) = (s, a)`,
and `T ≥ N + 1 / ε₀`, then every CCMLE `P̃` at horizon `T + 1` satisfies `P̃(s, a, s', T) = 1`. -/
theorem ccmle_eq_one_of_deterministic_after [Fintype S] {σ : ℕ → S} {α : ℕ → A}
    {ε : ℕ → ℝ} {ε₀ : ℝ} {N T : ℕ} {s s' : S} {a : A}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (hε_const : ∀ t, ε t = ε₀) (hε_mem : ε₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hobs : ∀ t, N ≤ t → t ≤ T → σ t = s → α t = a → σ (t + 1) = s')
    (hT : (N : ℝ) + 1 / ε₀ ≤ (T : ℝ)) (hvis : σ T = s ∧ α T = a)
    (hccmle : IsCCMLE σ α ε (T + 1) Ptilde) : Ptilde s a s' (Fin.last T) = 1 := by
  classical
  have hε_pos : 0 < ε₀ := hε_mem.1; have hneS : Nonempty S := ⟨s⟩
  have hfeas := (isCCMLE_iff.mp hccmle).1
  have hpos_obs := (hccmle.pos_observed fun t ↦ (hε_const t).symm ▸ hε_pos.le).2
  by_contra hne1
  have hlt1 := lt_of_le_of_ne (hfeas.le_one s a s' (Fin.last T)) hne1
  have hNT : N ≤ T := by
    have : (N : ℝ) < (T : ℝ) := by linarith [one_div_pos.mpr hε_pos]
    exact_mod_cast this.le
  have hσT1 : σ (T + 1) = s' := hobs T hNT le_rfl hvis.1 hvis.2
  let preVisits : Finset ℕ := (Finset.range N).filter (fun t ↦ σ t = s ∧ α t = a)
  let t₀ : ℕ := if hpre : preVisits.Nonempty then preVisits.max' hpre else 0
  have ht₀_le_N : t₀ ≤ N := by
    dsimp only [t₀]; split_ifs with hpre
    · exact (mem_range.mp (mem_filter.mp (max'_mem preVisits hpre)).1).le
    · exact Nat.zero_le N
  have ht₀_lt_T1 : t₀ < T + 1 := by omega
  let p₀ : S → ℝ := if preVisits.Nonempty then (fun x ↦ Ptilde s a x ⟨t₀, ht₀_lt_T1⟩)
    else (fun x ↦ if x = s' then 1 else 0)
  have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun x ↦ by
    dsimp only [p₀]; by_cases h : preVisits.Nonempty
    · simp [h, hfeas.nonneg]
    · simp only [h, ↓reduceIte]; split_ifs <;> norm_num
  have hp₀_sum : ∑ x : S, p₀ x = 1 := by
    dsimp only [p₀]; by_cases h : preVisits.Nonempty
    · simp [h, hfeas.sum_eq_one]
    · simp [h, Finset.sum_ite_eq']
  have hp₀_match : t₀ ≠ 0 → ∀ x, p₀ x = Ptilde s a x ⟨t₀, ht₀_lt_T1⟩ := fun hne x ↦ by
    have hpre : preVisits.Nonempty := by by_contra hn; simp [t₀, hn] at hne
    simp [p₀, hpre]
  obtain ⟨qSlice, hQ_feas, hq_t₀, hq_s'⟩ :=
    exists_ramp_table hε_const hε_pos ht₀_lt_T1 hfeas s s' a p₀ hp₀_nn hp₀_sum hp₀_match
  let Q : S → A → S → Fin (T + 1) → ℝ := fun s₁ a₁ x τ ↦
    if s₁ = s ∧ a₁ = a ∧ t₀ ≤ τ.1 then qSlice τ.1 x else Ptilde s₁ a₁ x τ
  have hQ_dom : ∀ τ : Fin (T + 1),
      Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ ≤ Q (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ := fun τ ↦ by
    dsimp only [Q]; split_ifs with hc
    · by_cases hpre : preVisits.Nonempty
      · rcases lt_or_eq_of_le hc.2.2 with hgt | heq
        · have hgeN : N ≤ τ.1 := by
            by_contra hltN
            have hle : τ.1 ≤ t₀ := by
              simpa [t₀, hpre] using le_max' preVisits τ.1
                (mem_filter.mpr ⟨mem_range.mpr (by omega), hc.1, hc.2.1⟩)
            omega
          rw [hc.1, hc.2.1, hobs τ.1 hgeN (Nat.le_of_lt_succ τ.isLt) hc.1 hc.2.1, hq_s']
          exact le_min (hfeas.le_one _ _ _ _) (by
            simpa [p₀, hpre] using ptilde_drift_iter hε_const hfeas s a s' hc.2.2 τ.isLt)
        · rw [hc.1, hc.2.1, (Fin.ext heq.symm : τ = ⟨t₀, ht₀_lt_T1⟩), Fin.val_mk, hq_t₀]
          simp [p₀, hpre]
      · have hgeN : N ≤ τ.1 := by
          by_contra hltN
          exact hpre ⟨τ.1, mem_filter.mpr ⟨mem_range.mpr (by omega), hc.1, hc.2.1⟩⟩
        rw [hc.1, hc.2.1, hobs τ.1 hgeN (Nat.le_of_lt_succ τ.isLt) hc.1 hc.2.1, hq_s']
        have hnn : 0 ≤ ((τ.1 - t₀ : ℕ) : ℝ) * ε₀ := mul_nonneg (Nat.cast_nonneg _) hε_pos.le
        exact le_min (hfeas.le_one _ _ _ _)
          (by simp only [p₀, hpre, ↓reduceIte]; linarith [hfeas.le_one s a s' τ])
    · exact le_rfl
  have hQ_one : Q s a s' (Fin.last T) = 1 := by
    have ht₀_le_T : t₀ ≤ T := by omega
    dsimp only [Q]; simp only [Fin.val_last, true_and, ht₀_le_T, ↓reduceIte, hq_s']
    have hsub_ge : 1 / ε₀ ≤ ((T - t₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub ht₀_le_T]; linarith [show (t₀ : ℝ) ≤ (N : ℝ) by exact_mod_cast ht₀_le_N]
    have hge1 : 1 ≤ ((T - t₀ : ℕ) : ℝ) * ε₀ := (one_div_mul_cancel hε_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hsub_ge hε_pos.le)
    exact min_eq_left (by linarith [hp₀_nn s'])
  have hopt := (isCCMLE_iff.mp hccmle).2 Q hQ_feas
  have hQP_lt : negLogLikelihood σ α (T + 1) Q < negLogLikelihood σ α (T + 1) Ptilde := by
    rw [negLogLikelihood_def, negLogLikelihood_def,
      sum_ennreal_neg_log_of_pos Finset.univ _ (fun τ _ ↦ (hpos_obs τ).trans_le (hQ_dom τ)),
      sum_ennreal_neg_log_of_pos Finset.univ _ (fun τ _ ↦ hpos_obs τ), EReal.coe_lt_coe_iff]
    refine Finset.sum_lt_sum (fun τ _ ↦ neg_le_neg (Real.log_le_log (hpos_obs τ) (hQ_dom τ)))
      ⟨Fin.last T, Finset.mem_univ _, ?_⟩
    have hpT_pos : 0 < Ptilde s a s' (Fin.last T) := by
      have hp := hpos_obs (Fin.last T); rwa [Fin.val_last, hvis.1, hvis.2, hσT1] at hp
    rw [Fin.val_last, hvis.1, hvis.2, hσT1, hQ_one, Real.log_one, neg_zero]
    exact neg_pos.mpr (Real.log_neg hpT_pos hlt1)
  exact not_lt_of_ge hopt hQP_lt

private lemma ae_obs_of_kernel_eq_one [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) {s s' : S} {a : A}
    {t : ℕ} (hP1 : P s a s' t = 1) :
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π), ω t = s → policyActionAt π ω t = a → ω (t + 1) = s' := by
  classical
  let _ : MeasurableSpace S := ⊤
  rw [ae_iff]
  let E : Set ((Finset.Iic t → S) × S) :=
    {p | p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = s ∧ π t p.1 = a ∧ p.2 ≠ s'}
  have hpre : {ω : ℕ → S | ¬(ω t = s → policyActionAt π ω t = a → ω (t + 1) = s')} =
      (fun ω : ℕ → S ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' E := by
    ext ω; simp [E, policyActionAt_apply]
  have hmE : MeasurableSet E := MeasurableSet.of_discrete
  rw [hpre, ← Measure.map_apply ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
      hmE, ← tvmdpTrajMeasure_map_frestrictLe_compProd hP s₀ π t, Measure.compProd_apply hmE]
  refine (lintegral_eq_zero_iff (by fun_prop)).mpr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hx : x ⟨t, Finset.mem_Iic.mpr le_rfl⟩ = s ∧ π t x = a
  · have hsec : Prod.mk x ⁻¹' E = ({s'} : Set S)ᶜ := by ext y; simp [E, hx.1, hx.2]
    rw [hsec, measure_compl (MeasurableSet.of_discrete) (measure_ne_top _ _), measure_univ,
      policyStepKernel_apply_singleton, hx.1, hx.2, hP1, ENNReal.ofReal_one, tsub_self]
  · have hsec : Prod.mk x ⁻¹' E = ∅ := by
      ext y; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      tauto
    rw [hsec, measure_empty]

/-- Measure-theoretic finite-time exact recovery: under `tvmdpTrajMeasure hP s₀ π`, if
`ε_t = ε₀ ∈ (0, 1]` and `P(s, a, s', t) = 1` for all `t ≥ N`, then almost surely every CCMLE at
horizon `T + 1` with `T ≥ N + 1 / ε₀` and `(ω T, policyActionAt π ω T) = (s, a)` assigns `1` to
`(s, a, s', T)`. -/
theorem ae_ccmle_eq_one_of_deterministic_after [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) {ε : ℕ → ℝ} {ε₀ : ℝ}
    {N : ℕ} {s s' : S} {a : A} (hε_const : ∀ t, ε t = ε₀) (hε_mem : ε₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hP1 : ∀ t, N ≤ t → P s a s' t = 1) :
    ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      ∀ (T : ℕ), (N : ℝ) + 1 / ε₀ ≤ (T : ℝ) → ω T = s → policyActionAt π ω T = a →
        ∀ Ptilde : S → A → S → Fin (T + 1) → ℝ,
          IsCCMLE ω (policyActionAt π ω) ε (T + 1) Ptilde → Ptilde s a s' (Fin.last T) = 1 := by
  have hae_all : ∀ᵐ ω ∂(tvmdpTrajMeasure hP s₀ π),
      ∀ t, N ≤ t → ω t = s → policyActionAt π ω t = a → ω (t + 1) = s' := by
    rw [ae_all_iff]; intro t; by_cases ht : N ≤ t
    · filter_upwards [ae_obs_of_kernel_eq_one hP s₀ π (hP1 t ht)] with ω hω _ hs ha; exact hω hs ha
    · exact Filter.Eventually.of_forall fun _ hNt ↦ (ht hNt).elim
  filter_upwards [hae_all] with ω hω T hT hs ha Ptilde hccmle
  exact ccmle_eq_one_of_deterministic_after hε_const hε_mem
    (fun t hNt _ ↦ hω t hNt) hT ⟨hs, ha⟩ hccmle

/-- A forgetful CCMLE of window length `W` at step `T` (`W ≤ T`) is a CCMLE on the `W + 1`-step
sliding window starting at time `T - W`, using the shifted trajectory, actions, and drift bounds. -/
def IsForgetfulCCMLE [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T W : ℕ)
    (Pforget : S → A → S → Fin (W + 1) → ℝ) : Prop :=
  IsCCMLE (fun k ↦ σ (T - W + k)) (fun k ↦ α (T - W + k)) (fun k ↦ ε (T - W + k)) (W + 1) Pforget

lemma isForgetfulCCMLE_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T W : ℕ)
    (Pforget : S → A → S → Fin (W + 1) → ℝ) :
    IsForgetfulCCMLE σ α ε T W Pforget =
      IsCCMLE (fun k ↦ σ (T - W + k)) (fun k ↦ α (T - W + k)) (fun k ↦ ε (T - W + k)) (W + 1)
        Pforget := by rfl

@[simp, grind =]
lemma isForgetfulCCMLE_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T W : ℕ}
    {Pforget : S → A → S → Fin (W + 1) → ℝ} :
    IsForgetfulCCMLE σ α ε T W Pforget ↔
      IsCCMLE (fun k ↦ σ (T - W + k)) (fun k ↦ α (T - W + k)) (fun k ↦ ε (T - W + k)) (W + 1)
        Pforget := Iff.rfl

/-- Agreement of the forgetful CCMLE with the full CCMLE under the deterministic-after-`N`
condition: for any sliding window `W ≤ T` with `1 / ε₀ ≤ W` and `T ≥ N + 1 / ε₀`, any forgetful
CCMLE `Pforget` and any full CCMLE `Ptilde` both assign `1` to `(s, a, s')` at step `T`. -/
theorem forgetfulCCMLE_eq_one_of_deterministic_after [Fintype S] {σ : ℕ → S} {α : ℕ → A}
    {ε : ℕ → ℝ} {ε₀ : ℝ} {N T W : ℕ} {s s' : S} {a : A}
    {Pforget : S → A → S → Fin (W + 1) → ℝ} {Ptilde : S → A → S → Fin (T + 1) → ℝ}
    (hε_const : ∀ t, ε t = ε₀) (hε_mem : ε₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hobs : ∀ t, N ≤ t → t ≤ T → σ t = s → α t = a → σ (t + 1) = s')
    (hT : (N : ℝ) + 1 / ε₀ ≤ (T : ℝ)) (hW_le : W ≤ T) (hW_ge : 1 / ε₀ ≤ (W : ℝ))
    (hvis : σ T = s ∧ α T = a) (hforget : IsForgetfulCCMLE σ α ε T W Pforget)
    (hccmle : IsCCMLE σ α ε (T + 1) Ptilde) :
    Pforget s a s' (Fin.last W) = 1 ∧
      Pforget s a s' (Fin.last W) = Ptilde s a s' (Fin.last T) := by
  have hfull : Ptilde s a s' (Fin.last T) = 1 :=
    ccmle_eq_one_of_deterministic_after hε_const hε_mem hobs hT hvis hccmle
  let N' : ℕ := N - (T - W)
  have hNW : (N' : ℝ) + 1 / ε₀ ≤ (W : ℝ) := by
    by_cases hle : T - W ≤ N
    · rw [show N' = N - (T - W) from rfl, Nat.cast_sub hle, Nat.cast_sub hW_le]; linarith
    · rw [show N' = 0 from Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero, zero_add]
      exact hW_ge
  have hobs' : ∀ k, N' ≤ k → k ≤ W →
      σ (T - W + k) = s → α (T - W + k) = a → σ (T - W + (k + 1)) = s' := fun k hk1 hk2 hs ha ↦ by
    rw [← Nat.add_assoc]
    exact hobs (T - W + k) (by dsimp only [N'] at hk1; omega) (by omega) hs ha
  have hvis' : σ (T - W + W) = s ∧ α (T - W + W) = a := by rwa [Nat.sub_add_cancel hW_le]
  have hfg : Pforget s a s' (Fin.last W) = 1 :=
    ccmle_eq_one_of_deterministic_after (N := N') (fun k ↦ hε_const (T - W + k)) hε_mem
      hobs' hNW hvis' (isForgetfulCCMLE_iff.mp hforget)
  exact ⟨hfg, hfg.trans hfull.symm⟩

end DeterministicAfterAndForgetful

end Papers.arxiv_1911_12976

end
