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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1911_12976.Defs

/-!
# Estimate Uncertainty, Slice Polytopes, and Active Learning / Control Objectives

Definitions and API for extended CCMLEs, slice sets in `EuclideanSpace ℝ S`, estimate uncertainty
`U^t_{σ,α}(s,a)`, and active learning and control-policy optimization objectives for *Learning and
Planning for Time-Varying MDPs Using Maximum Likelihood Estimation* (`arXiv:1911.12976v2`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.IsCCMLEExtendedFeasible`,
  `Papers.arxiv_1911_12976.restrictFinSucc`, `Papers.arxiv_1911_12976.IsExtendedCCMLE`,
  `Papers.arxiv_1911_12976.ccmleSlicePolytope`: extended CCMLE tables on `{0, …, T}` and slice
  sets `𝒫^T_{σ,α}(s,a,t)` in `EuclideanSpace ℝ S`.
- `Papers.arxiv_1911_12976.augmentedNegLogLikelihood`,
  `Papers.arxiv_1911_12976.IsAugmentedCCMLE`,
  `Papers.arxiv_1911_12976.augmentedSlicePolytope`: one-step augmented CCMLEs and slice sets
  `𝒫^{T+1}_{σ̄_{s'},ᾱ}(s,a,t)` after an additional observation `(s,a,s')` at time `T`.
- `Papers.arxiv_1911_12976.ccmleSensitivity`, `Papers.arxiv_1911_12976.ccmleUncertainty`:
  sensitivity to a single observation and estimate uncertainty `U^t_{σ,α}(s,a)`.
- `Papers.arxiv_1911_12976.totalUncertainty`,
  `Papers.arxiv_1911_12976.IsGreedyOneStepLearningAction`,
  `Papers.arxiv_1911_12976.pathAvgRewardLimInf`,
  `Papers.arxiv_1911_12976.expectedAvgRewardLimInf`,
  `Papers.arxiv_1911_12976.IsOptimalControlPolicy`,
  `Papers.arxiv_1911_12976.expectedCumulativeUncertainty`,
  `Papers.arxiv_1911_12976.IsHorizonLearningPolicy`,
  `Papers.arxiv_1911_12976.expectedBonusReturn`,
  `Papers.arxiv_1911_12976.IsExplorationBonusPolicy`: active learning and exploration-bonus
  control-policy objectives.

## Source correspondence

- Section 2 (`\label{probdef}`, `main.tex:159-172`), Problem 1 (`main.tex:159-161`) and Problem 2
  (`\label{proopt}`, `main.tex:167-172`).
- Section 4 (`\label{unc}`, `main.tex:285-298`), Definition 8.
- Section 5 (`\label{pols}`, `main.tex:316-351`), Eq. (7)–(8).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

/-! ### Section 4: Extended CCMLEs (for `t ≤ T`) and Uncertainty of Estimates -/

section UncertaintyDefs

variable {S A : Type*}

/-- Extended CCMLE feasibility on `Fin (T + 1)` (`t ∈ {0, …, T}`), including the boundary
variables `P̃(·, ·, ·, T)` coupled to `t < T` via the step-wise drift constraints. -/
def IsCCMLEExtendedFeasible [Fintype S] (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) : Prop :=
  IsCCMLEFeasible ε (T + 1) Ptilde

lemma isCCMLEExtendedFeasible_def [Fintype S] (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    IsCCMLEExtendedFeasible ε T Ptilde = IsCCMLEFeasible ε (T + 1) Ptilde := by
  rfl

@[simp, grind =]
lemma isCCMLEExtendedFeasible_iff [Fintype S] {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ} :
    IsCCMLEExtendedFeasible ε T Ptilde ↔ IsCCMLEFeasible ε (T + 1) Ptilde := Iff.rfl

/-- Restrict an extended table on `Fin (T + 1)` to its `Fin T` prefix (`t < T`). -/
def restrictFinSucc (T : ℕ) (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    S → A → S → Fin T → ℝ :=
  fun s a s' t ↦ Ptilde s a s' t.castSucc

lemma restrictFinSucc_def (T : ℕ) (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    restrictFinSucc T Ptilde = fun s a s' t ↦ Ptilde s a s' t.castSucc := by
  rfl

@[simp, grind =]
lemma restrictFinSucc_apply (T : ℕ) (Ptilde : S → A → S → Fin (T + 1) → ℝ)
    (s : S) (a : A) (s' : S) (t : Fin T) :
    restrictFinSucc T Ptilde s a s' t = Ptilde s a s' t.castSucc := by
  rfl

/-- `P̃ : S → A → S → Fin (T + 1) → ℝ` is an extended CCMLE at horizon `T` if it satisfies the
constraints on `{0, …, T}` and minimizes the observed negative log-likelihood over `{0, …, T - 1}`.
-/
def IsExtendedCCMLE [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) : Prop :=
  IsCCMLEExtendedFeasible ε T Ptilde ∧
    ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEExtendedFeasible ε T Q →
      negLogLikelihood σ α T (restrictFinSucc T Ptilde) ≤
        negLogLikelihood σ α T (restrictFinSucc T Q)

lemma isExtendedCCMLE_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    IsExtendedCCMLE σ α ε T Ptilde =
      (IsCCMLEExtendedFeasible ε T Ptilde ∧
        ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEExtendedFeasible ε T Q →
          negLogLikelihood σ α T (restrictFinSucc T Ptilde) ≤
            negLogLikelihood σ α T (restrictFinSucc T Q)) := by
  rfl

@[simp, grind =]
lemma isExtendedCCMLE_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin (T + 1) → ℝ} :
    IsExtendedCCMLE σ α ε T Ptilde ↔
      IsCCMLEExtendedFeasible ε T Ptilde ∧
        ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEExtendedFeasible ε T Q →
          negLogLikelihood σ α T (restrictFinSucc T Ptilde) ≤
            negLogLikelihood σ α T (restrictFinSucc T Q) := Iff.rfl

/-- Slice set `𝒫^T_{σ,α}(s, a, t)` in `EuclideanSpace ℝ S`: for `t ≤ T`, the set of probability
vectors `P̃(s, a, ·, t)` realized by extended CCMLEs on `{0, …, T}`. -/
def ccmleSlicePolytope [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) : Set (EuclideanSpace ℝ S) :=
  {x | ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
    IsExtendedCCMLE σ α ε T Ptilde ∧ x = WithLp.toLp 2 (fun s' ↦ Ptilde s a s' t)}

lemma ccmleSlicePolytope_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleSlicePolytope σ α ε T s a t =
      {x | ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
        IsExtendedCCMLE σ α ε T Ptilde ∧ x = WithLp.toLp 2 (fun s' ↦ Ptilde s a s' t)} := by
  rfl

@[simp, grind =]
lemma mem_ccmleSlicePolytope_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {s : S} {a : A} {t : Fin (T + 1)} {x : EuclideanSpace ℝ S} :
    x ∈ ccmleSlicePolytope σ α ε T s a t ↔
      ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
        IsExtendedCCMLE σ α ε T Ptilde ∧ x = WithLp.toLp 2 (fun s' ↦ Ptilde s a s' t) := Iff.rfl

/-- Augmented negative log-likelihood objective at horizon `T + 1` with an additional hypothetical
transition `(s, a, s')` observed at time `T`:
`-∑_{t=0}^{T-1} log P̃(s_t, a_t, s_{t+1}, t) - log P̃(s, a, s', T)`. -/
def augmentedNegLogLikelihood (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) : EReal :=
  (∑ τ : Fin T, -ENNReal.log
      (ENNReal.ofReal (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc))) +
    (-ENNReal.log (ENNReal.ofReal (Ptilde s a s' (Fin.last T))))

lemma augmentedNegLogLikelihood_def (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S)
    (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    augmentedNegLogLikelihood σ α T s a s' Ptilde =
      (∑ τ : Fin T, -ENNReal.log
          (ENNReal.ofReal (Ptilde (σ τ.1) (α τ.1) (σ (τ.1 + 1)) τ.castSucc))) +
        (-ENNReal.log (ENNReal.ofReal (Ptilde s a s' (Fin.last T)))) := by
  rfl

/-- `P̃` on `Fin (T + 1)` is a CCMLE for `(σ̄_{s'}, ᾱ)`, i.e., feasible on `{0, …, T}` and
minimizing `augmentedNegLogLikelihood σ α T s a s'`. -/
def IsAugmentedCCMLE [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (s' : S) (Ptilde : S → A → S → Fin (T + 1) → ℝ) : Prop :=
  IsCCMLEFeasible ε (T + 1) Ptilde ∧
    ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEFeasible ε (T + 1) Q →
      augmentedNegLogLikelihood σ α T s a s' Ptilde ≤ augmentedNegLogLikelihood σ α T s a s' Q

lemma isAugmentedCCMLE_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (s' : S) (Ptilde : S → A → S → Fin (T + 1) → ℝ) :
    IsAugmentedCCMLE σ α ε T s a s' Ptilde =
      (IsCCMLEFeasible ε (T + 1) Ptilde ∧
        ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEFeasible ε (T + 1) Q →
          augmentedNegLogLikelihood σ α T s a s' Ptilde ≤
            augmentedNegLogLikelihood σ α T s a s' Q) := by
  rfl

@[simp, grind =]
lemma isAugmentedCCMLE_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {s : S} {a : A} {s' : S} {Ptilde : S → A → S → Fin (T + 1) → ℝ} :
    IsAugmentedCCMLE σ α ε T s a s' Ptilde ↔
      IsCCMLEFeasible ε (T + 1) Ptilde ∧
        ∀ Q : S → A → S → Fin (T + 1) → ℝ, IsCCMLEFeasible ε (T + 1) Q →
          augmentedNegLogLikelihood σ α T s a s' Ptilde ≤
            augmentedNegLogLikelihood σ α T s a s' Q := Iff.rfl

/-- Slice set `𝒫^{T+1}_{σ̄_{s'}, ᾱ}(s, a, t)` in `EuclideanSpace ℝ S` after observing one
additional transition `(s, a, s')` at time `T`. -/
def augmentedSlicePolytope [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (s' : S) (t : Fin (T + 1)) : Set (EuclideanSpace ℝ S) :=
  {y | ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
    IsAugmentedCCMLE σ α ε T s a s' Ptilde ∧ y = WithLp.toLp 2 (fun s'' ↦ Ptilde s a s'' t)}

lemma augmentedSlicePolytope_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (s' : S) (t : Fin (T + 1)) :
    augmentedSlicePolytope σ α ε T s a s' t =
      {y | ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
        IsAugmentedCCMLE σ α ε T s a s' Ptilde ∧
          y = WithLp.toLp 2 (fun s'' ↦ Ptilde s a s'' t)} := by
  rfl

@[simp, grind =]
lemma mem_augmentedSlicePolytope_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {s : S} {a : A} {s' : S} {t : Fin (T + 1)} {y : EuclideanSpace ℝ S} :
    y ∈ augmentedSlicePolytope σ α ε T s a s' t ↔
      ∃ Ptilde : S → A → S → Fin (T + 1) → ℝ,
        IsAugmentedCCMLE σ α ε T s a s' Ptilde ∧
          y = WithLp.toLp 2 (fun s'' ↦ Ptilde s a s'' t) := Iff.rfl

/-- Sensitivity term `sup_{s' ∈ S} sup_{x ∈ 𝒫^T(s,a,t), y ∈ 𝒫^{T+1}_{s'}(s,a,t)} d(x, y)`
measuring maximum Euclidean shift of a CCMLE slice under a single additional observation. -/
def ccmleSensitivity [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) : ℝ :=
  sSup {r : ℝ | ∃ s' : S, ∃ x ∈ ccmleSlicePolytope σ α ε T s a t,
    ∃ y ∈ augmentedSlicePolytope σ α ε T s a s' t, r = dist x y}

lemma ccmleSensitivity_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleSensitivity σ α ε T s a t =
      sSup {r : ℝ | ∃ s' : S, ∃ x ∈ ccmleSlicePolytope σ α ε T s a t,
        ∃ y ∈ augmentedSlicePolytope σ α ε T s a s' t, r = dist x y} := by
  rfl

/-- Uncertainty `U^t_{σ,α}(s, a)` of the CCMLE estimates `P̃^T(s, a, ·, t)` at horizon `T` for
`t ≤ T`: `max(ccmleSensitivity, diam(𝒫^T_{σ,α}(s, a, t)))`. -/
def ccmleUncertainty [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) : ℝ :=
  max (ccmleSensitivity σ α ε T s a t) (Metric.diam (ccmleSlicePolytope σ α ε T s a t))

lemma ccmleUncertainty_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (t : Fin (T + 1)) :
    ccmleUncertainty σ α ε T s a t =
      max (ccmleSensitivity σ α ε T s a t) (Metric.diam (ccmleSlicePolytope σ α ε T s a t)) := by
  rfl

end UncertaintyDefs

/-! ### Section 2 & Section 5: Problem Statements and Active Learning / Control Policies -/

section PolicyObjectives

/-- Total environment uncertainty `𝕌(T) = ∑_{(s,a)} U^T_{σ,α}(s, a)`. -/
def totalUncertainty {S A : Type*} [Fintype S] [Fintype A]
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ s : S, ∑ a : A, ccmleUncertainty σ α ε T s a (Fin.last T)

lemma totalUncertainty_def {S A : Type*} [Fintype S] [Fintype A]
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) :
    totalUncertainty σ α ε T = ∑ s : S, ∑ a : A, ccmleUncertainty σ α ε T s a (Fin.last T) := by
  rfl

/-- One-step greedy optimal learning action selection minimizing expected total uncertainty after
taking action `a` from state `s_T`. -/
def IsGreedyOneStepLearningAction {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → S → ℕ → ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) (aStar : A) : Prop := by
  classical
  exact ∀ a : A,
    (∑ s' : S, P (σ T) aStar s' T *
      totalUncertainty (Function.update σ (T + 1) s') (Function.update α T aStar) ε (T + 1)) ≤
    (∑ s' : S, P (σ T) a s' T *
      totalUncertainty (Function.update σ (T + 1) s') (Function.update α T a) ε (T + 1))

@[simp, grind =]
lemma isGreedyOneStepLearningAction_iff {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℕ → ℝ} {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ} {aStar : A} :
    IsGreedyOneStepLearningAction P σ α ε T aStar ↔
      ∀ a : A,
        (∑ s' : S, P (σ T) aStar s' T *
          totalUncertainty (Function.update σ (T + 1) s') (Function.update α T aStar) ε (T + 1)) ≤
        (∑ s' : S, P (σ T) a s' T *
          totalUncertainty (Function.update σ (T + 1) s') (Function.update α T a) ε (T + 1)) := by
  simp only [IsGreedyOneStepLearningAction]

/-- Pathwise `liminf` average reward `liminf_{T → ∞} ((∑_{t=0}^T R(s_t, π_t)) / T)` on an infinite
system run, valued in `EReal`. -/
def pathAvgRewardLimInf {S A : Type*} (R : S → A → ℝ) (π : HistoryPolicy S A)
    (ω : ℕ → S) : EReal :=
  Filter.liminf (fun T : ℕ ↦
    (((∑ t ∈ Finset.Icc 0 T, R (ω t) (policyActionAt π ω t)) / (T : ℝ) : ℝ) : EReal)) atTop

lemma pathAvgRewardLimInf_def {S A : Type*} (R : S → A → ℝ) (π : HistoryPolicy S A)
    (ω : ℕ → S) :
    pathAvgRewardLimInf R π ω =
      Filter.liminf (fun T : ℕ ↦
        (((∑ t ∈ Finset.Icc 0 T, R (ω t) (policyActionAt π ω t)) / (T : ℝ) : ℝ) : EReal))
        atTop := by
  rfl

/-- Expected asymptotic average reward `𝔼[liminf_{T → ∞} (∑_{t=0}^T R(s_t, π_t)) / T]` of a
history policy `π` starting at `s₀` under TVMDP kernel `P`. -/
def expectedAvgRewardLimInf {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (R : S → A → ℝ) (s₀ : S) (π : HistoryPolicy S A) : ℝ := by
  let _ : MeasurableSpace S := ⊤
  exact ∫ ω, (pathAvgRewardLimInf R π ω).toReal ∂(tvmdpTrajMeasure hP s₀ π)

lemma expectedAvgRewardLimInf_def {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (R : S → A → ℝ) (s₀ : S) (π : HistoryPolicy S A) :
    let _ : MeasurableSpace S := ⊤
    expectedAvgRewardLimInf hP R s₀ π =
      ∫ ω, (pathAvgRewardLimInf R π ω).toReal ∂(tvmdpTrajMeasure hP s₀ π) := by
  rfl

/-- `π*` is an optimal infinite-run average reward control policy from initial state `s₀` if it
maximizes `expectedAvgRewardLimInf`. -/
def IsOptimalControlPolicy {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (R : S → A → ℝ) (s₀ : S) (πStar : HistoryPolicy S A) : Prop :=
  ∀ π : HistoryPolicy S A,
    expectedAvgRewardLimInf hP R s₀ π ≤ expectedAvgRewardLimInf hP R s₀ πStar

@[simp, grind =]
lemma isOptimalControlPolicy_iff {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    {hP : IsTVMDPKernel P} {R : S → A → ℝ} {s₀ : S} {πStar : HistoryPolicy S A} :
    IsOptimalControlPolicy hP R s₀ πStar ↔
      ∀ π : HistoryPolicy S A,
        expectedAvgRewardLimInf hP R s₀ π ≤ expectedAvgRewardLimInf hP R s₀ πStar := Iff.rfl

/-- Splice an already-observed history `(σ_0, …, σ_T)`, `(α_0, …, α_{T-1})` with a future roll-out
`ω : ℕ → S` starting at `ω 0 = σ T` under a future history policy `π` from time `T` onward:
states on `[0, T)` agree with `σ`, and states at `T + k` equal `ω k`. -/
def spliceStateRun {S : Type*} (σ : ℕ → S) (T : ℕ) (ω : ℕ → S) : ℕ → S :=
  fun n ↦ if n < T then σ n else ω (n - T)

/-- Splice observed actions `(α_0, …, α_{T-1})` with future actions selected by `π` along `ω`. -/
def spliceActionRun {S A : Type*} (α : ℕ → A) (T : ℕ) (π : HistoryPolicy S A) (ω : ℕ → S) :
    ℕ → A :=
  fun n ↦ if n < T then α n else policyActionAt π ω (n - T)

@[simp]
lemma spliceStateRun_of_lt {S : Type*} (σ : ℕ → S) (T : ℕ) (ω : ℕ → S) {n : ℕ} (hn : n < T) :
    spliceStateRun σ T ω n = σ n := by
  simp [spliceStateRun, hn]

@[simp]
lemma spliceStateRun_add {S : Type*} (σ : ℕ → S) (T : ℕ) (ω : ℕ → S) (k : ℕ) :
    spliceStateRun σ T ω (T + k) = ω k := by
  simp [spliceStateRun]

@[simp]
lemma spliceActionRun_of_lt {S A : Type*} (α : ℕ → A) (T : ℕ) (π : HistoryPolicy S A)
    (ω : ℕ → S) {n : ℕ} (hn : n < T) :
    spliceActionRun α T π ω n = α n := by
  simp [spliceActionRun, hn]

@[simp]
lemma spliceActionRun_add {S A : Type*} (α : ℕ → A) (T : ℕ) (π : HistoryPolicy S A)
    (ω : ℕ → S) (k : ℕ) :
    spliceActionRun α T π ω (T + k) = policyActionAt π ω k := by
  simp [spliceActionRun]

/-- Time-shifted TVMDP kernel `P_{T + ·}` starting from planning time `T`. -/
def shiftTVMDPKernel {S A : Type*} (P : S → A → S → ℕ → ℝ) (T : ℕ) : S → A → S → ℕ → ℝ :=
  fun s a s' t ↦ P s a s' (T + t)

@[simp, grind =]
lemma shiftTVMDPKernel_apply {S A : Type*} (P : S → A → S → ℕ → ℝ) (T : ℕ)
    (s : S) (a : A) (s' : S) (t : ℕ) :
    shiftTVMDPKernel P T s a s' t = P s a s' (T + t) := by
  rfl

lemma IsTVMDPKernel.shift {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (T : ℕ) : IsTVMDPKernel (shiftTVMDPKernel P T) :=
  isTVMDPKernel_iff.mpr
    ⟨fun s a s' t ↦ hP.nonneg s a s' (T + t), fun s a t ↦ hP.sum_eq_one s a (T + t)⟩

/-- Finite-horizon expected cumulative total uncertainty `𝔼[∑_{t=0}^{H-1} 𝕌_ψ(T + t)]` starting
from state `s` at time `T` under a stationary policy `ψ` and assumed CCMLE transition model `P̂`. -/
def expectedCumulativeUncertainty {S A : Type*} [Fintype S] [Fintype A]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ) (s : S) (ψ : StationaryPolicy S A) : ℝ := by
  let _ : MeasurableSpace S := ⊤
  exact ∫ ω, (∑ t ∈ Finset.range H,
    totalUncertainty (spliceStateRun σ T ω) (spliceActionRun α T ψ.toHistoryPolicy ω)
      ε (T + t)) ∂(tvmdpTrajMeasure (hPhat.shift T) s ψ.toHistoryPolicy)

lemma expectedCumulativeUncertainty_def {S A : Type*} [Fintype S] [Fintype A]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ) (s : S) (ψ : StationaryPolicy S A) :
    let _ : MeasurableSpace S := ⊤
    expectedCumulativeUncertainty hPhat σ α ε T H s ψ =
      ∫ ω, (∑ t ∈ Finset.range H,
        totalUncertainty (spliceStateRun σ T ω) (spliceActionRun α T ψ.toHistoryPolicy ω)
          ε (T + t)) ∂(tvmdpTrajMeasure (hPhat.shift T) s ψ.toHistoryPolicy) := by
  rfl

/-- At starting state `s`, `ψ*` minimizes expected cumulative uncertainty over all stationary
policies `ψ : S → A` on horizon `H` at planning time `T`. -/
def IsHorizonLearningPolicy {S A : Type*} [Fintype S] [Fintype A]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ) (s : S) (ψStar : StationaryPolicy S A) :
    Prop :=
  ∀ ψ : StationaryPolicy S A,
    expectedCumulativeUncertainty hPhat σ α ε T H s ψStar ≤
      expectedCumulativeUncertainty hPhat σ α ε T H s ψ

@[simp, grind =]
lemma isHorizonLearningPolicy_iff {S A : Type*} [Fintype S] [Fintype A]
    {Phat : S → A → S → ℕ → ℝ} {hPhat : IsTVMDPKernel Phat}
    {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T H : ℕ} {s : S} {ψStar : StationaryPolicy S A} :
    IsHorizonLearningPolicy hPhat σ α ε T H s ψStar ↔
      ∀ ψ : StationaryPolicy S A,
        expectedCumulativeUncertainty hPhat σ α ε T H s ψStar ≤
          expectedCumulativeUncertainty hPhat σ α ε T H s ψ := Iff.rfl

/-- Finite-horizon expected reward plus uncertainty exploration bonus
`𝔼[∑_{t=0}^{H-1} (R(s_{T+t}, π_{T+t}) + β U_{T+t}(s_{T+t}, π_{T+t}))]` under CCMLE model `P̂`. -/
def expectedBonusReturn {S A : Type*} [Fintype S]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ)
    (π : HistoryPolicy S A) : ℝ := by
  let _ : MeasurableSpace S := ⊤
  exact ∫ ω, (∑ t ∈ Finset.range H,
    (R (ω t) (policyActionAt π ω t) +
      β * ccmleUncertainty (spliceStateRun σ T ω) (spliceActionRun α T π ω)
        ε (T + t) (ω t) (policyActionAt π ω t) (Fin.last (T + t))))
    ∂(tvmdpTrajMeasure (hPhat.shift T) (σ T) π)

lemma expectedBonusReturn_def {S A : Type*} [Fintype S]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ)
    (π : HistoryPolicy S A) :
    let _ : MeasurableSpace S := ⊤
    expectedBonusReturn hPhat R β σ α ε T H π =
      ∫ ω, (∑ t ∈ Finset.range H,
        (R (ω t) (policyActionAt π ω t) +
           β * ccmleUncertainty (spliceStateRun σ T ω) (spliceActionRun α T π ω)
            ε (T + t) (ω t) (policyActionAt π ω t) (Fin.last (T + t))))
        ∂(tvmdpTrajMeasure (hPhat.shift T) (σ T) π) := by
  rfl

/-- `π*` is an optimal exploration-bonus control policy of horizon `H` at planning time `T` if it
maximizes `expectedBonusReturn`. -/
def IsExplorationBonusPolicy {S A : Type*} [Fintype S]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ)
    (πStar : HistoryPolicy S A) : Prop :=
  ∀ π : HistoryPolicy S A,
    expectedBonusReturn hPhat R β σ α ε T H π ≤ expectedBonusReturn hPhat R β σ α ε T H πStar

@[simp, grind =]
lemma isExplorationBonusPolicy_iff {S A : Type*} [Fintype S]
    {Phat : S → A → S → ℕ → ℝ} {hPhat : IsTVMDPKernel Phat}
    {R : S → A → ℝ} {β : ℝ} {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T H : ℕ}
    {πStar : HistoryPolicy S A} :
    IsExplorationBonusPolicy hPhat R β σ α ε T H πStar ↔
      ∀ π : HistoryPolicy S A,
        expectedBonusReturn hPhat R β σ α ε T H π ≤
          expectedBonusReturn hPhat R β σ α ε T H πStar := Iff.rfl

end PolicyObjectives

end Papers.arxiv_1911_12976

end
