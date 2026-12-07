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

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Time-Varying MDPs, Trajectories, Visitation Counters, and CCMLE

Core definitions and foundational API for *Learning and Planning for Time-Varying MDPs Using
Maximum Likelihood Estimation* (`arXiv:1911.12976v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.IsTVMDPKernel`, `Papers.arxiv_1911_12976.SatisfiesDriftBound`,
  `Papers.arxiv_1911_12976.IsTimeInvariantKernel`,
  `Papers.arxiv_1911_12976.IsEventuallyTimeInvariantKernel`: time-varying Markov decision
  process transition kernels, step-wise drift bounds `|P(s,a,s',t+1) - P(s,a,s',t)| ≤ ε_t`,
  time-invariant kernels, and eventually time-invariant (ETI) kernels.
- `Papers.arxiv_1911_12976.HistoryPolicy`, `Papers.arxiv_1911_12976.StationaryPolicy`,
  `Papers.arxiv_1911_12976.policyStepKernel`, `Papers.arxiv_1911_12976.tvmdpTrajMeasure`,
  `Papers.arxiv_1911_12976.policyActionAt`: history-dependent and time-invariant policies and
  canonical Ionescu–Tulcea infinite-run trajectory probability measures on `ℕ → S`.
- `Papers.arxiv_1911_12976.visitCountBetween`, `Papers.arxiv_1911_12976.transCountBetween`,
  `Papers.arxiv_1911_12976.visitCount`, `Papers.arxiv_1911_12976.transCount`: transition and
  state-action visit counters `#_l^k(s,a)` and `#_l^k(s,a,s')`.
- `Papers.arxiv_1911_12976.IsCCMLEFeasible`, `Papers.arxiv_1911_12976.pathLikelihood`,
  `Papers.arxiv_1911_12976.negLogLikelihood`, `Papers.arxiv_1911_12976.IsCCMLE`,
  `Papers.arxiv_1911_12976.ccmleSet`: constrained likelihood and extended-real negative
  log-likelihood (`EReal`, where `-ENNReal.log 0 = ⊤`) for Change-Conscious Maximum Likelihood
  Estimation (CCMLE).

## Source correspondence

- Section 2 (`\label{probdef}`, `main.tex:129-179`), Eq. (1)–(2).
- Section 3 (`\label{estim}`, `main.tex:181-218`), Eq. (3)–(4).

## Formalization notes

See `README.md` (`## Formalization Notes`) for Proposition 3 when `#(s, a) = 0`.
All definitions here follow the compiled equations verbatim.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

/-! ### Section 2: Time-Varying Markov Decision Processes and Drift Bounds -/

section TVMDPDefs

variable {S A : Type*}

/-- A transition probability function `P : S → A → S → ℕ → ℝ` is a valid time-varying Markov
decision process (TVMDP) kernel on a finite state space `S` if its entries are nonnegative and sum
to `1` over next states `s' ∈ S` at every `(s, a, t)`. -/
def IsTVMDPKernel [Fintype S] (P : S → A → S → ℕ → ℝ) : Prop :=
  (∀ s a s' t, 0 ≤ P s a s' t) ∧ ∀ s a t, ∑ s' : S, P s a s' t = 1

lemma isTVMDPKernel_def [Fintype S] (P : S → A → S → ℕ → ℝ) :
    IsTVMDPKernel P = ((∀ s a s' t, 0 ≤ P s a s' t) ∧ ∀ s a t, ∑ s' : S, P s a s' t = 1) := by
  rfl

@[simp, grind =]
lemma isTVMDPKernel_iff [Fintype S] {P : S → A → S → ℕ → ℝ} :
    IsTVMDPKernel P ↔ (∀ s a s' t, 0 ≤ P s a s' t) ∧ ∀ s a t, ∑ s' : S, P s a s' t = 1 :=
  Iff.rfl

lemma IsTVMDPKernel.nonneg [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (s' : S) (t : ℕ) : 0 ≤ P s a s' t :=
  hP.1 s a s' t

lemma IsTVMDPKernel.sum_eq_one [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (t : ℕ) : ∑ s' : S, P s a s' t = 1 :=
  hP.2 s a t

lemma IsTVMDPKernel.le_one [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (s' : S) (t : ℕ) : P s a s' t ≤ 1 := by
  rw [← hP.sum_eq_one s a t]
  exact Finset.single_le_sum (fun x _ ↦ hP.nonneg s a x t) (Finset.mem_univ s')

/-- Convert a valid TVMDP transition slice `P(s, a, ·, t)` into a canonical `PMF S`. -/
def IsTVMDPKernel.toPMF [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (t : ℕ) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal (P s a s' t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ hP.nonneg s a s' t), hP.sum_eq_one s a t,
      ENNReal.ofReal_one])

@[simp, grind =]
lemma IsTVMDPKernel.toPMF_apply [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (t : ℕ) (s' : S) :
    hP.toPMF s a t s' = ENNReal.ofReal (P s a s' t) := by
  simp [IsTVMDPKernel.toPMF]

lemma IsTVMDPKernel.toReal_toPMF_apply [Fintype S] {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P)
    (s : S) (a : A) (t : ℕ) (s' : S) :
    (hP.toPMF s a t s').toReal = P s a s' t := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (hP.nonneg s a s' t)]

/-- Global transition rate-of-change bound:
`|P(s, a, s', t + 1) - P(s, a, s', t)| ≤ ε t` for all `s, s' ∈ S`, `a ∈ A`, and `t ∈ ℕ`. -/
def SatisfiesDriftBound (P : S → A → S → ℕ → ℝ) (ε : ℕ → ℝ) : Prop :=
  ∀ s a s' t, |P s a s' (t + 1) - P s a s' t| ≤ ε t

lemma satisfiesDriftBound_def (P : S → A → S → ℕ → ℝ) (ε : ℕ → ℝ) :
    SatisfiesDriftBound P ε = ∀ s a s' t, |P s a s' (t + 1) - P s a s' t| ≤ ε t := by
  rfl

@[simp, grind =]
lemma satisfiesDriftBound_iff {P : S → A → S → ℕ → ℝ} {ε : ℕ → ℝ} :
    SatisfiesDriftBound P ε ↔ ∀ s a s' t, |P s a s' (t + 1) - P s a s' t| ≤ ε t := Iff.rfl

/-- A TVMDP transition kernel is time-invariant if `P(s, a, s', t) = P(s, a, s', 0)` for all `t`. -/
def IsTimeInvariantKernel (P : S → A → S → ℕ → ℝ) : Prop :=
  ∀ s a s' t, P s a s' t = P s a s' 0

lemma isTimeInvariantKernel_def (P : S → A → S → ℕ → ℝ) :
    IsTimeInvariantKernel P = ∀ s a s' t, P s a s' t = P s a s' 0 := by
  rfl

@[simp, grind =]
lemma isTimeInvariantKernel_iff {P : S → A → S → ℕ → ℝ} :
    IsTimeInvariantKernel P ↔ ∀ s a s' t, P s a s' t = P s a s' 0 := Iff.rfl

/-- A TVMDP transition kernel is eventually time-invariant (ETI) from time `N` onward if
`P(s, a, s', t) = P(s, a, s', N)` for all `t ≥ N`. -/
def IsEventuallyTimeInvariantKernel (P : S → A → S → ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ s a s' t, N ≤ t → P s a s' t = P s a s' N

lemma isEventuallyTimeInvariantKernel_def (P : S → A → S → ℕ → ℝ) (N : ℕ) :
    IsEventuallyTimeInvariantKernel P N = ∀ s a s' t, N ≤ t → P s a s' t = P s a s' N := by
  rfl

@[simp, grind =]
lemma isEventuallyTimeInvariantKernel_iff {P : S → A → S → ℕ → ℝ} {N : ℕ} :
    IsEventuallyTimeInvariantKernel P N ↔ ∀ s a s' t, N ≤ t → P s a s' t = P s a s' N := Iff.rfl

lemma SatisfiesDriftBound.eventuallyTimeInvariant_of_eq_zero {P : S → A → S → ℕ → ℝ}
    {ε : ℕ → ℝ} {N : ℕ} (hdrift : SatisfiesDriftBound P ε) (hε : ∀ t ≥ N, ε t = 0) :
    IsEventuallyTimeInvariantKernel P N := by
  intro s a s' t ht
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hstep : |P s a s' (k + 1) - P s a s' k| ≤ 0 := by
      simpa [hε k hk] using hdrift s a s' k
    have heq : P s a s' (k + 1) = P s a s' k := sub_eq_zero.mp (abs_nonpos_iff.mp hstep)
    exact heq.trans ih

lemma SatisfiesDriftBound.timeInvariant_of_eq_zero {P : S → A → S → ℕ → ℝ} {ε : ℕ → ℝ}
    (hdrift : SatisfiesDriftBound P ε) (hε : ∀ t, ε t = 0) :
    IsTimeInvariantKernel P := fun s a s' t ↦
  (hdrift.eventuallyTimeInvariant_of_eq_zero (N := 0) (fun k _ ↦ hε k)) s a s' t (Nat.zero_le t)

end TVMDPDefs

/-! ### Policies and Canonical Ionescu–Tulcea Trajectory Measures -/

section TrajectoryMeasure

/-- A history-dependent time-varying policy on state space `S` and action space `A`: at each time
step `t : ℕ`, given the state prefix `x : Finset.Iic t → S` (`s_0, …, s_t`), selects an action in
`A`. Note that along any deterministic policy `π`, the past actions `a_0, …, a_{t-1}` are uniquely
determined by `s_0, …, s_t`. -/
abbrev HistoryPolicy (S A : Type*) : Type _ :=
  (t : ℕ) → (Finset.Iic t → S) → A

/-- A time-invariant (stationary) deterministic policy `π : S → A`. -/
abbrev StationaryPolicy (S A : Type*) : Type _ :=
  S → A

/-- Embed a stationary policy `ψ : S → A` as a history-dependent policy reading the current state
`x ⟨t, Finset.mem_Iic.mpr le_rfl⟩`. -/
def StationaryPolicy.toHistoryPolicy {S A : Type*} (ψ : StationaryPolicy S A) :
    HistoryPolicy S A :=
  fun t x ↦ ψ (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩)

@[simp, grind =]
lemma StationaryPolicy.toHistoryPolicy_apply {S A : Type*} (ψ : StationaryPolicy S A)
    (t : ℕ) (x : Finset.Iic t → S) :
    ψ.toHistoryPolicy t x = ψ (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
  rfl

/-- Action taken at time `t` along an infinite state trajectory `ω : ℕ → S` under history policy
`π`. -/
def policyActionAt {S A : Type*} (π : HistoryPolicy S A) (ω : ℕ → S) (t : ℕ) : A :=
  π t (frestrictLe t ω)

lemma policyActionAt_def {S A : Type*} (π : HistoryPolicy S A) (ω : ℕ → S) (t : ℕ) :
    policyActionAt π ω t = π t (frestrictLe t ω) := by
  rfl

@[simp, grind =]
lemma policyActionAt_apply {S A : Type*} (π : HistoryPolicy S A) (ω : ℕ → S) (t : ℕ) :
    policyActionAt π ω t = π t (frestrictLe t ω) := by
  rfl

lemma policyActionAt_stationary {S A : Type*} (ψ : StationaryPolicy S A) (ω : ℕ → S) (t : ℕ) :
    policyActionAt ψ.toHistoryPolicy ω t = ψ (ω t) := by
  rfl

/-- One-step Markov kernel from state prefixes `Finset.Iic t → S` to `S` at step `t`, equipped with
the discrete measurable space `⊤` on the finite state space `S`. -/
def policyStepKernel {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (π : HistoryPolicy S A) (t : ℕ) :
    @Kernel (Finset.Iic t → S) S
      (@MeasurableSpace.pi (Finset.Iic t) (fun _ ↦ S) (fun _ ↦ ⊤)) ⊤ := by
  let _ : MeasurableSpace S := ⊤
  exact Kernel.ofPMF (fun x ↦ hP.toPMF (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (π t x) t)

instance instIsMarkovKernelPolicyStepKernel {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (π : HistoryPolicy S A) (t : ℕ) :
    @IsMarkovKernel (Finset.Iic t → S) S
      (@MeasurableSpace.pi (Finset.Iic t) (fun _ ↦ S) (fun _ ↦ ⊤)) ⊤
      (policyStepKernel hP π t) := by
  let _ : MeasurableSpace S := ⊤
  dsimp only [policyStepKernel]
  infer_instance

/-- Canonical Ionescu–Tulcea probability measure on infinite state runs `ℕ → S` starting at initial
state `s₀` and evolving under TVMDP kernel `P` and history policy `π`. -/
def tvmdpTrajMeasure {S A : Type*} [Fintype S] {P : S → A → S → ℕ → ℝ}
    (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) :
    @Measure (ℕ → S) (@MeasurableSpace.pi ℕ (fun _ ↦ S) (fun _ ↦ ⊤)) := by
  let _ : MeasurableSpace S := ⊤
  exact Kernel.trajMeasure (X := fun _ : ℕ ↦ S) (Measure.dirac s₀) (policyStepKernel hP π)

instance instIsProbabilityMeasureTvmdpTrajMeasure {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) :
    @IsProbabilityMeasure (ℕ → S) (@MeasurableSpace.pi ℕ (fun _ ↦ S) (fun _ ↦ ⊤))
      (tvmdpTrajMeasure hP s₀ π) := by
  let _ : MeasurableSpace S := ⊤
  dsimp only [tvmdpTrajMeasure]
  infer_instance

lemma policyStepKernel_apply_singleton {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (π : HistoryPolicy S A) (t : ℕ)
    (x : Finset.Iic t → S) (s' : S) :
    policyStepKernel hP π t x {s'} =
      ENNReal.ofReal (P (x ⟨t, Finset.mem_Iic.mpr le_rfl⟩) (π t x) s' t) := by
  let _ : MeasurableSpace S := ⊤
  dsimp only [policyStepKernel]
  rw [Kernel.ofPMF_apply_singleton, IsTVMDPKernel.toPMF_apply]

lemma tvmdpTrajMeasure_def {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) :
    tvmdpTrajMeasure hP s₀ π =
      @Kernel.trajMeasure (fun _ : ℕ ↦ S) (fun _ ↦ ⊤)
        (@Measure.dirac S ⊤ s₀) (policyStepKernel hP π) _ := by
  rfl

lemma tvmdpTrajMeasure_map_frestrictLe_compProd {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S) (π : HistoryPolicy S A) (t : ℕ) :
    let _ : MeasurableSpace S := ⊤
    (tvmdpTrajMeasure hP s₀ π).map (frestrictLe t) ⊗ₘ policyStepKernel hP π t =
      (tvmdpTrajMeasure hP s₀ π).map (fun ω ↦ (frestrictLe t ω, ω (t + 1))) := by
  let _ : MeasurableSpace S := ⊤
  dsimp only [tvmdpTrajMeasure]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

end TrajectoryMeasure

/-! ### Visit and Transition Counters along Finite and Infinite Runs -/

section Counters

variable {S A : Type*}

/-- Number of visits `#_l^k(s, a)` to state-action pair `(s, a)` on `[l, k)`:
`#{t ∈ [l, k) | s_t = s ∧ a_t = a}`. -/
def visitCountBetween (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) : ℕ := by
  classical
  exact ((Finset.Ico l k).filter (fun t ↦ σ t = s ∧ α t = a)).card

lemma visitCountBetween_def [DecidableEq S] [DecidableEq A]
    (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) :
    visitCountBetween σ α l k s a =
      ((Finset.Ico l k).filter (fun t ↦ σ t = s ∧ α t = a)).card := by
  simp only [visitCountBetween]
  congr 1
  ext t
  simp

/-- Number of transitions `#_l^k(s, a, s')` on `[l, k)`:
`#{t ∈ [l, k) | s_t = s ∧ a_t = a ∧ s_{t+1} = s'}`. -/
def transCountBetween (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) (s' : S) : ℕ := by
  classical
  exact ((Finset.Ico l k).filter (fun t ↦ σ t = s ∧ α t = a ∧ σ (t + 1) = s')).card

lemma transCountBetween_def [DecidableEq S] [DecidableEq A]
    (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) (s' : S) :
    transCountBetween σ α l k s a s' =
      ((Finset.Ico l k).filter (fun t ↦ σ t = s ∧ α t = a ∧ σ (t + 1) = s')).card := by
  simp only [transCountBetween]
  congr 1
  ext t
  simp

/-- Cumulative state-action visit count `#(s, a) = #_0^T(s, a)` up to horizon `T`. -/
def visitCount (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) : ℕ :=
  visitCountBetween σ α 0 T s a

lemma visitCount_def (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) :
    visitCount σ α T s a = visitCountBetween σ α 0 T s a := by
  rfl

lemma visitCount_eq_card_filter [DecidableEq S] [DecidableEq A]
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) :
    visitCount σ α T s a =
      ((Finset.range T).filter (fun t ↦ σ t = s ∧ α t = a)).card := by
  rw [visitCount_def, visitCountBetween_def, Nat.Ico_zero_eq_range]

/-- Cumulative state-action-next-state transition count `#(s, a, s')` up to `T`. -/
def transCount (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S) : ℕ :=
  transCountBetween σ α 0 T s a s'

lemma transCount_def (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S) :
    transCount σ α T s a s' = transCountBetween σ α 0 T s a s' := by
  rfl

lemma transCount_eq_card_filter [DecidableEq S] [DecidableEq A]
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S) :
    transCount σ α T s a s' =
      ((Finset.range T).filter (fun t ↦ σ t = s ∧ α t = a ∧ σ (t + 1) = s')).card := by
  rw [transCount_def, transCountBetween_def, Nat.Ico_zero_eq_range]

@[simp, grind =]
lemma visitCountBetween_self (σ : ℕ → S) (α : ℕ → A) (l : ℕ) (s : S) (a : A) :
    visitCountBetween σ α l l s a = 0 := by
  classical simp [visitCountBetween]

@[simp, grind =]
lemma transCountBetween_self (σ : ℕ → S) (α : ℕ → A) (l : ℕ) (s : S) (a : A) (s' : S) :
    transCountBetween σ α l l s a s' = 0 := by
  classical simp [transCountBetween]

@[simp, grind =]
lemma visitCount_zero (σ : ℕ → S) (α : ℕ → A) (s : S) (a : A) :
    visitCount σ α 0 s a = 0 :=
  visitCountBetween_self σ α 0 s a

@[simp, grind =]
lemma transCount_zero (σ : ℕ → S) (α : ℕ → A) (s : S) (a : A) (s' : S) :
    transCount σ α 0 s a s' = 0 :=
  transCountBetween_self σ α 0 s a s'

lemma sum_transCountBetween_eq_visitCountBetween [Fintype S]
    (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) :
    ∑ s' : S, transCountBetween σ α l k s a s' = visitCountBetween σ α l k s a := by
  classical
  simp only [transCountBetween, visitCountBetween]
  rw [← Finset.card_biUnion]
  · congr 1
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨s', ht, hs, ha, _⟩ ↦ ⟨ht, hs, ha⟩, fun ⟨ht, hs, ha⟩ ↦ ⟨σ (t + 1), ht, hs, ha, rfl⟩⟩
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      simp only [Finset.mem_filter] at ht₁ ht₂
      exact hne (ht₁.2.2.2.symm.trans ht₂.2.2.2)

lemma sum_transCount_eq_visitCount [Fintype S]
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) :
    ∑ s' : S, transCount σ α T s a s' = visitCount σ α T s a :=
  sum_transCountBetween_eq_visitCountBetween σ α 0 T s a

lemma transCountBetween_le_visitCountBetween
    (σ : ℕ → S) (α : ℕ → A) (l k : ℕ) (s : S) (a : A) (s' : S) :
    transCountBetween σ α l k s a s' ≤ visitCountBetween σ α l k s a := by
  classical
  simp only [transCountBetween, visitCountBetween]
  exact Finset.card_le_card fun t ht ↦ by
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, ht.2.1, ht.2.2.1⟩

lemma transCount_le_visitCount
    (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (s : S) (a : A) (s' : S) :
    transCount σ α T s a s' ≤ visitCount σ α T s a :=
  transCountBetween_le_visitCountBetween σ α 0 T s a s'

lemma visitCount_split (σ : ℕ → S) (α : ℕ → A) {N T : ℕ} (hNT : N ≤ T) (s : S) (a : A) :
    visitCount σ α T s a = visitCount σ α N s a + visitCountBetween σ α N T s a := by
  classical
  simp only [visitCount, visitCountBetween]
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico
    (Nat.zero_le N) hNT]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 N T)

lemma transCount_split (σ : ℕ → S) (α : ℕ → A) {N T : ℕ} (hNT : N ≤ T)
    (s : S) (a : A) (s' : S) :
    transCount σ α T s a s' = transCount σ α N s a s' + transCountBetween σ α N T s a s' := by
  classical
  simp only [transCount, transCountBetween]
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico
    (Nat.zero_le N) hNT]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 N T)

end Counters

/-! ### Section 3: Change-Conscious Maximum Likelihood Estimation (CCMLE) -/

section CCMLEDefs

variable {S A : Type*}

/-- Feasibility of a finite-horizon transition probability table
`P̃ : S → A → S → Fin T → ℝ` for Change-Conscious Maximum Likelihood Estimation: nonnegativity,
row-sum `1` at every `t < T`, and drift `|P̃(s,a,s',t+1) - P̃(s,a,s',t)| ≤ ε_t` for consecutive
times `t, t + 1 < T`. -/
def IsCCMLEFeasible [Fintype S] (ε : ℕ → ℝ) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) : Prop :=
  (∀ s a s' (t : Fin T), 0 ≤ Ptilde s a s' t) ∧
    (∀ s a (t : Fin T), ∑ s' : S, Ptilde s a s' t = 1) ∧
    ∀ s a s' (t : ℕ) (ht : t + 1 < T),
      |Ptilde s a s' ⟨t + 1, ht⟩ - Ptilde s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t

lemma isCCMLEFeasible_def [Fintype S] (ε : ℕ → ℝ) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) :
    IsCCMLEFeasible ε T Ptilde =
      ((∀ s a s' (t : Fin T), 0 ≤ Ptilde s a s' t) ∧
        (∀ s a (t : Fin T), ∑ s' : S, Ptilde s a s' t = 1) ∧
        ∀ s a s' (t : ℕ) (ht : t + 1 < T),
          |Ptilde s a s' ⟨t + 1, ht⟩ - Ptilde s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t) := by
  rfl

@[simp, grind =]
lemma isCCMLEFeasible_iff [Fintype S] {ε : ℕ → ℝ} {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ} :
    IsCCMLEFeasible ε T Ptilde ↔
      (∀ s a s' (t : Fin T), 0 ≤ Ptilde s a s' t) ∧
        (∀ s a (t : Fin T), ∑ s' : S, Ptilde s a s' t = 1) ∧
        ∀ s a s' (t : ℕ) (ht : t + 1 < T),
          |Ptilde s a s' ⟨t + 1, ht⟩ - Ptilde s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t := Iff.rfl

lemma IsCCMLEFeasible.nonneg [Fintype S] {ε : ℕ → ℝ} {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (h : IsCCMLEFeasible ε T Ptilde) (s : S) (a : A) (s' : S) (t : Fin T) :
    0 ≤ Ptilde s a s' t := h.1 s a s' t

lemma IsCCMLEFeasible.sum_eq_one [Fintype S] {ε : ℕ → ℝ} {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (h : IsCCMLEFeasible ε T Ptilde) (s : S) (a : A) (t : Fin T) :
    ∑ s' : S, Ptilde s a s' t = 1 := h.2.1 s a t

lemma IsCCMLEFeasible.drift [Fintype S] {ε : ℕ → ℝ} {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (h : IsCCMLEFeasible ε T Ptilde) (s : S) (a : A) (s' : S) (t : ℕ) (ht : t + 1 < T) :
    |Ptilde s a s' ⟨t + 1, ht⟩ - Ptilde s a s' ⟨t, Nat.lt_of_succ_lt ht⟩| ≤ ε t :=
  h.2.2 s a s' t ht

lemma IsCCMLEFeasible.le_one [Fintype S] {ε : ℕ → ℝ} {T : ℕ} {Ptilde : S → A → S → Fin T → ℝ}
    (h : IsCCMLEFeasible ε T Ptilde) (s : S) (a : A) (s' : S) (t : Fin T) :
    Ptilde s a s' t ≤ 1 := by
  rw [← h.sum_eq_one s a t]
  exact Finset.single_le_sum (fun x _ ↦ h.nonneg s a x t) (Finset.mem_univ s')

/-- Uniform transition table `1 / |S|` on `Fin T`, feasible whenever `S` is nonempty and `ε ≥ 0`. -/
def uniformCCMLETable [Fintype S] (T : ℕ) : S → A → S → Fin T → ℝ :=
  fun _ _ _ _ ↦ (Fintype.card S : ℝ)⁻¹

@[simp, grind =]
lemma uniformCCMLETable_apply [Fintype S] (T : ℕ) (s : S) (a : A) (s' : S) (t : Fin T) :
    uniformCCMLETable T s a s' t = (Fintype.card S : ℝ)⁻¹ := by
  rfl

lemma isCCMLEFeasible_uniformCCMLETable [Fintype S] [Nonempty S] {ε : ℕ → ℝ}
    (hε : ∀ t, 0 ≤ ε t) (T : ℕ) :
    IsCCMLEFeasible ε T (uniformCCMLETable (S := S) (A := A) T) := by
  refine ⟨fun _ _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card S)),
    fun _ _ _ ↦ ?_, fun _ _ _ t _ ↦ ?_⟩
  · simp [uniformCCMLETable, Finset.sum_const, nsmul_eq_mul]
  · simp [uniformCCMLETable, hε t]

/-- Path likelihood `∏_{t=0}^{T-1} P̃(s_t, a_t, s_{t+1}, t)` along `(σ, α)` up to time `T`. -/
def pathLikelihood (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) : ℝ :=
  ∏ t : Fin T, Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t

lemma pathLikelihood_def (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) :
    pathLikelihood σ α T Ptilde = ∏ t : Fin T, Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t := by
  rfl

/-- Extended-real negative log-likelihood `∑_{t=0}^{T-1} (-log P̃(s_t, a_t, s_{t+1}, t))` in
`EReal`, using `ENNReal.log` on `ENNReal.ofReal` so `P̃ = 0` yields `-ENNReal.log 0 = ⊤`. -/
def negLogLikelihood (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) : EReal :=
  ∑ t : Fin T, -ENNReal.log (ENNReal.ofReal (Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t))

lemma negLogLikelihood_def (σ : ℕ → S) (α : ℕ → A) (T : ℕ) (Ptilde : S → A → S → Fin T → ℝ) :
    negLogLikelihood σ α T Ptilde =
      ∑ t : Fin T, -ENNReal.log (ENNReal.ofReal (Ptilde (σ t.1) (α t.1) (σ (t.1 + 1)) t)) := by
  rfl

/-- `P̃` is a Change-Conscious Maximum Likelihood Estimate (CCMLE) at horizon `T` if it is
feasible and minimizes the extended-real negative log-likelihood `negLogLikelihood`. -/
def IsCCMLE [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin T → ℝ) : Prop :=
  IsCCMLEFeasible ε T Ptilde ∧
    ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
      negLogLikelihood σ α T Ptilde ≤ negLogLikelihood σ α T Q

lemma isCCMLE_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (Ptilde : S → A → S → Fin T → ℝ) :
    IsCCMLE σ α ε T Ptilde =
      (IsCCMLEFeasible ε T Ptilde ∧
        ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
          negLogLikelihood σ α T Ptilde ≤ negLogLikelihood σ α T Q) := by
  rfl

@[simp, grind =]
lemma isCCMLE_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin T → ℝ} :
    IsCCMLE σ α ε T Ptilde ↔
      IsCCMLEFeasible ε T Ptilde ∧
        ∀ Q : S → A → S → Fin T → ℝ, IsCCMLEFeasible ε T Q →
          negLogLikelihood σ α T Ptilde ≤ negLogLikelihood σ α T Q := Iff.rfl

/-- Set `𝒫^T` of all CCMLE transition tables up to time `T`. -/
def ccmleSet [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) :
    Set (S → A → S → Fin T → ℝ) :=
  {Ptilde | IsCCMLE σ α ε T Ptilde}

lemma ccmleSet_def [Fintype S] (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) :
    ccmleSet σ α ε T = {Ptilde | IsCCMLE σ α ε T Ptilde} := by
  rfl

@[simp, grind =]
lemma mem_ccmleSet_iff [Fintype S] {σ : ℕ → S} {α : ℕ → A} {ε : ℕ → ℝ} {T : ℕ}
    {Ptilde : S → A → S → Fin T → ℝ} :
    Ptilde ∈ ccmleSet σ α ε T ↔ IsCCMLE σ α ε T Ptilde := Iff.rfl

end CCMLEDefs

end Papers.arxiv_1911_12976

end
