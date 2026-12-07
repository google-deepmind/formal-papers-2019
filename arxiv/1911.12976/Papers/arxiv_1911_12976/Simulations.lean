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

public import Papers.arxiv_1911_12976.AsymptoticETI
public import Papers.arxiv_1911_12976.CCMLE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Section 5 Policy Existence and Section 6 Numerical Examples

Formalization of finite-horizon optimal learning and exploration-bonus control policy existence
(Section 5) and the analytical TVMDP models, drift bounds, uncertainty scaling, and theoretical
instantiations for the simulation scenarios (Sections 6.1–6.3) of *Learning and Planning for
Time-Varying MDPs Using Maximum Likelihood Estimation* (`arXiv:1911.12976v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1911_12976.exists_isGreedyOneStepLearningAction`,
  `Papers.arxiv_1911_12976.exists_isHorizonLearningPolicy`,
  `Papers.arxiv_1911_12976.expectedBonusReturn_congr_lt`,
  `Papers.arxiv_1911_12976.exists_isExplorationBonusPolicy`: existence of optimal greedy
  one-step, finite-horizon learning, and exploration-bonus control policies.
- `Papers.arxiv_1911_12976.GridAction`, `Papers.arxiv_1911_12976.GridState`,
  `Papers.arxiv_1911_12976.patrolKernel`: Section 6.1 `n × n` gridworld patrolling TVMDP with
  wall bounce-back and eventually time-invariant switching dynamics (`N = 100`, `ε = 1 / 100`),
  together with Theorem 4, Theorem 5 (`T ≥ 200`), and Remark 11 instantiations on the `5 × 5` grid.
- `Papers.arxiv_1911_12976.periodicTwoStateKernel`,
  `Papers.arxiv_1911_12976.TwoStateControlAction`,
  `Papers.arxiv_1911_12976.periodicControlKernel`,
  `Papers.arxiv_1911_12976.periodicControlReward`,
  `Papers.arxiv_1911_12976.ccmleUncertainty_fin2_eq_sqrt_two_mul_switchUncertainty`: Section 6.2
  periodic two-state TVMDP, Eq. (9) drift bound `(1 - cos(1/100) + sin(1/100)) / 2`, controlled
  two-state TVMDP, and exact `√2` scaling of `ccmleUncertainty` on two outcomes.
- `Papers.arxiv_1911_12976.mabTVMDPKernel`, `Papers.arxiv_1911_12976.mabReward`: Section 6.3
  multi-armed bandit TVMDP and analytical drift margins (`≤ 0.095 ≤ 0.25 / 2.5` overall and
  `≤ 0.038 ≤ 0.25 / 6.5` on arm 5).

## Source correspondence

- Section 5 (`\label{pols}`, `main.tex:316-351`), Eq. (7)–(8).
- Section 6.1 (`\label{sim1}`, `main.tex:389-480`).
- Section 6.2 (`\label{sim2}`, `main.tex:482-601`), Eq. (9)
  (`\label{vare}`, `main.tex:515-518`) and `√2` uncertainty scaling (`main.tex:583`).
- Section 6.3 (`\label{mab}`, `main.tex:602-624`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1911_12976

/-! ### Section 5: Existence of Optimal Learning and Control Policies -/

section PolicyExistence

/-- On finite state and action spaces, there always exists a greedy one-step optimal learning
action minimizing expected total uncertainty at step `T + 1`. -/
theorem exists_isGreedyOneStepLearningAction {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → S → ℕ → ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ) :
    ∃ aStar : A, IsGreedyOneStepLearningAction P σ α ε T aStar := by
  classical
  let obj : A → ℝ := fun a ↦ ∑ s' : S,
    P (σ T) a s' T *
      totalUncertainty (Function.update σ (T + 1) s') (Function.update α T a) ε (T + 1)
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_min_image Finset.univ obj Finset.univ_nonempty
  exact ⟨aStar, isGreedyOneStepLearningAction_iff.mpr fun a ↦ haStar a (Finset.mem_univ a)⟩

/-- On finite state and action spaces, there always exists a stationary policy minimizing
finite-horizon expected cumulative uncertainty over `StationaryPolicy S A = S → A`. -/
theorem exists_isHorizonLearningPolicy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ) (s : S) :
    ∃ ψStar : StationaryPolicy S A, IsHorizonLearningPolicy hPhat σ α ε T H s ψStar := by
  classical
  obtain ⟨ψStar, _, hψStar⟩ := Finset.exists_min_image
    (Finset.univ : Finset (StationaryPolicy S A))
    (expectedCumulativeUncertainty hPhat σ α ε T H s) Finset.univ_nonempty
  exact ⟨ψStar, isHorizonLearningPolicy_iff.mpr fun ψ ↦ hψStar ψ (Finset.mem_univ ψ)⟩

private lemma partialTraj_congr {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ₁ κ₂ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    {k : ℕ} (hκ : ∀ j < k, κ₁ j = κ₂ j) :
    Kernel.partialTraj κ₁ 0 k = Kernel.partialTraj κ₂ 0 k := by
  induction k with
  | zero => rw [Kernel.partialTraj_self, Kernel.partialTraj_self]
  | succ m ih =>
    rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le m),
      Kernel.partialTraj_succ_eq_comp (Nat.zero_le m),
      Kernel.partialTraj_succ_self m, Kernel.partialTraj_succ_self m,
      hκ m (Nat.lt_succ_self m), ih (fun j hj ↦ hκ j (Nat.lt_succ_of_lt hj))]

private lemma tvmdpTrajMeasure_map_frestrictLe_congr {S A : Type*} [Fintype S]
    {P : S → A → S → ℕ → ℝ} (hP : IsTVMDPKernel P) (s₀ : S)
    {π₁ π₂ : HistoryPolicy S A} {k : ℕ} (hπ : ∀ j < k, ∀ x, π₁ j x = π₂ j x) :
    let _ : MeasurableSpace S := ⊤
    (tvmdpTrajMeasure hP s₀ π₁).map (frestrictLe k) =
      (tvmdpTrajMeasure hP s₀ π₂).map (frestrictLe k) := by
  intro _
  have hker : ∀ j < k, policyStepKernel hP π₁ j = policyStepKernel hP π₂ j := by
    intro j hj
    refine Kernel.ext fun x ↦ Measure.ext_iff_singleton.mpr fun s' ↦ ?_
    rw [policyStepKernel_apply_singleton, policyStepKernel_apply_singleton, hπ j hj x]
  have hpt : Kernel.partialTraj (X := fun _ : ℕ ↦ S) (policyStepKernel hP π₁) 0 k =
      Kernel.partialTraj (X := fun _ : ℕ ↦ S) (policyStepKernel hP π₂) 0 k :=
    partialTraj_congr (X := fun _ : ℕ ↦ S) (policyStepKernel hP π₁)
      (policyStepKernel hP π₂) hker
  have htr : ∀ π : HistoryPolicy S A,
      (tvmdpTrajMeasure hP s₀ π).map (frestrictLe k) =
        (Kernel.partialTraj (X := fun _ : ℕ ↦ S) (policyStepKernel hP π) 0 k) ∘ₘ
          ((@Measure.dirac S ⊤ s₀).map (MeasurableEquiv.piUnique _).symm) := fun π ↦ by
    rw [tvmdpTrajMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (measurable_frestrictLe k),
      Kernel.traj_map_frestrictLe]
  rw [htr π₁, htr π₂, hpt]

private lemma ccmleUncertainty_congr {S A : Type*} [Fintype S]
    {σ₁ σ₂ : ℕ → S} {α₁ α₂ : ℕ → A} {ε : ℕ → ℝ} {K : ℕ}
    (hσ : ∀ n ≤ K, σ₁ n = σ₂ n) (hα : ∀ n < K, α₁ n = α₂ n)
    (s : S) (a : A) (u : Fin (K + 1)) :
    ccmleUncertainty σ₁ α₁ ε K s a u = ccmleUncertainty σ₂ α₂ ε K s a u := by
  have hnll : ∀ Q : S → A → S → Fin K → ℝ,
      negLogLikelihood σ₁ α₁ K Q = negLogLikelihood σ₂ α₂ K Q := fun Q ↦ by
    rw [negLogLikelihood_def, negLogLikelihood_def]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hσ τ.1 (Nat.le_of_lt τ.isLt), hα τ.1 τ.isLt, hσ (τ.1 + 1) τ.isLt]
  have haugnll : ∀ s' (Q : S → A → S → Fin (K + 1) → ℝ),
      augmentedNegLogLikelihood σ₁ α₁ K s a s' Q =
        augmentedNegLogLikelihood σ₂ α₂ K s a s' Q := fun s' Q ↦ by
    rw [augmentedNegLogLikelihood_def, augmentedNegLogLikelihood_def]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hσ τ.1 (Nat.le_of_lt τ.isLt), hα τ.1 τ.isLt, hσ (τ.1 + 1) τ.isLt]
  have hpoly : ccmleSlicePolytope σ₁ α₁ ε K s a u = ccmleSlicePolytope σ₂ α₂ ε K s a u := by
    ext x
    simp only [mem_ccmleSlicePolytope_iff, isExtendedCCMLE_iff, hnll]
  have haug : ∀ s', augmentedSlicePolytope σ₁ α₁ ε K s a s' u =
      augmentedSlicePolytope σ₂ α₂ ε K s a s' u := fun s' ↦ by
    ext y
    simp only [mem_augmentedSlicePolytope_iff, isAugmentedCCMLE_iff, haugnll]
  have hsens : ccmleSensitivity σ₁ α₁ ε K s a u = ccmleSensitivity σ₂ α₂ ε K s a u := by
    rw [ccmleSensitivity_def, ccmleSensitivity_def]
    simp only [hpoly, haug]
  rw [ccmleUncertainty_def, ccmleUncertainty_def, hsens, hpoly]

private lemma bonusIntegrand_congr {S A : Type*} [Fintype S]
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T m : ℕ)
    {ω₁ ω₂ : ℕ → S} {π₁ π₂ : HistoryPolicy S A}
    (hω : ∀ k ≤ m, ω₁ k = ω₂ k) (hπ : ∀ t ≤ m, ∀ x, π₁ t x = π₂ t x) :
    (∑ t ∈ Finset.range (m + 1),
      (R (ω₁ t) (policyActionAt π₁ ω₁ t) +
        β * ccmleUncertainty (spliceStateRun σ T ω₁) (spliceActionRun α T π₁ ω₁)
          ε (T + t) (ω₁ t) (policyActionAt π₁ ω₁ t) (Fin.last (T + t)))) =
    (∑ t ∈ Finset.range (m + 1),
      (R (ω₂ t) (policyActionAt π₂ ω₂ t) +
        β * ccmleUncertainty (spliceStateRun σ T ω₂) (spliceActionRun α T π₂ ω₂)
          ε (T + t) (ω₂ t) (policyActionAt π₂ ω₂ t) (Fin.last (T + t)))) := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  have hact : ∀ j ≤ m, policyActionAt π₁ ω₁ j = policyActionAt π₂ ω₂ j := fun j hjm ↦ by
    rw [policyActionAt_apply, policyActionAt_apply, hπ j hjm]
    congr 1
    ext ⟨k, hk⟩
    exact hω k ((Finset.mem_Iic.mp hk).trans hjm)
  have hunc : ccmleUncertainty (spliceStateRun σ T ω₁) (spliceActionRun α T π₁ ω₁)
        ε (T + t) (ω₁ t) (policyActionAt π₁ ω₁ t) (Fin.last (T + t)) =
      ccmleUncertainty (spliceStateRun σ T ω₂) (spliceActionRun α T π₂ ω₂)
        ε (T + t) (ω₂ t) (policyActionAt π₂ ω₂ t) (Fin.last (T + t)) := by
    rw [hω t htm, hact t htm]
    refine ccmleUncertainty_congr (fun n hn ↦ ?_) (fun n hn ↦ ?_) _ _ _
    · rcases lt_or_ge n T with hnT | hTn
      · rw [spliceStateRun_of_lt _ _ _ hnT, spliceStateRun_of_lt _ _ _ hnT]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTn
        rw [spliceStateRun_add, spliceStateRun_add]
        exact hω k (by omega)
    · rcases lt_or_ge n T with hnT | hTn
      · rw [spliceActionRun_of_lt _ _ _ _ hnT, spliceActionRun_of_lt _ _ _ _ hnT]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hTn
        rw [spliceActionRun_add, spliceActionRun_add]
        exact hact k (by omega)
  rw [hunc, hω t htm, hact t htm]

/-- If two history policies `π₁` and `π₂` agree at all steps `t < H`, then they achieve the exact
same finite-horizon expected exploration-bonus return `expectedBonusReturn`. -/
theorem expectedBonusReturn_congr_lt {S A : Type*} [Fintype S]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ)
    {π₁ π₂ : HistoryPolicy S A} (hπ : ∀ t < H, ∀ x, π₁ t x = π₂ t x) :
    expectedBonusReturn hPhat R β σ α ε T H π₁ =
      expectedBonusReturn hPhat R β σ α ε T H π₂ := by
  let _ : MeasurableSpace S := ⊤
  cases H with
  | zero => simp [expectedBonusReturn_def]
  | succ m =>
    let extPref (x : Finset.Iic m → S) : ℕ → S := fun k ↦
      if hk : k ≤ m then x ⟨k, Finset.mem_Iic.mpr hk⟩ else σ T
    let F (π : HistoryPolicy S A) (x : Finset.Iic m → S) : ℝ :=
      ∑ t ∈ Finset.range (m + 1),
        (R (extPref x t) (policyActionAt π (extPref x) t) +
          β * ccmleUncertainty (spliceStateRun σ T (extPref x))
            (spliceActionRun α T π (extPref x))
            ε (T + t) (extPref x t) (policyActionAt π (extPref x) t) (Fin.last (T + t)))
    have hF_eq : ∀ π ω,
        (∑ t ∈ Finset.range (m + 1),
          (R (ω t) (policyActionAt π ω t) +
            β * ccmleUncertainty (spliceStateRun σ T ω) (spliceActionRun α T π ω)
              ε (T + t) (ω t) (policyActionAt π ω t) (Fin.last (T + t)))) =
        F π (frestrictLe m ω) := fun π ω ↦ by
      refine bonusIntegrand_congr R β σ α ε T m (fun k hk ↦ ?_) (fun _ _ _ ↦ rfl)
      simp [extPref, hk, Preorder.frestrictLe_apply]
    have hF_congr : F π₁ = F π₂ := by
      ext x
      exact bonusIntegrand_congr R β σ α ε T m (fun _ _ ↦ rfl)
        (fun t htm ↦ hπ t (Nat.lt_succ_of_le htm))
    have hmeas : AEStronglyMeasurable (F π₁)
        ((tvmdpTrajMeasure (hPhat.shift T) (σ T) π₁).map (frestrictLe m)) := by
      let _ : DiscreteMeasurableSpace (Finset.Iic m → S) := inferInstance
      exact Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable
    have hmap : (tvmdpTrajMeasure (hPhat.shift T) (σ T) π₁).map (frestrictLe m) =
        (tvmdpTrajMeasure (hPhat.shift T) (σ T) π₂).map (frestrictLe m) :=
      tvmdpTrajMeasure_map_frestrictLe_congr (hPhat.shift T) (σ T)
        fun j hj ↦ hπ j (hj.trans (Nat.lt_succ_self m))
    rw [expectedBonusReturn_def, expectedBonusReturn_def]
    simp_rw [hF_eq]
    rw [← integral_map (measurable_frestrictLe m).aemeasurable hmeas, hmap, hF_congr,
      integral_map (measurable_frestrictLe m).aemeasurable (hF_congr ▸ hmap ▸ hmeas)]

/-- On finite state and action spaces, there always exists an optimal exploration-bonus control
policy `πStar : HistoryPolicy S A` maximizing `expectedBonusReturn` over horizon `H`. -/
theorem exists_isExplorationBonusPolicy {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    {Phat : S → A → S → ℕ → ℝ} (hPhat : IsTVMDPKernel Phat)
    (R : S → A → ℝ) (β : ℝ) (σ : ℕ → S) (α : ℕ → A) (ε : ℕ → ℝ) (T H : ℕ) :
    ∃ πStar : HistoryPolicy S A, IsExplorationBonusPolicy hPhat R β σ α ε T H πStar := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  let PrefixPolicy := (t : Fin H) → (Finset.Iic t.1 → S) → A
  let a₀ : A := Classical.arbitrary A
  let embed (p : PrefixPolicy) : HistoryPolicy S A := fun t x ↦
    if ht : t < H then p ⟨t, ht⟩ x else a₀
  obtain ⟨pStar, _, hpStar⟩ := Finset.exists_max_image (Finset.univ : Finset PrefixPolicy)
    (fun p ↦ expectedBonusReturn hPhat R β σ α ε T H (embed p)) Finset.univ_nonempty
  refine ⟨embed pStar, isExplorationBonusPolicy_iff.mpr fun π ↦ ?_⟩
  let p : PrefixPolicy := fun t x ↦ π t.1 x
  have heq : expectedBonusReturn hPhat R β σ α ε T H π =
      expectedBonusReturn hPhat R β σ α ε T H (embed p) :=
    expectedBonusReturn_congr_lt hPhat R β σ α ε T H fun t ht x ↦ by
      simp [embed, ht, p]
  rw [heq]
  exact hpStar p (Finset.mem_univ p)

end PolicyExistence

/-! ### Section 6.1: Gridworld Patrol with ETI Dynamics -/

section PatrolSimulation

/-- Five patrolling actions on the gridworld: move north, east, south, west, or stay in place. -/
inductive GridAction : Type
  | north
  | east
  | south
  | west
  | stay
  deriving DecidableEq

instance instInhabitedGridAction : Inhabited GridAction := ⟨.north⟩

instance instFintypeGridAction : Fintype GridAction where
  elems := {.north, .east, .south, .west, .stay}
  complete a := by cases a <;> simp

/-- `(n + 2) × (n + 2)` grid coordinates modeling an `n × n` interior (`1 ≤ i, j ≤ n`) surrounded
by a 1-tile outer wall border (`i ∈ {0, n + 1}` or `j ∈ {0, n + 1}`). -/
abbrev GridState (n : ℕ) : Type := Fin (n + 2) × Fin (n + 2)

/-- Predicate identifying non-edge interior grid tiles `1 ≤ i ≤ n` and `1 ≤ j ≤ n`. -/
def isInteriorTile (n : ℕ) (s : GridState n) : Prop :=
  1 ≤ s.1.1 ∧ s.1.1 ≤ n ∧ 1 ≤ s.2.1 ∧ s.2.1 ≤ n

instance instDecidablePredIsInteriorTile (n : ℕ) : DecidablePred (isInteriorTile n) :=
  fun s ↦ inferInstanceAs (Decidable (1 ≤ s.1.1 ∧ s.1.1 ≤ n ∧ 1 ≤ s.2.1 ∧ s.2.1 ≤ n))

/-- One-step northward target tile on `GridState n` (capped at north wall `n + 1`). -/
def gridNorth (n : ℕ) (s : GridState n) : GridState n :=
  (s.1, ⟨min (s.2.1 + 1) (n + 1), by omega⟩)

/-- One-step southward target tile on `GridState n` (floored at south wall `0`). -/
def gridSouth (n : ℕ) (s : GridState n) : GridState n :=
  (s.1, ⟨s.2.1 - 1, by omega⟩)

/-- One-step eastward target tile on `GridState n` (capped at east wall `n + 1`). -/
def gridEast (n : ℕ) (s : GridState n) : GridState n :=
  (⟨min (s.1.1 + 1) (n + 1), by omega⟩, s.2)

/-- One-step westward target tile on `GridState n` (floored at west wall `0`). -/
def gridWest (n : ℕ) (s : GridState n) : GridState n :=
  (⟨s.1.1 - 1, by omega⟩, s.2)

/-- Wall bounce-back target on `GridState n`, returning border coordinates to the nearest interior
tile `1 ≤ i, j ≤ n`. -/
def gridBounce (n : ℕ) (s : GridState n) : GridState n :=
  (⟨min (max 1 s.1.1) n, by omega⟩, ⟨min (max 1 s.2.1) n, by omega⟩)

/-- Time-varying opposite-direction switch probability `min(1, t / 100)` of Section 6.1. -/
def patrolSwitchProb (t : ℕ) : ℝ :=
  min 1 ((t : ℝ) / 100)

/-- Section 6.1 patrolling TVMDP kernel on the `(n + 2) × (n + 2)` walled gridworld:
on interior tiles, actions `north`/`south` (resp. `east`/`west`) flip directions linearly over
`t ∈ [0, 100]` and become deterministic from `t = 100` onward; on wall tiles, every action
bounces deterministically to the nearest interior tile. -/
def patrolKernel (n : ℕ) : GridState n → GridAction → GridState n → ℕ → ℝ :=
  fun s a s' t ↦
    if isInteriorTile n s then
      match a with
      | .north =>
          if s' = gridNorth n s then 1 - patrolSwitchProb t
          else if s' = gridSouth n s then patrolSwitchProb t else 0
      | .east =>
          if s' = gridEast n s then 1 - patrolSwitchProb t
          else if s' = gridWest n s then patrolSwitchProb t else 0
      | .south =>
          if s' = gridSouth n s then 1 - patrolSwitchProb t
          else if s' = gridNorth n s then patrolSwitchProb t else 0
      | .west =>
          if s' = gridWest n s then 1 - patrolSwitchProb t
          else if s' = gridEast n s then patrolSwitchProb t else 0
      | .stay => if s' = s then 1 else 0
    else if s' = gridBounce n s then 1 else 0

private lemma patrolSwitchProb_nonneg (t : ℕ) : 0 ≤ patrolSwitchProb t :=
  le_min zero_le_one (div_nonneg (Nat.cast_nonneg t) (by norm_num))

private lemma patrolSwitchProb_le_one (t : ℕ) : patrolSwitchProb t ≤ 1 :=
  min_le_left _ _

private lemma patrolSwitchProb_eq_one {t : ℕ} (ht : 100 ≤ t) : patrolSwitchProb t = 1 := by
  refine min_eq_left ?_
  have h : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

private lemma patrolSwitchProb_step_le {t : ℕ} (ht : t < 100) :
    |patrolSwitchProb (t + 1) - patrolSwitchProb t| ≤ 1 / 100 := by
  have ht1 : (t : ℝ) + 1 ≤ 100 := by exact_mod_cast ht
  have ht0 : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have h1 : patrolSwitchProb (t + 1) = ((t : ℝ) + 1) / 100 := by
    rw [patrolSwitchProb, Nat.cast_succ, min_eq_right (by linarith)]
  have h2 : patrolSwitchProb t = (t : ℝ) / 100 := by
    rw [patrolSwitchProb, min_eq_right (by linarith)]
  rw [h1, h2, show ((t : ℝ) + 1) / 100 - (t : ℝ) / 100 = 1 / 100 by ring]
  norm_num

private lemma gridNorth_ne_gridSouth {n : ℕ} {s : GridState n} (hs : isInteriorTile n s) :
    gridNorth n s ≠ gridSouth n s := by
  rcases hs with ⟨_, _, hj1, hjn⟩
  intro heq
  have h2 := congrArg (fun p : GridState n ↦ p.2.1) heq
  dsimp only [gridNorth, gridSouth] at h2
  omega

private lemma gridEast_ne_gridWest {n : ℕ} {s : GridState n} (hs : isInteriorTile n s) :
    gridEast n s ≠ gridWest n s := by
  rcases hs with ⟨hi1, hin, _, _⟩
  intro heq
  have h1 := congrArg (fun p : GridState n ↦ p.1.1) heq
  dsimp only [gridEast, gridWest] at h1
  omega

private lemma sum_ite_two_eq {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hne : a ≠ b) (u v : ℝ) :
    (∑ x : α, if x = a then u else if x = b then v else 0) = u + v := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  have hsum : (∑ x ∈ Finset.univ.erase a, if x = a then u else if x = b then v else 0) =
      ∑ x ∈ Finset.univ.erase a, if x = b then v else 0 :=
    Finset.sum_congr rfl fun x hx ↦
      ite_eq_right_iff.mpr fun hxa ↦ False.elim ((Finset.mem_erase.mp hx).1 hxa)
  rw [hsum, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hb ↦ False.elim (hb (Finset.mem_erase.mpr ⟨hne.symm, mem_univ b⟩))]

/-- `patrolKernel n` is a valid TVMDP transition kernel on `GridState n` for every `n`. -/
theorem isTVMDPKernel_patrolKernel (n : ℕ) : IsTVMDPKernel (patrolKernel n) := by
  refine isTVMDPKernel_iff.mpr ⟨fun s a s' t ↦ ?_, fun s a t ↦ ?_⟩
  · have h0 := patrolSwitchProb_nonneg t
    have h1 := patrolSwitchProb_le_one t
    dsimp only [patrolKernel]
    by_cases hs : isInteriorTile n s
    · simp only [hs, ↓reduceIte]
      cases a <;> dsimp only <;> split_ifs <;> linarith
    · simp only [hs, ↓reduceIte]; split_ifs <;> linarith
  · dsimp only [patrolKernel]
    by_cases hs : isInteriorTile n s
    · simp only [hs, ↓reduceIte]
      cases a <;> dsimp only
      · rw [sum_ite_two_eq (gridNorth_ne_gridSouth hs)]; ring
      · rw [sum_ite_two_eq (gridEast_ne_gridWest hs)]; ring
      · rw [sum_ite_two_eq (gridNorth_ne_gridSouth hs).symm]; ring
      · rw [sum_ite_two_eq (gridEast_ne_gridWest hs).symm]; ring
      · simp
    · simp [hs]

/-- Piecewise drift bound for `patrolKernel n`: `ε t = 1 / 100` for `t < 100` and `0` for
`t ≥ 100`. -/
theorem satisfiesDriftBound_patrolKernel_eti (n : ℕ) :
    SatisfiesDriftBound (patrolKernel n) (fun t ↦ if t < 100 then (1 / 100 : ℝ) else 0) := by
  refine satisfiesDriftBound_iff.mpr fun s a s' t ↦ ?_
  set bnd : ℝ := if t < 100 then (1 / 100 : ℝ) else 0
  have hstep : |patrolSwitchProb (t + 1) - patrolSwitchProb t| ≤ bnd := by
    dsimp only [bnd]
    split_ifs with ht
    · exact patrolSwitchProb_step_le ht
    · rw [patrolSwitchProb_eq_one (by omega), patrolSwitchProb_eq_one (by omega)]; simp
  have hstep' : |(1 - patrolSwitchProb (t + 1)) - (1 - patrolSwitchProb t)| ≤ bnd := by
    rw [show (1 - patrolSwitchProb (t + 1)) - (1 - patrolSwitchProb t) =
      -(patrolSwitchProb (t + 1) - patrolSwitchProb t) by ring, abs_neg]
    exact hstep
  have hrhs : 0 ≤ bnd := by dsimp only [bnd]; split_ifs <;> norm_num
  dsimp only [patrolKernel]
  by_cases hs : isInteriorTile n s
  · simp only [hs, ↓reduceIte]
    cases a <;> dsimp only
    · split_ifs
      · exact hstep'
      · exact hstep
      · simpa only [sub_self, abs_zero] using hrhs
    · split_ifs
      · exact hstep'
      · exact hstep
      · simpa only [sub_self, abs_zero] using hrhs
    · split_ifs
      · exact hstep'
      · exact hstep
      · simpa only [sub_self, abs_zero] using hrhs
    · split_ifs
      · exact hstep'
      · exact hstep
      · simpa only [sub_self, abs_zero] using hrhs
    · simpa only [sub_self, abs_zero] using hrhs
  · simp only [hs, ↓reduceIte, sub_self, abs_zero]; exact hrhs

/-- Constant rate-of-change bound `1 / 100` for `patrolKernel n`. -/
theorem satisfiesDriftBound_patrolKernel (n : ℕ) :
    SatisfiesDriftBound (patrolKernel n) (fun _ ↦ (1 / 100 : ℝ)) := by
  refine satisfiesDriftBound_iff.mpr fun s a s' t ↦ ?_
  refine (satisfiesDriftBound_iff.mp (satisfiesDriftBound_patrolKernel_eti n) s a s' t).trans ?_
  split_ifs <;> norm_num

/-- `patrolKernel n` is eventually time-invariant from `t = 100` onward. -/
theorem isEventuallyTimeInvariantKernel_patrolKernel (n : ℕ) :
    IsEventuallyTimeInvariantKernel (patrolKernel n) 100 :=
  (satisfiesDriftBound_patrolKernel_eti n).eventuallyTimeInvariant_of_eq_zero fun _ ht ↦
    ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr ht hlt)

/-- Theorem 4 instantiated on the `5 × 5` patrol gridworld (`patrolKernel 5`):
almost surely on `{#(s,a) → ∞}`, every CCMLE sequence converges to the true ETI kernel. -/
theorem patrolKernel_ae_tendsto_ccmle (s₀ : GridState 5)
    (π : HistoryPolicy (GridState 5) GridAction)
    (s : GridState 5) (a : GridAction) (s' : GridState 5) :
    let _ : MeasurableSpace (GridState 5) := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure (isTVMDPKernel_patrolKernel 5) s₀ π),
      Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
        ∀ Ptilde : (T : ℕ) → GridState 5 → GridAction → GridState 5 → Fin T → ℝ,
          (∀ T : ℕ, IsCCMLE ω (policyActionAt π ω)
            (fun t ↦ if t < 100 then (1 / 100 : ℝ) else 0) T (Ptilde T)) →
            Tendsto (fun T : ℕ ↦
              if hT : 0 < T then
                Ptilde T s a s' ⟨T - 1, Nat.sub_lt hT zero_lt_one⟩ - patrolKernel 5 s a s' (T - 1)
              else 0) atTop (𝓝 0) :=
  ae_tendsto_ccmle_eti (isTVMDPKernel_patrolKernel 5)
    (satisfiesDriftBound_patrolKernel_eti 5)
    ⟨100, fun _ ht ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr ht hlt)⟩ s₀ π s a s'

/-- Remark 11 instantiated on the `5 × 5` patrol gridworld (`patrolKernel 5`): almost surely on
`{#(s,a) → ∞}`, the CCMLE estimate uncertainty vanishes asymptotically. -/
theorem patrolKernel_ae_tendsto_ccmleUncertainty_zero
    (s₀ : GridState 5) (π : HistoryPolicy (GridState 5) GridAction)
    (s : GridState 5) (a : GridAction) :
    let _ : MeasurableSpace (GridState 5) := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure (isTVMDPKernel_patrolKernel 5) s₀ π),
      Tendsto (fun T ↦ visitCount ω (policyActionAt π ω) T s a) atTop atTop →
        Tendsto (fun T : ℕ ↦
          ccmleUncertainty ω (policyActionAt π ω)
            (fun t ↦ if t < 100 then (1 / 100 : ℝ) else 0) T s a (Fin.last T))
          atTop (𝓝 0) :=
  ae_tendsto_ccmleUncertainty_zero_of_eti (isTVMDPKernel_patrolKernel 5)
    (satisfiesDriftBound_patrolKernel_eti 5)
    ⟨100, fun _ ht ↦ ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr ht hlt)⟩ s₀ π s a

/-- Theorem 5 instantiated on `patrolKernel 5` with `ε = 1 / 100`: for any
interior tile `s` and `T ≥ 200` (`100 + 1 / (1 / 100) = 200`), any visit to `(s, north)` at time
`T` yields exact CCMLE recovery `P̃^{T+1}(s, north, south(s), T) = 1` almost surely. -/
theorem patrolKernel_finite_time_recovery
    (s₀ : GridState 5) (π : HistoryPolicy (GridState 5) GridAction)
    {s : GridState 5} (hs : isInteriorTile 5 s) :
    let _ : MeasurableSpace (GridState 5) := ⊤
    ∀ᵐ ω ∂(tvmdpTrajMeasure (isTVMDPKernel_patrolKernel 5) s₀ π),
      ∀ T : ℕ, 200 ≤ T → ω T = s → policyActionAt π ω T = .north →
        ∀ Ptilde : GridState 5 → GridAction → GridState 5 → Fin (T + 1) → ℝ,
          IsCCMLE ω (policyActionAt π ω) (fun _ ↦ (1 / 100 : ℝ)) (T + 1) Ptilde →
            Ptilde s .north (gridSouth 5 s) (Fin.last T) = 1 := by
  have hP1 : ∀ t, 100 ≤ t → patrolKernel 5 s .north (gridSouth 5 s) t = 1 := by
    intro t ht
    simp [patrolKernel, hs, (gridNorth_ne_gridSouth hs).symm, patrolSwitchProb_eq_one ht]
  have h := ae_ccmle_eq_one_of_deterministic_after (isTVMDPKernel_patrolKernel 5) s₀ π
    (ε := fun _ ↦ (1 / 100 : ℝ)) (ε₀ := 1 / 100) (N := 100) (s := s) (s' := gridSouth 5 s)
    (a := .north) (fun _ ↦ rfl) ⟨by norm_num, by norm_num⟩ hP1
  filter_upwards [h] with ω hω T hT hωs hωa Ptilde hccmle
  have hTreal : (100 : ℝ) + 1 / (1 / 100 : ℝ) ≤ (T : ℝ) := by
    have : (200 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  exact hω T hTreal hωs hωa Ptilde hccmle

end PatrolSimulation

/-! ### Section 6.2: Periodic Two-State TVMDP, Eq. (9) Drift, Control, and `√2` Scaling -/

section PeriodicTwoStateSimulation

/-- Figure `\label{2mdp}`: two-state periodic Markov chain (`0` = `s¹`, `1` = `s²`) with switching
probability `(1 + sin(t / 100)) / 2` and self-loop probability `(1 - sin(t / 100)) / 2`. -/
def periodicTwoStateKernel : Fin 2 → Unit → Fin 2 → ℕ → ℝ :=
  fun s _ s' t ↦
    if s' = s then (1 - Real.sin ((t : ℝ) / 100)) / 2
    else (1 + Real.sin ((t : ℝ) / 100)) / 2

/-- Eq. (9): analytical single-step drift bound
`ε = (1 - cos(1/100) + sin(1/100)) / 2`. -/
def periodicDriftBound : ℝ :=
  (1 - Real.cos (1 / 100) + Real.sin (1 / 100)) / 2

lemma periodicDriftBound_nonneg : 0 ≤ periodicDriftBound := by
  have hcos : Real.cos (1 / 100) ≤ 1 := Real.cos_le_one _
  have hsin : 0 ≤ Real.sin (1 / 100) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.one_le_pi_div_two])
  dsimp only [periodicDriftBound]
  linarith

private lemma abs_sin_step_div_hundred_half_le (t : ℕ) :
    |Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)| / 2 ≤
      periodicDriftBound := by
  have harg : ((t + 1 : ℕ) : ℝ) / 100 = (t : ℝ) / 100 + (1 / 100 : ℝ) := by
    push_cast; ring
  have hsin : 0 ≤ Real.sin (1 / 100) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.one_le_pi_div_two])
  have hcos : Real.cos (1 / 100) ≤ 1 := Real.cos_le_one _
  have hdiff : Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100) =
      (Real.cos (1 / 100) - 1) * Real.sin ((t : ℝ) / 100) +
        Real.sin (1 / 100) * Real.cos ((t : ℝ) / 100) := by
    rw [harg, Real.sin_add]; ring
  have habs : |Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)| ≤
      (1 - Real.cos (1 / 100)) + Real.sin (1 / 100) := by
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr hcos), neg_sub, abs_of_nonneg hsin]
    have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hcos)
      (Real.abs_sin_le_one ((t : ℝ) / 100))
    have h2 := mul_le_of_le_one_right hsin (Real.abs_cos_le_one ((t : ℝ) / 100))
    linarith
  dsimp only [periodicDriftBound]
  linarith

/-- `periodicTwoStateKernel` is a valid TVMDP kernel on `Fin 2`. -/
theorem isTVMDPKernel_periodicTwoStateKernel : IsTVMDPKernel periodicTwoStateKernel := by
  refine isTVMDPKernel_iff.mpr ⟨fun s _ s' t ↦ ?_, fun s _ t ↦ ?_⟩
  · have h1 := Real.neg_one_le_sin ((t : ℝ) / 100)
    have h2 := Real.sin_le_one ((t : ℝ) / 100)
    dsimp only [periodicTwoStateKernel]
    split_ifs <;> linarith
  · fin_cases s <;> simp [periodicTwoStateKernel, Fin.sum_univ_two] <;> ring

/-- Eq. (9): `periodicTwoStateKernel` satisfies the drift bound
`periodicDriftBound = (1 - cos(1/100) + sin(1/100)) / 2`. -/
theorem satisfiesDriftBound_periodicTwoStateKernel :
    SatisfiesDriftBound periodicTwoStateKernel (fun _ ↦ periodicDriftBound) := by
  refine satisfiesDriftBound_iff.mpr fun s _ s' t ↦ ?_
  dsimp only [periodicTwoStateKernel]
  split_ifs
  · have hrew : (1 - Real.sin (((t + 1 : ℕ) : ℝ) / 100)) / 2 -
        (1 - Real.sin ((t : ℝ) / 100)) / 2 =
        -(Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)) / 2 := by ring
    rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact abs_sin_step_div_hundred_half_le t
  · have hrew : (1 + Real.sin (((t + 1 : ℕ) : ℝ) / 100)) / 2 -
        (1 + Real.sin ((t : ℝ) / 100)) / 2 =
        (Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)) / 2 := by ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact abs_sin_step_div_hundred_half_le t

/-- Three actions of Figure `\label{2mdpb}`: `red` (stochastic at `s¹`), `blue` (deterministic
self-loop at `s¹`), and `black` (deterministic return from `s²` to `s¹`). -/
inductive TwoStateControlAction : Type
  | red
  | blue
  | black
  deriving DecidableEq

instance instInhabitedTwoStateControlAction : Inhabited TwoStateControlAction := ⟨.red⟩

instance instFintypeTwoStateControlAction : Fintype TwoStateControlAction where
  elems := {.red, .blue, .black}
  complete a := by cases a <;> simp

/-- Figure `\label{2mdpb}`: controlled periodic two-state TVMDP kernel on `Fin 2`. At `s = 0`
(`s¹`), `red` switches to `1` w.p. `(1 + sin(t/100))/2`, while `blue` (and inactive `black`) stay
at `0` deterministically; at `s = 1` (`s²`), `black` (and inactive actions) return deterministically
to `0`. -/
def periodicControlKernel : Fin 2 → TwoStateControlAction → Fin 2 → ℕ → ℝ :=
  fun s a s' t ↦
    if s = 0 then
      match a with
      | .red =>
          if s' = 1 then (1 + Real.sin ((t : ℝ) / 100)) / 2
          else (1 - Real.sin ((t : ℝ) / 100)) / 2
      | .blue | .black => if s' = 0 then 1 else 0
    else if s' = 0 then 1 else 0

/-- Reward function of Figure `\label{2mdpb}`: `R(s¹, red) = 0`, `R(s¹, blue) = 1`,
`R(s², black) = 3` (and `0` on inactive state-action pairs). -/
def periodicControlReward : Fin 2 → TwoStateControlAction → ℝ :=
  fun s a ↦
    if s = 0 then
      match a with
      | .blue => 1
      | .red | .black => 0
    else
      match a with
      | .black => 3
      | .red | .blue => 0

/-- `periodicControlKernel` is a valid TVMDP kernel on `Fin 2`. -/
theorem isTVMDPKernel_periodicControlKernel : IsTVMDPKernel periodicControlKernel := by
  refine isTVMDPKernel_iff.mpr ⟨fun s a s' t ↦ ?_, fun s a t ↦ ?_⟩
  · have h1 := Real.neg_one_le_sin ((t : ℝ) / 100)
    have h2 := Real.sin_le_one ((t : ℝ) / 100)
    fin_cases s <;> cases a <;> fin_cases s' <;>
      simp [periodicControlKernel] <;> linarith
  · fin_cases s <;> cases a <;> simp [periodicControlKernel, Fin.sum_univ_two] ; ring

/-- `periodicControlKernel` satisfies the Eq. (9) drift bound `periodicDriftBound`. -/
theorem satisfiesDriftBound_periodicControlKernel :
    SatisfiesDriftBound periodicControlKernel (fun _ ↦ periodicDriftBound) := by
  refine satisfiesDriftBound_iff.mpr fun s a s' t ↦ ?_
  have hnn := periodicDriftBound_nonneg
  dsimp only [periodicControlKernel]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    cases a <;> dsimp only
    · split_ifs
      · have hrew : (1 + Real.sin (((t + 1 : ℕ) : ℝ) / 100)) / 2 -
            (1 + Real.sin ((t : ℝ) / 100)) / 2 =
            (Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)) / 2 := by ring
        rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact abs_sin_step_div_hundred_half_le t
      · have hrew : (1 - Real.sin (((t + 1 : ℕ) : ℝ) / 100)) / 2 -
            (1 - Real.sin ((t : ℝ) / 100)) / 2 =
            -(Real.sin (((t + 1 : ℕ) : ℝ) / 100) - Real.sin ((t : ℝ) / 100)) / 2 := by ring
        rw [hrew, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact abs_sin_step_div_hundred_half_le t
    · simpa only [sub_self, abs_zero] using hnn
    · simpa only [sub_self, abs_zero] using hnn
  · simp only [hs, ↓reduceIte, sub_self, abs_zero]; exact hnn

/-- Two-outcome Euclidean simplex scaling (`main.tex:583`): for any two probability vectors `x, y`
on `Fin 2` (`x 0 + x 1 = 1` and `y 0 + y 1 = 1`), `dist x y = √2 * |x k - y k|` for every
coordinate `k : Fin 2`. -/
theorem euclideanSpace_fin2_dist_simplex {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 + x 1 = 1) (hy : y 0 + y 1 = 1) (k : Fin 2) :
    dist x y = Real.sqrt 2 * |x k - y k| := by
  have h01 : x 0 - y 0 = -(x 1 - y 1) := by linarith
  have habs : |x 0 - y 0| = |x 1 - y 1| := by rw [h01, abs_neg]
  have hk_eq : |x 1 - y 1| = |x k - y k| := by
    fin_cases k
    · exact habs.symm
    · rfl
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← sq_abs (x 0 - y 0), ← sq_abs (x 1 - y 1), habs, hk_eq, ← two_mul,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq (abs_nonneg _)]

/-- Projection of the extended CCMLE slice polytope `ccmleSlicePolytope` onto coordinate `k`. -/
def switchSliceSet {A : Type*} (σ : ℕ → Fin 2) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : Fin 2) (a : A) (t : Fin (T + 1)) (k : Fin 2) : Set ℝ :=
  {p : ℝ | ∃ x ∈ ccmleSlicePolytope σ α ε T s a t, p = x k}

/-- Projection of the augmented CCMLE slice polytope `augmentedSlicePolytope` onto `k`. -/
def augSwitchSliceSet {A : Type*} (σ : ℕ → Fin 2) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : Fin 2) (a : A) (s' : Fin 2) (t : Fin (T + 1)) (k : Fin 2) : Set ℝ :=
  {q : ℝ | ∃ y ∈ augmentedSlicePolytope σ α ε T s a s' t, q = y k}

/-- One-dimensional sensitivity of the estimated probability of coordinate `k` on `Fin 2`. -/
def switchSensitivity {A : Type*} (σ : ℕ → Fin 2) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : Fin 2) (a : A) (t : Fin (T + 1)) (k : Fin 2) : ℝ :=
  sSup {r : ℝ | ∃ s' : Fin 2, ∃ p ∈ switchSliceSet σ α ε T s a t k,
    ∃ q ∈ augSwitchSliceSet σ α ε T s a s' t k, r = |p - q|}

/-- One-dimensional uncertainty of the estimated probability of coordinate `k` on `Fin 2`. -/
def switchUncertainty {A : Type*} (σ : ℕ → Fin 2) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : Fin 2) (a : A) (t : Fin (T + 1)) (k : Fin 2) : ℝ :=
  max (switchSensitivity σ α ε T s a t k) (Metric.diam (switchSliceSet σ α ε T s a t k))

private lemma ccmleSlicePolytope_fin2_simplex {A : Type*} {σ : ℕ → Fin 2} {α : ℕ → A}
    {ε : ℕ → ℝ} {T : ℕ} {s : Fin 2} {a : A} {t : Fin (T + 1)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ccmleSlicePolytope σ α ε T s a t) :
    (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧ x 0 + x 1 = 1 := by
  rcases mem_ccmleSlicePolytope_iff.mp hx with ⟨Ptilde, hExt, rfl⟩
  have hFeas := isCCMLEExtendedFeasible_iff.mp (isExtendedCCMLE_iff.mp hExt).1
  refine ⟨fun k ↦ ⟨hFeas.nonneg s a k t, hFeas.le_one s a k t⟩, ?_⟩
  simpa [Fin.sum_univ_two] using hFeas.sum_eq_one s a t

private lemma augmentedSlicePolytope_fin2_simplex {A : Type*} {σ : ℕ → Fin 2} {α : ℕ → A}
    {ε : ℕ → ℝ} {T : ℕ} {s s' : Fin 2} {a : A} {t : Fin (T + 1)}
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ augmentedSlicePolytope σ α ε T s a s' t) :
    (∀ k, 0 ≤ y k ∧ y k ≤ 1) ∧ y 0 + y 1 = 1 := by
  rcases mem_augmentedSlicePolytope_iff.mp hy with ⟨Ptilde, hAug, rfl⟩
  have hFeas := (isAugmentedCCMLE_iff.mp hAug).1
  refine ⟨fun k ↦ ⟨hFeas.nonneg s a k t, hFeas.le_one s a k t⟩, ?_⟩
  simpa [Fin.sum_univ_two] using hFeas.sum_eq_one s a t

private lemma sSup_image_mul_pos {c : ℝ} (hc : 0 < c) (S : Set ℝ) (hbdd : BddAbove S) :
    sSup ((fun r ↦ c * r) '' S) = c * sSup S := by
  by_cases hne : S.Nonempty
  · have himg : ((fun r ↦ c * r) '' S).Nonempty := hne.image _
    have hbdd_img : BddAbove ((fun r ↦ c * r) '' S) := by
      rcases hbdd with ⟨B, hB⟩
      exact ⟨c * B, by rintro _ ⟨r, hr, rfl⟩; exact mul_le_mul_of_nonneg_left (hB hr) hc.le⟩
    refine le_antisymm (csSup_le himg ?_) ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd hr) hc.le
    · rw [mul_comm, ← le_div_iff₀ hc]
      refine csSup_le hne fun r hr ↦ (le_div_iff₀ hc).mpr ?_
      rw [mul_comm]
      exact le_csSup hbdd_img ⟨r, hr, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty, mul_zero]

/-- Two-outcome uncertainty scaling (`main.tex:583`): on `S = Fin 2`, the CCMLE uncertainty
`ccmleUncertainty` equals `√2` times the one-dimensional coordinate uncertainty
`switchUncertainty`. -/
theorem ccmleUncertainty_fin2_eq_sqrt_two_mul_switchUncertainty {A : Type*}
    (σ : ℕ → Fin 2) (α : ℕ → A) (ε : ℕ → ℝ) (T : ℕ)
    (s : Fin 2) (a : A) (t : Fin (T + 1)) (k : Fin 2) :
    ccmleUncertainty σ α ε T s a t =
      Real.sqrt 2 * switchUncertainty σ α ε T s a t k := by
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  let S₁ : Set ℝ := {r : ℝ | ∃ s' : Fin 2, ∃ p ∈ switchSliceSet σ α ε T s a t k,
    ∃ q ∈ augSwitchSliceSet σ α ε T s a s' t k, r = |p - q|}
  have hS₁_bdd : BddAbove S₁ := ⟨1, by
    rintro r ⟨s', p, ⟨x, hx, rfl⟩, q, ⟨y, hy, rfl⟩, rfl⟩
    have hx01 := (ccmleSlicePolytope_fin2_simplex hx).1 k
    have hy01 := (augmentedSlicePolytope_fin2_simplex hy).1 k
    exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hsens_eq : ccmleSensitivity σ α ε T s a t =
      Real.sqrt 2 * switchSensitivity σ α ε T s a t k := by
    rw [ccmleSensitivity_def, switchSensitivity]
    have himg : {r : ℝ | ∃ s' : Fin 2, ∃ x ∈ ccmleSlicePolytope σ α ε T s a t,
        ∃ y ∈ augmentedSlicePolytope σ α ε T s a s' t, r = dist x y} =
        (fun r ↦ Real.sqrt 2 * r) '' S₁ := by
      ext r
      constructor
      · rintro ⟨s', x, hx, y, hy, rfl⟩
        refine ⟨|x k - y k|, ⟨s', x k, ⟨x, hx, rfl⟩, y k, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
        exact (euclideanSpace_fin2_dist_simplex (ccmleSlicePolytope_fin2_simplex hx).2
          (augmentedSlicePolytope_fin2_simplex hy).2 k).symm
      · rintro ⟨r₁, ⟨s', p, ⟨x, hx, rfl⟩, q, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        refine ⟨s', x, hx, y, hy, ?_⟩
        exact (euclideanSpace_fin2_dist_simplex (ccmleSlicePolytope_fin2_simplex hx).2
          (augmentedSlicePolytope_fin2_simplex hy).2 k).symm
    rw [himg, sSup_image_mul_pos hsqrt_pos S₁ hS₁_bdd]
  have hdiam_eq : Metric.diam (ccmleSlicePolytope σ α ε T s a t) =
      Real.sqrt 2 * Metric.diam (switchSliceSet σ α ε T s a t k) := by
    have hbdd1 : Bornology.IsBounded (switchSliceSet σ α ε T s a t k) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun p ⟨x, hx, hp⟩ ↦ by
        have h01 := (ccmleSlicePolytope_fin2_simplex hx).1 k
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, hp, abs_of_nonneg h01.1]
        exact h01.2⟩
    have hbdd2 : Bornology.IsBounded (ccmleSlicePolytope σ α ε T s a t) :=
      Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Real.sqrt 2, fun x hx ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hx0 := (ccmleSlicePolytope_fin2_simplex hx).1 0
        have hx1 := (ccmleSlicePolytope_fin2_simplex hx).1 1
        simp only [Real.norm_eq_abs, sq_abs]
        refine Real.sqrt_le_sqrt ?_
        nlinarith⟩
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hsqrt_nn Metric.diam_nonneg)
        fun x hx y hy ↦ ?_
      rw [euclideanSpace_fin2_dist_simplex (ccmleSlicePolytope_fin2_simplex hx).2
        (ccmleSlicePolytope_fin2_simplex hy).2 k, ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hbdd1 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩) hsqrt_nn
    · rw [mul_comm, ← le_div_iff₀ hsqrt_pos]
      refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hsqrt_nn)
        fun p ⟨x, hx, hp⟩ q ⟨y, hy, hq⟩ ↦ ?_
      rw [hp, hq, le_div_iff₀ hsqrt_pos, mul_comm, Real.dist_eq,
        ← euclideanSpace_fin2_dist_simplex (ccmleSlicePolytope_fin2_simplex hx).2
          (ccmleSlicePolytope_fin2_simplex hy).2 k]
      exact Metric.dist_le_diam_of_mem hbdd2 hx hy
  rw [ccmleUncertainty_def, switchUncertainty, hsens_eq, hdiam_eq, mul_max_of_nonneg _ _ hsqrt_nn]

end PeriodicTwoStateSimulation

/-! ### Section 6.3: Multi-Armed Bandit TVMDP -/

section MABSimulation

/-- Winning transition probability `0.95 * (sin(γ * t + δ) + 1) / (k + 1)` for arm `k ≥ 1`. -/
def mabArmProb (γ δ : ℝ) (k t : ℕ) : ℝ :=
  (0.95 : ℝ) * (Real.sin (γ * (t : ℝ) + δ) + 1) / ((k : ℝ) + 1)

/-- Section 6.3 multi-armed bandit encoded as a TVMDP on `Fin (m + 3)` states (`0` = decision
state `s₀`, `1..m+1` = reward states `s₁..s_{m+1}`, `m+2` = zero-reward failure state `s_{n+1}`)
and `Fin (m + 1)` arms (`0` = deterministic arm 1, `i ≥ 1` = periodic arm `i.1 + 1`). -/
def mabTVMDPKernel (m : ℕ) (γ δ : Fin (m + 1) → ℝ) :
    Fin (m + 3) → Fin (m + 1) → Fin (m + 3) → ℕ → ℝ :=
  fun s i s' t ↦
    if s = 0 then
      if i.1 = 0 then (if s' = ⟨1, by omega⟩ then 1 else 0)
      else
        if s' = ⟨i.1 + 1, by omega⟩ then mabArmProb (γ i) (δ i) i.1 t
        else if s' = Fin.last (m + 2) then 1 - mabArmProb (γ i) (δ i) i.1 t else 0
    else if s' = 0 then 1 else 0

/-- Reward function for the Section 6.3 multi-armed bandit TVMDP: `R(sᵢ, ·) = i` for
`1 ≤ i ≤ m + 1`, and `0` at `s₀` and `s_{m+2}`. -/
def mabReward (m : ℕ) : Fin (m + 3) → Fin (m + 1) → ℝ :=
  fun s _ ↦ if s.1 ≤ m + 1 then (s.1 : ℝ) else 0

private lemma mabArmProb_nonneg (γ δ : ℝ) (k t : ℕ) : 0 ≤ mabArmProb γ δ k t := by
  have hsin : 0 ≤ Real.sin (γ * (t : ℝ) + δ) + 1 := by
    linarith [Real.neg_one_le_sin (γ * (t : ℝ) + δ)]
  have hden : 0 < (k : ℝ) + 1 := by positivity
  dsimp only [mabArmProb]
  exact div_nonneg (mul_nonneg (by norm_num) hsin) hden.le

private lemma mabArmProb_le_one (γ δ : ℝ) {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    mabArmProb γ δ k t ≤ 1 := by
  have hsin : Real.sin (γ * (t : ℝ) + δ) + 1 ≤ 2 := by linarith [Real.sin_le_one (γ * (t : ℝ) + δ)]
  have hnum : (0.95 : ℝ) * (Real.sin (γ * (t : ℝ) + δ) + 1) ≤ 1.9 := by linarith
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  dsimp only [mabArmProb]
  rw [div_le_one (by linarith)]
  linarith

/-- `mabTVMDPKernel m γ δ` is a valid TVMDP transition kernel for all `γ, δ`. -/
theorem isTVMDPKernel_mabTVMDPKernel (m : ℕ) (γ δ : Fin (m + 1) → ℝ) :
    IsTVMDPKernel (mabTVMDPKernel m γ δ) := by
  refine isTVMDPKernel_iff.mpr ⟨fun s i s' t ↦ ?_, fun s i t ↦ ?_⟩
  · dsimp only [mabTVMDPKernel]
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [hi, ↓reduceIte]
        have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi
        have h0 := mabArmProb_nonneg (γ i) (δ i) i.1 t
        have h1 := mabArmProb_le_one (γ i) (δ i) hi1 t
        split_ifs <;> linarith
    · simp only [hs, ↓reduceIte]; split_ifs <;> norm_num
  · dsimp only [mabTVMDPKernel]
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte]
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [hi, ↓reduceIte]
        have hne : (⟨i.1 + 1, by omega⟩ : Fin (m + 3)) ≠ Fin.last (m + 2) := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp only [Fin.val_last] at hval
          omega
        rw [sum_ite_two_eq hne]; ring
    · simp [hs]

/-- Exact single-step drift bound `0.95 / (i.1 + 1) * |γ i|` for `mabTVMDPKernel`. -/
theorem mabTVMDPKernel_step_drift_le (m : ℕ) (γ δ : Fin (m + 1) → ℝ)
    (s : Fin (m + 3)) (i : Fin (m + 1)) (s' : Fin (m + 3)) (t : ℕ) :
    |mabTVMDPKernel m γ δ s i s' (t + 1) - mabTVMDPKernel m γ δ s i s' t| ≤
      (0.95 : ℝ) / ((i.1 : ℝ) + 1) * |γ i| := by
  have hrhs : 0 ≤ (0.95 : ℝ) / ((i.1 : ℝ) + 1) * |γ i| := by positivity
  have hp : |mabArmProb (γ i) (δ i) i.1 (t + 1) - mabArmProb (γ i) (δ i) i.1 t| ≤
      (0.95 : ℝ) / ((i.1 : ℝ) + 1) * |γ i| := by
    have hdiff : mabArmProb (γ i) (δ i) i.1 (t + 1) - mabArmProb (γ i) (δ i) i.1 t =
        (0.95 : ℝ) / ((i.1 : ℝ) + 1) *
          (Real.sin (γ i * ((t + 1 : ℕ) : ℝ) + δ i) - Real.sin (γ i * (t : ℝ) + δ i)) := by
      dsimp only [mabArmProb]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Real.abs_sin_sub_sin_le _ _).trans_eq ?_
    have harg : (γ i * ((t + 1 : ℕ) : ℝ) + δ i) - (γ i * (t : ℝ) + δ i) = γ i := by
      push_cast; ring
    rw [harg]
  dsimp only [mabTVMDPKernel]
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    by_cases hi : i.1 = 0
    · simpa only [hi, ↓reduceIte, sub_self, abs_zero] using hrhs
    · simp only [hi, ↓reduceIte]
      split_ifs
      · exact hp
      · rw [show (1 - mabArmProb (γ i) (δ i) i.1 (t + 1)) - (1 - mabArmProb (γ i) (δ i) i.1 t) =
          -(mabArmProb (γ i) (δ i) i.1 (t + 1) - mabArmProb (γ i) (δ i) i.1 t) by ring, abs_neg]
        exact hp
      · simpa only [sub_self, abs_zero] using hrhs
  · simp only [hs, ↓reduceIte, sub_self, abs_zero]; exact hrhs

/-- Section 6.3 drift-bound margin: when `0 ≤ γ i ≤ 1 / 5` for all arms, the single-step
probability change across all arms and states is at most `0.095 ≤ 0.25 / 2.5` (hence a `2.5×`
margin below `ε = 0.25`). -/
theorem satisfiesDriftBound_mabTVMDPKernel (m : ℕ) {γ δ : Fin (m + 1) → ℝ}
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 / 5) :
    SatisfiesDriftBound (mabTVMDPKernel m γ δ) (fun _ ↦ (0.095 : ℝ)) ∧
      SatisfiesDriftBound (mabTVMDPKernel m γ δ) (fun _ ↦ (0.25 : ℝ) / 2.5) := by
  have hmrg : (0.095 : ℝ) ≤ (0.25 : ℝ) / 2.5 := by norm_num
  have h0095 : SatisfiesDriftBound (mabTVMDPKernel m γ δ) (fun _ ↦ (0.095 : ℝ)) := by
    refine satisfiesDriftBound_iff.mpr fun s i s' t ↦ ?_
    by_cases hi0 : i.1 = 0
    · dsimp only [mabTVMDPKernel]
      split_ifs <;> norm_num [hi0]
    · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
      have hden : (2 : ℝ) ≤ (i.1 : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hi1
        linarith
      have hcoef : (0.95 : ℝ) / ((i.1 : ℝ) + 1) ≤ (0.95 : ℝ) / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      have habsγ : |γ i| ≤ 1 / 5 := by rw [abs_of_nonneg (hγ i).1]; exact (hγ i).2
      have hmul : (0.95 : ℝ) / ((i.1 : ℝ) + 1) * |γ i| ≤ (0.95 : ℝ) / 2 * (1 / 5) :=
        mul_le_mul hcoef habsγ (abs_nonneg _) (by norm_num)
      exact (mabTVMDPKernel_step_drift_le m γ δ s i s' t).trans (hmul.trans (by norm_num))
  exact ⟨h0095, satisfiesDriftBound_iff.mpr fun s i s' t ↦
    (satisfiesDriftBound_iff.mp h0095 s i s' t).trans hmrg⟩

/-- Section 6.3 fifth-arm margin (`i.1 = 4`): when `0 ≤ γ i ≤ 1 / 5`, the single-step drift on
arm 5 (`i = 4`, paper index `5`) is at most `0.038 ≤ 0.25 / 6.5` (a `6.5×` margin below `0.25`). -/
theorem mabTVMDPKernel_arm5_drift_le (m : ℕ) {γ δ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    (hi : i.1 = 4) (hγ : 0 ≤ γ i ∧ γ i ≤ 1 / 5)
    (s s' : Fin (m + 3)) (t : ℕ) :
    |mabTVMDPKernel m γ δ s i s' (t + 1) - mabTVMDPKernel m γ δ s i s' t| ≤ (0.038 : ℝ) ∧
      (0.038 : ℝ) ≤ (0.25 : ℝ) / 6.5 := by
  have habs : |γ i| ≤ 1 / 5 := by rw [abs_of_nonneg hγ.1]; exact hγ.2
  have h1 : (0.95 : ℝ) / ((i.1 : ℝ) + 1) * |γ i| ≤ (0.038 : ℝ) := by
    rw [hi]; norm_num; linarith
  exact ⟨(mabTVMDPKernel_step_drift_le m γ δ s i s' t).trans h1, by norm_num⟩

end MABSimulation

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint non-vacuity of `IsTVMDPKernel`, `SatisfiesDriftBound`, and
`IsEventuallyTimeInvariantKernel` on the `5 × 5` patrol TVMDP (`patrolKernel 5`). -/
theorem nonvacuity_patrol_eti_domain :
    IsTVMDPKernel (patrolKernel 5) ∧
      SatisfiesDriftBound (patrolKernel 5) (fun t ↦ if t < 100 then (1 / 100 : ℝ) else 0) ∧
      SatisfiesDriftBound (patrolKernel 5) (fun _ ↦ (1 / 100 : ℝ)) ∧
      IsEventuallyTimeInvariantKernel (patrolKernel 5) 100 :=
  ⟨isTVMDPKernel_patrolKernel 5, satisfiesDriftBound_patrolKernel_eti 5,
    satisfiesDriftBound_patrolKernel 5, isEventuallyTimeInvariantKernel_patrolKernel 5⟩

/-- Joint non-vacuity of `IsTVMDPKernel` and `SatisfiesDriftBound` on both the uncontrolled and
controlled periodic two-state TVMDPs (`periodicTwoStateKernel` and `periodicControlKernel`). -/
theorem nonvacuity_periodic_two_state_domain :
    IsTVMDPKernel periodicTwoStateKernel ∧
      SatisfiesDriftBound periodicTwoStateKernel (fun _ ↦ periodicDriftBound) ∧
      IsTVMDPKernel periodicControlKernel ∧
      SatisfiesDriftBound periodicControlKernel (fun _ ↦ periodicDriftBound) :=
  ⟨isTVMDPKernel_periodicTwoStateKernel, satisfiesDriftBound_periodicTwoStateKernel,
    isTVMDPKernel_periodicControlKernel, satisfiesDriftBound_periodicControlKernel⟩

/-- Joint non-vacuity on the 5-arm bandit TVMDP (`m = 4`, `γ _ = 1 / 5`, `δ _ = 0`) with both
the `2.5×` global margin and `6.5×` fifth-arm margin. -/
theorem nonvacuity_mab_five_arm_domain :
    IsTVMDPKernel (mabTVMDPKernel 4 (fun _ ↦ 1 / 5) (fun _ ↦ 0)) ∧
      SatisfiesDriftBound (mabTVMDPKernel 4 (fun _ ↦ 1 / 5) (fun _ ↦ 0))
        (fun _ ↦ (0.25 : ℝ) / 2.5) ∧
      ∀ s s' t, |mabTVMDPKernel 4 (fun _ ↦ 1 / 5) (fun _ ↦ 0) s 4 s' (t + 1) -
        mabTVMDPKernel 4 (fun _ ↦ 1 / 5) (fun _ ↦ 0) s 4 s' t| ≤ (0.25 : ℝ) / 6.5 := by
  have hdrift := satisfiesDriftBound_mabTVMDPKernel 4 (δ := fun _ ↦ 0)
    (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  refine ⟨isTVMDPKernel_mabTVMDPKernel 4 _ _, hdrift.2, fun s s' t ↦ ?_⟩
  have h5 := mabTVMDPKernel_arm5_drift_le 4 (γ := fun _ ↦ 1 / 5) (δ := fun _ ↦ 0) (i := 4) rfl
    ⟨by norm_num, le_rfl⟩ s s' t
  exact h5.1.trans h5.2

/-- Joint non-vacuity of Section 5 optimal policies (`IsGreedyOneStepLearningAction`,
`IsHorizonLearningPolicy`, and `IsExplorationBonusPolicy`) instantiated on `periodicControlKernel`
and `periodicControlReward`. -/
theorem nonvacuity_section5_policies_on_periodicControl
    (σ : ℕ → Fin 2) (α : ℕ → TwoStateControlAction) (T H : ℕ) :
    (∃ aStar, IsGreedyOneStepLearningAction periodicControlKernel σ α
      (fun _ ↦ periodicDriftBound) T aStar) ∧
    (∃ ψStar, IsHorizonLearningPolicy isTVMDPKernel_periodicControlKernel σ α
      (fun _ ↦ periodicDriftBound) T H 0 ψStar) ∧
    (∃ πStar, IsExplorationBonusPolicy isTVMDPKernel_periodicControlKernel
      periodicControlReward (3 / Real.sqrt 2) σ α (fun _ ↦ periodicDriftBound) T H πStar) :=
  ⟨exists_isGreedyOneStepLearningAction periodicControlKernel σ α
      (fun _ ↦ periodicDriftBound) T,
    exists_isHorizonLearningPolicy isTVMDPKernel_periodicControlKernel σ α
      (fun _ ↦ periodicDriftBound) T H 0,
    exists_isExplorationBonusPolicy isTVMDPKernel_periodicControlKernel
      periodicControlReward (3 / Real.sqrt 2) σ α (fun _ ↦ periodicDriftBound) T H⟩

end NonVacuity

end Papers.arxiv_1911_12976

end
