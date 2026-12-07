module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946,
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_00946.Benchmarks
public import Papers.arxiv_1902_00946.MultiscaleStability

/-!
# End-to-End Closed-Loop Benchmarks: Braess Section VI, Cyclic `Ex1Q`, and `Parallel2Q` Shift

This module instantiates the global multiscale closed-loop stabilization theorems
(`Papers.arxiv_1902_00946.MultiscaleStability`) on the three concrete benchmark networks from
Giacomo Como and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation
Networks* (`arXiv:1902.00946v3`), under standard Lean axioms:

1. **Section VI Braess simulation network (`BraessQ`, `lam = 1`, `η = 0.1`)**:
   instantiates `braessSimFlowDensity` (`φ_e(x_e) = 2 (1 - exp(-x_e))`), the exact Section VI
   initial condition `(braessSimX0, braessSimZ0)` (`x = (4, 2, 3, 1, 5)`, `z = (1/2, 1/6, 1/3)`),
   and both explicit logit best-response (`logitBR`) and slack-entropy barrier trajectories under
   dynamic and constant marginal cost pricing converging toward `braessOptFlow`.
2. **Cyclic four-node bottleneck network (`Ex1Q`, `min_e C_e = 1 < lam = 2 < minCut = 3` and
   `lam = 0`)**:
   instantiates `ex1FlowDensity` with capacities `(3, 1, 1, 1, 1, 3)` and explicit sub-capacity
   path preference `ex1SimZ0 = (3/5, 3/5, 7/10, 1/10)`, proving global closed-loop stabilization via
   `barrierEntropyPerturbation` at `lam = 2` (outside the logit-codomain regime) and exponential
   decay at `lam = 0`.
3. **Asymmetric parallel multigraph (`Parallel2Q`, Remark 4 throughput shift `lam = 1 → 2`)**:
   proves that dynamic feedback marginal cost tolls stabilize trajectories around
   `socialOptimum` simultaneously for every `0 ≤ lam < 3` (including `lam = 2 > C_0 = 1`),
   whereas constant marginal cost tolls precomputed at `lam = 1` stabilize around a distinct
   Wardrop equilibrium `≠ parFlowVec (1/2) (3/2)` when throughput shifts to `lam = 2`.

## Main declarations

* `Papers.arxiv_1902_00946.braessSimFlowDensity`, `Papers.arxiv_1902_00946.braessSimX0`,
  `Papers.arxiv_1902_00946.braessSimZ0`,
  `Papers.arxiv_1902_00946.braessSimZ0_mem_openPathPrefs`,
  `Papers.arxiv_1902_00946.braessSimZ0_mem_barrierIntDom`,
  `Papers.arxiv_1902_00946.closedLoop_braess_marginalCost_logit`,
  `Papers.arxiv_1902_00946.closedLoop_braess_marginalCost_logit_eta_pointOne`,
  `Papers.arxiv_1902_00946.closedLoop_braess_constMarginal_logit`,
  `Papers.arxiv_1902_00946.closedLoop_braess_marginalCost_barrier`.
* `Papers.arxiv_1902_00946.ex1RealCap`, `Papers.arxiv_1902_00946.ex1FlowDensity`,
  `Papers.arxiv_1902_00946.ex1SimZ0`,
  `Papers.arxiv_1902_00946.ex1SimZ0_mem_openPathPrefs`,
  `Papers.arxiv_1902_00946.ex1SimZ0_mem_barrierIntDom`,
  `Papers.arxiv_1902_00946.closedLoop_ex1Q_marginalCost_barrier`,
  `Papers.arxiv_1902_00946.closedLoop_ex1Q_zero_lam`.
* `Papers.arxiv_1902_00946.closedLoop_parallel2Q_asym_dynamic_marginalCost`,
  `Papers.arxiv_1902_00946.closedLoop_parallel2Q_asym_constMarginal_shift_ne`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):

* Section VI (lines 1708–1766):
  `braessSimFlowDensity`, `braessSimX0`, `braessSimZ0`,
  `closedLoop_braess_marginalCost_logit`, `closedLoop_braess_marginalCost_logit_eta_pointOne`,
  `closedLoop_braess_constMarginal_logit`, `closedLoop_braess_marginalCost_barrier`.
* Section II, Example 1 (Figure 1, Eq. (11), lines 737–786):
  `ex1RealCap`, `ex1FlowDensity`, `ex1SimZ0`, `closedLoop_ex1Q_marginalCost_barrier`,
  `closedLoop_ex1Q_zero_lam`.
* Section III, Remark 4 (Eq. (30), lines 1194–1204):
  `closedLoop_parallel2Q_asym_dynamic_marginalCost`,
  `closedLoop_parallel2Q_asym_constMarginal_shift_ne`.
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset Set
open scoped ENNReal Topology

/-! ### 1. Section VI Braess Closed-Loop Simulation (`BraessQ`, `lam = 1`, `η = 0.1`) -/

section BraessClosedLoop

/-- Uniform `expFlowDensity 2` flow-density profile for the Section VI Braess simulation on
`BraessQ`. -/
noncomputable def braessSimFlowDensity : Link BraessQ → ℝ → ℝ :=
  fun _ ↦ expFlowDensity 2

/-- Definitional expansion of `braessSimFlowDensity`. -/
theorem braessSimFlowDensity_def :
    braessSimFlowDensity = fun _ : Link BraessQ ↦ expFlowDensity 2 := by rfl

@[simp]
theorem braessSimFlowDensity_apply (e : Link BraessQ) :
    braessSimFlowDensity e = expFlowDensity 2 := by rw [braessSimFlowDensity_def]

/-- Every link of `braessSimFlowDensity` satisfies `IsFlowDensity`. -/
theorem isFlowDensity_braessSimFlowDensity (e : Link BraessQ) :
    IsFlowDensity (braessSimFlowDensity e) := by
  rw [braessSimFlowDensity_apply]
  exact isFlowDensity_expFlowDensity (by norm_num)

/-- Typeclass witness that `braessSimFlowDensity e` satisfies `IsFlowDensity` on `BraessQ`. -/
instance instIsFlowDensityBraessSim (e : Link BraessQ) :
    IsFlowDensity (braessSimFlowDensity e) :=
  isFlowDensity_braessSimFlowDensity e

/-- Section VI initial link-density vector `(4, 2, 3, 1, 5)` on `BraessQ` (`x_{i_1}(0)=4`,
`x_{i_2}(0)=2`, `x_{i_3}(0)=3`, `x_{i_4}(0)=1`, `x_{i_5}(0)=5`). -/
noncomputable def braessSimX0 : EuclideanSpace ℝ (Link BraessQ) :=
  WithLp.toLp 2 fun
    | ⟨0, 1, _⟩ => 4
    | ⟨0, 2, _⟩ => 2
    | ⟨1, 2, _⟩ => 3
    | ⟨1, 3, _⟩ => 1
    | ⟨2, 3, _⟩ => 5
    | ⟨_, _, _⟩ => 0

/-- Definitional expansion of `braessSimX0`. -/
theorem braessSimX0_def :
    braessSimX0 = WithLp.toLp 2 fun
      | ⟨0, 1, _⟩ => 4
      | ⟨0, 2, _⟩ => 2
      | ⟨1, 2, _⟩ => 3
      | ⟨1, 3, _⟩ => 1
      | ⟨2, 3, _⟩ => 5
      | ⟨_, _, _⟩ => 0 := by rfl

@[simp] theorem braessSimX0_link01 (a : BraessQ 0 1) : braessSimX0 ⟨0, 1, a⟩ = 4 := by
  rw [braessSimX0_def]; rfl
@[simp] theorem braessSimX0_link02 (a : BraessQ 0 2) : braessSimX0 ⟨0, 2, a⟩ = 2 := by
  rw [braessSimX0_def]; rfl
@[simp] theorem braessSimX0_link12 (a : BraessQ 1 2) : braessSimX0 ⟨1, 2, a⟩ = 3 := by
  rw [braessSimX0_def]; rfl
@[simp] theorem braessSimX0_link13 (a : BraessQ 1 3) : braessSimX0 ⟨1, 3, a⟩ = 1 := by
  rw [braessSimX0_def]; rfl
@[simp] theorem braessSimX0_link23 (a : BraessQ 2 3) : braessSimX0 ⟨2, 3, a⟩ = 5 := by
  rw [braessSimX0_def]; rfl

/-- All coordinates of `braessSimX0` are nonnegative. -/
theorem braessSimX0_nonneg (e : Link BraessQ) : 0 ≤ braessSimX0 e := by
  rcases e with ⟨u, v, a⟩
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Section VI initial path-preference vector `(1/2, 1/6, 1/3)` on `BraessQ` (`z_{γ^(1)}(0)=1/2`,
`z_{γ^(2)}(0)=1/6`, `z_{γ^(3)}(0)=1/3`). -/
noncomputable def braessSimZ0 : EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3) := by
  classical
  exact WithLp.toLp 2 fun γ ↦
    if γ = braessPath1 then 1 / 2
    else if γ = braessPath2 then 1 / 6
    else 1 / 3

private lemma braess_paths_ne_local :
    braessPath1 ≠ braessPath2 ∧ braessPath1 ≠ braessPath3 ∧ braessPath2 ≠ braessPath3 := by
  classical
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath BraessQ 0 3)) =
      {braessPath1, braessPath2, braessPath3} := by
    ext γ; simpa using braess_simplePath_cases γ
  have hcard : ({braessPath1, braessPath2, braessPath3} :
      Finset (TauCeti.SimplePath BraessQ 0 3)).card = 3 := by
    rw [← huniv, Finset.card_univ, card_simplePath_braessQ]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Finset.insert_idem] at hcard
    have hle := Finset.card_insert_le braessPath2 ({braessPath3} :
      Finset (TauCeti.SimplePath BraessQ 0 3))
    have h1 : ({braessPath3} : Finset (TauCeti.SimplePath BraessQ 0 3)).card = 1 :=
      Finset.card_singleton _
    omega
  · have hmem : braessPath3 ∈ ({braessPath2, braessPath3} :
        Finset (TauCeti.SimplePath BraessQ 0 3)) := by simp
    rw [h, Finset.insert_eq_of_mem hmem] at hcard
    have hle := Finset.card_insert_le braessPath2 ({braessPath3} :
      Finset (TauCeti.SimplePath BraessQ 0 3))
    have h1 : ({braessPath3} : Finset (TauCeti.SimplePath BraessQ 0 3)).card = 1 :=
      Finset.card_singleton _
    omega
  · rw [h] at hcard
    have hmem : braessPath3 ∈ ({braessPath3} :
        Finset (TauCeti.SimplePath BraessQ 0 3)) := by simp
    rw [Finset.insert_eq_of_mem hmem] at hcard
    have hle := Finset.card_insert_le braessPath1 ({braessPath3} :
      Finset (TauCeti.SimplePath BraessQ 0 3))
    have h1 : ({braessPath3} : Finset (TauCeti.SimplePath BraessQ 0 3)).card = 1 :=
      Finset.card_singleton _
    omega

@[simp]
theorem braessSimZ0_path1 : braessSimZ0 braessPath1 = 1 / 2 := by
  unfold braessSimZ0; dsimp; split_ifs <;> simp_all

@[simp]
theorem braessSimZ0_path2 : braessSimZ0 braessPath2 = 1 / 6 := by
  unfold braessSimZ0; dsimp; split_ifs <;> simp_all [braess_paths_ne_local.1.symm]

@[simp]
theorem braessSimZ0_path3 : braessSimZ0 braessPath3 = 1 / 3 := by
  unfold braessSimZ0; dsimp
  split_ifs <;> simp_all [braess_paths_ne_local.2.1.symm, braess_paths_ne_local.2.2.symm]

/-- `braessSimZ0` lies in the unit-throughput simplex `pathSimplex BraessQ 0 3 1`. -/
theorem braessSimZ0_mem_pathSimplex :
    braessSimZ0 ∈ pathSimplex BraessQ 0 3 1 := by
  classical
  obtain ⟨h12, h13, h23⟩ := braess_paths_ne_local
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath BraessQ 0 3)) =
      {braessPath1, braessPath2, braessPath3} := by
    ext γ; simpa using braess_simplePath_cases γ
  rw [mem_pathSimplex_iff]
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rcases braess_simplePath_cases γ with rfl | rfl | rfl <;> simp
  · rw [huniv, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    simp; norm_num

/-- Every path preference coordinate of `braessSimZ0` is strictly positive. -/
theorem braessSimZ0_pos (γ : TauCeti.SimplePath BraessQ 0 3) : 0 < braessSimZ0 γ := by
  rcases braess_simplePath_cases γ with rfl | rfl | rfl <;> simp

/-- `braessSimZ0` belongs to `openPathPrefs BraessQ (netCap braessSimFlowDensity) 0 3 1`. -/
theorem braessSimZ0_mem_openPathPrefs :
    braessSimZ0 ∈ openPathPrefs BraessQ (netCap braessSimFlowDensity) 0 3 1 := by
  have hlt : ∀ e, ENNReal.ofReal 1 < netCap braessSimFlowDensity e := by
    simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two
  rw [mem_openPathPrefs_iff,
    (feasiblePathPrefs_eq_pathSimplex_iff (netCap braessSimFlowDensity) 0 3 zero_le_one).2 hlt]
  exact ⟨braessSimZ0_mem_pathSimplex, braessSimZ0_pos⟩

/-- For every `β > 0`, `braessSimZ0` lies in the barrier interior domain
`barrierIntDom BraessQ (netCap braessSimFlowDensity) 0 3 1 β`. -/
theorem braessSimZ0_mem_barrierIntDom {β : ℝ} (hβ : 0 < β) :
    braessSimZ0 ∈ barrierIntDom BraessQ (netCap braessSimFlowDensity) 0 3 1 β := by
  rw [mem_barrierIntDom_iff]
  refine ⟨braessSimZ0_mem_pathSimplex, braessSimZ0_pos, fun e ↦ ?_⟩
  have hlt_cut :
      ENNReal.ofReal 1 < minCutCapacity BraessQ (netCap braessSimFlowDensity) 0 3 := by
    simpa [braessSimFlowDensity_def] using lt_minCutCapacity_braessQ_expFlowDensity_two
  have heff : effLinkCap (netCap braessSimFlowDensity) 1 e = 2 := by
    rw [effLinkCap_def, netCap_apply, braessSimFlowDensity_apply,
      linkCapacity_expFlowDensity (by norm_num)]
    have hmin : ENNReal.ofReal 2 ⊓ ENNReal.ofReal (1 + 1) = ENNReal.ofReal 2 :=
      min_eq_left (by norm_num)
    rw [hmin, ENNReal.toReal_ofReal (by norm_num)]
  have href := barrierRef_mem_openPathPrefs zero_lt_one (netCap_pos braessSimFlowDensity) hlt_cut
  have href_nn : 0 ≤ eqFlow BraessQ 0 3
      (barrierRef BraessQ (netCap braessSimFlowDensity) 0 3 1) e :=
    eqFlow_nonneg ((mem_pathSimplex_iff _ _ _ _ _).1
      ((mem_feasiblePathPrefs_iff _ _ _ _ _ _).1
        ((mem_openPathPrefs_iff _ _ _ _ _ _).1 href).1).1).1 e
  have hslack_le : barrierRefSlack BraessQ (netCap braessSimFlowDensity) 0 3 1 e ≤ 2 := by
    rw [barrierRefSlack_def, heff]; linarith
  have heps_mul :
      barrierEps β * barrierRefSlack BraessQ (netCap braessSimFlowDensity) 0 3 1 e < 1 := by
    calc barrierEps β * barrierRefSlack BraessQ (netCap braessSimFlowDensity) 0 3 1 e
        ≤ barrierEps β * 2 := mul_le_mul_of_nonneg_left hslack_le (barrierEps_pos hβ).le
      _ < (1 / 2) * 2 := mul_lt_mul_of_pos_right (barrierEps_lt_half hβ) (by norm_num)
      _ = 1 := by norm_num
  have hbound_gt : 1 < barrierBound BraessQ (netCap braessSimFlowDensity) 0 3 1 β e := by
    rw [barrierBound_def, heff]; linarith
  exact (eqFlow_le_lam braessSimZ0_mem_pathSimplex e).trans_lt hbound_gt

/-- **Section VI Braess closed-loop logit stabilization under dynamic marginal cost pricing**:
from the exact Section VI initial state `(braessSimX0, braessSimZ0)`, for all `β > 0` and `η > 0`,
the closed-loop logit ODE admits a `[0, ∞)`-unique trajectory tracking
`perturbedEqFlowNegEntropy` within `δbar η → 0`, while `perturbedEqFlowNegEntropy → braessOptFlow`
as `β → ∞`. -/
theorem closedLoop_braess_marginalCost_logit :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
          ∃ (x : ℝ → EuclideanSpace ℝ (Link BraessQ))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3)),
            IsClosedLoopTraj braessSimFlowDensity
                (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                  simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e))
                η braessSimX0 braessSimZ0 x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR BraessQ 0 3 1 β
                (latencyVec braessSimFlowDensity (flowVec braessSimFlowDensity (x t)))
                (decentralizedPolicy (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                  (flowVec braessSimFlowDensity (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj braessSimFlowDensity
                  (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                  (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                    simpa [braessSimFlowDensity_def] using
                      lt_netCap_braessQ_expFlowDensity_two e))
                  η braessSimX0 braessSimZ0 x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec braessSimFlowDensity (x t) -
                perturbedEqFlowNegEntropy braessSimFlowDensity
                  (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1 β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowNegEntropy braessSimFlowDensity
          (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1)
        Filter.atTop (𝓝 braessOptFlow) := by
  obtain ⟨hpos, htend⟩ := corollary_marginalCost_logit_of_pos (Q := BraessQ) (o := 0) (d := 3)
    braessSimFlowDensity zero_lt_one (fun e ↦ by
      simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e)
  refine ⟨fun β hβ ↦ ?_, by simpa [braessSimFlowDensity_def,
    socialOptimum_braessQ_expFlowDensity_two] using htend⟩
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj⟩ := hpos β hβ
  exact ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη ↦
    htraj hη braessSimX0_nonneg braessSimZ0_mem_openPathPrefs⟩

/-- Explicit `η = 1 / 10` specialization of `closedLoop_braess_marginalCost_logit` matching the
Section VI simulation time-scale ratio `η = 0.1`. -/
theorem closedLoop_braess_marginalCost_logit_eta_pointOne :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∃ (x : ℝ → EuclideanSpace ℝ (Link BraessQ))
          (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3)),
          IsClosedLoopTraj braessSimFlowDensity
              (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
              (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e))
              (1 / 10) braessSimX0 braessSimZ0 x z ∧
            (∀ t ≥ 0, HasDerivWithinAt z ((1 / 10 : ℝ) • (logitBR BraessQ 0 3 1 β
              (latencyVec braessSimFlowDensity (flowVec braessSimFlowDensity (x t)))
              (decentralizedPolicy (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                (flowVec braessSimFlowDensity (x t))) - z t)) (Set.Ici 0) t) ∧
            (∀ x' z', IsClosedLoopTraj braessSimFlowDensity
                (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                  simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e))
                (1 / 10) braessSimX0 braessSimZ0 x' z' →
              EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
            Filter.limsup (fun t ↦ ‖flowVec braessSimFlowDensity (x t) -
              perturbedEqFlowNegEntropy braessSimFlowDensity
                (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1 β‖)
              Filter.atTop ≤ δbar (1 / 10)) ∧
      Filter.Tendsto
        (perturbedEqFlowNegEntropy braessSimFlowDensity
          (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1)
        Filter.atTop (𝓝 braessOptFlow) := by
  obtain ⟨hpos, htend⟩ := closedLoop_braess_marginalCost_logit
  refine ⟨fun β hβ ↦ ?_, htend⟩
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj⟩ := hpos β hβ
  exact ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj (by norm_num)⟩

/-- **Section VI Braess closed-loop logit stabilization under constant marginal cost pricing**
precomputed for `lam = 1`, from `(braessSimX0, braessSimZ0)`. -/
theorem closedLoop_braess_constMarginal_logit :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
          ∃ (x : ℝ → EuclideanSpace ℝ (Link BraessQ))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3)),
            IsClosedLoopTraj braessSimFlowDensity
                (constMarginalTollLink BraessQ braessSimFlowDensity 0 3 1)
                (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                  simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e))
                η braessSimX0 braessSimZ0 x z ∧
              (∀ t ≥ 0, HasDerivWithinAt z (η • (logitBR BraessQ 0 3 1 β
                (latencyVec braessSimFlowDensity (flowVec braessSimFlowDensity (x t)))
                (decentralizedPolicy (constMarginalTollLink BraessQ braessSimFlowDensity 0 3 1)
                  (flowVec braessSimFlowDensity (x t))) - z t)) (Set.Ici 0) t) ∧
              (∀ x' z', IsClosedLoopTraj braessSimFlowDensity
                  (constMarginalTollLink BraessQ braessSimFlowDensity 0 3 1)
                  (negEntropyPerturbation 0 3 zero_lt_one hβ (fun e ↦ by
                    simpa [braessSimFlowDensity_def] using
                      lt_netCap_braessQ_expFlowDensity_two e))
                  η braessSimX0 braessSimZ0 x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec braessSimFlowDensity (x t) -
                perturbedEqFlowNegEntropy braessSimFlowDensity
                  (constMarginalTollLink BraessQ braessSimFlowDensity 0 3 1) 0 3 1 β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowNegEntropy braessSimFlowDensity
          (constMarginalTollLink BraessQ braessSimFlowDensity 0 3 1) 0 3 1)
        Filter.atTop (𝓝 braessOptFlow) := by
  have hC : ∀ e, ENNReal.ofReal 1 < netCap braessSimFlowDensity e := fun e ↦ by
    simpa [braessSimFlowDensity_def] using lt_netCap_braessQ_expFlowDensity_two e
  obtain ⟨hpos, htend⟩ := corollary_constMarginalCost_logit_of_pos (Q := BraessQ) (o := 0)
    (d := 3) braessSimFlowDensity zero_lt_one hC
  exact ⟨fun β hβ ↦ let ⟨δ, h1, h2, h3, h4⟩ := hpos β hβ
    ⟨δ, h1, h2, h3, fun {η} hη ↦ h4 hη braessSimX0_nonneg braessSimZ0_mem_openPathPrefs⟩,
    by simpa [braessSimFlowDensity_def, socialOptimum_braessQ_expFlowDensity_two] using htend⟩

/-- **Section VI Braess closed-loop slack-entropy barrier stabilization** under dynamic marginal
cost pricing from `(braessSimX0, braessSimZ0)` for all `β > 0` and `η > 0`. -/
theorem closedLoop_braess_marginalCost_barrier :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
          ∃ (x : ℝ → EuclideanSpace ℝ (Link BraessQ))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath BraessQ 0 3)),
            IsClosedLoopTraj braessSimFlowDensity
                (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                (barrierEntropyPerturbation zero_lt_one (netCap_pos braessSimFlowDensity)
                  (by simpa [braessSimFlowDensity_def] using
                    lt_minCutCapacity_braessQ_expFlowDensity_two) hβ)
                η braessSimX0 braessSimZ0 x z ∧
              (∀ x' z', IsClosedLoopTraj braessSimFlowDensity
                  (fun e ↦ marginalCostTollLink (braessSimFlowDensity e))
                  (barrierEntropyPerturbation zero_lt_one (netCap_pos braessSimFlowDensity)
                    (by simpa [braessSimFlowDensity_def] using
                      lt_minCutCapacity_braessQ_expFlowDensity_two) hβ)
                  η braessSimX0 braessSimZ0 x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec braessSimFlowDensity (x t) -
                perturbedEqFlowBarrier braessSimFlowDensity
                  (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1 β‖)
                Filter.atTop ≤ δbar η) ∧
      Filter.Tendsto
        (perturbedEqFlowBarrier braessSimFlowDensity
          (fun e ↦ marginalCostTollLink (braessSimFlowDensity e)) 0 3 1)
        Filter.atTop (𝓝 braessOptFlow) := by
  have hlt : ENNReal.ofReal 1 < minCutCapacity BraessQ (netCap braessSimFlowDensity) 0 3 := by
    simpa [braessSimFlowDensity_def] using lt_minCutCapacity_braessQ_expFlowDensity_two
  obtain ⟨hpos, htend⟩ := corollary_marginalCost_barrier_of_pos braessSimFlowDensity zero_lt_one hlt
  refine ⟨fun β hβ ↦ ?_, ?_⟩
  · obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj⟩ := hpos β hβ
    exact ⟨δbar, hδ_nn, hδ_mono, hδ_tend, fun {η} hη ↦
      htraj hη braessSimX0_nonneg braessSimZ0_mem_openPathPrefs⟩
  · simpa [braessSimFlowDensity_def, socialOptimum_braessQ_expFlowDensity_two] using htend

end BraessClosedLoop

/-! ### 2. Cyclic Four-Node Benchmark (`Ex1Q`, `lam = 2` and `lam = 0`) -/

section CyclicEx1QClosedLoop

/-- Real-valued link capacities `(3, 1, 1, 1, 1, 3)` on the cyclic network `Ex1Q`. -/
noncomputable def ex1RealCap : Link Ex1Q → ℝ
  | ⟨0, 1, _⟩ => 3
  | ⟨0, 2, _⟩ => 1
  | ⟨1, 2, _⟩ => 1
  | ⟨2, 1, _⟩ => 1
  | ⟨1, 3, _⟩ => 1
  | ⟨2, 3, _⟩ => 3
  | ⟨_, _, _⟩ => 1

/-- Definitional expansion of `ex1RealCap`. -/
theorem ex1RealCap_def :
    ex1RealCap = fun
      | ⟨0, 1, _⟩ => 3
      | ⟨0, 2, _⟩ => 1
      | ⟨1, 2, _⟩ => 1
      | ⟨2, 1, _⟩ => 1
      | ⟨1, 3, _⟩ => 1
      | ⟨2, 3, _⟩ => 3
      | ⟨_, _, _⟩ => 1 := by rfl

@[simp] theorem ex1RealCap_link01 (a : Ex1Q 0 1) : ex1RealCap ⟨0, 1, a⟩ = 3 := by
  rw [ex1RealCap_def]; rfl
@[simp] theorem ex1RealCap_link02 (a : Ex1Q 0 2) : ex1RealCap ⟨0, 2, a⟩ = 1 := by
  rw [ex1RealCap_def]; rfl
@[simp] theorem ex1RealCap_link12 (a : Ex1Q 1 2) : ex1RealCap ⟨1, 2, a⟩ = 1 := by
  rw [ex1RealCap_def]; rfl
@[simp] theorem ex1RealCap_link21 (a : Ex1Q 2 1) : ex1RealCap ⟨2, 1, a⟩ = 1 := by
  rw [ex1RealCap_def]; rfl
@[simp] theorem ex1RealCap_link13 (a : Ex1Q 1 3) : ex1RealCap ⟨1, 3, a⟩ = 1 := by
  rw [ex1RealCap_def]; rfl
@[simp] theorem ex1RealCap_link23 (a : Ex1Q 2 3) : ex1RealCap ⟨2, 3, a⟩ = 3 := by
  rw [ex1RealCap_def]; rfl

/-- Positivity of `ex1RealCap` on every link of `Ex1Q`. -/
theorem ex1RealCap_pos (e : Link Ex1Q) : 0 < ex1RealCap e := by
  rcases e with ⟨u, v, a⟩
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- Upper bound `ex1RealCap e ≤ 3` on every link of `Ex1Q`. -/
theorem ex1RealCap_le_three (e : Link Ex1Q) : ex1RealCap e ≤ 3 := by
  rcases e with ⟨u, v, a⟩
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- Agreement `ENNReal.ofReal (ex1RealCap e) = ex1Cap e` on `Ex1Q`. -/
theorem ofReal_ex1RealCap_eq_ex1Cap (e : Link Ex1Q) : ENNReal.ofReal (ex1RealCap e) = ex1Cap e := by
  rcases e with ⟨u, v, a⟩
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- **Example 1 (label: `exemplegraph`, Figure 1)**: exponential flow-density profile on the
cyclic four-node network `Ex1Q` realizing capacities `(3, 1, 1, 1, 1, 3)`. -/
noncomputable def ex1FlowDensity : Link Ex1Q → ℝ → ℝ :=
  fun e ↦ expFlowDensity (ex1RealCap e)

/-- Definitional expansion of `ex1FlowDensity`. -/
theorem ex1FlowDensity_def :
    ex1FlowDensity = fun e : Link Ex1Q ↦ expFlowDensity (ex1RealCap e) := by rfl

@[simp]
theorem ex1FlowDensity_apply (e : Link Ex1Q) :
    ex1FlowDensity e = expFlowDensity (ex1RealCap e) := by rw [ex1FlowDensity_def]

/-- Every link of `ex1FlowDensity` satisfies `IsFlowDensity`. -/
theorem isFlowDensity_ex1FlowDensity (e : Link Ex1Q) :
    IsFlowDensity (ex1FlowDensity e) := by
  rw [ex1FlowDensity_apply]
  exact isFlowDensity_expFlowDensity (ex1RealCap_pos e)

/-- Typeclass witness that `ex1FlowDensity e` satisfies `IsFlowDensity` on every link of `Ex1Q`.
-/
instance instIsFlowDensityEx1 (e : Link Ex1Q) : IsFlowDensity (ex1FlowDensity e) :=
  isFlowDensity_ex1FlowDensity e

/-- The network capacity vector of `ex1FlowDensity` equals `ex1Cap`. -/
theorem netCap_ex1FlowDensity_eq : netCap ex1FlowDensity = ex1Cap := by
  funext e
  rw [netCap_apply, ex1FlowDensity_apply, linkCapacity_expFlowDensity (ex1RealCap_pos e),
    ofReal_ex1RealCap_eq_ex1Cap e]

/-- The minimum `0`–`3` cut capacity of `(Ex1Q, ex1FlowDensity)` equals `3`. -/
theorem minCutCapacity_ex1FlowDensity :
    minCutCapacity Ex1Q (netCap ex1FlowDensity) 0 3 = 3 := by
  rw [netCap_ex1FlowDensity_eq, minCutCapacity_ex1Q]

/-- Throughput `lam = 2` (exceeding bottleneck link capacity `1`) lies strictly below
`minCutCapacity Ex1Q (netCap ex1FlowDensity) 0 3 = 3`. -/
theorem lt_minCutCapacity_ex1FlowDensity_two :
    ENNReal.ofReal 2 < minCutCapacity Ex1Q (netCap ex1FlowDensity) 0 3 := by
  rw [minCutCapacity_ex1FlowDensity]; norm_num

/-- Explicit interior feasible path-preference vector `(3/5, 3/5, 7/10, 1/10)` at throughput
`lam = 2` on `Ex1Q` (inducing sub-capacity link flows `13/10, 7/10, 7/10, 1/10, 7/10, 13/10`). -/
noncomputable def ex1SimZ0 : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3) := by
  classical
  exact WithLp.toLp 2 fun γ ↦
    if γ = ex1Path1 then 3 / 5
    else if γ = ex1Path2 then 3 / 5
    else if γ = ex1Path3 then 7 / 10
    else 1 / 10

@[simp]
theorem ex1SimZ0_path1 : ex1SimZ0 ex1Path1 = 3 / 5 := by
  unfold ex1SimZ0; dsimp; split_ifs <;> simp_all

@[simp]
theorem ex1SimZ0_path2 : ex1SimZ0 ex1Path2 = 3 / 5 := by
  unfold ex1SimZ0; dsimp; split_ifs <;> simp_all [ex1_paths_ne.1.symm]

@[simp]
theorem ex1SimZ0_path3 : ex1SimZ0 ex1Path3 = 7 / 10 := by
  unfold ex1SimZ0; dsimp; split_ifs <;> simp_all [ex1_paths_ne.2.1.symm, ex1_paths_ne.2.2.2.1.symm]

@[simp]
theorem ex1SimZ0_path4 : ex1SimZ0 ex1Path4 = 1 / 10 := by
  unfold ex1SimZ0; dsimp
  split_ifs <;> simp_all [ex1_paths_ne.2.2.1.symm, ex1_paths_ne.2.2.2.2.1.symm,
    ex1_paths_ne.2.2.2.2.2.symm]

/-- `ex1SimZ0` belongs to `pathSimplex Ex1Q 0 3 2`. -/
theorem ex1SimZ0_mem_pathSimplex : ex1SimZ0 ∈ pathSimplex Ex1Q 0 3 2 := by
  classical
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := ex1_paths_ne
  have huniv : (Finset.univ : Finset (TauCeti.SimplePath Ex1Q 0 3)) =
      {ex1Path1, ex1Path2, ex1Path3, ex1Path4} := by
    ext γ; simpa using ex1_simplePath_cases γ
  rw [mem_pathSimplex_iff]
  refine ⟨fun γ ↦ ?_, ?_⟩
  · rcases ex1_simplePath_cases γ with rfl | rfl | rfl | rfl
    · rw [ex1SimZ0_path1]; norm_num
    · rw [ex1SimZ0_path2]; norm_num
    · rw [ex1SimZ0_path3]; norm_num
    · rw [ex1SimZ0_path4]; norm_num
  · rw [huniv, Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    simp; norm_num

/-- Every path preference coordinate of `ex1SimZ0` is strictly positive. -/
theorem ex1SimZ0_pos (γ : TauCeti.SimplePath Ex1Q 0 3) : 0 < ex1SimZ0 γ := by
  rcases ex1_simplePath_cases γ with rfl | rfl | rfl | rfl <;> simp

/-- Every link flow induced by `ex1SimZ0` lies strictly below `(3 / 4) * ex1RealCap e`. -/
theorem eqFlow_ex1SimZ0_lt_three_quarters_cap (e : Link Ex1Q) :
    eqFlow Ex1Q 0 3 ex1SimZ0 e < (3 / 4) * ex1RealCap e := by
  rcases e with ⟨u, v, a⟩
  rcases a.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [eqFlow_ex1Q_link01, ex1SimZ0_path1, ex1SimZ0_path3, ex1RealCap_link01]; norm_num
  · rw [eqFlow_ex1Q_link02, ex1SimZ0_path2, ex1SimZ0_path4, ex1RealCap_link02]; norm_num
  · rw [eqFlow_ex1Q_link12, ex1SimZ0_path3, ex1RealCap_link12]; norm_num
  · rw [eqFlow_ex1Q_link21, ex1SimZ0_path4, ex1RealCap_link21]; norm_num
  · rw [eqFlow_ex1Q_link13, ex1SimZ0_path1, ex1SimZ0_path4, ex1RealCap_link13]; norm_num
  · rw [eqFlow_ex1Q_link23, ex1SimZ0_path2, ex1SimZ0_path3, ex1RealCap_link23]; norm_num

/-- `ex1SimZ0` belongs to `openPathPrefs Ex1Q (netCap ex1FlowDensity) 0 3 2`. -/
theorem ex1SimZ0_mem_openPathPrefs :
    ex1SimZ0 ∈ openPathPrefs Ex1Q (netCap ex1FlowDensity) 0 3 2 := by
  rw [mem_openPathPrefs_iff, mem_feasiblePathPrefs_iff, mem_feasibleFlows_netCap_iff]
  refine ⟨⟨ex1SimZ0_mem_pathSimplex, fun e ↦ mem_subCapacity.mpr ⟨?_, ?_⟩⟩, ex1SimZ0_pos⟩
  · exact eqFlow_nonneg (fun γ ↦ (ex1SimZ0_pos γ).le) e
  · rw [ex1FlowDensity_apply, linkCapacity_expFlowDensity (ex1RealCap_pos e)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ex1RealCap_pos e)).mpr
      (by linarith [eqFlow_ex1SimZ0_lt_three_quarters_cap e, ex1RealCap_pos e])

/-- For every `β ≥ 1`, `ex1SimZ0` belongs to `barrierIntDom Ex1Q (netCap ex1FlowDensity) 0 3 2 β`.
-/
theorem ex1SimZ0_mem_barrierIntDom {β : ℝ} (hβ : 1 ≤ β) :
    ex1SimZ0 ∈ barrierIntDom Ex1Q (netCap ex1FlowDensity) 0 3 2 β := by
  rw [mem_barrierIntDom_iff]
  refine ⟨ex1SimZ0_mem_pathSimplex, ex1SimZ0_pos, fun e ↦ ?_⟩
  have heff : effLinkCap (netCap ex1FlowDensity) 2 e = ex1RealCap e := by
    rw [effLinkCap_def, netCap_apply, ex1FlowDensity_apply,
      linkCapacity_expFlowDensity (ex1RealCap_pos e)]
    have hmin : ENNReal.ofReal (ex1RealCap e) ⊓ ENNReal.ofReal (2 + 1) =
        ENNReal.ofReal (ex1RealCap e) :=
      min_eq_left (ENNReal.ofReal_le_ofReal ((ex1RealCap_le_three e).trans (by norm_num)))
    rw [hmin, ENNReal.toReal_ofReal (ex1RealCap_pos e).le]
  have href := barrierRef_mem_openPathPrefs (by norm_num : (0 : ℝ) < 2)
    (netCap_pos ex1FlowDensity) lt_minCutCapacity_ex1FlowDensity_two
  have href_nn : 0 ≤ eqFlow Ex1Q 0 3 (barrierRef Ex1Q (netCap ex1FlowDensity) 0 3 2) e :=
    eqFlow_nonneg ((mem_pathSimplex_iff _ _ _ _ _).1
      ((mem_feasiblePathPrefs_iff _ _ _ _ _ _).1
        ((mem_openPathPrefs_iff _ _ _ _ _ _).1 href).1).1).1 e
  have hslack_le : barrierRefSlack Ex1Q (netCap ex1FlowDensity) 0 3 2 e ≤ ex1RealCap e := by
    rw [barrierRefSlack_def, heff]; linarith
  have hslack_nn : 0 ≤ barrierRefSlack Ex1Q (netCap ex1FlowDensity) 0 3 2 e :=
    (barrierRefSlack_pos (by norm_num : (0 : ℝ) < 2) (netCap_pos ex1FlowDensity)
      lt_minCutCapacity_ex1FlowDensity_two e).le
  have heps_le : barrierEps β ≤ 1 / 4 := by
    rw [barrierEps_def, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have heps_mul :
      barrierEps β * barrierRefSlack Ex1Q (netCap ex1FlowDensity) 0 3 2 e ≤
        (1 / 4) * ex1RealCap e := by
    calc barrierEps β * barrierRefSlack Ex1Q (netCap ex1FlowDensity) 0 3 2 e
        ≤ (1 / 4) * barrierRefSlack Ex1Q (netCap ex1FlowDensity) 0 3 2 e :=
          mul_le_mul_of_nonneg_right heps_le hslack_nn
      _ ≤ (1 / 4) * ex1RealCap e := mul_le_mul_of_nonneg_left hslack_le (by norm_num)
  have hbound_ge : (3 / 4 : ℝ) * ex1RealCap e ≤
      barrierBound Ex1Q (netCap ex1FlowDensity) 0 3 2 β e := by
    rw [barrierBound_def, heff]; linarith
  exact (eqFlow_ex1SimZ0_lt_three_quarters_cap e).trans_le hbound_ge

/-- **Example 1 (label: `exemplegraph`, Figure 1), cyclic bottleneck-exceeding
(`min C_e = 1 < lam = 2 < minCut = 3`) closed-loop stabilization**: via
`barrierEntropyPerturbation`, dynamic marginal cost tolls globally stabilize all initial
conditions in `openPathPrefs Ex1Q (netCap ex1FlowDensity) 0 3 2` (including `(x₀, ex1SimZ0)` for
all `β > 0`) around `socialOptimum Ex1Q ex1FlowDensity 0 3 2`. -/
theorem closedLoop_ex1Q_marginalCost_barrier :
    (∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        (∀ {η : ℝ}, 0 < η →
          ∀ {x₀ : EuclideanSpace ℝ (Link Ex1Q)} (_ : ∀ e, 0 ≤ x₀ e)
            {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)}
            (_ : z₀ ∈ openPathPrefs Ex1Q (netCap ex1FlowDensity) 0 3 2),
            ∃ (x : ℝ → EuclideanSpace ℝ (Link Ex1Q))
              (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)),
              IsClosedLoopTraj ex1FlowDensity (fun e ↦ marginalCostTollLink (ex1FlowDensity e))
                  (barrierEntropyPerturbation (by norm_num : (0 : ℝ) < 2)
                    (netCap_pos ex1FlowDensity) lt_minCutCapacity_ex1FlowDensity_two hβ)
                  η x₀ z₀ x z ∧
                (∀ x' z', IsClosedLoopTraj ex1FlowDensity
                    (fun e ↦ marginalCostTollLink (ex1FlowDensity e))
                    (barrierEntropyPerturbation (by norm_num : (0 : ℝ) < 2)
                      (netCap_pos ex1FlowDensity) lt_minCutCapacity_ex1FlowDensity_two hβ)
                    η x₀ z₀ x' z' →
                  EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
                Filter.limsup (fun t ↦ ‖flowVec ex1FlowDensity (x t) -
                  perturbedEqFlowBarrier ex1FlowDensity
                    (fun e ↦ marginalCostTollLink (ex1FlowDensity e)) 0 3 2 β‖)
                  Filter.atTop ≤ δbar η) ∧
        (∀ {η : ℝ}, 0 < η → ∀ {x₀ : EuclideanSpace ℝ (Link Ex1Q)} (_ : ∀ e, 0 ≤ x₀ e),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Ex1Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Ex1Q 0 3)),
            IsClosedLoopTraj ex1FlowDensity (fun e ↦ marginalCostTollLink (ex1FlowDensity e))
                (barrierEntropyPerturbation (by norm_num : (0 : ℝ) < 2)
                  (netCap_pos ex1FlowDensity) lt_minCutCapacity_ex1FlowDensity_two hβ)
                η x₀ ex1SimZ0 x z ∧
              Filter.limsup (fun t ↦ ‖flowVec ex1FlowDensity (x t) -
                perturbedEqFlowBarrier ex1FlowDensity
                  (fun e ↦ marginalCostTollLink (ex1FlowDensity e)) 0 3 2 β‖)
                Filter.atTop ≤ δbar η)) ∧
      Filter.Tendsto
        (perturbedEqFlowBarrier ex1FlowDensity
          (fun e ↦ marginalCostTollLink (ex1FlowDensity e)) 0 3 2)
        Filter.atTop (𝓝 (socialOptimum Ex1Q ex1FlowDensity 0 3 2)) := by
  obtain ⟨hpos, htend⟩ := corollary_marginalCost_barrier_of_pos ex1FlowDensity
    (by norm_num : (0 : ℝ) < 2) lt_minCutCapacity_ex1FlowDensity_two
  refine ⟨fun β hβ ↦ ?_, htend⟩
  obtain ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj⟩ := hpos β hβ
  refine ⟨δbar, hδ_nn, hδ_mono, hδ_tend, htraj, fun {η} hη {x₀} hx₀ ↦ ?_⟩
  obtain ⟨x, z, htr, _, hlim⟩ := htraj hη hx₀ ex1SimZ0_mem_openPathPrefs
  exact ⟨x, z, htr, hlim⟩

/-- **Zero-throughput (`lam = 0`) global exponential convergence on cyclic `Ex1Q`**:
`wardropEq = socialOptimum = 0`, and every nonnegative initial density `x₀` produces a
`[0, ∞)`-unique zero-throughput trajectory whose flows decay exponentially to `0`. -/
theorem closedLoop_ex1Q_zero_lam (ωLink : Link Ex1Q → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Link Ex1Q)) (hx₀ : ∀ e, 0 ≤ x₀ e) :
    wardropEq Ex1Q ex1FlowDensity ωLink 0 3 0 = 0 ∧
      socialOptimum Ex1Q ex1FlowDensity 0 3 0 = 0 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Link Ex1Q), IsZeroFlowTraj ex1FlowDensity 0 3 x₀ x ∧
        (∀ x', IsZeroFlowTraj ex1FlowDensity 0 3 x₀ x' → EqOn x' x (Set.Ici 0)) ∧
        ∃ α > 0, ∃ M ≥ 0, (∀ t ≥ 0, ‖flowVec ex1FlowDensity (x t)‖ ≤ M * Real.exp (-α * t)) ∧
          Filter.Tendsto (fun t ↦ flowVec ex1FlowDensity (x t)) Filter.atTop (𝓝 0) :=
  theorem_main_zero_lam ex1FlowDensity ωLink x₀ hx₀

end CyclicEx1QClosedLoop

/-! ### 3. `Parallel2Q` Remark 4 Throughput-Shift Closed-Loop Comparison (`lam = 1 → 2`) -/

section Parallel2QClosedLoopShift

local instance instIsFlowDensityAsymPar (e : Link Parallel2Q) :
    IsFlowDensity (asymParFlowDensity e) :=
  isFlowDensity_asymParFlowDensity e

/-- **Dynamic marginal cost stabilization across arbitrary sub-min-cut throughputs on
`(Parallel2Q, asymParFlowDensity)`**: for every `0 ≤ lam` with `ENNReal.ofReal lam < 3`
(including `lam = 1` with social optimum `parFlowVec 0 1` and `lam = 2 > C_0 = 1` with social
optimum `parFlowVec (1/2) (3/2)`), dynamic feedback marginal cost tolls stabilize closed-loop
trajectories around `socialOptimum Parallel2Q asymParFlowDensity 0 1 lam`. -/
theorem closedLoop_parallel2Q_asym_dynamic_marginalCost {lam : ℝ} (hlam : 0 ≤ lam)
    (hlt : ENNReal.ofReal lam < 3) :
    Filter.Tendsto
        (perturbedEqFlowBarrier asymParFlowDensity
          (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) 0 1 lam)
        Filter.atTop (𝓝 (socialOptimum Parallel2Q asymParFlowDensity 0 1 lam)) ∧
      (∀ (hlam_pos : 0 < lam) (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ,
        (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧ Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Parallel2Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)}
          (_ : z₀ ∈ openPathPrefs Parallel2Q (netCap asymParFlowDensity) 0 1 lam),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Parallel2Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)),
            IsClosedLoopTraj asymParFlowDensity
                (fun e ↦ marginalCostTollLink (asymParFlowDensity e))
                (barrierEntropyPerturbation hlam_pos (netCap_pos asymParFlowDensity)
                  (minCutCapacity_parallel2Q_asymParFlowDensity.symm ▸ hlt) hβ)
                η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj asymParFlowDensity
                  (fun e ↦ marginalCostTollLink (asymParFlowDensity e))
                  (barrierEntropyPerturbation hlam_pos (netCap_pos asymParFlowDensity)
                    (minCutCapacity_parallel2Q_asymParFlowDensity.symm ▸ hlt) hβ)
                  η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec asymParFlowDensity (x t) -
                perturbedEqFlowBarrier asymParFlowDensity
                  (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) 0 1 lam β‖)
                Filter.atTop ≤ δbar η) ∧
      (lam = 1 →
        Filter.Tendsto
          (perturbedEqFlowBarrier asymParFlowDensity
            (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) 0 1 1)
          Filter.atTop (𝓝 (parFlowVec 0 1))) ∧
      (lam = 2 →
        Filter.Tendsto
          (perturbedEqFlowBarrier asymParFlowDensity
            (fun e ↦ marginalCostTollLink (asymParFlowDensity e)) 0 1 2)
          Filter.atTop (𝓝 (parFlowVec (1 / 2) (3 / 2)))) := by
  have hlt_cut : ENNReal.ofReal lam < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 :=
    minCutCapacity_parallel2Q_asymParFlowDensity.symm ▸ hlt
  obtain ⟨htend, hpos, _⟩ := corollary_marginalCost_barrier asymParFlowDensity hlam hlt_cut
  refine ⟨htend, hpos, ?_, ?_⟩
  · rintro rfl; simpa [socialOptimum_parallel2Q_asymParFlowDensity_one] using htend
  · rintro rfl; simpa [socialOptimum_parallel2Q_asymParFlowDensity_two] using htend

/-- **Non-robustness of precomputed constant marginal cost tolls under throughput shift in
closed loop (Remark 4)**: when exogenous throughput shifts from nominal `1` to `2` on
`(Parallel2Q, asymParFlowDensity)`, precomputed constant tolls
`constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1` still stabilize closed-loop
trajectories around a generalized Wardrop equilibrium `yW`, which strictly differs from the
new social optimum `parFlowVec (1 / 2) (3 / 2)`. -/
theorem closedLoop_parallel2Q_asym_constMarginal_shift_ne :
    let ωConst := constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1
    let yW := wardropEq Parallel2Q asymParFlowDensity ωConst 0 1 2
    yW ≠ socialOptimum Parallel2Q asymParFlowDensity 0 1 2 ∧
      yW ≠ parFlowVec (1 / 2) (3 / 2) ∧
      Filter.Tendsto (perturbedEqFlowBarrier asymParFlowDensity ωConst 0 1 2) Filter.atTop (𝓝 yW) ∧
      ∀ (β : ℝ) (hβ : 0 < β), ∃ δbar : ℝ → ℝ, (∀ r, 0 ≤ δbar r) ∧ Monotone δbar ∧
        Filter.Tendsto δbar (𝓝 0) (𝓝 0) ∧
        ∀ {η : ℝ}, 0 < η →
        ∀ {x₀ : EuclideanSpace ℝ (Link Parallel2Q)} (_ : ∀ e, 0 ≤ x₀ e)
          {z₀ : EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)}
          (_ : z₀ ∈ openPathPrefs Parallel2Q (netCap asymParFlowDensity) 0 1 2),
          ∃ (x : ℝ → EuclideanSpace ℝ (Link Parallel2Q))
            (z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Parallel2Q 0 1)),
            IsClosedLoopTraj asymParFlowDensity ωConst
                (barrierEntropyPerturbation (by norm_num : (0 : ℝ) < 2)
                  (netCap_pos asymParFlowDensity)
                  (by rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num) hβ)
                η x₀ z₀ x z ∧
              (∀ x' z', IsClosedLoopTraj asymParFlowDensity ωConst
                  (barrierEntropyPerturbation (by norm_num : (0 : ℝ) < 2)
                    (netCap_pos asymParFlowDensity)
                    (by rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num) hβ)
                  η x₀ z₀ x' z' →
                EqOn x' x (Set.Ici 0) ∧ EqOn z' z (Set.Ici 0)) ∧
              Filter.limsup (fun t ↦ ‖flowVec asymParFlowDensity (x t) -
                perturbedEqFlowBarrier asymParFlowDensity ωConst 0 1 2 β‖)
                Filter.atTop ≤ δbar η := by
  have hlt1 : ENNReal.ofReal 1 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  have hlt2 : ENNReal.ofReal 2 < minCutCapacity Parallel2Q (netCap asymParFlowDensity) 0 1 := by
    rw [minCutCapacity_parallel2Q_asymParFlowDensity]; norm_num
  have hy1_sub : ∀ e, socialOptimum Parallel2Q asymParFlowDensity 0 1 1 e ∈
      subCapacity (linkCapacity (asymParFlowDensity e)) :=
    (mem_feasibleFlows_netCap_iff asymParFlowDensity _).1
      (socialOptimum_mem_feasibleFlows asymParFlowDensity zero_le_one hlt1)
  obtain ⟨hpos, htend⟩ := theorem_main_barrier_of_pos asymParFlowDensity
    (constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1)
    (by norm_num : (0 : ℝ) < 2) hlt2
    (isLocallyLipschitzLink_constMarginalTollLink asymParFlowDensity 0 1 1)
    (fun e _ _ ↦ by rw [constMarginalTollLink_apply]; exact marginalCostTollLink_nonneg (hy1_sub e))
    (fun e ↦ by
      rw [show constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1 e =
        fun _ ↦ marginalCostTollLink (asymParFlowDensity e)
          (socialOptimum Parallel2Q asymParFlowDensity 0 1 1 e) from
        funext (constMarginalTollLink_apply Parallel2Q asymParFlowDensity 0 1 1 e)]
      exact strictMonoOn_latencyReal_add monotoneOn_const)
  have hne := wardropEq_constMarginalTollLink_parallel2Q_ne_socialOptimum
  have hne2 : wardropEq Parallel2Q asymParFlowDensity
      (constMarginalTollLink Parallel2Q asymParFlowDensity 0 1 1) 0 1 2 ≠
      parFlowVec (1 / 2) (3 / 2) := by
    simpa [socialOptimum_parallel2Q_asymParFlowDensity_two] using hne
  exact ⟨hne, hne2, htend, hpos⟩

end Parallel2QClosedLoopShift

end Papers.arxiv_1902_00946
