module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicholas M. Boffi and Jean-Jacques E. Slotine, "Implicit Regularization and Momentum Algorithms in
Nonlinearly Parameterized Adaptive Control and Prediction", arXiv:1912.13154v7 (v7),
https://arxiv.org/abs/1912.13154; Neural Computation (2021) 33(3):590-673,
DOI: 10.1162/neco_a_01360 (https://doi.org/10.1162/neco_a_01360). Copyright (c) 2019-2023 Nicholas
M. Boffi and Jean-Jacques E. Slotine, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties per Section 5
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_1912_13154.BregmanAdaptation
import Papers.arxiv_1912_13154.SlidingFilter

/-!
# Sliding-Variable Filter Hierarchy, Local Boundedness, and Error-Model Bootstrap

This module formalizes Section 2.1 (linearly parameterized sliding dynamics and standing
Assumption 2.1) and Appendix C (Lemma C.2) of Boffi and Slotine, *Implicit Regularization and
Momentum Algorithms in Nonlinearly Parameterized Adaptive Control and Prediction*
(`arXiv:1912.13154v7`):

1. **Uniform-in-time local boundedness (Assumption 2.1)**: `IsLocallyBoundedUniformlyInTime`
   for nonlinearly parameterized plants $f(\mathbf{x}, \hat{\mathbf{a}}, t)$ and its linear
   regressor specialization `IsRegressorLocallyBounded` for $\mathbf{Y}(\mathbf{x}, t)$.
2. **`(n - 1)`-stage sliding-variable dynamics (Section 2.1)**:
   `IsSlidingSystem` couples the $n$-th order plant tracking error
   $\tilde{\mathbf{x}} = \mathbf{x} - \mathbf{x}_d \in \mathbb{R}^{m+1}$
   ($\frac{d}{dt}\tilde{x}_k = \tilde{x}_{k+1}$ for $0 \le k < m$) to
   $s = (\frac{d}{dt} + \lambda)^m \tilde{x}_0 = \sum_{j=0}^m \binom{m}{j}\lambda^{m-j}\tilde{x}_j$.
   Via Pascal's identity on the intermediate stages
   $z_k = \sum_{j=0}^k \binom{k}{j}\lambda^{k-j}\tilde{x}_j$ ($\dot{z}_k = -\lambda z_k + z_{k+1}$)
   and unit-lower-triangular back-substitution, boundedness of $s$ and $\mathbf{x}_d$ implies
   boundedness of $\mathbf{x}$ (`IsSlidingSystem.bdd_of_s_bdd`), and $s \to 0$ implies
   $\mathbf{x} - \mathbf{x}_d \to 0$ (`IsSlidingSystem.tendsto_zero`).
3. **Lemma C.2 error-model bootstrap (Appendix C)**:
   - `errorModel_finiteHorizon_bdd`: on any finite existence interval $[0, T)$, bounded
     $\int_0^t \tilde{f}^2 \le C$ and bounded $\mathbf{x}_d$ imply uniform bounds on $|s(t)|$ and
     $\|\mathbf{x}(t)\|$ whose constants depend only on initial data and $(m, \lambda, \eta, C,
     B_d)$ and are independent of $T$.
   - `errorModel_convergence` / `errorModel_convergence_of_integrableOn`: deduces
     $s \in \mathcal{L}_\infty \cap \mathcal{L}_2$, $\mathbf{x} \in \mathcal{L}_\infty$,
     $\tilde{f} \in \mathcal{L}_\infty \cap \mathcal{L}_2$, $s \to 0$, and
     $\mathbf{x} \to \mathbf{x}_d$ without assuming a priori boundedness of $\tilde{f}$ or
     $\dot{s}$.
   - `linearSliding_bootstrap`: analogous bootstrap for linearly parameterized adaptation laws
     once a Lyapunov function yields $s \in \mathcal{L}_\infty \cap \mathcal{L}_2$ and
     $\hat{\mathbf{a}} \in \mathcal{L}_\infty$.

All declarations live in `namespace Papers.arxiv_1912_13154`.

## Main declarations

- `IsLocallyBoundedUniformlyInTime`,
  `IsRegressorLocallyBounded`,
  `IsRegressorLocallyBounded.isLocallyBoundedUniformlyInTime`.
- `slidingHierarchy_bdd_of_bdd`,
  `slidingHierarchy_bdd_and_tendsto_zero`.
- `IsSlidingSystem`,
  `IsSlidingSystem.bdd_of_s_bdd`,
  `IsSlidingSystem.tendsto_zero`.
- `errorModel_finiteHorizon_bdd`,
  `errorModel_convergence`,
  `errorModel_convergence_of_integrableOn`,
  `linearSliding_bootstrap`.

## Source correspondence

All references are to `arXiv:1912.13154v7`:
- Section 2.1: `slidingHierarchy_bdd_of_bdd`, `slidingHierarchy_bdd_and_tendsto_zero`,
  `IsSlidingSystem`, `IsSlidingSystem.bdd_of_s_bdd`, `IsSlidingSystem.tendsto_zero`.
- Section 2.1 (Assumption 2.1): `IsLocallyBoundedUniformlyInTime`, `IsRegressorLocallyBounded`,
  `IsRegressorLocallyBounded.isLocallyBoundedUniformlyInTime`.
- Appendix C (Lemma C.2): `errorModel_finiteHorizon_bdd`, `errorModel_convergence`,
  `errorModel_convergence_of_integrableOn`, `linearSliding_bootstrap`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_1912_13154

/-! ### 1. Standing Local-Boundedness Regularity (Assumption 2.1) -/

section LocalBoundedness

variable {n p : ℕ}

/-- **Uniform-in-time local boundedness** (Assumption 2.1, label: `assmp:bound`) of a
parameterized scalar plant dynamics `f : ℝⁿ → ℝᵖ → ℝ → ℝ`: on every bounded ball `‖x‖ ≤ R`,
`‖θ‖ ≤ R`, `|f x θ t|` is uniformly bounded over all `t ≥ 0`. -/
@[expose]
def IsLocallyBoundedUniformlyInTime
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) : Prop :=
  ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin p)), ‖x‖ ≤ R → ‖θ‖ ≤ R → ∀ t ≥ (0 : ℝ), |f x θ t| ≤ M

/-- Definitional unfolding of `IsLocallyBoundedUniformlyInTime`. -/
theorem isLocallyBoundedUniformlyInTime_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) :
    IsLocallyBoundedUniformlyInTime f =
      ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n))
        (θ : EuclideanSpace ℝ (Fin p)), ‖x‖ ≤ R → ‖θ‖ ≤ R → ∀ t ≥ (0 : ℝ), |f x θ t| ≤ M :=
  rfl

@[simp, grind =]
theorem isLocallyBoundedUniformlyInTime_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ} :
    IsLocallyBoundedUniformlyInTime f ↔
      ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n))
        (θ : EuclideanSpace ℝ (Fin p)), ‖x‖ ≤ R → ‖θ‖ ≤ R → ∀ t ≥ (0 : ℝ), |f x θ t| ≤ M :=
  Iff.rfl

/-- **Uniform-in-time local boundedness** (Assumption 2.1, label: `assmp:bound`) of a linear
regressor `Y : ℝⁿ → ℝ → ℝᵖ`: on every bounded state ball `‖x‖ ≤ R`, `‖Y x t‖` is uniformly
bounded over all `t ≥ 0`. -/
@[expose]
def IsRegressorLocallyBounded
    (Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n)),
    ‖x‖ ≤ R → ∀ t ≥ (0 : ℝ), ‖Y x t‖ ≤ M

/-- Definitional unfolding of `IsRegressorLocallyBounded`. -/
theorem isRegressorLocallyBounded_def
    (Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)) :
    IsRegressorLocallyBounded Y =
      ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n)),
        ‖x‖ ≤ R → ∀ t ≥ (0 : ℝ), ‖Y x t‖ ≤ M :=
  rfl

@[simp, grind =]
theorem isRegressorLocallyBounded_iff
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)} :
    IsRegressorLocallyBounded Y ↔
      ∀ R ≥ (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ (x : EuclideanSpace ℝ (Fin n)),
        ‖x‖ ≤ R → ∀ t ≥ (0 : ℝ), ‖Y x t‖ ≤ M :=
  Iff.rfl

/-- A locally bounded regressor `Y(x, t)` induces a locally bounded linearly parameterized plant
`f(x, θ, t) = ⟪Y(x, t), θ⟫`. -/
theorem IsRegressorLocallyBounded.isLocallyBoundedUniformlyInTime
    {Y : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin p)}
    (hY : IsRegressorLocallyBounded Y) :
    IsLocallyBoundedUniformlyInTime (fun x θ t ↦ ⟪Y x t, θ⟫) := by
  intro R hR
  obtain ⟨M, hM_nn, hM⟩ := hY R hR
  refine ⟨M * R, mul_nonneg hM_nn hR, fun x θ hx hθ t ht ↦ ?_⟩
  exact (abs_real_inner_le_norm (Y x t) θ).trans
    (mul_le_mul (hM x hx t ht) hθ (norm_nonneg _) hM_nn)

end LocalBoundedness

/-! ### 2. `m`-Stage Sliding Filter Cascade and Binomial Inversion (Section 2.1) -/

section SlidingHierarchy

/-- **Boundedness of an `m`-stage sliding-variable filter hierarchy**:
for the cascade `(d/dt + λ)^m z₀ = s` (`λ > 0`) represented by stages `z : Fin (m + 1) → ℝ → ℝ`
satisfying `z_k' = -λ z_k + z_{k+1}` for `0 ≤ k < m` on `[0, ∞)`, if the top sliding variable
`z (Fin.last m)` is continuous and uniformly bounded on `[0, ∞)`, then every stage `z k` is
continuous and uniformly bounded on `[0, ∞)` (prior to establishing `z (Fin.last m) → 0`). -/
theorem slidingHierarchy_bdd_of_bdd {m : ℕ} {z : Fin (m + 1) → ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hstep : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (z k.castSucc) (-lam * z k.castSucc t + z k.succ t) t)
    (hs_cont : ContinuousOn (z (Fin.last m)) (Ici (0 : ℝ)))
    (hs_bd : ∀ t ≥ (0 : ℝ), |z (Fin.last m) t| ≤ M) :
    ∀ k : Fin (m + 1), ContinuousOn (z k) (Ici (0 : ℝ)) ∧
      ∃ M_k ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |z k t| ≤ M_k := by
  suffices haux : ∀ d : ℕ, ∀ k : Fin (m + 1), m - k.val = d →
      ContinuousOn (z k) (Ici (0 : ℝ)) ∧
      ∃ M_k ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |z k t| ≤ M_k from fun k ↦ haux (m - k.val) k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkeq : k = Fin.last m := by ext; simp [Fin.last]; omega
    rw [hkeq]
    exact ⟨hs_cont, ⟨M, hM, hs_bd⟩⟩
  | succ d ih =>
    intro k hk
    have hk_lt : k.val < m := by omega
    let k' : Fin m := ⟨k.val, hk_lt⟩
    have hk'_cast : k'.castSucc = k := by ext; rfl
    have hk'_succ : m - k'.succ.val = d := by simp [k']; omega
    rcases ih k'.succ hk'_succ with ⟨hsucc_cont, ⟨M_succ, hM_succ, hsucc_bd⟩⟩
    rw [← hk'_cast]
    have hcont : ContinuousOn (z k'.castSucc) (Ici (0 : ℝ)) := fun t ht ↦
      (hstep k' t ht).continuousAt.continuousWithinAt
    have hbd : ∀ t ≥ (0 : ℝ), |z k'.castSucc t| ≤ |z k'.castSucc 0| + M_succ / lam :=
      firstOrderFilter_bdd_of_bdd hlam hM_succ (hstep k') hsucc_cont hsucc_bd
    exact ⟨hcont, ⟨|z k'.castSucc 0| + M_succ / lam, by positivity, hbd⟩⟩

/-- **Stability of an `m`-stage sliding-variable filter hierarchy**:
for the cascade `(d/dt + λ)^m z₀ = s` (`λ > 0`) represented by stages `z : Fin (m + 1) → ℝ → ℝ`
satisfying `z_k' = -λ z_k + z_{k+1}` for `0 ≤ k < m` on `[0, ∞)`, if the top sliding variable
`z (Fin.last m)` is continuous, uniformly bounded, and tends to `0` as `t → ∞`, then every stage
`z k` (and in particular the tracking error `z 0`) is continuous, uniformly bounded on `[0, ∞)`,
and tends to `0` as `t → ∞`. -/
theorem slidingHierarchy_bdd_and_tendsto_zero {m : ℕ} {z : Fin (m + 1) → ℝ → ℝ} {lam M : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hstep : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (z k.castSucc) (-lam * z k.castSucc t + z k.succ t) t)
    (hs_cont : ContinuousOn (z (Fin.last m)) (Ici (0 : ℝ)))
    (hs_bd : ∀ t ≥ (0 : ℝ), |z (Fin.last m) t| ≤ M)
    (hs_lim : Tendsto (z (Fin.last m)) atTop (𝓝 0)) :
    ∀ k : Fin (m + 1), ContinuousOn (z k) (Ici (0 : ℝ)) ∧
      (∃ M_k ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |z k t| ≤ M_k) ∧
      Tendsto (z k) atTop (𝓝 0) := by
  have hbdd_all := slidingHierarchy_bdd_of_bdd hlam hM hstep hs_cont hs_bd
  suffices haux : ∀ d : ℕ, ∀ k : Fin (m + 1), m - k.val = d →
      Tendsto (z k) atTop (𝓝 0) from
    fun k ↦ ⟨(hbdd_all k).1, (hbdd_all k).2, haux (m - k.val) k rfl⟩
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkeq : k = Fin.last m := by ext; simp [Fin.last]; omega
    rwa [hkeq]
  | succ d ih =>
    intro k hk
    have hk_lt : k.val < m := by omega
    let k' : Fin m := ⟨k.val, hk_lt⟩
    have hk'_cast : k'.castSucc = k := by ext; rfl
    have hk'_succ : m - k'.succ.val = d := by simp [k']; omega
    rcases hbdd_all k'.succ with ⟨hsucc_cont, ⟨M_succ, hM_succ, hsucc_bd⟩⟩
    rw [← hk'_cast]
    exact firstOrderFilter_tendsto_zero hlam hM_succ (hstep k') hsucc_cont hsucc_bd
      (ih k'.succ hk'_succ)

/-- **`(m + 1)`-st order sliding-variable system**:
couples the state trajectory `x` and desired trajectory `x_d` in `EuclideanSpace ℝ (Fin (m + 1))`
to the scalar sliding variable `s = (d/dt + λ)^m (x₀ - x_{d,0})`:
1. `0 < lam`,
2. `d/dt (x - x_d)_k = (x - x_d)_{k+1}` for each `k : Fin m` and `t ≥ 0`,
3. `s(t) = ∑_{j=0}^m C(m, j) λ^{m - j} (x(t) - x_d(t))_j` for all `t ≥ 0`. -/
@[expose]
def IsSlidingSystem {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ → ℝ) : Prop :=
  0 < lam ∧
    (∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t) ∧
    (∀ t ≥ (0 : ℝ),
      s t = ∑ j : Fin (m + 1), (m.choose j.val : ℝ) * lam ^ (m - j.val) * (x t - x_d t) j)

/-- Definitional unfolding of `IsSlidingSystem`. -/
theorem isSlidingSystem_def {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (s : ℝ → ℝ) :
    IsSlidingSystem lam x x_d s =
      (0 < lam ∧
        (∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
          HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t) ∧
        (∀ t ≥ (0 : ℝ),
          s t = ∑ j : Fin (m + 1),
            (m.choose j.val : ℝ) * lam ^ (m - j.val) * (x t - x_d t) j)) :=
  rfl

@[grind =]
theorem isSlidingSystem_iff {m : ℕ} {lam : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ} :
    IsSlidingSystem lam x x_d s ↔
      0 < lam ∧
        (∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
          HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t) ∧
        (∀ t ≥ (0 : ℝ),
          s t = ∑ j : Fin (m + 1),
            (m.choose j.val : ℝ) * lam ^ (m - j.val) * (x t - x_d t) j) :=
  Iff.rfl

private noncomputable def errCoord {m : ℕ}
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (j : ℕ) (t : ℝ) : ℝ :=
  if hj : j < m + 1 then (x t - x_d t) ⟨j, hj⟩ else 0

private noncomputable def slidingStage {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d j t

private lemma errCoord_eq_sub_sum {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (k : ℕ) (t : ℝ) :
    errCoord x x_d k t =
      slidingStage lam x x_d k t -
        ∑ j ∈ Finset.range k, (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d j t := by
  unfold slidingStage
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
    one_mul]
  ring

private lemma slidingStage_top_eq {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (t : ℝ) :
    slidingStage lam x x_d m t =
      ∑ j : Fin (m + 1), (m.choose j.val : ℝ) * lam ^ (m - j.val) * (x t - x_d t) j := by
  unfold slidingStage
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [errCoord, j.isLt]

private lemma slidingStage_pascal_eq {m : ℕ} (lam : ℝ)
    (x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))) (k : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) =
      -lam * slidingStage lam x x_d k t + slidingStage lam x x_d (k + 1) t := by
  suffices hpascal :
      (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) +
        lam * slidingStage lam x x_d k t =
      slidingStage lam x x_d (k + 1) t by linarith
  unfold slidingStage
  have hlhs1 : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t =
      (∑ j ∈ Finset.range k, (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) +
        errCoord x x_d (k + 1) t := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
      one_mul]
  have hlhs2 : lam * ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * lam ^ (k - i) * errCoord x x_d i t =
      (∑ j ∈ Finset.range k,
        (k.choose (j + 1) : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) +
        lam ^ (k + 1) * errCoord x x_d 0 t := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · rw [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, pow_succ]
      ring
  have hrhs : ∑ i ∈ Finset.range (k + 2),
      ((k + 1).choose i : ℝ) * lam ^ (k + 1 - i) * errCoord x x_d i t =
      (∑ j ∈ Finset.range k,
        ((k + 1).choose (j + 1) : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) +
        errCoord x x_d (k + 1) t + lam ^ (k + 1) * errCoord x x_d 0 t := by
    rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
      one_mul, Nat.choose_zero_right, Nat.sub_zero]
  rw [hlhs1, hlhs2, hrhs]
  have hmid : (∑ j ∈ Finset.range k, (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) +
      (∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) =
      ∑ j ∈ Finset.range k,
        ((k + 1).choose (j + 1) : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  linarith

private lemma tendsto_sum_zero_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : Tendsto (f a) atTop (𝓝 (0 : ℝ)) := hf a (Finset.mem_insert_self a s)
    have hs0 : Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (0 : ℝ)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := ha0.add hs0
    rw [add_zero] at hadd
    exact hadd.congr fun t ↦ (Finset.sum_insert ha).symm

private lemma hasDerivAt_errCoord {m : ℕ} {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hderiv : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t)
    {j : ℕ} (hj : j < m) {t : ℝ} (ht : t ≥ (0 : ℝ)) :
    HasDerivAt (errCoord x x_d j) (errCoord x x_d (j + 1) t) t := by
  have hj1 : j < m + 1 := by omega
  have hj2 : j + 1 < m + 1 := by omega
  have hfn : errCoord x x_d j = fun τ ↦ (x τ - x_d τ) (⟨j, hj⟩ : Fin m).castSucc := by
    ext τ; simp [errCoord, hj1]
  have hval : errCoord x x_d (j + 1) t = (x t - x_d t) (⟨j, hj⟩ : Fin m).succ := by
    simp [errCoord, hj2]
  rw [hfn, hval]
  exact hderiv ⟨j, hj⟩ t ht

private lemma hasDerivAt_slidingStage {m : ℕ} {lam : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hderiv : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t)
    {k : ℕ} (hk : k < m) {t : ℝ} (ht : t ≥ (0 : ℝ)) :
    HasDerivAt (slidingStage lam x x_d k)
      (-lam * slidingStage lam x x_d k t + slidingStage lam x x_d (k + 1) t) t := by
  have hsum : HasDerivAt (slidingStage lam x x_d k)
      (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) t) t := by
    unfold slidingStage
    refine HasDerivAt.fun_sum fun j hj ↦ ?_
    have hj_lt : j < m := by
      have := Finset.mem_range.mp hj
      omega
    exact (hasDerivAt_errCoord hderiv hj_lt ht).const_mul _
  exact hsum.congr_deriv (slidingStage_pascal_eq lam x x_d k t)

private lemma euclidean_norm_sq_eq_sum {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ∑ i : Fin d, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [sq]

/-- **Tracking-error and state boundedness from bounded sliding variable**:
if `(x, x_d, s)` satisfies `IsSlidingSystem lam x x_d s` with `s` continuous and bounded on
`[0, ∞)` and `x_d` bounded on `[0, ∞)`, then both `x - x_d` and `x` are uniformly bounded on
`[0, ∞)`. -/
theorem IsSlidingSystem.bdd_of_s_bdd {m : ℕ} {lam M_s B_d : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    (hsys : IsSlidingSystem lam x x_d s)
    (hM_s : 0 ≤ M_s) (hB_d : 0 ≤ B_d)
    (hs_cont : ContinuousOn s (Ici (0 : ℝ)))
    (hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ M_s)
    (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d) :
    (∃ B_e ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t - x_d t‖ ≤ B_e) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) := by
  rcases hsys with ⟨hlam, hderiv, hs_eq⟩
  let z : Fin (m + 1) → ℝ → ℝ := fun k t ↦ slidingStage lam x x_d k.val t
  have hstep : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (z k.castSucc) (-lam * z k.castSucc t + z k.succ t) t :=
    fun k t ht ↦ hasDerivAt_slidingStage hderiv k.isLt ht
  have htop_eq : EqOn (z (Fin.last m)) s (Ici (0 : ℝ)) := fun t ht ↦
    (slidingStage_top_eq lam x x_d t).trans (hs_eq t ht).symm
  have hz_cont : ContinuousOn (z (Fin.last m)) (Ici (0 : ℝ)) := hs_cont.congr htop_eq
  have hz_bd : ∀ t ≥ (0 : ℝ), |z (Fin.last m) t| ≤ M_s := fun t ht ↦ by
    rw [htop_eq ht]; exact hs_bd t ht
  have hz_all := slidingHierarchy_bdd_of_bdd hlam hM_s hstep hz_cont hz_bd
  have herr_bdd : ∀ k : ℕ, k < m + 1 →
      ∃ C_k ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |errCoord x x_d k t| ≤ C_k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases (hz_all ⟨k, hk⟩).2 with ⟨M_k, hM_k_nn, hM_k⟩
      choose C hC_nn hC using fun (j : Fin k) ↦ ih j.val j.isLt (j.isLt.trans hk)
      set B_k := M_k + ∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * C j
      have hB_k_nn : 0 ≤ B_k := add_nonneg hM_k_nn
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hC_nn j))
      refine ⟨B_k, hB_k_nn, fun t ht ↦ ?_⟩
      rw [errCoord_eq_sub_sum lam x x_d k t, ← Fin.sum_univ_eq_sum_range]
      have h1 : |slidingStage lam x x_d k t| ≤ M_k := hM_k t ht
      have h2 : |∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * errCoord x x_d j.val t| ≤
          ∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * C j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hC j t ht) (by positivity)
      calc |slidingStage lam x x_d k t -
            ∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * errCoord x x_d j.val t|
          ≤ |slidingStage lam x x_d k t| +
              |∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * errCoord x x_d j.val t| :=
            abs_sub _ _
        _ ≤ B_k := add_le_add h1 h2
  choose D hD_nn hD using fun (i : Fin (m + 1)) ↦ herr_bdd i.val i.isLt
  set B_e := Real.sqrt (∑ i : Fin (m + 1), D i ^ 2)
  have hB_e_nn : 0 ≤ B_e := Real.sqrt_nonneg _
  have he_bd : ∀ t ≥ (0 : ℝ), ‖x t - x_d t‖ ≤ B_e := fun t ht ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (x t - x_d t)), euclidean_norm_sq_eq_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : |(x t - x_d t) i| ≤ D i := by simpa [errCoord, i.isLt] using hD i t ht
    have hsq := mul_self_le_mul_self (abs_nonneg _) hi
    simpa [sq, sq_abs] using hsq
  refine ⟨⟨B_e, hB_e_nn, he_bd⟩, ⟨B_e + B_d, add_nonneg hB_e_nn hB_d, fun t ht ↦ ?_⟩⟩
  calc ‖x t‖ = ‖(x t - x_d t) + x_d t‖ := by rw [sub_add_cancel]
    _ ≤ ‖x t - x_d t‖ + ‖x_d t‖ := norm_add_le _ _
    _ ≤ B_e + B_d := add_le_add (he_bd t ht) (hx_d t ht)

/-- **Asymptotic convergence of all tracking-error derivatives from `s → 0`**:
if `(x, x_d, s)` satisfies `IsSlidingSystem lam x x_d s` with `s` continuous, bounded on `[0, ∞)`,
and `s(t) → 0` as `t → ∞`, then `x(t) - x_d(t) → 0` in `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem IsSlidingSystem.tendsto_zero {m : ℕ} {lam M_s : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s : ℝ → ℝ}
    (hsys : IsSlidingSystem lam x x_d s)
    (hM_s : 0 ≤ M_s)
    (hs_cont : ContinuousOn s (Ici (0 : ℝ)))
    (hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ M_s)
    (hs_lim : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  rcases hsys with ⟨hlam, hderiv, hs_eq⟩
  let z : Fin (m + 1) → ℝ → ℝ := fun k t ↦ slidingStage lam x x_d k.val t
  have hstep : ∀ (k : Fin m), ∀ t ≥ (0 : ℝ),
      HasDerivAt (z k.castSucc) (-lam * z k.castSucc t + z k.succ t) t :=
    fun k t ht ↦ hasDerivAt_slidingStage hderiv k.isLt ht
  have htop_eq : EqOn (z (Fin.last m)) s (Ici (0 : ℝ)) := fun t ht ↦
    (slidingStage_top_eq lam x x_d t).trans (hs_eq t ht).symm
  have hz_cont : ContinuousOn (z (Fin.last m)) (Ici (0 : ℝ)) := hs_cont.congr htop_eq
  have hz_bd : ∀ t ≥ (0 : ℝ), |z (Fin.last m) t| ≤ M_s := fun t ht ↦ by
    rw [htop_eq ht]; exact hs_bd t ht
  have hz_lim : Tendsto (z (Fin.last m)) atTop (𝓝 0) :=
    hs_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (htop_eq ht).symm)
  have hz_all := slidingHierarchy_bdd_and_tendsto_zero hlam hM_s hstep hz_cont hz_bd hz_lim
  have herr_lim : ∀ k : ℕ, k < m + 1 → Tendsto (errCoord x x_d k) atTop (𝓝 0) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hzk : Tendsto (slidingStage lam x x_d k) atTop (𝓝 0) := (hz_all ⟨k, hk⟩).2.2
      have hsum_lim : Tendsto
          (fun t ↦ ∑ j ∈ Finset.range k,
            (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d j t) atTop (𝓝 0) :=
        tendsto_sum_zero_aux (Finset.range k) fun j hj ↦ by
          have hj_lt : j < m + 1 := (Finset.mem_range.mp hj).trans hk
          simpa using (ih j (Finset.mem_range.mp hj) hj_lt).const_mul
            ((k.choose j : ℝ) * lam ^ (k - j))
      have hsub := hzk.sub hsum_lim
      rw [sub_zero] at hsub
      exact hsub.congr fun t ↦ (errCoord_eq_sub_sum lam x x_d k t).symm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_lim : Tendsto (fun t ↦ ‖x t - x_d t‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun t ↦ ‖x t - x_d t‖ ^ 2) = fun t ↦ ∑ i : Fin (m + 1), ((x t - x_d t) i) ^ 2 := by
      ext t; exact euclidean_norm_sq_eq_sum (x t - x_d t)
    rw [heq]
    exact tendsto_sum_zero_aux Finset.univ fun i _ ↦ by
      have hi : Tendsto (fun t ↦ (x t - x_d t) i) atTop (𝓝 0) :=
        (herr_lim i.val i.isLt).congr fun t ↦ by simp [errCoord, i.isLt]
      simpa using hi.pow 2
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x t - x_d t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (x t - x_d t))

end SlidingHierarchy

/-! ### 3. Error-Model Bootstrap and Maximal-Existence Bounds (Lemma C.2) -/

section ErrorModelBootstrap

private lemma firstOrderFilter_bdd_on_Icc {z u : ℝ → ℝ} {lam M T : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hz : ∀ τ ∈ Icc (0 : ℝ) T, HasDerivAt z (-lam * z τ + u τ) τ)
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) T))
    (hu_bd : ∀ τ ∈ Icc (0 : ℝ) T, |u τ| ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) T, |z t| ≤ |z 0| + M / lam := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  rw [firstOrderFilter_variationOfConstants ht.1 (fun τ hτ ↦ hz τ (hsub hτ)) (hu_cont.mono hsub)]
  have h1 : |Real.exp (-lam * t) * z 0| ≤ |z 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
  have hint1 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * u τ) volume 0 t :=
    (ContinuousOn.mul (by fun_prop) (hu_cont.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hint2 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * M) volume 0 t :=
    (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc ht.1
  have h2 : |∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * u τ| ≤
      ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * M :=
    (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
      (intervalIntegral.integral_mono_on ht.1 hint1.abs hint2 fun τ hτ ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hu_bd τ (hsub hτ)) (Real.exp_pos _).le)
  have h3 : ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * M ≤ M / lam := by
    have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun r ↦ (M / lam) * Real.exp (-lam * (t - r)))
          (Real.exp (-lam * (t - τ)) * M) τ := fun τ _ ↦ by
      have hsub_d : HasDerivAt (fun r : ℝ ↦ t - r) (-1) τ := by
        simpa using (hasDerivAt_const τ t).fun_sub (hasDerivAt_id τ)
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * (t - r)))
          (lam * Real.exp (-lam * (t - τ))) τ := by
        refine (HasDerivAt.exp ((hsub_d.const_mul (-lam)).congr_deriv (by ring))).congr_deriv ?_
        ring
      refine (hexp_d.const_mul (M / lam)).congr_deriv ?_
      field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    have hnn : 0 ≤ (M / lam) * Real.exp (-lam * t) := by positivity
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 (h2.trans h3))

private noncomputable def stageBddAux (z₀ : ℕ → ℝ) (M_s lam : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => M_s
  | d + 1 => |z₀ (m - (d + 1))| + stageBddAux z₀ M_s lam m d / lam

/-- **Finite-horizon `T`-independent a priori bound for sliding error dynamics**
(Lemma C.2, label: `lem:conv`): given `m`, `lam > 0`, `η > 0`, `C`, `B_d ≥ 0`, and initial
error/sliding values `(e₀, s₀)`, there exists a state bound `B_x ≥ 0` **independent of the
existence horizon `T`** such that for any `[0, T)` solution `(x, x_d, s, f_tilde)` with
`x 0 - x_d 0 = e₀`, `s 0 = s₀`, `∫₀ᵗ f_tilde^2 ≤ C`, and `‖x_d t‖ ≤ B_d` on `[0, T)`, both
`|s t| ≤ |s₀| + √(C / (2 η))` and `‖x t‖ ≤ B_x` hold across all `t ∈ [0, T)` (ruling out
finite-time escape). -/
theorem errorModel_finiteHorizon_bdd (m : ℕ) {lam η C B_d : ℝ}
    (hlam : 0 < lam) (hη : 0 < η) (hB_d : 0 ≤ B_d)
    (e₀ : EuclideanSpace ℝ (Fin (m + 1))) (s₀ : ℝ) :
    ∃ B_x ≥ (0 : ℝ), ∀ {T : ℝ}
      {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {s f_tilde : ℝ → ℝ},
        x 0 - x_d 0 = e₀ → s 0 = s₀ →
        (∀ (k : Fin m), ∀ t ∈ Ico (0 : ℝ) T,
          HasDerivAt (fun τ ↦ (x τ - x_d τ) k.castSucc) ((x t - x_d t) k.succ) t) →
        (∀ t ∈ Ico (0 : ℝ) T,
          s t = ∑ j : Fin (m + 1),
            (m.choose j.val : ℝ) * lam ^ (m - j.val) * (x t - x_d t) j) →
        (∀ t ∈ Ico (0 : ℝ) T, HasDerivAt s (-η * s t + f_tilde t) t) →
        ContinuousOn f_tilde (Ico (0 : ℝ) T) →
        (∀ t ∈ Ico (0 : ℝ) T, ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2 ≤ C) →
        (∀ t ∈ Ico (0 : ℝ) T, ‖x_d t‖ ≤ B_d) →
        ∀ t ∈ Ico (0 : ℝ) T,
          |s t| ≤ |s₀| + Real.sqrt ((1 / (2 * η)) * C) ∧ ‖x t‖ ≤ B_x := by
  let z₀ : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * lam ^ (k - j) * (if hj : j < m + 1 then e₀ ⟨j, hj⟩ else 0)
  set M_s := |s₀| + Real.sqrt ((1 / (2 * η)) * C)
  have hM_s : 0 ≤ M_s := by positivity
  let stageBdd : ℕ → ℝ := stageBddAux z₀ M_s lam m
  have hstageBdd_nn : ∀ d : ℕ, 0 ≤ stageBdd d := by
    intro d; induction d with
    | zero => simpa [stageBdd, stageBddAux] using hM_s
    | succ d ih => simp only [stageBdd, stageBddAux] at *; positivity
  have herr_ex : ∀ k : ℕ, k < m + 1 →
      ∃ C_k ≥ (0 : ℝ), ∀ {T : ℝ} {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))},
        (∀ j ≤ m, ∀ t ∈ Ico (0 : ℝ) T, |slidingStage lam x x_d j t| ≤ stageBdd (m - j)) →
        ∀ t ∈ Ico (0 : ℝ) T, |errCoord x x_d k t| ≤ C_k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      choose D hD_nn hD using fun (j : Fin k) ↦ ih j.val j.isLt (j.isLt.trans hk)
      set C_k := stageBdd (m - k) +
        ∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * D j
      have hC_k_nn : 0 ≤ C_k := add_nonneg (hstageBdd_nn _)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hD_nn j))
      refine ⟨C_k, hC_k_nn, fun {T x x_d} hstage t ht ↦ ?_⟩
      rw [errCoord_eq_sub_sum lam x x_d k t, ← Fin.sum_univ_eq_sum_range]
      have h1 : |slidingStage lam x x_d k t| ≤ stageBdd (m - k) := hstage k (by omega) t ht
      have h2 : |∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * errCoord x x_d j.val t| ≤
          ∑ j : Fin k, (k.choose j.val : ℝ) * lam ^ (k - j.val) * D j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hD j hstage t ht) (by positivity)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  choose E hE_nn hE using fun (i : Fin (m + 1)) ↦ herr_ex i.val i.isLt
  set B_e := Real.sqrt (∑ i : Fin (m + 1), E i ^ 2)
  refine ⟨B_e + B_d, add_nonneg (Real.sqrt_nonneg _) hB_d,
    fun {T x x_d s f_tilde} he₀ hs₀ hderiv hs_eq hs hf_cont hf_L2 hx_d t ht ↦ ?_⟩
  have hsub_t : Icc (0 : ℝ) t ⊆ Ico (0 : ℝ) T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_lt ht.2⟩
  have hs_le : ∀ τ ∈ Icc (0 : ℝ) t, |s τ| ≤ M_s := fun τ hτ ↦ by
    have hsub_τ : Icc (0 : ℝ) τ ⊆ Ico (0 : ℝ) T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt (hsub_t hτ).2⟩
    have h1 := firstOrderFilter_abs_le_of_integral_sq hη hτ.1
      (fun r hr ↦ hs r (hsub_τ hr)) (hf_cont.mono hsub_τ)
    have h2 : Real.sqrt ((1 / (2 * η)) * ∫ r in (0 : ℝ)..τ, f_tilde r ^ 2) ≤
        Real.sqrt ((1 / (2 * η)) * C) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hf_L2 τ (hsub_t hτ)) (by positivity))
    rw [hs₀] at h1
    dsimp [M_s]; linarith
  have hstage_t : ∀ d : ℕ, ∀ k ≤ m, m - k = d →
      ContinuousOn (slidingStage lam x x_d k) (Icc (0 : ℝ) t) ∧
      ∀ τ ∈ Icc (0 : ℝ) t, |slidingStage lam x x_d k τ| ≤ stageBdd d := by
    intro d; induction d with
    | zero =>
      intro k hk hmk
      have hkm : k = m := by omega
      rw [hkm]
      have heq : EqOn (slidingStage lam x x_d m) s (Icc (0 : ℝ) t) := fun τ hτ ↦
        (slidingStage_top_eq lam x x_d τ).trans (hs_eq τ (hsub_t hτ)).symm
      have hs_c : ContinuousOn s (Icc (0 : ℝ) t) := fun τ hτ ↦
        (hs τ (hsub_t hτ)).continuousAt.continuousWithinAt
      refine ⟨hs_c.congr heq, fun τ hτ ↦ ?_⟩
      rw [heq hτ]
      simpa [stageBdd, stageBddAux] using hs_le τ hτ
    | succ d ih =>
      intro k hk hmk
      have hk_lt : k < m := by omega
      have hmk' : m - (k + 1) = d := by omega
      rcases ih (k + 1) (by omega) hmk' with ⟨hnext_c, hnext_bd⟩
      have hstep_k : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt (slidingStage lam x x_d k)
          (-lam * slidingStage lam x x_d k τ + slidingStage lam x x_d (k + 1) τ) τ := by
        intro τ hτ
        have hsum : HasDerivAt (slidingStage lam x x_d k)
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℝ) * lam ^ (k - j) * errCoord x x_d (j + 1) τ) τ := by
          unfold slidingStage
          refine HasDerivAt.fun_sum fun j hj ↦ ?_
          have hj_lt : j < m := by have := Finset.mem_range.mp hj; omega
          have hj1 : j < m + 1 := by omega
          have hj2 : j + 1 < m + 1 := by omega
          have hfn : errCoord x x_d j = fun r ↦ (x r - x_d r) (⟨j, hj_lt⟩ : Fin m).castSucc := by
            ext r; simp [errCoord, hj1]
          have hval : errCoord x x_d (j + 1) τ = (x τ - x_d τ) (⟨j, hj_lt⟩ : Fin m).succ := by
            simp [errCoord, hj2]
          rw [hfn, hval]
          exact (hderiv ⟨j, hj_lt⟩ τ (hsub_t hτ)).const_mul _
        exact hsum.congr_deriv (slidingStage_pascal_eq lam x x_d k τ)
      have hcont_k : ContinuousOn (slidingStage lam x x_d k) (Icc (0 : ℝ) t) := fun τ hτ ↦
        (hstep_k τ hτ).continuousAt.continuousWithinAt
      have hz0_eq : slidingStage lam x x_d k 0 = z₀ k := by
        unfold slidingStage z₀ errCoord
        simp [he₀]
      have hbd_k := firstOrderFilter_bdd_on_Icc hlam (hstageBdd_nn d) hstep_k hnext_c hnext_bd
      have hkeq : m - (d + 1) = k := by omega
      refine ⟨hcont_k, fun τ hτ ↦ ?_⟩
      simpa [stageBdd, stageBddAux, hkeq, hz0_eq] using hbd_k τ hτ
  have herr_at_t : ∀ i : Fin (m + 1), |errCoord x x_d i.val t| ≤ E i := fun i ↦ by
    let x_c : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun _ ↦ x t
    let xd_c : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun _ ↦ x_d t
    have hst_c : ∀ j ≤ m, ∀ r ∈ Ico (0 : ℝ) T,
        |slidingStage lam x_c xd_c j r| ≤ stageBdd (m - j) := fun j hj _ _ ↦
      (hstage_t (m - j) j hj rfl).2 t ⟨ht.1, le_rfl⟩
    exact hE i hst_c t ht
  have he_norm : ‖x t - x_d t‖ ≤ B_e := by
    rw [← Real.sqrt_sq (norm_nonneg (x t - x_d t)), euclidean_norm_sq_eq_sum]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : |(x t - x_d t) i| ≤ E i := by
      simpa [errCoord, i.isLt] using herr_at_t i
    have hsq := mul_self_le_mul_self (abs_nonneg _) hi
    simpa [sq, sq_abs] using hsq
  refine ⟨hs_le t ⟨ht.1, le_rfl⟩, ?_⟩
  calc ‖x t‖ = ‖(x t - x_d t) + x_d t‖ := by rw [sub_add_cancel]
    _ ≤ ‖x t - x_d t‖ + ‖x_d t‖ := norm_add_le _ _
    _ ≤ B_e + B_d := add_le_add he_norm (hx_d t ht)

/-- **Sliding error-model bootstrap from `L²` function-approximation error**
(Lemma C.2, label: `lem:conv`): consider the `(m + 1)`-st order sliding system `(x, x_d, s)`
coupled to the first-order sliding filter `s' = -η s + (f(x, a_hat, t) - f(x, a, t))` (`η > 0`)
under uniform-in-time local boundedness (`IsLocallyBoundedUniformlyInTime f`), bounded desired
trajectory `x_d`, bounded parameter estimate `a_hat`, and bounded finite-horizon `L²` energy
`∫₀ᵗ (f(x τ, a_hat τ, τ) - f(x τ, a, τ))^2 dτ ≤ C`. Then:
1. `|s(t)| ≤ |s(0)| + √((1 / (2 η)) * C)` for all `t ≥ 0` (`s ∈ L^∞`),
2. `x` is uniformly bounded on `[0, ∞)` (`x ∈ L^∞`),
3. `f(x, a_hat, t) - f(x, a, t)` is uniformly bounded on `[0, ∞)` (`f̃ ∈ L^∞`),
4. `(f(x, a_hat, t) - f(x, a, t))^2` is integrable on `[0, ∞)` (`f̃ ∈ L²`),
5. `s^2` is integrable on `[0, ∞)` (`s ∈ L²`),
6. `s(t) → 0` as `t → ∞`,
7. `x(t) - x_d(t) → 0` as `t → ∞`. -/
theorem errorModel_convergence {m p : ℕ} {lam η C B_d B_a : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {s : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hη : 0 < η)
    (hsys : IsSlidingSystem lam x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (ha_hat : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hf_L2 : ∀ t ≥ (0 : ℝ), ∫ τ in (0 : ℝ)..t, (f (x τ) (a_hat τ) τ - f (x τ) a τ) ^ 2 ≤ C) :
    (∀ t ≥ (0 : ℝ), |s t| ≤ |s 0| + Real.sqrt ((1 / (2 * η)) * C)) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  let f_tilde : ℝ → ℝ := fun t ↦ f (x t) (a_hat t) t - f (x t) a t
  have hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ |s 0| + Real.sqrt ((1 / (2 * η)) * C) := fun t ht ↦ by
    have h1 := firstOrderFilter_abs_le_of_integral_sq hη ht
      (fun τ hτ ↦ hs τ hτ.1) (hf_cont.mono fun τ (hτ : τ ∈ Icc (0 : ℝ) t) ↦ hτ.1)
    have h2 : Real.sqrt ((1 / (2 * η)) * ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2) ≤
        Real.sqrt ((1 / (2 * η)) * C) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hf_L2 t ht) (by positivity))
    linarith
  set M_s := |s 0| + Real.sqrt ((1 / (2 * η)) * C)
  have hM_s : 0 ≤ M_s := by positivity
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs t ht).continuousAt.continuousWithinAt
  obtain ⟨_, ⟨B_x, hB_x_nn, hx_bd⟩⟩ :=
    hsys.bdd_of_s_bdd hM_s hB_d hs_cont hs_bd hx_d
  set R := max B_x (max B_a ‖a‖)
  have hR_nn : 0 ≤ R := le_max_of_le_left hB_x_nn
  obtain ⟨M_f, hM_f_nn, hM_f⟩ := hf_loc R hR_nn
  have hf_bd : ∀ t ≥ (0 : ℝ), |f_tilde t| ≤ 2 * M_f := fun t ht ↦ by
    have hxR : ‖x t‖ ≤ R := (hx_bd t ht).trans (le_max_left _ _)
    have ha_hatR : ‖a_hat t‖ ≤ R :=
      (ha_hat t ht).trans ((le_max_left B_a ‖a‖).trans (le_max_right B_x _))
    have haR : ‖a‖ ≤ R := (le_max_right B_a ‖a‖).trans (le_max_right B_x _)
    have h1 := hM_f (x t) (a_hat t) hxR ha_hatR t ht
    have h2 := hM_f (x t) a hxR haR t ht
    calc |f (x t) (a_hat t) t - f (x t) a t|
        ≤ |f (x t) (a_hat t) t| + |f (x t) a t| := abs_sub _ _
      _ ≤ 2 * M_f := by linarith
  have hf_int : IntegrableOn (fun t ↦ f_tilde t ^ 2) (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0
      (f := fun t ↦ f_tilde t ^ 2) (l := atTop) (b := id) (fun b ↦ ?_) tendsto_id ?_
    · by_cases hb : 0 ≤ b
      · have hsub : Icc (0 : ℝ) b ⊆ Ici (0 : ℝ) := fun τ hτ ↦ hτ.1
        exact ((hf_cont.pow 2).mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (by dsimp [id]; linarith)]; exact integrableOn_empty
    · refine Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_
      dsimp only [id]
      have heq : ∫ τ in (0 : ℝ)..t, ‖f_tilde τ ^ 2‖ = ∫ τ in (0 : ℝ)..t, f_tilde τ ^ 2 :=
        intervalIntegral.integral_congr fun τ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
      rw [heq]
      exact hf_L2 t ht
  obtain ⟨_, hs_int, hs_lim⟩ := firstOrderFilter_tendsto_zero_of_L2 hη hs hf_cont hf_int
  have hx_lim := hsys.tendsto_zero hM_s hs_cont hs_bd hs_lim
  exact ⟨hs_bd, ⟨B_x, hB_x_nn, hx_bd⟩, ⟨2 * M_f, by positivity, hf_bd⟩,
    hf_int, hs_int, hs_lim, hx_lim⟩

/-- **`IntegrableOn` wrapper for sliding error-model convergence** (Lemma C.2, label: `lem:conv`):
deduces `s ∈ L^∞ ∩ L²`, `x ∈ L^∞`, `f̃ ∈ L^∞`, `s → 0`, and `x - x_d → 0` directly from
`IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici 0) volume` and
`∀ t ≥ 0, ‖a_hat t - a‖ ≤ B_a`. -/
theorem errorModel_convergence_of_integrableOn {m p : ℕ} {lam η B_d B_a : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {s : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hη : 0 < η)
    (hsys : IsSlidingSystem lam x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (ha_hat : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a)
    (hf_loc : IsLocallyBoundedUniformlyInTime f)
    (hs : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + (f (x t) (a_hat t) t - f (x t) a t)) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) (a_hat t) t - f (x t) a t) (Ici (0 : ℝ)))
    (hf_int : IntegrableOn (fun t ↦ (f (x t) (a_hat t) t - f (x t) a t) ^ 2) (Ici (0 : ℝ)) volume) :
    (∃ B_s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |s t| ≤ B_s) ∧
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |f (x t) (a_hat t) t - f (x t) a t| ≤ B_f) ∧
    IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  set C := ∫ τ in Ici (0 : ℝ), (f (x τ) (a_hat τ) τ - f (x τ) a τ) ^ 2
  have hf_L2 : ∀ t ≥ (0 : ℝ),
      ∫ τ in (0 : ℝ)..t, (f (x τ) (a_hat τ) τ - f (x τ) a τ) ^ 2 ≤ C := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ (h : _ ∈ Ioc _ _) ↦ mem_Ici.mpr h.1.le)
  have ha_norm : ∀ t ≥ (0 : ℝ), ‖a_hat t‖ ≤ B_a + ‖a‖ := fun t ht ↦ by
    have htri : ‖a_hat t‖ ≤ ‖a_hat t - a‖ + ‖a‖ := by
      calc ‖a_hat t‖ = ‖(a_hat t - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖a_hat t - a‖ + ‖a‖ := norm_add_le _ _
    linarith [ha_hat t ht]
  obtain ⟨hs_bd, hx_bd, hf_bd, _, hs_int, hs_lim, hx_lim⟩ :=
    errorModel_convergence hη hsys hB_d hx_d ha_norm hf_loc hs hf_cont hf_L2
  exact ⟨⟨|s 0| + Real.sqrt ((1 / (2 * η)) * C), by positivity, hs_bd⟩,
    hx_bd, hf_bd, hs_int, hs_lim, hx_lim⟩

/-- **Linearly parameterized sliding bootstrap (Lemma C.2, label: `lem:conv`)**:
for a linearly parameterized plant `s' = -η s + ⟪Y(x, t), a_hat - a⟫` (`η > 0`) coupled to
`IsSlidingSystem lam x x_d s` with `IsRegressorLocallyBounded Y` and bounded `x_d`, once a Lyapunov
function establishes `|s t| ≤ B_s`, `‖a_hat t - a‖ ≤ B_a`, and `s^2 ∈ L¹([0, ∞))`, it follows
automatically that `x ∈ L^∞`, `Y(x, t) ∈ L^∞`, `⟪Y(x, t), a_hat - a⟫ ∈ L^∞`, `s(t) → 0`, and
`x(t) - x_d(t) → 0` (without assuming a priori boundedness of `s'`). -/
theorem linearSliding_bootstrap {m p : ℕ} {lam η B_d B_s B_a : ℝ}
    {x x_d : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    {a_hat : ℝ → EuclideanSpace ℝ (Fin p)} {a : EuclideanSpace ℝ (Fin p)}
    {s : ℝ → ℝ}
    {Y : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → EuclideanSpace ℝ (Fin p)}
    (hη : 0 < η)
    (hsys : IsSlidingSystem lam x x_d s)
    (hB_d : 0 ≤ B_d) (hx_d : ∀ t ≥ (0 : ℝ), ‖x_d t‖ ≤ B_d)
    (hY_loc : IsRegressorLocallyBounded Y)
    (hB_s : 0 ≤ B_s) (hs_bd : ∀ t ≥ (0 : ℝ), |s t| ≤ B_s)
    (hB_a : 0 ≤ B_a) (ha_bd : ∀ t ≥ (0 : ℝ), ‖a_hat t - a‖ ≤ B_a)
    (hs_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt s (-η * s t + ⟪Y (x t) t, a_hat t - a⟫) t)
    (hs_L2 : IntegrableOn (fun t ↦ s t ^ 2) (Ici (0 : ℝ)) volume) :
    (∃ B_x ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ B_x) ∧
    (∃ B_Y ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖Y (x t) t‖ ≤ B_Y) ∧
    (∃ B_f ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_f) ∧
    Tendsto s atTop (𝓝 0) ∧
    Tendsto (fun t ↦ x t - x_d t) atTop (𝓝 0) := by
  have hs_cont : ContinuousOn s (Ici (0 : ℝ)) := fun t ht ↦
    (hs_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨_, ⟨B_x, hB_x_nn, hx_bd⟩⟩ :=
    hsys.bdd_of_s_bdd hB_s hB_d hs_cont hs_bd hx_d
  obtain ⟨B_Y, hB_Y_nn, hY_bd_ball⟩ := hY_loc B_x hB_x_nn
  have hY_bd : ∀ t ≥ (0 : ℝ), ‖Y (x t) t‖ ≤ B_Y := fun t ht ↦
    hY_bd_ball (x t) (hx_bd t ht) t ht
  have hf_bd : ∀ t ≥ (0 : ℝ), |⟪Y (x t) t, a_hat t - a⟫| ≤ B_Y * B_a := fun t ht ↦
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hY_bd t ht) (ha_bd t ht) (norm_nonneg _) hB_Y_nn)
  have hs'_bd : ∀ t ≥ (0 : ℝ), |-η * s t + ⟪Y (x t) t, a_hat t - a⟫| ≤ η * B_s + B_Y * B_a :=
    fun t ht ↦ by
      calc |-η * s t + ⟪Y (x t) t, a_hat t - a⟫|
          ≤ |-η * s t| + |⟪Y (x t) t, a_hat t - a⟫| := abs_add_le _ _
        _ = η * |s t| + |⟪Y (x t) t, a_hat t - a⟫| := by rw [abs_mul, abs_neg, abs_of_pos hη]
        _ ≤ η * B_s + B_Y * B_a :=
            add_le_add (mul_le_mul_of_nonneg_left (hs_bd t ht) hη.le) (hf_bd t ht)
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    barbalat_scalar_sq_tendsto_zero hB_s (by positivity) hs_L2 hs_deriv hs_bd hs'_bd
  have hx_lim := hsys.tendsto_zero hB_s hs_cont hs_bd hs_lim
  exact ⟨⟨B_x, hB_x_nn, hx_bd⟩, ⟨B_Y, hB_Y_nn, hY_bd⟩,
    ⟨B_Y * B_a, mul_nonneg hB_Y_nn hB_a, hf_bd⟩, hs_lim, hx_lim⟩

end ErrorModelBootstrap

end Papers.arxiv_1912_13154
