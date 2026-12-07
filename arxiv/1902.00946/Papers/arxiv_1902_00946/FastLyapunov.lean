module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Rosario Maggistro,
   "Distributed Dynamic Pricing of Multiscale Transportation Networks", arXiv:1902.00946 (v3),
   https://arxiv.org/abs/1902.00946. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_1902_00946.FastDynamics
public import Papers.arxiv_1902_00946.Latency

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Fast-Scale Equilibrium Densities, $\ell_1$ Lyapunov Dissipation, and Trajectory Integral Bounds

This module formalizes the equilibrium link-density map, unweighted and weighted $\ell_1$ Lyapunov
functions, fast-scale dissipation inequalities on general cyclic multigraphs and acyclic networks,
and absolutely continuous trajectory integral chain-rule identities and bounds from Giacomo Como
and Rosario Maggistro, *Distributed Dynamic Pricing of Multiscale Transportation Networks*
(`arXiv:1902.00946v3`), under standard Lean axioms.

## Main declarations

* **Equilibrium densities and unweighted $\ell_1$ Lyapunov functions**:
  `Papers.arxiv_1902_00946.eqDensity`, `Papers.arxiv_1902_00946.eqDensity_nonneg`,
  `Papers.arxiv_1902_00946.hasFDerivWithinAt_eqDensity`,
  `Papers.arxiv_1902_00946.hasDerivWithinAt_eqDensity_comp`, `Papers.arxiv_1902_00946.lyapV`,
  `Papers.arxiv_1902_00946.lyapW`, `Papers.arxiv_1902_00946.gradWXDot`,
  `Papers.arxiv_1902_00946.sign_sub_eqDensity_eq_sign_flow_sub`.
* **Weighted $\ell_1$ dissipation, unweighted sharp bounds, cyclic and acyclic weights**:
  `Papers.arxiv_1902_00946.weightedLyapW`, `Papers.arxiv_1902_00946.gradWeightedWXDot`,
  `Papers.arxiv_1902_00946.gradWeightedW_x_dot_flowDrift_le_activeSet`,
  `Papers.arxiv_1902_00946.gradWeightedW_x_dot_flowDrift_le`,
  `Papers.arxiv_1902_00946.gradWeightedW_x_dot_flowDrift_le_neg_lyapV`,
  `Papers.arxiv_1902_00946.gradW_x_dot_flowDrift_nonpos`,
  `Papers.arxiv_1902_00946.gradW_x_dot_flowDrift_le_neg_inf`,
  `Papers.arxiv_1902_00946.gradW_x_dot_flowDrift_le_neg_inf_of_pos`,
  `Papers.arxiv_1902_00946.not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV`,
  `Papers.arxiv_1902_00946.cyclicLyapBound`, `Papers.arxiv_1902_00946.cyclicLyapWeight`,
  `Papers.arxiv_1902_00946.exists_cyclicLyapWeight`,
  `Papers.arxiv_1902_00946.gradWeightedW_dagWeight_flowDrift_le_neg_lyapV`.
* **Trajectory integral chain-rule identity and perturbation bounds**:
  `Papers.arxiv_1902_00946.intervalIntegrable_gradWeightedW_x_dot`,
  `Papers.arxiv_1902_00946.weightedLyapW_sub_eq_integral`,
  `Papers.arxiv_1902_00946.lyapW_sub_eq_integral`,
  `Papers.arxiv_1902_00946.weightedLyapW_sub_le_integral`,
  `Papers.arxiv_1902_00946.lyapW_sub_le_integral`,
  `Papers.arxiv_1902_00946.sum_weight_inv_derivWithin_abs_eqFlow_sub_le`.

## Source correspondence

`tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`):
* Section 1.1 (`sgn`, lines 627–628) and Section IV (Eq. (34), lines 1256–1265):
  `eqDensity`, `lyapV`, `lyapW`, `gradWXDot`, `sign_sub_eqDensity_eq_sign_flow_sub`.
* Section IV, Lemma 3 (Eqs. (40)–(41), lines 1312–1370):
  `weightedLyapW`, `gradWeightedWXDot`, `gradW_x_dot_flowDrift_nonpos`,
  `gradW_x_dot_flowDrift_le_neg_inf`, `gradW_x_dot_flowDrift_le_neg_inf_of_pos`,
  `exists_cyclicLyapWeight`, `gradWeightedW_dagWeight_flowDrift_le_neg_lyapV`.
* Section IV (Eq. (45), Lemma 7, lines 1440–1497):
  `weightedLyapW_sub_eq_integral`, `lyapW_sub_eq_integral`, `weightedLyapW_sub_le_integral`,
  `lyapW_sub_le_integral`, `sum_weight_inv_derivWithin_abs_eqFlow_sub_le`.

## Formalization notes

In `tolls_TAC_rev_2_submitted_Arxiv.tex` (`arXiv:1902.00946v3`, Section IV, Lemma 3, line 1342):
the proof writes
`\min_{k \in \overline{\mathcal{E}}} \delta_k \ge \|\delta\|_1 / |\mathcal{E}|`, conflating `\min`
with `\max`. On the two-link series network `0 → 1 → 2` with `expFlowDensity 3` and `\lambda = 1`,
no `\varsigma > 0` satisfies `\nabla_x W(x, z)' H(y, z) \le -\varsigma V(y, z)` for unweighted
`W(x, z) = \|x - x^z\|_1` (`not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV`). Unweighted `W`
satisfies `\nabla_x W(x, z)' H(y, z) \le 0` and the `\min_{k \in \overline{\mathcal{E}}} \delta_k`
bound (`gradW_x_dot_flowDrift_nonpos`, `gradW_x_dot_flowDrift_le_neg_inf`,
`gradW_x_dot_flowDrift_le_neg_inf_of_pos`), while strict `-V(y, z)` dissipation holds via weighted
`\ell_1` norms: for any fixed `z` on cyclic multigraphs (`exists_cyclicLyapWeight`), and uniformly
across all feasible `z` on acyclic networks via `dagWeight Q`
(`gradWeightedW_dagWeight_flowDrift_le_neg_lyapV`).
-/

public section

namespace Papers.arxiv_1902_00946

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Equilibrium Densities and Unweighted $\ell_1$ Lyapunov Functions -/

section SignAndCalculusHelpers

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Real.sign_of_neg hr, abs_of_neg hr]; ring
  · simp
  · rw [Real.sign_of_pos hr, abs_of_pos hr, one_mul]

private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma sign_mul_le_abs (s r : ℝ) : Real.sign s * r ≤ |r| :=
  (le_abs_self _).trans <| by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sign_le_one s) (abs_nonneg r)).trans_eq (one_mul _)

private lemma hasDerivWithinAt_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {g : ℝ → E} {g' : E} {S : Set ℝ} {s : ℝ}
    (hg : HasDerivWithinAt g g' S s) :
    HasDerivWithinAt (fun r ↦ L (g r)) (L g') S s := by
  simpa [Function.comp_def] using
    HasFDerivWithinAt.hasDerivWithinAt (L.hasFDerivAt.comp_hasDerivWithinAt s hg)

end SignAndCalculusHelpers

section EqDensity

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- Equilibrium link-density vector `x^z` with coordinates `φ_i⁻¹(y_i^z)`. -/
noncomputable def eqDensity (φ : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : EuclideanSpace ℝ (Link Q) :=
  WithLp.toLp 2 fun i ↦ invFlowDensity (φ i) (eqFlow Q o d z i)

/-- Definitional expansion of `eqDensity`. -/
theorem eqDensity_def (φ : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    eqDensity φ o d z = WithLp.toLp 2 fun i ↦ invFlowDensity (φ i) (eqFlow Q o d z i) := by rfl

@[simp, grind =]
theorem eqDensity_apply (φ : Link Q → ℝ → ℝ) (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (i : Link Q) :
    eqDensity φ o d z i = invFlowDensity (φ i) (eqFlow Q o d z i) := by rfl

/-- Feasible path preferences `z ∈ feasiblePathPrefs` induce sub-capacity link flows. -/
theorem eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs {φ : Link Q → ℝ → ℝ} {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) (i : Link Q) :
    eqFlow Q o d z i ∈ subCapacity (linkCapacity (φ i)) :=
  mem_subCapacity.2 ((mem_feasibleFlows_iff _ _).1
    (((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).2) i)

/-- Sub-capacity equilibrium flow on link `i` yields `0 ≤ eqDensity φ o d z i`. -/
theorem eqDensity_nonneg_of_mem_subCapacity {φ : Link Q → ℝ → ℝ} {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {i : Link Q} [IsFlowDensity (φ i)]
    (hy : eqFlow Q o d z i ∈ subCapacity (linkCapacity (φ i))) :
    0 ≤ eqDensity φ o d z i :=
  invFlowDensity_nonneg hy

/-- Every coordinate of `eqDensity φ o d z` is nonnegative for feasible path preferences `z`. -/
theorem eqDensity_nonneg {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)] {o d : V} {lam : ℝ}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) (i : Link Q) :
    0 ≤ eqDensity φ o d z i :=
  eqDensity_nonneg_of_mem_subCapacity (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)

/-- Applying `φ i` to `eqDensity φ o d z i` recovers `eqFlow Q o d z i` when `z` is feasible. -/
theorem flow_eqDensity_eq_eqFlow {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)] {o d : V}
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) (i : Link Q) :
    φ i (eqDensity φ o d z i) = eqFlow Q o d z i :=
  flow_apply_invFlowDensity (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)

/-- Monotonicity bound `eqDensity φ o d z i ≤ invFlowDensity (φ i) cbar` below `cbar`. -/
theorem eqDensity_le_invFlowDensity {φ : Link Q → ℝ → ℝ} {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {i : Link Q} [IsFlowDensity (φ i)] {cbar : ℝ}
    (h0 : 0 ≤ eqFlow Q o d z i) (hle : eqFlow Q o d z i ≤ cbar)
    (hc : cbar ∈ subCapacity (linkCapacity (φ i))) :
    eqDensity φ o d z i ≤ invFlowDensity (φ i) cbar :=
  strictMonoOn_invFlowDensity.monotoneOn
    (mem_subCapacity.2 ⟨h0, (ENNReal.ofReal_le_ofReal hle).trans_lt (mem_subCapacity.1 hc).2⟩)
    hc hle

/-- Within-feasible-set Fréchet derivative of the `i`-th coordinate of `eqDensity`. -/
theorem hasFDerivWithinAt_eqDensity {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)] {o d : V}
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) (i : Link Q) :
    HasFDerivWithinAt (fun w ↦ eqDensity φ o d w i)
      ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ •
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqFlow Q o d)))
      (feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) z := by
  let S := feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam
  let L : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqFlow Q o d)
  have hinv : HasFDerivWithinAt (invFlowDensity (φ i))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹)
      (subCapacity (linkCapacity (φ i))) (L z) :=
    (hasDerivWithinAt_invFlowDensity
      (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)).hasFDerivWithinAt
  have hcomp := hinv.comp z (L.hasFDerivWithinAt (s := S)) fun _ hw ↦
    eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs (lam := lam) hw i
  have hlin : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹).comp L =
      (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ • L := by ext v; simp [mul_comm]
  rwa [hlin] at hcomp

/-- Chain-rule derivative of `s ↦ eqDensity φ o d (z s) i` along a feasible curve `z`. -/
theorem hasDerivWithinAt_eqDensity_comp {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)] {o d : V}
    {lam : ℝ} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {z' : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {S : Set ℝ} {s : ℝ} (hs : s ∈ S)
    (hfeas : ∀ r ∈ S, z r ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hz : HasDerivWithinAt z z' S s) (i : Link Q) :
    HasDerivWithinAt (fun r ↦ eqDensity φ o d (z r) i)
      ((derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d z' i) S s :=
  HasDerivWithinAt.comp s
    (hasDerivWithinAt_invFlowDensity
      (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs (hfeas s hs) i))
    (hasDerivWithinAt_clm_comp ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqFlow Q o d)) hz)
    fun r hr ↦ eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs (hfeas r hr) i

/-- Upper bound on `(derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹` below `cbar`. -/
theorem inv_derivWithin_eqDensity_le {φ : Link Q → ℝ → ℝ} {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {i : Link Q} [IsFlowDensity (φ i)] {cbar : ℝ}
    (h0 : 0 ≤ eqFlow Q o d z i) (hle : eqFlow Q o d z i ≤ cbar)
    (hc : cbar ∈ subCapacity (linkCapacity (φ i))) :
    (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ ≤
      (derivWithin (φ i) (Set.Ici 0) (invFlowDensity (φ i) cbar))⁻¹ := by
  have hy : eqFlow Q o d z i ∈ subCapacity (linkCapacity (φ i)) :=
    mem_subCapacity.2 ⟨h0, (ENNReal.ofReal_le_ofReal hle).trans_lt (mem_subCapacity.1 hc).2⟩
  exact inv_anti₀ (derivWithin_pos_of_isFlowDensity (invFlowDensity_nonneg hc))
    ((strictAntiOn_derivWithin_of_isFlowDensity (φ := φ i)).antitoneOn
      (eqDensity_nonneg_of_mem_subCapacity hy) (invFlowDensity_nonneg hc)
      (eqDensity_le_invFlowDensity h0 hle hc))

end EqDensity

section LyapVDef

variable {V : Type*}

/-- Flow-space $\ell_1$ distance `V(y, z) = ‖y - y^z‖₁` from equilibrium link flow. -/
noncomputable def lyapV (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (y : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  ∑ i : Link Q, |y i - eqFlow Q o d z i|

/-- Definitional expansion of `lyapV`. -/
theorem lyapV_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)]
    [∀ u v, DecidableEq (Q u v)] (o d : V) (y : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    lyapV Q o d y z = ∑ i : Link Q, |y i - eqFlow Q o d z i| := by rfl

end LyapVDef

section UnweightedAndWeightedDefs

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

/-- `lyapV` is nonnegative. -/
theorem lyapV_nonneg (o d : V) (y : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : 0 ≤ lyapV Q o d y z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Coordinatewise lower bound `|y i - eqFlow Q o d z i| ≤ lyapV Q o d y z`. -/
theorem abs_sub_eqFlow_le_lyapV (o d : V) (y : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (i : Link Q) :
    |y i - eqFlow Q o d z i| ≤ lyapV Q o d y z :=
  Finset.single_le_sum (f := fun j ↦ |y j - eqFlow Q o d z j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Density-space unweighted $\ell_1$ Lyapunov function `W(x, z) = ‖x - x^z‖₁`. -/
noncomputable def lyapW (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  ∑ i : Link Q, |x i - eqDensity φ o d z i|

/-- Definitional expansion of `lyapW`. -/
theorem lyapW_def (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    lyapW φ o d x z = ∑ i : Link Q, |x i - eqDensity φ o d z i| := by rfl

/-- `lyapW` is nonnegative. -/
theorem lyapW_nonneg (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    0 ≤ lyapW φ o d x z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Coordinatewise lower bound `|x i - eqDensity φ o d z i| ≤ lyapW φ o d x z`. -/
theorem abs_sub_eqDensity_le_lyapW (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (i : Link Q) :
    |x i - eqDensity φ o d z i| ≤ lyapW φ o d x z :=
  Finset.single_le_sum (f := fun j ↦ |x j - eqDensity φ o d z j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

/-- Unweighted directional pairing `∇_x W(x, z)' v = ∑_i sgn(x_i - x_i^z) v_i`. -/
noncomputable def gradWXDot (φ : Link Q → ℝ → ℝ) (o d : V)
    (x v : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  ∑ i : Link Q, Real.sign (x i - eqDensity φ o d z i) * v i

/-- Definitional expansion of `gradWXDot`. -/
theorem gradW_x_dot_def (φ : Link Q → ℝ → ℝ) (o d : V)
    (x v : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    gradWXDot φ o d x v z = ∑ i : Link Q, Real.sign (x i - eqDensity φ o d z i) * v i := by rfl

/-- Strict monotonicity of `φ i` equates `sgn(x_i - x_i^z)` and `sgn(φ_i(x_i) - y_i^z)`. -/
theorem sign_sub_eqDensity_eq_sign_flow_sub {φ : Link Q → ℝ → ℝ} {o d : V}
    {x : EuclideanSpace ℝ (Link Q)} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {i : Link Q} [hφ : IsFlowDensity (φ i)] (hx : 0 ≤ x i)
    (hy : eqFlow Q o d z i ∈ subCapacity (linkCapacity (φ i))) :
    Real.sign (x i - eqDensity φ o d z i) = Real.sign (φ i (x i) - eqFlow Q o d z i) := by
  have hx₀ : 0 ≤ eqDensity φ o d z i := eqDensity_nonneg_of_mem_subCapacity hy
  have hφ₀ : φ i (eqDensity φ o d z i) = eqFlow Q o d z i := flow_apply_invFlowDensity hy
  rcases lt_trichotomy (x i) (eqDensity φ o d z i) with hlt | heq | hgt
  · rw [Real.sign_of_neg (sub_neg.2 hlt),
      Real.sign_of_neg (sub_neg.2 (hφ₀ ▸ hφ.strictMonoOn hx hx₀ hlt))]
  · rw [heq, sub_self, ← hφ₀, sub_self]
  · rw [Real.sign_of_pos (sub_pos.2 hgt),
      Real.sign_of_pos (sub_pos.2 (hφ₀ ▸ hφ.strictMonoOn hx₀ hx hgt))]

/-- Equivalence `x i ≠ eqDensity φ o d z i ↔ φ i (x i) ≠ eqFlow Q o d z i`. -/
theorem ne_eqDensity_iff_flow_ne_eqFlow {φ : Link Q → ℝ → ℝ} {o d : V}
    {x : EuclideanSpace ℝ (Link Q)} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    {i : Link Q} [IsFlowDensity (φ i)] (hx : 0 ≤ x i)
    (hy : eqFlow Q o d z i ∈ subCapacity (linkCapacity (φ i))) :
    x i ≠ eqDensity φ o d z i ↔ φ i (x i) ≠ eqFlow Q o d z i := by
  constructor <;> intro hne heq
  · have hs := sign_sub_eqDensity_eq_sign_flow_sub hx hy
    rw [heq, sub_self, Real.sign_zero, Real.sign_eq_zero_iff, sub_eq_zero] at hs
    exact hne hs
  · rw [heq, eqDensity_apply, flow_apply_invFlowDensity hy] at hne; exact hne rfl

/-! ### 2. Weighted $\ell_1$ Dissipation, Unweighted Sharp Bounds, and Cyclic M-Matrix Weights -/

/-- Weighted $\ell_1$ Lyapunov function `W_w(x, z) = ∑_i w_i |x_i - x_i^z|`. -/
noncomputable def weightedLyapW (w : Link Q → ℝ) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  ∑ i : Link Q, w i * |x i - eqDensity φ o d z i|

/-- Definitional expansion of `weightedLyapW`. -/
theorem weightedLyapW_def (w : Link Q → ℝ) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    weightedLyapW w φ o d x z = ∑ i : Link Q, w i * |x i - eqDensity φ o d z i| := by rfl

/-- Unit weights reduce `weightedLyapW` to `lyapW`. -/
@[simp]
theorem weightedLyapW_one (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    weightedLyapW (fun _ ↦ 1) φ o d x z = lyapW φ o d x z := by
  simp [weightedLyapW_def, lyapW_def]

/-- `weightedLyapW` is nonnegative whenever `0 ≤ w i` for all links `i`. -/
theorem weightedLyapW_nonneg {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    0 ≤ weightedLyapW w φ o d x z :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)

/-- Lower comparison `lyapW ≤ weightedLyapW` when `1 ≤ w i` for all links `i`. -/
theorem lyapW_le_weightedLyapW {w : Link Q → ℝ} (hw : ∀ i, 1 ≤ w i) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    lyapW φ o d x z ≤ weightedLyapW w φ o d x z :=
  Finset.sum_le_sum fun i _ ↦ by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

/-- Upper comparison `weightedLyapW ≤ W * lyapW` when `w i ≤ W` for all links `i`. -/
theorem weightedLyapW_le_mul_lyapW {w : Link Q → ℝ} {W : ℝ} (hw : ∀ i, w i ≤ W)
    (φ : Link Q → ℝ → ℝ) (o d : V) (x : EuclideanSpace ℝ (Link Q))
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    weightedLyapW w φ o d x z ≤ W * lyapW φ o d x z := by
  rw [weightedLyapW_def, lyapW_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (abs_nonneg _)

/-- Weighted directional pairing `∇_x W_w(x, z)' v = ∑_i w_i sgn(x_i - x_i^z) v_i`. -/
noncomputable def gradWeightedWXDot (w : Link Q → ℝ) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x v : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℝ :=
  ∑ i : Link Q, w i * Real.sign (x i - eqDensity φ o d z i) * v i

/-- Definitional expansion of `gradWeightedWXDot`. -/
theorem gradWeightedW_x_dot_def (w : Link Q → ℝ) (φ : Link Q → ℝ → ℝ) (o d : V)
    (x v : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    gradWeightedWXDot w φ o d x v z =
      ∑ i : Link Q, w i * Real.sign (x i - eqDensity φ o d z i) * v i := by rfl

/-- Unit weights reduce `gradWeightedWXDot` to `gradWXDot`. -/
@[simp]
theorem gradWeightedW_x_dot_one (φ : Link Q → ℝ → ℝ) (o d : V)
    (x v : EuclideanSpace ℝ (Link Q)) (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) :
    gradWeightedWXDot (fun _ ↦ 1) φ o d x v z = gradWXDot φ o d x v z := by
  simp [gradWeightedW_x_dot_def, gradW_x_dot_def]

end UnweightedAndWeightedDefs

section DissipationBounds

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]

/-- Active-set flow dissipation inequality in pure flow coordinates `y` for `z ∈ pathSimplex`. -/
theorem sum_weight_sign_sub_eqFlow_mul_flowDrift_le_activeSet {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i) (y : EuclideanSpace ℝ (Link Q))
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) :
    let Ebar := Finset.univ.filter (fun i : Link Q ↦ y i ≠ eqFlow Q o d z i)
    ∑ i : Link Q, w i * Real.sign (y i - eqFlow Q o d z i) * flowDrift Q o d lam y z i ≤
      - ∑ j ∈ Ebar, |y j - eqFlow Q o d z j| *
          (w j - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i) := by
  intro Ebar
  let δ : Link Q → ℝ := fun i ↦ y i - eqFlow Q o d z i
  have hz_nn : ∀ γ, 0 ≤ z γ := ((mem_pathSimplex_iff Q o d lam z).1 hz).1
  have hdrift : ∀ i : Link Q,
      flowDrift Q o d lam y z i =
        localChoice Q o d z i * (∑ j ∈ inLinks Q i.1, δ j) - δ i := fun i ↦ by
    have hfix := localChoice_mul_inflow_eq_eqFlow hz i
    dsimp only [δ]; rw [flowDrift_apply, Finset.sum_sub_distrib]; linear_combination hfix
  have hrestrict : (∑ i : Link Q, w i * Real.sign (δ i) * flowDrift Q o d lam y z i) =
      ∑ i ∈ Ebar, w i * Real.sign (δ i) * flowDrift Q o d lam y z i := by
    rw [← Finset.sum_subset (Finset.subset_univ Ebar)]
    intro i _ hi_not
    have hyi : y i = eqFlow Q o d z i := by
      by_contra hne; exact hi_not (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
    dsimp only [δ]; rw [hyi, sub_self, Real.sign_zero, mul_zero, zero_mul]
  change (∑ i : Link Q, w i * Real.sign (δ i) * flowDrift Q o d lam y z i) ≤
    - ∑ j ∈ Ebar, |δ j| *
        (w j - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i)
  rw [hrestrict]
  have hterm : ∀ i ∈ Ebar, w i * Real.sign (δ i) * flowDrift Q o d lam y z i ≤
      (w i * localChoice Q o d z i) *
        (∑ j ∈ Ebar.filter (fun e ↦ e.2.1 = i.1), |δ j|) - |δ i| * w i := by
    intro i _
    rw [hdrift i, mul_sub, show w i * Real.sign (δ i) * δ i = |δ i| * w i by
      rw [mul_assoc, sign_mul_self_eq_abs, mul_comm]]
    refine sub_le_sub_right ?_ _
    have hre : w i * Real.sign (δ i) * (localChoice Q o d z i * ∑ j ∈ inLinks Q i.1, δ j) =
        (w i * localChoice Q o d z i) * ∑ j ∈ inLinks Q i.1, Real.sign (δ i) * δ j := by
      rw [← Finset.mul_sum]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (localChoice_nonneg hz_nn i))
    have hsub : Ebar.filter (fun e ↦ e.2.1 = i.1) ⊆ inLinks Q i.1 := fun e he ↦
      mem_inLinks_iff.2 (Finset.mem_filter.1 he).2
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_le_sum fun j _ ↦ sign_mul_le_abs _ _
    · intro j hj hj_not
      have hjeq : y j = eqFlow Q o d z j := by
        by_contra hne
        exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩,
          mem_inLinks_iff.1 hj⟩)
      dsimp only [δ]; rw [hjeq, sub_self, mul_zero]
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum_le
  have hswap : (∑ i ∈ Ebar, (w i * localChoice Q o d z i) *
        ∑ j ∈ Ebar.filter (fun e ↦ e.2.1 = i.1), |δ j|) =
      ∑ j ∈ Ebar, |δ j| *
        ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i := by
    simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h1 h2 h3
    · ring
    · exact (h2 h1.symm).elim
    · exact (h1 h3.symm).elim
    · rfl
  have hcomb : (∑ j ∈ Ebar, |δ j| *
        ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i) -
        (∑ j ∈ Ebar, |δ j| * w j) =
      - ∑ j ∈ Ebar, |δ j| *
          (w j - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hswap, hcomb]

/-- Active-set weighted $\ell_1$ dissipation inequality along `flowDrift` for `x ≥ 0`. -/
theorem gradWeightedW_x_dot_flowDrift_le_activeSet {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    let y : EuclideanSpace ℝ (Link Q) := WithLp.toLp 2 fun i ↦ φ i (x i)
    let Ebar := Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)
    gradWeightedWXDot w φ o d x (flowDrift Q o d lam y z) z ≤
      - ∑ j ∈ Ebar, |φ j (x j) - eqFlow Q o d z j| *
          (w j - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i * w i) := by
  intro y Ebar
  have hz_sim := ((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1
  have hEbar : Ebar = Finset.univ.filter (fun i : Link Q ↦ y i ≠ eqFlow Q o d z i) := by
    ext i; simp only [Ebar, y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_eqDensity_iff_flow_ne_eqFlow (hx i)
      (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)
  have hgrad : gradWeightedWXDot w φ o d x (flowDrift Q o d lam y z) z =
      ∑ i : Link Q, w i * Real.sign (y i - eqFlow Q o d z i) * flowDrift Q o d lam y z i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [sign_sub_eqDensity_eq_sign_flow_sub (hx i)
        (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz i)]
  rw [hgrad, hEbar]
  exact sum_weight_sign_sub_eqFlow_mul_flowDrift_le_activeSet hw y hz_sim

/-- Full-sum master weighted $\ell_1$ dissipation inequality along `flowDrift`. -/
theorem gradWeightedW_x_dot_flowDrift_le {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    gradWeightedWXDot w φ o d x
        (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - ∑ j : Link Q, |φ j (x j) - eqFlow Q o d z j| *
          (w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * w i) := by
  have hz_nn : ∀ γ, 0 ≤ z γ := ((mem_pathSimplex_iff Q o d lam z).1
    (((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1)).1
  let Ebar := Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)
  refine (gradWeightedW_x_dot_flowDrift_le_activeSet hw hx hz).trans ?_
  rw [neg_le_neg_iff, ← Finset.sum_subset (Finset.subset_univ Ebar)]
  · refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _)
      (abs_nonneg _)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ mem_outLinks_iff.2 (Finset.mem_filter.1 hi).2)
      fun i _ _ ↦ mul_nonneg (localChoice_nonneg hz_nn i) (hw i)
  · intro j _ hj_not
    have hx_eq : x j = eqDensity φ o d z j := by
      by_contra hne; exact hj_not (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
    rw [hx_eq, flow_eqDensity_eq_eqFlow hz j, sub_self, abs_zero, zero_mul]

/-- **Lemma 3 (label: `gradienteW`, weighted form)**: strict M-matrix margin
`1 ≤ w j - ∑ i ∈ outLinks Q j.2.1, G_i(z) w_i` yields `- lyapV` dissipation. -/
theorem gradWeightedW_x_dot_flowDrift_le_neg_lyapV {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hmargin : ∀ j : Link Q, 1 ≤ w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * w i) :
    gradWeightedWXDot w φ o d x
        (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - lyapV Q o d (WithLp.toLp 2 fun i ↦ φ i (x i)) z := by
  refine (gradWeightedW_x_dot_flowDrift_le hw hx hz).trans ?_
  rw [neg_le_neg_iff, lyapV_def]
  exact Finset.sum_le_sum fun j _ ↦ by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hmargin j) (abs_nonneg _)

/-- **Lemma 3 (label: `gradienteW`, unweighted nonpositivity)**: for unweighted `lyapW`, the
fast-scale Lyapunov pairing is nonpositive on feasible states. -/
theorem gradW_x_dot_flowDrift_nonpos {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {x : EuclideanSpace ℝ (Link Q)}
    (hx : ∀ i, 0 ≤ x i) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    gradWXDot φ o d x (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤ 0 := by
  rw [← gradWeightedW_x_dot_one]
  refine (gradWeightedW_x_dot_flowDrift_le (fun _ ↦ zero_le_one) hx hz).trans ?_
  rw [Right.neg_nonpos_iff]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sub_nonneg.2 ?_)
  simp only [mul_one]
  by_cases hne : (outLinks Q j.2.1).Nonempty
  · exact (sum_outLinks_localChoice z hne).le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]; exact zero_le_one

private theorem gradW_x_dot_flowDrift_le_neg_inf_of_sup {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ}
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) {B : ℝ} (hB : 0 < B)
    {Ebar : Finset (Link Q)} (hEbar : Ebar = Finset.univ.filter (fun i ↦ x i ≠ eqDensity φ o d z i))
    (hE : Ebar.Nonempty)
    (hsup : B⁻¹ ≤ Ebar.sup' hE (fun j ↦ 1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1),
      localChoice Q o d z i)) :
    gradWXDot φ o d x (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - B⁻¹ * Ebar.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|) := by
  subst hEbar
  have hz_nn : ∀ γ, 0 ≤ z γ := ((mem_pathSimplex_iff Q o d lam z).1
    (((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1)).1
  rw [← gradWeightedW_x_dot_one]
  have hact := gradWeightedW_x_dot_flowDrift_le_activeSet (w := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hx hz
  simp only [mul_one] at hact
  refine hact.trans ?_
  rw [neg_mul, neg_le_neg_iff]
  set E := Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)
  let g : Link Q → ℝ := fun j ↦ 1 - ∑ i ∈ E.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i
  have hg_nn : ∀ j ∈ E, 0 ≤ g j := fun j _ ↦ sub_nonneg.2 <| by
    have hsub : E.filter (fun e ↦ e.1 = j.2.1) ⊆ outLinks Q j.2.1 := fun e he ↦
      mem_outLinks_iff.2 (Finset.mem_filter.1 he).2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ localChoice_nonneg hz_nn i
    by_cases hne : (outLinks Q j.2.1).Nonempty
    · exact hle.trans_eq (sum_outLinks_localChoice z hne)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hle
      exact hle.trans zero_le_one
  obtain ⟨j₀, hj₀, hgj₀⟩ := Finset.exists_mem_eq_sup' hE g
  have hgj₀_ge : B⁻¹ ≤ g j₀ := hgj₀ ▸ hsup
  have hmin_nn : 0 ≤ E.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|) := by
    rw [Finset.le_inf'_iff]; exact fun k _ ↦ abs_nonneg _
  calc B⁻¹ * E.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|)
      ≤ g j₀ * E.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|) :=
        mul_le_mul_of_nonneg_right hgj₀_ge hmin_nn
    _ ≤ g j₀ * |φ j₀ (x j₀) - eqFlow Q o d z j₀| :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ hj₀) ((inv_pos.2 hB).le.trans hgj₀_ge)
    _ = |φ j₀ (x j₀) - eqFlow Q o d z j₀| * g j₀ := mul_comm _ _
    _ ≤ ∑ j ∈ E, |φ j (x j) - eqFlow Q o d z j| * g j :=
        Finset.single_le_sum (f := fun j ↦ |φ j (x j) - eqFlow Q o d z j| * g j)
          (fun j hj ↦ mul_nonneg (abs_nonneg _) (hg_nn j hj)) hj₀

/-- **Lemma 3 (label: `gradienteW`, active-set minimum)**: active-set minimum dissipation bound
for unweighted `lyapW` across all feasible `z`. -/
theorem gradW_x_dot_flowDrift_le_neg_inf {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {x : EuclideanSpace ℝ (Link Q)}
    (hx : ∀ i, 0 ≤ x i) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hE : (Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)).Nonempty) :
    let Ebar := Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)
    gradWXDot φ o d x (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ)⁻¹ *
          Ebar.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|) :=
  gradW_x_dot_flowDrift_le_neg_inf_of_sup hx hz
    ((Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨o⟩)).trans_le (le_max_left _ _)) rfl hE
    (lemma_l1_pathSimplex
      (((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1) hE)

/-- **Lemma 3 (label: `gradienteW`, sharp `|V|⁻¹` active-set)**: sharp `|V|⁻¹` active-set
minimum dissipation bound for unweighted `lyapW` on `openPathPrefs`. -/
theorem gradW_x_dot_flowDrift_le_neg_inf_of_pos {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} [IsTrafficNetwork Q o d] {lam : ℝ} {x : EuclideanSpace ℝ (Link Q)}
    (hx : ∀ i, 0 ≤ x i) {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ openPathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hE : (Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)).Nonempty) :
    let Ebar := Finset.univ.filter (fun i : Link Q ↦ x i ≠ eqDensity φ o d z i)
    gradWXDot φ o d x (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - (Fintype.card V : ℝ)⁻¹ * Ebar.inf' hE (fun k ↦ |φ k (x k) - eqFlow Q o d z k|) :=
  gradW_x_dot_flowDrift_le_neg_inf_of_sup hx
    (((mem_openPathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1)
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨o⟩)) rfl hE (lemma_l1_openPathPrefs hz hE)

end DissipationBounds

section CyclicMMatrixWeights

variable {V : Type*}

/-- Uniform upper bound `|E| * (max |V| |E|)^|E|` on cyclic M-matrix Lyapunov weights. -/
def cyclicLyapBound (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)] : ℝ :=
  (Fintype.card (Link Q) : ℝ) *
    (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ) ^ Fintype.card (Link Q)

/-- Definitional expansion of `cyclicLyapBound`. -/
theorem cyclicLyapBound_def (Q : V → V → Type*) [Fintype V] [∀ u v, Fintype (Q u v)] :
    cyclicLyapBound Q = (Fintype.card (Link Q) : ℝ) *
      (max (Fintype.card V) (Fintype.card (Link Q)) : ℝ) ^ Fintype.card (Link Q) := by rfl

section RoutingSurvival

variable {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

private noncomputable def routingSurvProb (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) : ℕ → Link Q → ℝ
  | 0, _ => 1
  | k + 1, j => ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * routingSurvProb o d z k i

private theorem routingSurvProb_nonneg {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) :
    ∀ k j, 0 ≤ routingSurvProb o d z k j
  | 0, _ => zero_le_one
  | k + 1, _ => Finset.sum_nonneg fun i _ ↦
      mul_nonneg (localChoice_nonneg hz i) (routingSurvProb_nonneg hz k i)

private theorem routingSurvProb_antitone_step {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) :
    ∀ k j, routingSurvProb o d z (k + 1) j ≤ routingSurvProb o d z k j
  | 0, j => by
    simp only [routingSurvProb, mul_one]
    by_cases hne : (outLinks Q j.2.1).Nonempty
    · exact (sum_outLinks_localChoice z hne).le
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]; exact zero_le_one
  | k + 1, _ => Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (routingSurvProb_antitone_step hz k i) (localChoice_nonneg hz i)

private theorem routingSurvProb_le_one {o d : V}
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : ∀ γ, 0 ≤ z γ) :
    ∀ k j, routingSurvProb o d z k j ≤ 1
  | 0, _ => le_rfl
  | k + 1, j => (routingSurvProb_antitone_step hz k j).trans (routingSurvProb_le_one hz k j)

private theorem contDiffOn_routingSurvProb (o d : V) [IsTrafficNetwork Q o d] :
    ∀ k j, ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ routingSurvProb o d z k j)
      {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}
  | 0, _ => contDiffOn_const
  | k + 1, _ => ContDiffOn.sum fun i _ ↦
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (contDiffOn_localChoice o d))).mul (contDiffOn_routingSurvProb o d k i))

end RoutingSurvival

/-- Explicit finite-Neumann M-matrix weight vector `w` for fixed path preferences `z` on any
traffic network (including networks with directed cycles). -/
noncomputable def cyclicLyapWeight (Q : V → V → Type*) [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    (z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)) (j : Link Q) : ℝ :=
  ((max (Fintype.card V) (Fintype.card (Link Q)) : ℝ) ^ Fintype.card (Link Q)) *
    ∑ k ∈ Finset.range (Fintype.card (Link Q)), routingSurvProb o d z k j

/-- **Lemma 3 (label: `gradienteW`, cyclic M-matrix weights)**: explicit M-matrix bounds and
strict unit dissipation margin of `cyclicLyapWeight Q o d z` for any `z ∈ pathSimplex Q o d lam`
on any (possibly cyclic) multigraph traffic network. -/
theorem cyclicLyapWeight_spec {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) :
    (∀ i, 1 ≤ cyclicLyapWeight Q o d z i ∧ cyclicLyapWeight Q o d z i ≤ cyclicLyapBound Q) ∧
      ∀ j : Link Q,
        1 ≤ cyclicLyapWeight Q o d z j -
          ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * cyclicLyapWeight Q o d z i := by
  classical
  have hz_nn : ∀ γ, 0 ≤ z γ := ((mem_pathSimplex_iff Q o d lam z).1 hz).1
  let E := Fintype.card (Link Q)
  let B : ℝ := (max (Fintype.card V) E : ℝ)
  have hB1 : 1 ≤ B :=
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩ : (1 : ℝ) ≤ Fintype.card V).trans
      (le_max_left _ _)
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let c : ℝ := B⁻¹
  have hc_pos : 0 < c := inv_pos.2 hBpos
  have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ hB1
  let p : ℕ → Link Q → ℝ := fun k j ↦ 1 - routingSurvProb o d z k j
  have hp_mono : ∀ m j, p m j ≤ p (m + 1) j := fun m j ↦
    sub_le_sub_left (routingSurvProb_antitone_step hz_nn m j) 1
  have hp_step : ∀ m j, (j.2.1 = d ∧ p (m + 1) j = 1) ∨
      (j.2.1 ≠ d ∧ p (m + 1) j = ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * p m i) := by
    intro m j
    by_cases hjd : j.2.1 = d
    · exact Or.inl ⟨hjd, by simp [p, routingSurvProb, hjd, outLinks_sink_eq_empty (o := o)]⟩
    · refine Or.inr ⟨hjd, ?_⟩
      have hne := outLinks_nonempty_of_ne_sink (o := o) hjd (Or.inr ⟨j, Or.inr rfl⟩)
      change 1 - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * routingSurvProb o d z m i = _
      rw [← sum_outLinks_localChoice z hne, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [p]; ring
  let T : ℕ → Finset (Link Q) := fun m ↦ Finset.univ.filter fun j ↦ c ^ m ≤ p m j
  have hcard : ∀ m ≤ E, m ≤ (T m).card := by
    intro m hm
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hm_le : m ≤ (T m).card := ih (Nat.le_of_succ_le hm)
      have hc_pow : c ^ (m + 1) ≤ c ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hc_pos.le m) hc_le1
      have hTm_sub : T m ⊆ T (m + 1) := fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ j,
        hc_pow.trans ((Finset.mem_filter.1 hj).2.trans (hp_mono m j))⟩
      let Ebar : Finset (Link Q) := Finset.univ \ T m
      by_cases hEbar : Ebar.Nonempty
      · obtain ⟨j₀, hj₀, hgj₀⟩ := Finset.exists_mem_eq_sup' hEbar
          (fun j ↦ 1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j.2.1), localChoice Q o d z i)
        have hgj₀_ge : c ≤ 1 - ∑ i ∈ Ebar.filter (fun e ↦ e.1 = j₀.2.1), localChoice Q o d z i :=
          hgj₀ ▸ lemma_l1_multigraph hz_nn hEbar
        have hj₀_succ : j₀ ∈ T (m + 1) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ j₀, ?_⟩
          rcases hp_step m j₀ with ⟨_, hp1⟩ | ⟨hjd, hpsum⟩
          · rw [hp1]; exact pow_le_one₀ hc_pos.le hc_le1
          · rw [hpsum]
            have hne := outLinks_nonempty_of_ne_sink (o := o) hjd (Or.inr ⟨j₀, Or.inr rfl⟩)
            have hsum1 := sum_outLinks_localChoice z hne
            let O := (outLinks Q j₀.2.1).filter (fun e ↦ e ∉ Ebar)
            have hsplit := Finset.sum_filter_add_sum_filter_not (outLinks Q j₀.2.1)
              (fun e : Link Q ↦ e ∈ Ebar) (fun i ↦ localChoice Q o d z i)
            have hfilt_eq : (outLinks Q j₀.2.1).filter (fun e ↦ e ∈ Ebar) =
                Ebar.filter (fun e ↦ e.1 = j₀.2.1) := by ext e; simp [and_comm]
            have hO_ge : c ≤ ∑ i ∈ O, localChoice Q o d z i := by
              rw [hfilt_eq] at hsplit; linarith
            calc c ^ (m + 1) = c * c ^ m := by rw [pow_succ, mul_comm]
              _ ≤ (∑ i ∈ O, localChoice Q o d z i) * c ^ m :=
                  mul_le_mul_of_nonneg_right hO_ge (pow_nonneg hc_pos.le m)
              _ = ∑ i ∈ O, localChoice Q o d z i * c ^ m := Finset.sum_mul _ _ _
              _ ≤ ∑ i ∈ O, localChoice Q o d z i * p m i := Finset.sum_le_sum fun i hi ↦ by
                  have hi_Tm : i ∈ T m := by
                    by_contra hni
                    exact (Finset.mem_filter.1 hi).2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hni⟩)
                  exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hi_Tm).2
                    (localChoice_nonneg hz_nn i)
              _ ≤ ∑ i ∈ outLinks Q j₀.2.1, localChoice Q o d z i * p m i :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
                    mul_nonneg (localChoice_nonneg hz_nn i)
                      (sub_nonneg.2 (routingSurvProb_le_one hz_nn m i))
        calc m + 1 ≤ (T m).card + 1 := Nat.add_le_add_right hm_le 1
          _ = (insert j₀ (T m)).card :=
              (Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj₀).2).symm
          _ ≤ (T (m + 1)).card := Finset.card_le_card (Finset.insert_subset hj₀_succ hTm_sub)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEbar
        have hTm_univ : T m = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hEbar
        have hTsucc_univ : T (m + 1) = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ _) (hTm_univ ▸ hTm_sub)
        simpa [hTsucc_univ, E] using hm
  have hTE_univ : T E = Finset.univ :=
    Finset.eq_univ_of_card (T E) (le_antisymm (Finset.card_le_univ _) (hcard E le_rfl))
  have hpE_ge : ∀ j : Link Q, c ^ E ≤ p E j := fun j ↦ by
    have hj : j ∈ T E := by rw [hTE_univ]; exact Finset.mem_univ j
    exact (Finset.mem_filter.1 hj).2
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
  · dsimp only [cyclicLyapWeight]
    have hE_pos : 0 < E := Fintype.card_pos_iff.2 (IsTrafficNetwork.nonempty_link (o := o) (d := d))
    have hsum_ge1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range E, routingSurvProb o d z k i := by
      simpa [routingSurvProb] using Finset.single_le_sum
        (fun k _ ↦ routingSurvProb_nonneg hz_nn k i) (Finset.mem_range.2 hE_pos)
    simpa only [mul_one] using mul_le_mul (one_le_pow₀ hB1) hsum_ge1 zero_le_one
      (pow_nonneg hBpos.le E)
  · dsimp only [cyclicLyapWeight, cyclicLyapBound]
    have hsum_leE : ∑ k ∈ Finset.range E, routingSurvProb o d z k i ≤ (E : ℝ) :=
      (Finset.sum_le_sum fun k _ ↦ routingSurvProb_le_one hz_nn k i).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hsum_leE (pow_nonneg hBpos.le E)).trans_eq (mul_comm _ _)
  · have htel : cyclicLyapWeight Q o d z j -
          ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * cyclicLyapWeight Q o d z i =
        B ^ E * p E j := by
      dsimp only [cyclicLyapWeight]
      have hout : ∑ i ∈ outLinks Q j.2.1,
            localChoice Q o d z i * (B ^ E * ∑ k ∈ Finset.range E, routingSurvProb o d z k i) =
          B ^ E * ∑ k ∈ Finset.range E, routingSurvProb o d z (k + 1) j := by
        rw [Finset.mul_sum]
        simp_rw [routingSurvProb, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hout, ← mul_sub]; congr 1
      have hsub := Finset.sum_range_sub' (fun k ↦ routingSurvProb o d z k j) E
      rw [Finset.sum_sub_distrib] at hsub
      linarith [show routingSurvProb o d z 0 j = 1 from rfl]
    rw [htel]
    calc (1 : ℝ) = B ^ E * c ^ E := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero E hBpos.ne')]
      _ ≤ B ^ E * p E j := mul_le_mul_of_nonneg_left (hpE_ge j) (pow_nonneg hBpos.le E)

/-- On any (possibly cyclic) multigraph traffic network and any fixed `z ∈ pathSimplex Q o d lam`,
there exists a link weight vector `w` bounded between `1` and `cyclicLyapBound Q` satisfying
`1 ≤ w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * w i` for all links `j`. -/
theorem exists_cyclicLyapWeight {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {o d : V} [IsTrafficNetwork Q o d]
    {lam : ℝ} {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz : z ∈ pathSimplex Q o d lam) :
    ∃ w : Link Q → ℝ,
      (∀ i, 1 ≤ w i ∧ w i ≤ cyclicLyapBound Q) ∧
        ∀ j : Link Q, 1 ≤ w j - ∑ i ∈ outLinks Q j.2.1, localChoice Q o d z i * w i :=
  ⟨cyclicLyapWeight Q o d z, cyclicLyapWeight_spec hz⟩

/-- On `{z | ∀ γ, 0 < z γ}`, `cyclicLyapWeight Q o d · j` is `C^∞` smooth for every link `j`. -/
theorem contDiffOn_cyclicLyapWeight {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (j : Link Q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z ↦ cyclicLyapWeight Q o d z j)
      {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ} :=
  contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ contDiffOn_routingSurvProb o d k j)

/-- On `{z | ∀ γ, 0 < z γ}`, `cyclicLyapWeight Q o d · j` is locally Lipschitz. -/
theorem locallyLipschitzOn_cyclicLyapWeight {Q : V → V → Type*} [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V) [IsTrafficNetwork Q o d]
    (j : Link Q) :
    LocallyLipschitzOn {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}
      (fun z ↦ cyclicLyapWeight Q o d z j) :=
  ((contDiffOn_cyclicLyapWeight o d j).of_le (WithTop.coe_le_coe.2 le_top)).locallyLipschitzOn
    (convex_posPathPrefs Q o d)

/-- On any compact subset `K ⊆ {z | ∀ γ, 0 < z γ}`, all coordinates `cyclicLyapWeight Q o d · j`
share a common finite Lipschitz constant. -/
theorem exists_lipschitzOnWith_cyclicLyapWeight_of_isCompact {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (o d : V)
    [IsTrafficNetwork Q o d] {K : Set (EuclideanSpace ℝ (TauCeti.SimplePath Q o d))}
    (hK : IsCompact K)
    (hsub : K ⊆ {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d) | ∀ γ, 0 < z γ}) :
    ∃ L : ℝ≥0, ∀ j : Link Q, LipschitzOnWith L (fun z ↦ cyclicLyapWeight Q o d z j) K := by
  classical
  choose L hL using fun j : Link Q ↦
    ((locallyLipschitzOn_cyclicLyapWeight o d j).mono hsub).exists_lipschitzOnWith_of_compact hK
  exact ⟨Finset.univ.sup L, fun j ↦ (hL j).weaken (Finset.le_sup (Finset.mem_univ j))⟩

/-! #### Counterexample to Uniform Linear Unweighted Dissipation on Series Networks -/

/-- Arrow family of the two-link directed series network `0 → 1 → 2` on `Fin 3`. -/
abbrev SeriesArrows (u v : Fin 3) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))

private def seriesLink01 : Link SeriesArrows := ⟨0, 1, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
private def seriesLink12 : Link SeriesArrows := ⟨1, 2, ⟨Or.inr ⟨rfl, rfl⟩⟩⟩

private lemma seriesLink_cases (e : Link SeriesArrows) :
    e = seriesLink01 ∨ e = seriesLink12 := by
  rcases e with ⟨_, _, ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private def seriesPath : TauCeti.SimplePath SeriesArrows 0 2 :=
  ⟨((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons (⟨Or.inl ⟨rfl, rfl⟩⟩ : SeriesArrows 0 1)).cons
    (⟨Or.inr ⟨rfl, rfl⟩⟩ : SeriesArrows 1 2), (TauCeti.ArrowWalk.isPath_def _).2 (by decide)⟩

/-- The two-link series graph `0 → 1 → 2` is a valid traffic network from `0` to `2`. -/
instance instTrafficNetworkSeriesArrows : IsTrafficNetwork SeriesArrows 0 2 where
  loopFree _ := ⟨fun ⟨h⟩ ↦ by rcases h with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ <;> exact absurd hv (by decide)⟩
  ne := by decide
  reachable := ⟨seriesPath⟩
  everyLinkOnPath e := ⟨seriesPath, by
    rcases seriesLink_cases e with rfl | rfl <;> simp [seriesPath, seriesLink01, seriesLink12]⟩

private lemma seriesWalk00 (r : TauCeti.ArrowWalk SeriesArrows 0 0) : r = .nil 0 := by
  cases r with
  | nil => rfl
  | cons _ a => rcases a with ⟨⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact absurd h (by decide)

private lemma seriesWalk01 (q : TauCeti.ArrowWalk SeriesArrows 0 1) :
    q = (TauCeti.ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩ := by
  cases q with
  | cons r a =>
    rcases a with ⟨⟨rfl, _⟩ | ⟨_, h⟩⟩
    · rw [seriesWalk00 r]
    · exact absurd h (by decide)

private lemma seriesPath_unique (γ : TauCeti.SimplePath SeriesArrows 0 2) : γ = seriesPath := by
  rcases γ with ⟨p, _⟩
  apply Subtype.ext
  dsimp only [seriesPath]
  cases p with
  | cons q a =>
    rcases a with ⟨⟨_, h⟩ | ⟨rfl, _⟩⟩
    · exact absurd h (by decide)
    · rw [seriesWalk01 q]

/-- **Lemma 3 (label: `gradienteW`, unweighted counterexample)**: on the two-link series network
`0 → 1 → 2` with `expFlowDensity 3` and throughput `1`, no `ς > 0` satisfies
`gradWXDot φ 0 2 x (flowDrift SeriesArrows 0 2 1 y z) z ≤ - ς * lyapV ...` for all nonnegative
densities `x` and strictly positive feasible path preferences `z`. -/
theorem not_forall_gradW_x_dot_flowDrift_le_neg_pos_mul_lyapV :
    ¬ ∃ ς : ℝ, 0 < ς ∧
      ∀ (x : EuclideanSpace ℝ (Link SeriesArrows)) (_ : ∀ i, 0 ≤ x i)
        (z : EuclideanSpace ℝ (TauCeti.SimplePath SeriesArrows 0 2)),
        z ∈ openPathPrefs SeriesArrows (fun _ ↦ linkCapacity (expFlowDensity 3)) 0 2 1 →
        gradWXDot (fun _ ↦ expFlowDensity 3) 0 2 x
          (flowDrift SeriesArrows 0 2 1 (WithLp.toLp 2 fun i ↦ expFlowDensity 3 (x i)) z) z ≤
          - ς * lyapV SeriesArrows 0 2 (WithLp.toLp 2 fun i ↦ expFlowDensity 3 (x i)) z := by
  rintro ⟨ς, hς, hbound⟩
  let φ₀ := expFlowDensity 3
  let s01 := seriesLink01
  let s12 := seriesLink12
  have hφ : IsFlowDensity φ₀ := isFlowDensity_expFlowDensity (by norm_num)
  have hcap : linkCapacity φ₀ = ENNReal.ofReal 3 := linkCapacity_expFlowDensity (by norm_num)
  let z : EuclideanSpace ℝ (TauCeti.SimplePath SeriesArrows 0 2) := WithLp.toLp 2 fun _ ↦ 1
  have hz_univ : (Finset.univ : Finset (TauCeti.SimplePath SeriesArrows 0 2)) = {seriesPath} := by
    ext γ; simp [seriesPath_unique γ]
  have heqFlow_one : ∀ e : Link SeriesArrows, eqFlow SeriesArrows 0 2 z e = 1 := fun e ↦ by
    rw [eqFlow_apply_eq_sum_filter, hz_univ]
    have hmem : e ∈ seriesPath.1.arrows := by
      rcases seriesLink_cases e with rfl | rfl <;> simp [seriesPath, seriesLink01, seriesLink12]
    rw [Finset.filter_true_of_mem fun γ hγ ↦ (Finset.mem_singleton.1 hγ) ▸ hmem]; simp [z]
  have hz_open : z ∈ openPathPrefs SeriesArrows (fun _ ↦ linkCapacity φ₀) 0 2 1 := by
    rw [mem_openPathPrefs_iff, mem_feasiblePathPrefs_iff, mem_pathSimplex_iff,
      mem_feasibleFlows_iff]
    refine ⟨⟨⟨fun _ ↦ zero_le_one, by simp [hz_univ, z]⟩, fun e ↦ ?_⟩, fun _ ↦ zero_lt_one⟩
    rw [heqFlow_one e, hcap]
    exact ⟨zero_le_one, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩
  let ε : ℝ := min (1 / 2) (ς / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_ς : ε < ς := (min_le_right _ _).trans_lt (by linarith)
  have hy1_mem : (2 : ℝ) ∈ subCapacity (linkCapacity φ₀) :=
    mem_subCapacity.2 ⟨by norm_num, hcap ▸
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩
  have hy2_mem : 1 + ε ∈ subCapacity (linkCapacity φ₀) :=
    mem_subCapacity.2 ⟨by linarith, hcap ▸
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)⟩
  let x : EuclideanSpace ℝ (Link SeriesArrows) := WithLp.toLp 2 fun e ↦
    if e = s01 then invFlowDensity φ₀ 2 else invFlowDensity φ₀ (1 + ε)
  have hx_nn : ∀ e, 0 ≤ x e := fun e ↦ by
    dsimp [x]; split_ifs
    · exact invFlowDensity_nonneg (hφ := hφ) hy1_mem
    · exact invFlowDensity_nonneg (hφ := hφ) hy2_mem
  let y : EuclideanSpace ℝ (Link SeriesArrows) := WithLp.toLp 2 fun i ↦ φ₀ (x i)
  have hy01 : y s01 = 2 := flow_apply_invFlowDensity (hφ := hφ) hy1_mem
  have hy12 : y s12 = 1 + ε := by
    have hne : s12 ≠ s01 := by decide
    dsimp [y, x]; split_ifs with h
    · exact (hne h).elim
    · exact flow_apply_invFlowDensity (hφ := hφ) hy2_mem
  have hlink_univ : (Finset.univ : Finset (Link SeriesArrows)) = {s01, s12} := by
    ext e; simp [s01, s12, seriesLink_cases e]
  have hne01 : s01 ≠ s12 := by decide
  have hG : ∀ e : Link SeriesArrows, localChoice SeriesArrows 0 2 z e = 1 := fun e ↦ by
    have hsub : outLinks SeriesArrows e.1 = {e} := by
      ext e'
      rcases seriesLink_cases e with rfl | rfl <;>
        rcases seriesLink_cases e' with rfl | rfl <;> simp [seriesLink01, seriesLink12]
    have hpos : 0 < ∑ i ∈ outLinks SeriesArrows e.1, eqFlow SeriesArrows 0 2 z i := by
      rw [hsub, Finset.sum_singleton, heqFlow_one e]; exact zero_lt_one
    rw [localChoice_of_pos hpos, hsub, Finset.sum_singleton, heqFlow_one e, div_one]
  have hin0 : inLinks SeriesArrows (0 : Fin 3) = ∅ := inLinks_source_eq_empty (0 : Fin 3) 2
  have hin1 : inLinks SeriesArrows (1 : Fin 3) = {s01} := by
    ext e; rcases seriesLink_cases e with rfl | rfl <;> simp [s01, seriesLink01, seriesLink12]
  have hV_val : lyapV SeriesArrows 0 2 y z = 1 + ε := by
    rw [lyapV_def, hlink_univ, Finset.sum_pair hne01, hy01, hy12, heqFlow_one, heqFlow_one,
      show (2 : ℝ) - 1 = 1 by ring, show 1 + ε - 1 = ε by ring,
      abs_of_pos zero_lt_one, abs_of_pos hε_pos]
  have hgrad_val : gradWXDot (fun _ ↦ φ₀) 0 2 x (flowDrift SeriesArrows 0 2 1 y z) z = - ε := by
    have hz_feas := ((mem_openPathPrefs_iff _ _ (0 : Fin 3) 2 1 z).1 hz_open).1
    rw [gradW_x_dot_def, hlink_univ, Finset.sum_pair hne01,
      sign_sub_eqDensity_eq_sign_flow_sub (hφ := hφ) (hx_nn s01)
        (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz_feas s01),
      sign_sub_eqDensity_eq_sign_flow_sub (hφ := hφ) (hx_nn s12)
        (eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs hz_feas s12)]
    change Real.sign (y s01 - eqFlow SeriesArrows 0 2 z s01) *
        flowDrift SeriesArrows 0 2 1 y z s01 +
      Real.sign (y s12 - eqFlow SeriesArrows 0 2 z s12) *
        flowDrift SeriesArrows 0 2 1 y z s12 = - ε
    rw [hy01, hy12, heqFlow_one, heqFlow_one,
      Real.sign_of_pos (show (0 : ℝ) < 2 - 1 by norm_num),
      Real.sign_of_pos (show (0 : ℝ) < 1 + ε - 1 by linarith),
      flowDrift_apply, flowDrift_apply, hG, hG]
    change 1 * (1 * ((if (0 : Fin 3) = 0 then 1 else 0) +
          ∑ j ∈ inLinks SeriesArrows (0 : Fin 3), y j) - y s01) +
      1 * (1 * ((if (1 : Fin 3) = 0 then 1 else 0) +
          ∑ j ∈ inLinks SeriesArrows (1 : Fin 3), y j) - y s12) = - ε
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    rw [hin0, hin1, Finset.sum_empty, Finset.sum_singleton, hy01, hy12]
    simp only [↓reduceIte, h10]; ring
  have hle := hbound x hx_nn z hz_open
  rw [hgrad_val, hV_val] at hle
  nlinarith

end CyclicMMatrixWeights

/-! ### 3. Uniform Strict $\ell_1$ Dissipation on Acyclic Traffic Networks -/

section AcyclicDissipation

variable {V : Type*}

/-- **Lemma 3 (label: `gradienteW`, acyclic uniform weight)**: uniform strict $\ell_1$ dissipation
`gradWeightedWXDot (dagWeight Q) ... ≤ - lyapV` on any acyclic traffic network across all
feasible path preferences `z`. -/
theorem gradWeightedW_dagWeight_flowDrift_le_neg_lyapV {Q : V → V → Type*} [Fintype V]
    [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} [IsTrafficNetwork Q o d] [IsAcyclicNetwork Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Link Q)} (hx : ∀ i, 0 ≤ x i)
    {z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    gradWeightedWXDot (dagWeight Q) φ o d x
        (flowDrift Q o d lam (WithLp.toLp 2 fun i ↦ φ i (x i)) z) z ≤
      - lyapV Q o d (WithLp.toLp 2 fun i ↦ φ i (x i)) z :=
  gradWeightedW_x_dot_flowDrift_le_neg_lyapV
    (fun i ↦ zero_le_one.trans (one_le_dagWeight i)) hx hz
    (one_le_dagWeight_sub_sum_outLinks
      (((mem_pathSimplex_iff Q o d lam z).1
        (((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1)).1))

end AcyclicDissipation

/-! ### 4. Trajectory Integral Chain-Rule Identity and Perturbation Bounds -/

section ScalarTrajectoryHelpers

private lemma monotone_sign : Monotone Real.sign := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb]
  · rw [Real.sign_of_neg ha, Real.sign_zero]; norm_num
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb]; norm_num
  · linarith
  · rfl
  · rw [Real.sign_zero, Real.sign_of_pos hb]; norm_num
  · linarith
  · linarith
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb]

private lemma intervalIntegrable_sign_comp {u t : ℝ} (hut : u ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc u t)) :
    IntervalIntegrable (fun s ↦ Real.sign (g s)) volume u t := by
  have hg_meas : AEMeasurable g (volume.restrict (Set.uIoc u t)) := by
    rw [Set.uIoc_of_le hut]
    exact ((hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hmeas : AEStronglyMeasurable (fun s ↦ Real.sign (g s)) (volume.restrict (Set.uIoc u t)) :=
    (monotone_sign.measurable.comp_aemeasurable hg_meas).aestronglyMeasurable
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_sign_le_one (g s)

private lemma intervalIntegrable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
    funext fun x ↦ (Finset.sum_apply x s f).symm
  exact heq ▸ IntervalIntegrable.sum s h

/-- Chain-rule interval integral identity `|g t| - |g u| = ∫ s in u..t, Real.sign (g s) * g' s`
for any function `g` on `[u, t]` with continuous within-interval derivative `g'`. -/
theorem abs_sub_abs_eq_integral_sign_mul {u t : ℝ} (hut : u ≤ t) {g g' : ℝ → ℝ}
    (hg' : ContinuousOn g' (Set.Icc u t))
    (hd : ∀ s ∈ Set.Icc u t, HasDerivWithinAt g (g' s) (Set.Icc u t) s) :
    |g t| - |g u| = ∫ s in u..t, Real.sign (g s) * g' s ∧
      IntervalIntegrable (fun s ↦ Real.sign (g s) * g' s) volume u t := by
  rcases eq_or_lt_of_le hut with rfl | hlt
  · simp [IntervalIntegrable.refl]
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
    let K : ℝ≥0 := Real.toNNReal (max C 0)
    have hlip_g : LipschitzOnWith K g (Set.Icc u t) :=
      (convex_Icc u t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le hd fun s hs ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right C 0), coe_nnNorm]
        exact (hC s hs).trans (le_max_left C 0)
    have hlip_abs : LipschitzOnWith K (fun s ↦ |g s|) (Set.uIcc u t) := by
      rw [Set.uIcc_of_le hlt.le]
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      calc dist |g x| |g y| = |(|g x| - |g y|)| := Real.dist_eq _ _
        _ ≤ |g x - g y| := abs_abs_sub_abs_le_abs_sub _ _
        _ = dist (g x) (g y) := (Real.dist_eq _ _).symm
        _ ≤ K * dist x y := hlip_g.dist_le_mul x hx y hy
    have hac : AbsolutelyContinuousOnInterval (fun s ↦ |g s|) u t :=
      hlip_abs.absolutelyContinuousOnInterval
    obtain ⟨p, q, hp, hq, hpq⟩ :=
      hac.boundedVariationOn.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    have hae_diff : ∀ᵐ s ∂volume, s ∈ Set.Ioo u t → DifferentiableAt ℝ (fun r ↦ |g r|) s := by
      filter_upwards [hp.ae_differentiableWithinAt_of_mem,
        hq.ae_differentiableWithinAt_of_mem] with s hps hqs hs
      have hmem : s ∈ Set.uIcc u t := by
        rw [Set.uIcc_of_le hlt.le]; exact Set.Ioo_subset_Icc_self hs
      have hnhds : Set.uIcc u t ∈ 𝓝 s := by
        rw [Set.uIcc_of_le hlt.le]; exact Icc_mem_nhds hs.1 hs.2
      simpa [hpq] using ((hps hmem).differentiableAt hnhds).sub ((hqs hmem).differentiableAt hnhds)
    have hderiv_Ioo : ∀ s ∈ Set.Ioo u t, DifferentiableAt ℝ (fun r ↦ |g r|) s →
        deriv (fun r ↦ |g r|) s = Real.sign (g s) * g' s := by
      intro s hs hdiff
      have hds : HasDerivAt g (g' s) s :=
        (hd s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      rcases lt_trichotomy (g s) 0 with hneg | hzero | hpos
      · have hev : (fun r ↦ |g r|) =ᶠ[𝓝 s] fun r ↦ - g r := by
          filter_upwards [hds.continuousAt.eventually (gt_mem_nhds hneg)] with r hr
          exact abs_of_neg hr
        rw [(hds.neg.congr_of_eventuallyEq hev).deriv, Real.sign_of_neg hneg]; ring
      · rw [hzero, Real.sign_zero, zero_mul]
        have hmin : IsLocalMin (fun r ↦ |g r|) s := Filter.Eventually.of_forall fun r ↦ by
          dsimp only; rw [hzero, abs_zero]; exact abs_nonneg _
        exact hdiff.hasDerivAt.deriv.trans (hmin.hasDerivAt_eq_zero hdiff.hasDerivAt)
      · have hev : (fun r ↦ |g r|) =ᶠ[𝓝 s] g := by
          filter_upwards [hds.continuousAt.eventually (lt_mem_nhds hpos)] with r hr
          exact abs_of_pos hr
        rw [(hds.congr_of_eventuallyEq hev).deriv, Real.sign_of_pos hpos, one_mul]
    have hae_Ioc : ∀ᵐ s ∂volume, s ∈ Set.uIoc u t →
        deriv (fun r ↦ |g r|) s = Real.sign (g s) * g' s := by
      rw [Set.uIoc_of_le hlt.le]
      filter_upwards [Ioo_ae_eq_Ioc.symm, hae_diff] with s hs hdiff hmem
      have hs_oo := hs.mp hmem
      exact hderiv_Ioo s hs_oo (hdiff hs_oo)
    exact ⟨hac.integral_deriv_eq_sub.symm.trans (intervalIntegral.integral_congr_ae hae_Ioc),
      hac.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hae_Ioc)⟩

end ScalarTrajectoryHelpers

section TrajectoryIntegral

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
  [∀ u v, DecidableEq (Q u v)]

private theorem continuousOn_eqDensity_coord {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} {lam : ℝ} {S : Set ℝ} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_cont : ContinuousOn z S)
    (hz_feas : ∀ s ∈ S, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (i : Link Q) :
    ContinuousOn (fun s ↦ eqDensity φ o d (z s) i) S :=
  continuousOn_invFlowDensity.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqFlow Q o d)).continuous.comp_continuousOn hz_cont)
    fun s hs ↦ eqFlow_mem_subCapacity_of_mem_feasiblePathPrefs (hz_feas s hs) i

private theorem continuousOn_inv_derivWithin_eqDensity {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} {lam : ℝ} {S : Set ℝ}
    {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hz_cont : ContinuousOn z S)
    (hz_feas : ∀ s ∈ S, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (i : Link Q) :
    ContinuousOn (fun s ↦ (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹) S := by
  have hdφ : ContinuousOn (derivWithin (φ i) (Set.Ici 0)) (Set.Ici 0) :=
    ContDiffOn.continuousOn_derivWithin (IsFlowDensity.contDiffOn (φ := φ i))
      (uniqueDiffOn_Ici 0) (by norm_num)
  exact (hdφ.comp (continuousOn_eqDensity_coord hz_cont hz_feas i) fun s hs ↦
    eqDensity_nonneg (hz_feas s hs) i).inv₀ fun s hs ↦
      (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg (hz_feas s hs) i)).ne'

private lemma intervalIntegrable_weight_sign_mul {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} {lam u t : ℝ} (hut : u ≤ t) (w : Link Q → ℝ) {x : ℝ → EuclideanSpace ℝ (Link Q)}
    {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} {v : Link Q → ℝ → ℝ}
    (hx : ContinuousOn x (Set.Icc u t)) (hz : ContinuousOn z (Set.Icc u t))
    (hz_feas : ∀ s ∈ Set.Icc u t, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hv : ∀ i, ContinuousOn (v i) (Set.Icc u t)) :
    IntervalIntegrable
      (fun s ↦ ∑ i : Link Q, w i * Real.sign (x s i - eqDensity φ o d (z s) i) * v i s)
      volume u t := by
  refine intervalIntegrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hg : ContinuousOn (fun s ↦ x s i - eqDensity φ o d (z s) i) (Set.Icc u t) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx).sub
      (continuousOn_eqDensity_coord hz hz_feas i)
  have hvi : ContinuousOn (v i) (Set.uIcc u t) := by rw [Set.uIcc_of_le hut]; exact hv i
  simpa only [mul_assoc] using
    ((intervalIntegrable_sign_comp hut hg).mul_continuousOn hvi).const_mul (w i)

/-- Interval integrability of `s ↦ gradWeightedWXDot w φ o d (x s) (v s) (z s)` on `[u, t]`. -/
theorem intervalIntegrable_gradWeightedW_x_dot (w : Link Q → ℝ) {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} {lam u t : ℝ} (hut : u ≤ t)
    {x v : ℝ → EuclideanSpace ℝ (Link Q)} {z : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hx : ContinuousOn x (Set.Icc u t)) (hv : ContinuousOn v (Set.Icc u t))
    (hz : ContinuousOn z (Set.Icc u t))
    (hz_feas : ∀ s ∈ Set.Icc u t,
      z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam) :
    IntervalIntegrable (fun s ↦ gradWeightedWXDot w φ o d (x s) (v s) (z s)) volume u t :=
  intervalIntegrable_weight_sign_mul hut w hx hz hz_feas fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hv

/-- Exact trajectory integral chain-rule identity for `weightedLyapW` on `[u, t]`. -/
theorem weightedLyapW_sub_eq_integral (w : Link Q → ℝ) {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} {lam u t : ℝ} (hut : u ≤ t)
    {x x' : ℝ → EuclideanSpace ℝ (Link Q)}
    {z z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_feas : ∀ s ∈ Set.Icc u t, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hx'_cont : ContinuousOn x' (Set.Icc u t))
    (hx_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt x (x' s) (Set.Icc u t) s)
    (hz'_cont : ContinuousOn z' (Set.Icc u t))
    (hz_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt z (z' s) (Set.Icc u t) s) :
    weightedLyapW w φ o d (x t) (z t) - weightedLyapW w φ o d (x u) (z u) =
      ∫ s in u..t, ∑ i : Link Q, w i * Real.sign (x s i - eqDensity φ o d (z s) i) *
        (x' s i -
          (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i) := by
  have hz_cont : ContinuousOn z (Set.Icc u t) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
  let g' : Link Q → ℝ → ℝ := fun i s ↦
    x' s i - (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i
  have hcoord : ∀ i : Link Q,
      w i * |x t i - eqDensity φ o d (z t) i| - w i * |x u i - eqDensity φ o d (z u) i| =
        (∫ s in u..t, w i * Real.sign (x s i - eqDensity φ o d (z s) i) * g' i s) ∧
        IntervalIntegrable
          (fun s ↦ w i * Real.sign (x s i - eqDensity φ o d (z s) i) * g' i s) volume u t :=
    fun i ↦ by
      have hg'_cont : ContinuousOn (g' i) (Set.Icc u t) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx'_cont).sub
          ((continuousOn_inv_derivWithin_eqDensity hz_cont hz_feas i).mul
            (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
              (eqFlow Q o d)).continuous.comp_continuousOn hz'_cont))
      have hg_deriv : ∀ s ∈ Set.Icc u t,
          HasDerivWithinAt (fun r ↦ x r i - eqDensity φ o d (z r) i) (g' i s) (Set.Icc u t) s :=
        fun s hs ↦ (hasDerivWithinAt_clm_comp (EuclideanSpace.proj (𝕜 := ℝ) i) (hx_deriv s hs)).sub
          (hasDerivWithinAt_eqDensity_comp hs hz_feas (hz_deriv s hs) i)
      obtain ⟨heq, hint⟩ := abs_sub_abs_eq_integral_sign_mul hut hg'_cont hg_deriv
      refine ⟨?_, by simpa only [mul_assoc] using hint.const_mul (w i)⟩
      rw [← mul_sub, heq, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [weightedLyapW_def, weightedLyapW_def, ← Finset.sum_sub_distrib,
    intervalIntegral.integral_finsetSum fun i _ ↦ (hcoord i).2]
  exact Finset.sum_congr rfl fun i _ ↦ (hcoord i).1

/-- Exact trajectory integral chain-rule identity for unweighted `lyapW` on `[u, t]`. -/
theorem lyapW_sub_eq_integral {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} {lam u t : ℝ} (hut : u ≤ t) {x x' : ℝ → EuclideanSpace ℝ (Link Q)}
    {z z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_feas : ∀ s ∈ Set.Icc u t, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hx'_cont : ContinuousOn x' (Set.Icc u t))
    (hx_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt x (x' s) (Set.Icc u t) s)
    (hz'_cont : ContinuousOn z' (Set.Icc u t))
    (hz_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt z (z' s) (Set.Icc u t) s) :
    lyapW φ o d (x t) (z t) - lyapW φ o d (x u) (z u) =
      ∫ s in u..t, ∑ i : Link Q, Real.sign (x s i - eqDensity φ o d (z s) i) *
        (x' s i -
          (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ * eqFlow Q o d (z' s) i) := by
  simpa only [weightedLyapW_one, one_mul] using
    weightedLyapW_sub_eq_integral (fun _ ↦ 1) hut hz_feas hx'_cont hx_deriv hz'_cont hz_deriv

/-- Trajectory integral upper bound splitting fast-scale dissipation `gradWeightedWXDot` and
slow-scale path-preference drift magnitude on `[u, t]` for `w ≥ 0`. -/
theorem weightedLyapW_sub_le_integral {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i) {φ : Link Q → ℝ → ℝ}
    [∀ i, IsFlowDensity (φ i)] {o d : V} {lam u t : ℝ} (hut : u ≤ t)
    {x x' : ℝ → EuclideanSpace ℝ (Link Q)}
    {z z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_feas : ∀ s ∈ Set.Icc u t, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hx'_cont : ContinuousOn x' (Set.Icc u t))
    (hx_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt x (x' s) (Set.Icc u t) s)
    (hz'_cont : ContinuousOn z' (Set.Icc u t))
    (hz_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt z (z' s) (Set.Icc u t) s) :
    weightedLyapW w φ o d (x t) (z t) - weightedLyapW w φ o d (x u) (z u) ≤
      (∫ s in u..t, gradWeightedWXDot w φ o d (x s) (x' s) (z s)) +
        ∫ s in u..t, ∑ i : Link Q, w i *
          (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
            |eqFlow Q o d (z' s) i| := by
  rw [weightedLyapW_sub_eq_integral w hut hz_feas hx'_cont hx_deriv hz'_cont hz_deriv]
  let invd : ℝ → Link Q → ℝ := fun s i ↦
    (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹
  have hx_cont : ContinuousOn x (Set.Icc u t) := fun s hs ↦ (hx_deriv s hs).continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc u t) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
  have hgrad_int := intervalIntegrable_gradWeightedW_x_dot w hut hx_cont hx'_cont hz_cont hz_feas
  have hpert_cont : ContinuousOn (fun s ↦ ∑ i : Link Q,
      w i * invd s i * |eqFlow Q o d (z' s) i|) (Set.Icc u t) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuousOn_const.mul (continuousOn_inv_derivWithin_eqDensity hz_cont hz_feas i)).mul
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (eqFlow Q o d)).continuous.comp_continuousOn hz'_cont).abs)
  have hpert_int : IntervalIntegrable (fun s ↦ ∑ i : Link Q,
      w i * invd s i * |eqFlow Q o d (z' s) i|) volume u t :=
    hpert_cont.intervalIntegrable_of_Icc hut
  have hlhs_int := intervalIntegrable_weight_sign_mul hut w hx_cont hz_cont hz_feas fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx'_cont).sub
      ((continuousOn_inv_derivWithin_eqDensity hz_cont hz_feas i).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
          (eqFlow Q o d)).continuous.comp_continuousOn hz'_cont))
  rw [← intervalIntegral.integral_add hgrad_int hpert_int]
  refine intervalIntegral.integral_mono_on hut hlhs_int (hgrad_int.add hpert_int) fun s hs ↦ ?_
  rw [gradWeightedW_x_dot_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinv_nn : 0 ≤ invd s i :=
    (inv_pos.2 (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg (hz_feas s hs) i))).le
  have hterm : - (w i * Real.sign (x s i - eqDensity φ o d (z s) i)) *
        (invd s i * eqFlow Q o d (z' s) i) ≤
      w i * invd s i * |eqFlow Q o d (z' s) i| := by
    calc - (w i * Real.sign (x s i - eqDensity φ o d (z s) i)) * (invd s i * eqFlow Q o d (z' s) i)
        = w i * invd s i * (Real.sign (eqDensity φ o d (z s) i - x s i) * eqFlow Q o d (z' s) i) :=
          by rw [← neg_sub (eqDensity φ o d (z s) i) (x s i), Real.sign_neg]; ring
      _ ≤ w i * invd s i * |eqFlow Q o d (z' s) i| :=
          mul_le_mul_of_nonneg_left (sign_mul_le_abs _ _) (mul_nonneg (hw i) hinv_nn)
  linarith [hterm]

/-- Unweighted trajectory integral upper bound for `lyapW` on `[u, t]`. -/
theorem lyapW_sub_le_integral {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)]
    {o d : V} {lam u t : ℝ} (hut : u ≤ t) {x x' : ℝ → EuclideanSpace ℝ (Link Q)}
    {z z' : ℝ → EuclideanSpace ℝ (TauCeti.SimplePath Q o d)}
    (hz_feas : ∀ s ∈ Set.Icc u t, z s ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hx'_cont : ContinuousOn x' (Set.Icc u t))
    (hx_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt x (x' s) (Set.Icc u t) s)
    (hz'_cont : ContinuousOn z' (Set.Icc u t))
    (hz_deriv : ∀ s ∈ Set.Icc u t, HasDerivWithinAt z (z' s) (Set.Icc u t) s) :
    lyapW φ o d (x t) (z t) - lyapW φ o d (x u) (z u) ≤
      (∫ s in u..t, gradWXDot φ o d (x s) (x' s) (z s)) +
        ∫ s in u..t, ∑ i : Link Q,
          (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d (z s) i))⁻¹ *
            |eqFlow Q o d (z' s) i| := by
  simpa only [weightedLyapW_one, gradWeightedW_x_dot_one, one_mul] using
    weightedLyapW_sub_le_integral (fun _ ↦ zero_le_one) hut hz_feas hx'_cont hx_deriv
      hz'_cont hz_deriv

/-- Slow-scale perturbation bound `∑_i w_i (φ'_i(x_i^z))⁻¹ |y_i^F - y_i^z| ≤ 2 λ ℓ ∑_i w_i`. -/
theorem sum_weight_inv_derivWithin_abs_eqFlow_sub_le {w : Link Q → ℝ} (hw : ∀ i, 0 ≤ w i)
    {φ : Link Q → ℝ → ℝ} [∀ i, IsFlowDensity (φ i)] {o d : V} {lam ℓ : ℝ}
    {F z : EuclideanSpace ℝ (TauCeti.SimplePath Q o d)} (hF : F ∈ pathSimplex Q o d lam)
    (hz : z ∈ feasiblePathPrefs Q (fun e ↦ linkCapacity (φ e)) o d lam)
    (hℓ : ∀ i, (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ ≤ ℓ) :
    ∑ i : Link Q, w i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ *
        |eqFlow Q o d (F - z) i| ≤
      2 * lam * ℓ * ∑ i : Link Q, w i := by
  have hz_sim := ((mem_feasiblePathPrefs_iff Q (fun e ↦ linkCapacity (φ e)) o d lam z).1 hz).1
  have hF_nn : ∀ γ, 0 ≤ F γ := ((mem_pathSimplex_iff Q o d lam F).1 hF).1
  have hz_nn : ∀ γ, 0 ≤ z γ := ((mem_pathSimplex_iff Q o d lam z).1 hz_sim).1
  have hlam : 0 ≤ lam := ((mem_pathSimplex_iff Q o d lam F).1 hF).2 ▸
    Finset.sum_nonneg fun γ _ ↦ hF_nn γ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinv_pos : 0 < (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ :=
    inv_pos.2 (derivWithin_pos_of_isFlowDensity (eqDensity_nonneg hz i))
  have habs_le : |eqFlow Q o d (F - z) i| ≤ 2 * lam := by
    rw [map_sub, PiLp.sub_apply]
    exact abs_sub_le_iff.2 ⟨by linarith [eqFlow_le_lam hF i, eqFlow_nonneg hz_nn i],
      by linarith [eqFlow_le_lam hz_sim i, eqFlow_nonneg hF_nn i]⟩
  calc w i * (derivWithin (φ i) (Set.Ici 0) (eqDensity φ o d z i))⁻¹ * |eqFlow Q o d (F - z) i|
      ≤ w i * ℓ * (2 * lam) := mul_le_mul (mul_le_mul_of_nonneg_left (hℓ i) (hw i)) habs_le
        (abs_nonneg _) (mul_nonneg (hw i) (hinv_pos.le.trans (hℓ i)))
    _ = 2 * lam * ℓ * w i := by ring

end TrajectoryIntegral

end Papers.arxiv_1902_00946
