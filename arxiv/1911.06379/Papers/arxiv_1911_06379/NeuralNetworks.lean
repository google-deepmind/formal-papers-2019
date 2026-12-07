module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa, Mauricio
   Delbracio, Pablo Musé, Pauline Tan, "Solving Inverse Problems by Joint Posterior Maximization
   with a VAE Prior", arXiv:1911.06379, https://arxiv.org/abs/1911.06379v1. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mario González, Andrés Almansa,
Mauricio Delbracio, Pablo Musé, and Pauline Tan, "Solving Inverse Problems by Joint Posterior
Maximization with a VAE Prior", arXiv:1911.06379 (v1), https://arxiv.org/abs/1911.06379v1.
Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ActivationLipschitz
public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Multilayer Neural Networks and Lipschitz Activation Functions

This module formalizes the neural network framework and activation function properties used in
Section 2, Section 3.1, and Appendix A (`newdemo.tex` lines 40–57, `body.tex` lines 183, 277–286)
of Mario González, Andrés Almansa, Mauricio Delbracio, Pablo Musé, and Pauline Tan,
*"Solving Inverse Problems by Joint Posterior Maximization with a VAE Prior"*
(`arXiv:1911.06379v1`).

We reuse the canonical `PaperLib` activation functions and componentwise map:
* `Real.relu` (`PaperLib.Analysis.Approximation.BarronRidge`),
* `Real.elu` and `EuclideanSpace.compMap`
  (`PaperLib.Analysis.Approximation.ActivationLipschitz`),

and prove the paper-specific results in `namespace Papers.arxiv_1911_06379`:
1. Non-differentiability of `Real.relu` at `0` (`not_differentiableAt_relu_zero`).
2. Regularity and `1`-Lipschitz continuity of `eluOne := Real.elu 1` (`hasDerivAt_eluOne`,
   `differentiable_eluOne`, `deriv_eluOne`, `contDiff_eluOne`, `lipschitzWith_eluOne`).
3. Continuity and `C¹` smoothness of `EuclideanSpace.compMap ρ` (`continuous_compMap`,
   `contDiff_compMap`).
4. Inductive feedforward multilayer networks `MultilayerNetwork ρ d₁ d₂`, **Property 1**
   (`lipschitz-nn`, `MultilayerNetwork.exists_norm_eval_le`,
   `MultilayerNetwork.exists_norm_eval_le_eluOne`, `MultilayerNetwork.exists_norm_eval_le_relu`),
   together with the counterexample `property1_counterexample_without_map_zero` showing that the
   tacit hypothesis `ρ 0 = 0` is strictly necessary in Property 1.
5. The Section 3.1 MNIST 4-layer-width encoder and decoder architectures (`784 → 500 → 500 → 24`,
   `784 → 500 → 500 → 12`, and `12 → 500 → 500 → 784`, `body.tex` lines 277–286).

## Source correspondence

* Appendix A (`newdemo.tex` lines 40–50), Property 1 (`lipschitz-nn`) ↔
  `Papers.arxiv_1911_06379.MultilayerNetwork`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.norm_eval_sub_le`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.norm_eval_le`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.exists_norm_eval_le`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.exists_norm_eval_le_eluOne`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.exists_norm_eval_le_relu`,
  `Papers.arxiv_1911_06379.MultilayerNetwork.isBounded_image_eval`.
* Appendix A (`newdemo.tex` lines 52–56) and Section 2.2.2 (`body.tex` line 183) ↔
  `Papers.arxiv_1911_06379.not_differentiableAt_relu_zero`,
  `Papers.arxiv_1911_06379.eluOne`, `Papers.arxiv_1911_06379.contDiff_eluOne`,
  `Papers.arxiv_1911_06379.lipschitzWith_eluOne`.
* Section 3.1 (`body.tex` lines 277–286) ↔
  `Papers.arxiv_1911_06379.mkThreeTransitionNetwork`,
  `Papers.arxiv_1911_06379.mnistEncoderNetwork`,
  `Papers.arxiv_1911_06379.mnistMeanEncoderNetwork`,
  `Papers.arxiv_1911_06379.mnistDecoderNetwork`.

## Formalization Notes

* Property 1 (`lipschitz-nn`, `newdemo.tex:46–50`) omits the hypothesis `ρ(0) = 0`
  (which holds for both ELU and ReLU); see
  `Papers.arxiv_1911_06379.property1_counterexample_without_map_zero` and
  `README.md#formalization-notes`.
-/

public section

open scoped NNReal Topology
open Filter Set

namespace Papers.arxiv_1911_06379

/-! ### Scalar activation regularity: ReLU at `0` and ELU (`α = 1`) -/

/-- The ReLU activation function `Real.relu` is not differentiable at `0`
(`newdemo.tex` line 55). -/
theorem not_differentiableAt_relu_zero : ¬ DifferentiableAt ℝ Real.relu 0 := by
  intro h
  have h_right : HasDerivWithinAt Real.relu 1 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hx ↦ Real.relu_of_nonneg hx) Real.relu_zero
  have h_left : HasDerivWithinAt Real.relu 0 (Iic (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hx ↦ Real.relu_of_nonpos hx) Real.relu_zero
  have hd_right : 1 = deriv Real.relu 0 :=
    (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv (Ici (0 : ℝ))
      h_right h.hasDerivAt.hasDerivWithinAt
  have hd_left : 0 = deriv Real.relu 0 :=
    (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv (Iic (0 : ℝ))
      h_left h.hasDerivAt.hasDerivWithinAt
  linarith

/-- The Exponential Linear Unit (ELU) with parameter `α = 1` (`Real.elu 1`),
from Section 2.2.2 (`body.tex` line 183) and Appendix A (`newdemo.tex` line 54). -/
@[expose] noncomputable def eluOne (t : ℝ) : ℝ := Real.elu 1 t

/-- Definitional unfolding of `eluOne`. -/
theorem eluOne_def (t : ℝ) : eluOne t = Real.elu 1 t := rfl

/-- `eluOne` vanishes at `0`. -/
@[simp]
theorem eluOne_zero : eluOne 0 = 0 := by
  rw [eluOne_def, Real.elu_zero]

/-- On `[0, ∞)`, `eluOne` coincides with the identity. -/
theorem eluOne_of_nonneg {t : ℝ} (ht : 0 ≤ t) : eluOne t = t := by
  rw [eluOne_def, Real.elu_of_nonneg ht]

/-- On `(-∞, 0)`, `eluOne` is given by `t ↦ exp t - 1`. -/
theorem eluOne_of_neg {t : ℝ} (ht : t < 0) : eluOne t = Real.exp t - 1 := by
  rw [eluOne_def, Real.elu_of_neg ht, one_mul]

/-- On `(-∞, 0]`, `eluOne` agrees with `t ↦ exp t - 1`. -/
theorem eluOne_of_nonpos {t : ℝ} (ht : t ≤ 0) : eluOne t = Real.exp t - 1 := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · exact eluOne_of_neg hlt

/-- The ELU activation function `eluOne` (`α = 1`) is continuous on `ℝ`. -/
theorem continuous_eluOne : Continuous eluOne :=
  (Real.lipschitzWith_one_elu zero_le_one le_rfl).continuous

/-- The ELU activation `eluOne` (`α = 1`) has derivative `1` for `t ≥ 0` and `exp t` for `t < 0`,
matching smoothly at `t = 0` (`body.tex` line 183). -/
theorem hasDerivAt_eluOne (t : ℝ) :
    HasDerivAt eluOne (if 0 ≤ t then 1 else Real.exp t) t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · have hpos : (if 0 ≤ t then (1 : ℝ) else Real.exp t) = 1 := by
      simp [le_of_lt ht]
    rw [hpos]
    refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact eluOne_of_nonneg (le_of_lt hx)
  · simp only [le_refl, ↓reduceIte]
    have h_right : HasDerivWithinAt eluOne 1 (Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
        (fun _ hx ↦ eluOne_of_nonneg hx) eluOne_zero
    have h_exp : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) 1 0 := by
      simpa [Real.exp_zero] using (Real.hasDerivAt_exp (0 : ℝ)).sub_const (1 : ℝ)
    have h_left : HasDerivWithinAt eluOne 1 (Iic (0 : ℝ)) 0 :=
      h_exp.hasDerivWithinAt.congr (fun _ hx ↦ eluOne_of_nonpos hx) (by simp)
    have h_union : HasDerivWithinAt eluOne 1 (Ici (0 : ℝ) ∪ Iic (0 : ℝ)) 0 :=
      h_right.union h_left
    have h_univ : Ici (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
      ext x
      simp only [mem_union, mem_Ici, mem_Iic, mem_univ, iff_true]
      exact le_total 0 x
    rw [h_univ, hasDerivWithinAt_univ] at h_union
    exact h_union
  · have hneg : (if 0 ≤ t then (1 : ℝ) else Real.exp t) = Real.exp t := by
      simp [not_le.mpr ht]
    rw [hneg]
    refine ((Real.hasDerivAt_exp t).sub_const (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact eluOne_of_neg hx

/-- The ELU activation function `eluOne` is differentiable everywhere on `ℝ`. -/
theorem differentiable_eluOne : Differentiable ℝ eluOne :=
  fun t ↦ (hasDerivAt_eluOne t).differentiableAt

/-- Explicit formula for the derivative of `eluOne`. -/
theorem deriv_eluOne (t : ℝ) : deriv eluOne t = if 0 ≤ t then 1 else Real.exp t :=
  (hasDerivAt_eluOne t).deriv

/-- The ELU activation function `eluOne` (`α = 1`) is continuously differentiable (`C¹`) on `ℝ`
(`newdemo.tex` line 54, `body.tex` line 183). -/
theorem contDiff_eluOne : ContDiff ℝ 1 eluOne := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_eluOne, ?_⟩
  have h_eq : deriv eluOne = fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else Real.exp t :=
    funext deriv_eluOne
  rw [h_eq]
  refine Continuous.if_le continuous_const Real.continuous_exp
    continuous_const continuous_id ?_
  intro x hx
  subst hx
  simp

/-- The ELU activation function `eluOne` is `1`-Lipschitz (`LipschitzWith 1 eluOne`). -/
theorem lipschitzWith_eluOne : LipschitzWith 1 eluOne := by
  have h : eluOne = Real.elu 1 := funext eluOne_def
  rw [h]
  exact Real.lipschitzWith_one_elu zero_le_one le_rfl

/-! ### Componentwise continuity and `C¹` smoothness on `EuclideanSpace` -/

/-- Componentwise activation `EuclideanSpace.compMap ρ` is continuous when `ρ` is continuous. -/
theorem continuous_compMap {ρ : ℝ → ℝ} (hρ : Continuous ρ) (d : ℕ) :
    Continuous (EuclideanSpace.compMap ρ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have h_pi : Continuous (fun (x : Fin d → ℝ) (i : Fin d) ↦ ρ (x i)) :=
    continuous_pi fun i ↦ hρ.comp (continuous_apply i)
  exact e.symm.continuous.comp (h_pi.comp e.continuous)

/-- Componentwise activation `EuclideanSpace.compMap ρ` is `C¹` (`ContDiff ℝ 1`) when `ρ` is `C¹`.
-/
theorem contDiff_compMap {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (d : ℕ) :
    ContDiff ℝ 1 (EuclideanSpace.compMap ρ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have h_pi : ContDiff ℝ 1 (fun (x : Fin d → ℝ) (i : Fin d) ↦ ρ (x i)) :=
    contDiff_pi.mpr fun i ↦ hρ.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)
  exact e.symm.contDiff.comp (h_pi.comp e.contDiff)

/-! ### Feedforward multilayer neural networks and Property 1 -/

/-- Inductive representation of a finite-depth feedforward multilayer neural network with scalar
activation `ρ : ℝ → ℝ` mapping `EuclideanSpace ℝ (Fin d₁)` to `EuclideanSpace ℝ (Fin d₂)`
(`newdemo.tex` lines 40–43). Each layer consists of a continuous linear operator `W` followed by
the componentwise activation `EuclideanSpace.compMap ρ`. -/
inductive MultilayerNetwork (ρ : ℝ → ℝ) : ℕ → ℕ → Type
  | nil (d : ℕ) : MultilayerNetwork ρ d d
  | layer {d₁ d₂ d₃ : ℕ}
      (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
      (rest : MultilayerNetwork ρ d₂ d₃) : MultilayerNetwork ρ d₁ d₃

namespace MultilayerNetwork

/-- The number of layers in a multilayer neural network. -/
@[expose] def numLayers {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} : MultilayerNetwork ρ d₁ d₂ → ℕ
  | .nil _ => 0
  | .layer _ rest => rest.numLayers + 1

@[simp]
theorem numLayers_nil {ρ : ℝ → ℝ} (d : ℕ) :
    (MultilayerNetwork.nil (ρ := ρ) d).numLayers = 0 := rfl

@[simp]
theorem numLayers_layer {ρ : ℝ → ℝ} {d₁ d₂ d₃ : ℕ}
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (rest : MultilayerNetwork ρ d₂ d₃) :
    (MultilayerNetwork.layer W rest).numLayers = rest.numLayers + 1 := rfl

/-- Forward evaluation of a multilayer neural network on an input vector
`u : EuclideanSpace ℝ (Fin d₁)`. -/
@[expose] def eval {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} :
    MultilayerNetwork ρ d₁ d₂ → EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂)
  | .nil _, u => u
  | .layer W rest, u => rest.eval (EuclideanSpace.compMap ρ (W u))

@[simp]
theorem eval_nil {ρ : ℝ → ℝ} (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (MultilayerNetwork.nil (ρ := ρ) d).eval u = u := rfl

@[simp]
theorem eval_layer {ρ : ℝ → ℝ} {d₁ d₂ d₃ : ℕ}
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (rest : MultilayerNetwork ρ d₂ d₃) (u : EuclideanSpace ℝ (Fin d₁)) :
    (MultilayerNetwork.layer W rest).eval u = rest.eval (EuclideanSpace.compMap ρ (W u)) := rfl

/-- Explicit Lipschitz constant bound `C_θ = ∏_k (L ‖W_k‖)` for a multilayer neural network whose
activation function `ρ` is `L`-Lipschitz (`newdemo.tex` lines 46–50). -/
@[expose] noncomputable def lipBound {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} (L : ℝ) :
    MultilayerNetwork ρ d₁ d₂ → ℝ
  | .nil _ => 1
  | .layer W rest => (L * ‖W‖) * rest.lipBound L

@[simp]
theorem lipBound_nil {ρ : ℝ → ℝ} (L : ℝ) (d : ℕ) :
    (MultilayerNetwork.nil (ρ := ρ) d).lipBound L = 1 := rfl

@[simp]
theorem lipBound_layer {ρ : ℝ → ℝ} {d₁ d₂ d₃ : ℕ} (L : ℝ)
    (W : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (rest : MultilayerNetwork ρ d₂ d₃) :
    (MultilayerNetwork.layer W rest).lipBound L = (L * ‖W‖) * rest.lipBound L := rfl

/-- The Lipschitz constant bound `net.lipBound L` is nonnegative whenever `0 ≤ L`. -/
theorem lipBound_nonneg {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (net : MultilayerNetwork ρ d₁ d₂) : 0 ≤ net.lipBound L := by
  induction net with
  | nil _ => exact zero_le_one
  | layer W rest ih =>
    simp only [lipBound_layer]
    exact mul_nonneg (mul_nonneg hL (norm_nonneg W)) ih

/-- A multilayer neural network composed of continuous linear operators and an `L`-Lipschitz
activation `ρ` is globally Lipschitz with constant `net.lipBound L`. -/
theorem norm_eval_sub_le {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ≥0} (hLip : LipschitzWith L ρ)
    (net : MultilayerNetwork ρ d₁ d₂) (u v : EuclideanSpace ℝ (Fin d₁)) :
    ‖net.eval u - net.eval v‖ ≤ net.lipBound (L : ℝ) * ‖u - v‖ := by
  induction net with
  | nil _ => simp
  | layer W rest ih =>
    simp only [eval_layer, lipBound_layer]
    have h_rest := ih (EuclideanSpace.compMap ρ (W u)) (EuclideanSpace.compMap ρ (W v))
    have h_act :
        ‖EuclideanSpace.compMap ρ (W u) - EuclideanSpace.compMap ρ (W v)‖ ≤
          (L : ℝ) * ‖W u - W v‖ := by
      simpa [dist_eq_norm] using (EuclideanSpace.lipschitzWith_compMap hLip).dist_le_mul (W u) (W v)
    have h_W : ‖W u - W v‖ ≤ ‖W‖ * ‖u - v‖ := by
      rw [← map_sub]
      exact W.le_opNorm (u - v)
    calc ‖rest.eval (EuclideanSpace.compMap ρ (W u)) -
            rest.eval (EuclideanSpace.compMap ρ (W v))‖
        ≤ rest.lipBound (L : ℝ) *
            ‖EuclideanSpace.compMap ρ (W u) - EuclideanSpace.compMap ρ (W v)‖ := h_rest
      _ ≤ rest.lipBound (L : ℝ) * ((L : ℝ) * ‖W u - W v‖) :=
          mul_le_mul_of_nonneg_left h_act (rest.lipBound_nonneg L.coe_nonneg)
      _ ≤ rest.lipBound (L : ℝ) * ((L : ℝ) * (‖W‖ * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_W L.coe_nonneg) (rest.lipBound_nonneg L.coe_nonneg)
      _ = (L : ℝ) * ‖W‖ * rest.lipBound (L : ℝ) * ‖u - v‖ := by ring

/-- Every multilayer neural network with an `L`-Lipschitz activation function is globally
Lipschitz (`∃ C : ℝ≥0, LipschitzWith C net.eval`). -/
theorem lipschitzWith_eval {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ≥0} (hLip : LipschitzWith L ρ)
    (net : MultilayerNetwork ρ d₁ d₂) :
    ∃ C : ℝ≥0, LipschitzWith C net.eval := by
  refine ⟨⟨net.lipBound L, net.lipBound_nonneg L.coe_nonneg⟩, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact net.norm_eval_sub_le hLip u v

/-- If the activation function satisfies `ρ 0 = 0`, then `net.eval 0 = 0`. -/
@[simp]
theorem eval_zero {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} (hρ0 : ρ 0 = 0)
    (net : MultilayerNetwork ρ d₁ d₂) : net.eval 0 = 0 := by
  induction net with
  | nil _ => rfl
  | layer W rest ih =>
    simp [map_zero, EuclideanSpace.compMap_zero_of_map_zero hρ0, ih]

/-- Quantitative form of Property 1 (`lipschitz-nn`, `newdemo.tex` lines 46–50): for any
multilayer neural network `net` whose activation `ρ` is `L`-Lipschitz and satisfies `ρ 0 = 0`,
`‖net.eval u‖ ≤ net.lipBound L * ‖u‖` for all `u`. -/
theorem norm_eval_le {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ≥0} (hLip : LipschitzWith L ρ)
    (hρ0 : ρ 0 = 0) (net : MultilayerNetwork ρ d₁ d₂) (u : EuclideanSpace ℝ (Fin d₁)) :
    ‖net.eval u‖ ≤ net.lipBound (L : ℝ) * ‖u‖ := by
  have h := net.norm_eval_sub_le hLip u 0
  simpa [net.eval_zero hρ0] using h

/-- **Property 1** (`lipschitz-nn`, `newdemo.tex` lines 46–50): for any multilayer neural
network `net` composed of linear operators and a componentwise `L`-Lipschitz activation function
`ρ` with `ρ 0 = 0`, there exists a constant `C ≥ 0` such that `‖net.eval u‖ ≤ C * ‖u‖` for all
`u`. -/
theorem exists_norm_eval_le {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ≥0} (hLip : LipschitzWith L ρ)
    (hρ0 : ρ 0 = 0) (net : MultilayerNetwork ρ d₁ d₂) :
    ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin d₁), ‖net.eval u‖ ≤ C * ‖u‖ :=
  ⟨net.lipBound (L : ℝ), net.lipBound_nonneg L.coe_nonneg, net.norm_eval_le hLip hρ0⟩

/-- Specialization of Property 1 to multilayer neural networks with the
ELU (`α = 1`) activation function `eluOne`. -/
theorem exists_norm_eval_le_eluOne {d₁ d₂ : ℕ} (net : MultilayerNetwork eluOne d₁ d₂) :
    ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin d₁), ‖net.eval u‖ ≤ C * ‖u‖ :=
  net.exists_norm_eval_le lipschitzWith_eluOne eluOne_zero

/-- Specialization of Property 1 to multilayer neural networks with the
canonical ReLU activation function `Real.relu`. -/
theorem exists_norm_eval_le_relu {d₁ d₂ : ℕ} (net : MultilayerNetwork Real.relu d₁ d₂) :
    ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin d₁), ‖net.eval u‖ ≤ C * ‖u‖ :=
  net.exists_norm_eval_le Real.lipschitzWith_relu Real.relu_zero

/-- A multilayer neural network with an `L`-Lipschitz activation maps bounded sets to bounded sets
(Lemma 3 background, `newdemo.tex` line 94). -/
theorem isBounded_image_eval {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} {L : ℝ≥0} (hLip : LipschitzWith L ρ)
    (net : MultilayerNetwork ρ d₁ d₂) {s : Set (EuclideanSpace ℝ (Fin d₁))}
    (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (net.eval '' s) := by
  rcases net.lipschitzWith_eval hLip with ⟨C, hC⟩
  exact hC.isBounded_image hs

/-- Forward evaluation of a multilayer neural network is continuous whenever the scalar activation
`ρ` is continuous (`newdemo.tex` lines 68, 79). -/
theorem continuous_eval {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} (hρ : Continuous ρ)
    (net : MultilayerNetwork ρ d₁ d₂) :
    Continuous net.eval := by
  induction net with
  | nil _ => exact continuous_id
  | layer W rest ih =>
    exact ih.comp ((continuous_compMap hρ _).comp W.continuous)

/-- Forward evaluation of a multilayer neural network is continuously differentiable (`C¹`,
`ContDiff ℝ 1`) whenever the scalar activation `ρ` is `C¹` (`newdemo.tex` lines 65, 68). -/
theorem contDiff_eval {ρ : ℝ → ℝ} {d₁ d₂ : ℕ} (hρ : ContDiff ℝ 1 ρ)
    (net : MultilayerNetwork ρ d₁ d₂) :
    ContDiff ℝ 1 net.eval := by
  induction net with
  | nil _ => exact contDiff_id
  | layer W rest ih =>
    exact ih.comp ((contDiff_compMap hρ _).comp W.contDiff)

/-- Every multilayer neural network with the ELU (`α = 1`) activation `eluOne` is continuously
differentiable (`C¹`, `ContDiff ℝ 1`) (`newdemo.tex` lines 54, 65, `body.tex` line 183). -/
theorem contDiff_eval_eluOne {d₁ d₂ : ℕ} (net : MultilayerNetwork eluOne d₁ d₂) :
    ContDiff ℝ 1 net.eval :=
  net.contDiff_eval contDiff_eluOne

end MultilayerNetwork

/-- **Counterexample for Property 1 without `ρ(0) = 0`** (`lipschitz-nn`,
`newdemo.tex` lines 46–50): dropping the tacit assumption `ρ(0) = 0`, the `1`-Lipschitz activation
`ρ t = t + 1` (`0 < L = 1 < ∞`) gives a `1`-layer network on `EuclideanSpace ℝ (Fin 1)` for which
no constant `C : ℝ` satisfies `∀ u, ‖net.eval u‖ ≤ C * ‖u‖`. -/
theorem property1_counterexample_without_map_zero :
    let ρ : ℝ → ℝ := fun t ↦ t + 1
    LipschitzWith 1 ρ ∧
      ∃ net : MultilayerNetwork ρ 1 1,
        net.numLayers = 1 ∧
        ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin 1), ‖net.eval u‖ ≤ C * ‖u‖ := by
  intro ρ
  refine ⟨LipschitzWith.of_dist_le_mul fun s t ↦ by simp [ρ, Real.dist_eq],
    MultilayerNetwork.layer (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (.nil 1),
    rfl, ?_⟩
  rintro ⟨C, hC⟩
  have h0 := hC 0
  have heval0 :
      (MultilayerNetwork.layer (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        (.nil (ρ := ρ) 1)).eval 0 = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i
    simp [ρ]
  have hnorm0 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  rw [heval0, hnorm0, norm_zero, mul_zero] at h0
  linarith

/-! ### Section 3.1 MNIST 4-layer-width VAE architectures (`body.tex` lines 277–286) -/

/-- Constructor for a 4-layer-width (3-transition) feedforward neural network with layer sizes
`d₀ → d₁ → d₂ → d₃` (`body.tex` lines 279, 284). -/
@[expose] def mkThreeTransitionNetwork (ρ : ℝ → ℝ) {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin d₀) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (W₂ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (W₃ : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃)) :
    MultilayerNetwork ρ d₀ d₃ :=
  .layer W₁ (.layer W₂ (.layer W₃ (.nil d₃)))

theorem mkThreeTransitionNetwork_def (ρ : ℝ → ℝ) {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin d₀) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (W₂ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (W₃ : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃)) :
    mkThreeTransitionNetwork ρ W₁ W₂ W₃ = .layer W₁ (.layer W₂ (.layer W₃ (.nil d₃))) := rfl

@[simp]
theorem numLayers_mkThreeTransitionNetwork (ρ : ℝ → ℝ) {d₀ d₁ d₂ d₃ : ℕ}
    (W₁ : EuclideanSpace ℝ (Fin d₀) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (W₂ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (W₃ : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃)) :
    (mkThreeTransitionNetwork ρ W₁ W₂ W₃).numLayers = 3 := by
  rw [mkThreeTransitionNetwork_def]
  simp

/-- The Section 3.1 MNIST ELU stochastic encoder architecture (`body.tex` lines 277–280),
with displayed layer dimensions `784 → 500 → 500 → (12 + 12)` producing the `12`-dimensional
latent mean and `12`-dimensional diagonal covariance parameters. -/
@[expose] noncomputable def mnistEncoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :
    MultilayerNetwork eluOne 784 24 :=
  mkThreeTransitionNetwork eluOne W₁ W₂ W₃

theorem mnistEncoderNetwork_def
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :
    mnistEncoderNetwork W₁ W₂ W₃ = mkThreeTransitionNetwork eluOne W₁ W₂ W₃ := rfl

/-- The Section 3.1 MNIST ELU encoder mean-branch sub-network (`784 → 500 → 500 → 12`,
`body.tex` lines 277–280). -/
@[expose] noncomputable def mnistMeanEncoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 12)) :
    MultilayerNetwork eluOne 784 12 :=
  mkThreeTransitionNetwork eluOne W₁ W₂ W₃

theorem mnistMeanEncoderNetwork_def
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 12)) :
    mnistMeanEncoderNetwork W₁ W₂ W₃ = mkThreeTransitionNetwork eluOne W₁ W₂ W₃ := rfl

/-- The Section 3.1 MNIST ELU stochastic decoder architecture (`body.tex` lines 282–285),
with displayed layer dimensions `12 → 500 → 500 → 784` mapping a `12`-dimensional latent vector
to the `784`-dimensional image mean. -/
@[expose] noncomputable def mnistDecoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784)) :
    MultilayerNetwork eluOne 12 784 :=
  mkThreeTransitionNetwork eluOne W₁ W₂ W₃

theorem mnistDecoderNetwork_def
    (W₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784)) :
    mnistDecoderNetwork W₁ W₂ W₃ = mkThreeTransitionNetwork eluOne W₁ W₂ W₃ := rfl

/-- The Section 3.1 MNIST ELU encoder network is continuously differentiable (`C¹`) and satisfies
Property 1. -/
theorem contDiff_and_lip_mnistEncoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :
    (mnistEncoderNetwork W₁ W₂ W₃).numLayers = 3 ∧
      ContDiff ℝ 1 (mnistEncoderNetwork W₁ W₂ W₃).eval ∧
      ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin 784),
        ‖(mnistEncoderNetwork W₁ W₂ W₃).eval u‖ ≤ C * ‖u‖ :=
  ⟨by rw [mnistEncoderNetwork_def, numLayers_mkThreeTransitionNetwork],
    (mnistEncoderNetwork W₁ W₂ W₃).contDiff_eval_eluOne,
    (mnistEncoderNetwork W₁ W₂ W₃).exists_norm_eval_le_eluOne⟩

/-- The Section 3.1 MNIST ELU mean-encoder sub-network is continuously differentiable (`C¹`) and
satisfies Property 1. -/
theorem contDiff_and_lip_mnistMeanEncoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 784) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 12)) :
    (mnistMeanEncoderNetwork W₁ W₂ W₃).numLayers = 3 ∧
      ContDiff ℝ 1 (mnistMeanEncoderNetwork W₁ W₂ W₃).eval ∧
      ∃ C ≥ 0, ∀ u : EuclideanSpace ℝ (Fin 784),
        ‖(mnistMeanEncoderNetwork W₁ W₂ W₃).eval u‖ ≤ C * ‖u‖ :=
  ⟨by rw [mnistMeanEncoderNetwork_def, numLayers_mkThreeTransitionNetwork],
    (mnistMeanEncoderNetwork W₁ W₂ W₃).contDiff_eval_eluOne,
    (mnistMeanEncoderNetwork W₁ W₂ W₃).exists_norm_eval_le_eluOne⟩

/-- The Section 3.1 MNIST ELU decoder network is continuously differentiable (`C¹`) and satisfies
Property 1. -/
theorem contDiff_and_lip_mnistDecoderNetwork
    (W₁ : EuclideanSpace ℝ (Fin 12) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₂ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 500))
    (W₃ : EuclideanSpace ℝ (Fin 500) →L[ℝ] EuclideanSpace ℝ (Fin 784)) :
    (mnistDecoderNetwork W₁ W₂ W₃).numLayers = 3 ∧
      ContDiff ℝ 1 (mnistDecoderNetwork W₁ W₂ W₃).eval ∧
      ∃ C ≥ 0, ∀ z : EuclideanSpace ℝ (Fin 12),
        ‖(mnistDecoderNetwork W₁ W₂ W₃).eval z‖ ≤ C * ‖z‖ :=
  ⟨by rw [mnistDecoderNetwork_def, numLayers_mkThreeTransitionNetwork],
    (mnistDecoderNetwork W₁ W₂ W₃).contDiff_eval_eluOne,
    (mnistDecoderNetwork W₁ W₂ W₃).exists_norm_eval_le_eluOne⟩

end Papers.arxiv_1911_06379
