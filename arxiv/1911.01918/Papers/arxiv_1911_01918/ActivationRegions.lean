module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hu Qiang, Gao Feifei, Zhang Hao, Jin Shi,
   Li Geoffrey Ye, "Deep Learning for MIMO Channel Estimation: Interpretation, Performance, and
   Comparison", arXiv:1911.01918 (v3), https://arxiv.org/abs/1911.01918. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import Papers.arxiv_1911_01918.Defs

/-!
# ReLU DNN Architecture, Activation Regions, Piecewise Linearity, and Risk Decompositions

This module formalizes Section 3.1–3.2 (`\eqref{network1}`–`\eqref{network}`, Remark
`\ref{remark1}`), the approximation/generalization risk decompositions (`\eqref{decom}`–
`\eqref{decomp1}`), and the region-partitioned empirical trace formula (`\eqref{empirical1}`) of
`inference.tex` (`arXiv:1911.01918v3`).

## Source correspondence

From `inference.tex` (`arXiv:1911.01918v3`):

- `\eqref{network1}`: `dnnFun`, `layerOut`, `preAct`, `preAct_eq_eval_layerOut`.
- `\eqref{partition}`: `Pattern`, `hiddenSize`, `card_pattern_eq`, `linearRegion`, `activePatterns`,
  `card_activePatterns_le`, `iUnion_activePatterns_linearRegion`.
- `\eqref{hyperplane1}`, `\eqref{hyperplane}` (counterexample + repair): `diagMask`, `effWeight`,
  `upProd`, `upProdAt`, `equivWeight`, `equivBias`, `preAct_step_mem_linearRegion`,
  `hyperplane_repaired`, `hyperplane_literal_counterexample`.
- `\eqref{network}`, Remark `\ref{remark1}`: `regionWeight`, `regionBias`,
  `dnn_eq_affine_on_euclidLinearRegion`, `relu_dnn_piecewise_affine`.
- `\eqref{decom}`, `\eqref{decomp1}`: `mseLoss_sub_inf_decomp`,
  `mseLoss_inf_eq_approxError_add_mmse`.
- `\eqref{empirical1}`: `euclidDisjointRegion`, `regionSampleIdx`,
  `empiricalLoss_eq_sum_region_trace`.

## Formalization notes

- Eq. (12) (`inference.tex:198`) writes `(\prod_{p=0}^j \tilde{W}_{j+1-p}) b_{i-1-j}`
  for the bias expansion, which depends on `j + 1 - p` instead of `i - p` and evaluates to
  `3 ≠ 4` even on a scalar `[1, 1, 1, 1]` network (`hyperplane_literal_counterexample`). The
  repaired product is `\prod_{p=0}^j \tilde{W}_{i-p}` (`upProdAt c pat (i - j) (i + 1)`), with
  left-to-right matrix product `\tilde{W}_i ⋯ \tilde{W}_0` (`equivWeight`).
-/

public section

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped BigOperators Matrix

namespace Papers.arxiv_1911_01918

section ArchitectureAndLayers

/-- Total number of hidden neurons `\bar{d} = \sum_{i=1}^l d_i` in an `ANN`
(`inference.tex:180`, correcting the index typo `\sum_{i=1}^l d_l` in `inference.tex:164`). -/
@[expose] def hiddenSize (Φ : ANN) : ℕ :=
  ∑ k : Fin Φ.hiddenLength, Φ.dimAt (k.val + 1)

lemma hiddenSize_def (Φ : ANN) :
    hiddenSize Φ = ∑ k : Fin Φ.hiddenLength, Φ.dimAt (k.val + 1) := rfl

/-- Hidden-layer width `\max\{d_1, \dots, d_l\}` of an `ANN` (`inference.tex:164`). -/
@[expose] def hiddenWidth (Φ : ANN) : ℕ :=
  Finset.univ.sup fun k : Fin Φ.hiddenLength ↦ Φ.dimAt (k.val + 1)

lemma hiddenWidth_def (Φ : ANN) :
    hiddenWidth Φ = Finset.univ.sup fun k : Fin Φ.hiddenLength ↦ Φ.dimAt (k.val + 1) := rfl

/-- Total number of hidden neurons `\bar{d}` of an `ANNChain`. -/
@[expose] def hiddenSizeChain {m n : ℕ} (c : ANNChain m n) : ℕ :=
  ∑ k : Fin c.hiddenLength, c.dimAt (k.val + 1)

lemma hiddenSizeChain_eq_hiddenSize (Φ : ANN) :
    hiddenSizeChain Φ.chain = hiddenSize Φ := rfl

/-- ReLU DNN estimator `\mathbf{f}_{\boldsymbol{\theta}} : \mathbb{R}^d \to \mathbb{R}^d`
realized by architecture template `Φ₀` with flat parameters `θ : Fin Φ₀.chain.paramCount → ℝ`
(`\eqref{network1}`). -/
@[expose] noncomputable def dnnFun {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d)
    (hout : Φ₀.outDim = d) (θ : Fin Φ₀.chain.paramCount → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (ANN.mk Φ₀.inDim Φ₀.outDim (Φ₀.chain.ofParams θ)).realizeEuclidVec relu hin hout x

lemma dnnFun_def {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (θ : Fin Φ₀.chain.paramCount → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dnnFun Φ₀ hin hout θ x =
      (ANN.mk Φ₀.inDim Φ₀.outDim (Φ₀.chain.ofParams θ)).realizeEuclidVec relu hin hout x :=
  rfl

/-- For fixed `θ`, `dnnFun Φ₀ hin hout θ` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_dnnFun {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (θ : Fin Φ₀.chain.paramCount → ℝ) : Continuous (dnnFun Φ₀ hin hout θ) :=
  (ANN.mk Φ₀.inDim Φ₀.outDim (Φ₀.chain.ofParams θ)).continuous_realizeEuclidVec
    continuous_relu hin hout

/-- For fixed `θ`, `dnnFun Φ₀ hin hout θ` is Borel measurable. -/
theorem measurable_dnnFun {d : ℕ} (Φ₀ : ANN) (hin : Φ₀.inDim = d) (hout : Φ₀.outDim = d)
    (θ : Fin Φ₀.chain.paramCount → ℝ) : Measurable (dnnFun Φ₀ hin hout θ) :=
  (continuous_dnnFun Φ₀ hin hout θ).measurable

/-- Post-activation vector `\tilde{\mathbf{x}}_i` entering layer `i` of `c : ANNChain m n`
with `\tilde{\mathbf{x}}_0 = \mathbf{x}` and
`\tilde{\mathbf{x}}_{i+1} = \varphi(\mathcal{A}_i(\tilde{\mathbf{x}}_i))`. -/
@[expose] def layerOut : {m n : ℕ} → (c : ANNChain m n) → (i : ℕ) → (Fin m → ℝ) →
    (Fin (c.dimAt i) → ℝ)
  | _, _, _, 0, x => x
  | _, _, ANNChain.single _, _ + 1, _ => 0
  | _, _, ANNChain.cons head tail, i + 1, x =>
      layerOut tail i (multidimAct relu (head.eval x))

/-- Pre-activation affine output `\mathcal{A}_i(\tilde{\mathbf{x}}_i)` at layer `i` of `c`. -/
@[expose] def preAct : {m n : ℕ} → (c : ANNChain m n) → (i : ℕ) → (Fin m → ℝ) →
    (Fin (c.dimAt (i + 1)) → ℝ)
  | _, _, ANNChain.single L, 0, x => L.eval x
  | _, _, ANNChain.single _, _ + 1, _ => 0
  | _, _, ANNChain.cons head _, 0, x => head.eval x
  | _, _, ANNChain.cons head tail, i + 1, x =>
      preAct tail i (multidimAct relu (head.eval x))

@[simp]
lemma layerOut_zero {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
    layerOut c 0 x = x := by
  cases c <;> rfl

@[simp]
lemma preAct_single_zero {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    preAct (ANNChain.single L) 0 x = L.eval x := rfl

@[simp]
lemma preAct_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (x : Fin m → ℝ) :
    preAct (ANNChain.cons head tail) 0 x = head.eval x := rfl

@[simp]
lemma preAct_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (i : ℕ) (x : Fin m → ℝ) :
    preAct (ANNChain.cons head tail) (i + 1) x =
      preAct tail i (multidimAct relu (head.eval x)) := rfl

private lemma preAct_cast {m n : ℕ} (c : ANNChain m n) {i j : ℕ} (h : i = j) (x : Fin m → ℝ) :
    preAct c i x = castVec (congrArg (fun k ↦ c.dimAt (k + 1)) h) (preAct c j x) := by
  subst h
  rfl

/-- At every layer `i`, `preAct c i x = (c.layerAt i).eval (layerOut c i x)`. -/
theorem preAct_eq_eval_layerOut :
    ∀ {m n : ℕ} (c : ANNChain m n) (i : ℕ) (x : Fin m → ℝ),
      preAct c i x = (c.layerAt i).eval (layerOut c i x)
  | _, _, ANNChain.single _, 0, _ => rfl
  | _, _, ANNChain.single _, _ + 1, _ => by
    simp [preAct, layerOut, ANNChain.layerAt, AffineLayer.eval_def]
  | _, _, ANNChain.cons _ _, 0, _ => rfl
  | _, _, ANNChain.cons head tail, i + 1, x =>
    preAct_eq_eval_layerOut tail i (multidimAct relu (head.eval x))

/-- For each hidden layer index `i < c.hiddenLength`, `layerOut c (i + 1) x` applies
coordinatewise ReLU to `preAct c i x`. -/
theorem layerOut_succ_eq_multidimAct :
    ∀ {m n : ℕ} (c : ANNChain m n) {i : ℕ} (_ : i < c.hiddenLength) (x : Fin m → ℝ),
      layerOut c (i + 1) x = multidimAct relu (preAct c i x)
  | _, _, ANNChain.single _, _, hi, _ => by
    simp at hi
  | _, _, ANNChain.cons head tail, 0, _, x => by
    change layerOut tail 0 (multidimAct relu (head.eval x)) =
      multidimAct relu (head.eval x)
    exact layerOut_zero tail _
  | _, _, ANNChain.cons head tail, i + 1, hi, x => by
    have hi' : i < tail.hiddenLength := by
      rw [ANNChain.hiddenLength_cons] at hi
      rw [ANNChain.hiddenLength_def]
      omega
    exact layerOut_succ_eq_multidimAct tail hi' (multidimAct relu (head.eval x))

/-- The final pre-activation `preAct c c.hiddenLength x` agrees with `c.realize relu x` up to
the output dimension equality `c.dimAt (c.hiddenLength + 1) = n`. -/
theorem preAct_hiddenLength_eq_realize :
    ∀ {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ),
      preAct c c.hiddenLength x =
        castVec (by rw [ANNChain.hiddenLength_def, Nat.sub_add_cancel c.one_le_length,
          c.dimAt_length]) (c.realize relu x)
  | _, _, ANNChain.single L, x => by
    rw [preAct_cast (ANNChain.single L) (ANNChain.hiddenLength_single L), preAct_single_zero,
      ANNChain.realize_single]
    ext i
    simp only [castVec_apply]
    rfl
  | _, _, ANNChain.cons head tail, x => by
    have ih := preAct_hiddenLength_eq_realize tail (multidimAct relu (head.eval x))
    have htail : tail.length = tail.hiddenLength + 1 := by
      rw [ANNChain.hiddenLength_def, Nat.sub_add_cancel tail.one_le_length]
    rw [preAct_cast (ANNChain.cons head tail) (ANNChain.hiddenLength_cons head tail),
      preAct_cast (ANNChain.cons head tail) htail, preAct_cons_succ, ih]
    ext i
    simp only [castVec_apply, ANNChain.realize_cons]
    rfl

/-- Every `preAct c i` is continuous on `Fin m → ℝ`. -/
theorem continuous_preAct :
    ∀ {m n : ℕ} (c : ANNChain m n) (i : ℕ), Continuous (preAct c i)
  | _, _, ANNChain.single L, 0 => L.continuous_eval
  | _, _, ANNChain.single _, _ + 1 => continuous_const
  | _, _, ANNChain.cons head _, 0 => head.continuous_eval
  | _, _, ANNChain.cons head tail, i + 1 =>
      (continuous_preAct tail i).comp
        ((continuous_multidimAct continuous_relu).comp head.continuous_eval)

end ArchitectureAndLayers

section ActivationRegions

/-- Hidden-layer ReLU activation pattern `\{0, 1\}^{\bar{d}}` for `c : ANNChain m n`. -/
abbrev Pattern {m n : ℕ} (c : ANNChain m n) : Type :=
  (k : Fin c.hiddenLength) → Fin (c.dimAt (k.val + 1)) → Bool

/-- Total number of binary patterns equals `2 ^ hiddenSizeChain c` (`|\mathcal{K}| \le 2^{\bar{d}}`,
`inference.tex:180`). -/
theorem card_pattern_eq {m n : ℕ} (c : ANNChain m n) :
    Fintype.card (Pattern c) = 2 ^ hiddenSizeChain c := by
  classical
  change Fintype.card ((k : Fin c.hiddenLength) → Fin (c.dimAt (k.val + 1)) → Bool) =
    2 ^ hiddenSizeChain c
  rw [Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hiddenSizeChain, Finset.prod_pow_eq_pow_sum]

/-- Closed polyhedral linear region `\mathcal{X}_k` corresponding to activation pattern `pat`.
Boundary hyperplanes `preAct = 0` belong to both `true` and `false` regions, matching footnote 2
of `inference.tex:180`. -/
def linearRegion {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) : Set (Fin m → ℝ) :=
  {x | ∀ (k : Fin c.hiddenLength) (j : Fin (c.dimAt (k.val + 1))),
    if pat k j then 0 ≤ preAct c k.val x j else preAct c k.val x j ≤ 0}

lemma mem_linearRegion_iff {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (x : Fin m → ℝ) :
    x ∈ linearRegion c pat ↔
      ∀ (k : Fin c.hiddenLength) (j : Fin (c.dimAt (k.val + 1))),
        if pat k j then 0 ≤ preAct c k.val x j else preAct c k.val x j ≤ 0 :=
  Iff.rfl

/-- Every `linearRegion c pat` is closed in `Fin m → ℝ`. -/
theorem isClosed_linearRegion {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) :
    IsClosed (linearRegion c pat) := by
  have hcont : ∀ (k : Fin c.hiddenLength) (j : Fin (c.dimAt (k.val + 1))),
      IsClosed {x : Fin m → ℝ |
        if pat k j then 0 ≤ preAct c k.val x j else preAct c k.val x j ≤ 0} := by
    intro k j
    have hj : Continuous fun x : Fin m → ℝ ↦ preAct c k.val x j :=
      (continuous_apply j).comp (continuous_preAct c k.val)
    cases h : pat k j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isClosed_le hj continuous_const
    · simp only [↓reduceIte]
      exact isClosed_le continuous_const hj
  simpa only [linearRegion, Set.ofPred_forall] using
    isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ hcont k j

/-- Euclidean linear region `\mathcal{X}_k \subseteq \mathbb{R}^d` for an `ANN`. -/
def euclidLinearRegion {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (pat : Pattern Φ.chain) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | castVec hin x.ofLp ∈ linearRegion Φ.chain pat}

lemma mem_euclidLinearRegion_iff {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (pat : Pattern Φ.chain) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ euclidLinearRegion Φ hin pat ↔ castVec hin x.ofLp ∈ linearRegion Φ.chain pat :=
  Iff.rfl

/-- Canonical realized activation pattern `activePatternOf c x` assigned to input `x`. -/
noncomputable def activePatternOf {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) : Pattern c :=
  fun k j ↦ decide (0 ≤ preAct c k.val x j)

theorem mem_linearRegion_activePatternOf {m n : ℕ} (c : ANNChain m n) (x : Fin m → ℝ) :
    x ∈ linearRegion c (activePatternOf c x) := by
  intro k j
  simp only [activePatternOf]
  by_cases h : 0 ≤ preAct c k.val x j
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
    exact le_of_not_ge h

/-- Disjoint partitioned region assigned to `pat` via `activePatternOf`. -/
def disjointRegion {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) : Set (Fin m → ℝ) :=
  {x | activePatternOf c x = pat}

/-- Euclidean disjoint partitioned region assigned to `pat`. -/
def euclidDisjointRegion {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (pat : Pattern Φ.chain) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | activePatternOf Φ.chain (castVec hin x.ofLp) = pat}

lemma mem_euclidDisjointRegion_iff {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (pat : Pattern Φ.chain) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ euclidDisjointRegion Φ hin pat ↔
      activePatternOf Φ.chain (castVec hin x.ofLp) = pat :=
  Iff.rfl

theorem disjointRegion_subset_linearRegion {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) :
    disjointRegion c pat ⊆ linearRegion c pat := by
  intro x hx
  change activePatternOf c x = pat at hx
  rw [← hx]
  exact mem_linearRegion_activePatternOf c x

theorem euclidDisjointRegion_subset_euclidLinearRegion {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (pat : Pattern Φ.chain) :
    euclidDisjointRegion Φ hin pat ⊆ euclidLinearRegion Φ hin pat :=
  fun _ hx ↦ disjointRegion_subset_linearRegion Φ.chain pat hx

/-- Finite set `\mathcal{K} \subseteq \{0, 1\}^{\bar{d}}` of all realized activation patterns
(`inference.tex:180`). -/
noncomputable def activePatterns {m n : ℕ} (c : ANNChain m n) : Finset (Pattern c) := by
  classical
  exact Finset.univ.filter fun pat : Pattern c ↦ (linearRegion c pat).Nonempty

/-- **Upper bound on active patterns** (`|\mathcal{K}| \le 2^{\bar{d}}`, `inference.tex:180`). -/
theorem card_activePatterns_le {m n : ℕ} (c : ANNChain m n) :
    (activePatterns c).card ≤ 2 ^ hiddenSizeChain c := by
  classical
  have hsub : activePatterns c ⊆ Finset.univ := Finset.filter_subset _ _
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_univ, card_pattern_eq])

/-- **Input space partition** (`\mathcal{X} = \bigcup_{k=1}^{K} \mathcal{X}_k`,
`\eqref{partition}`). -/
theorem iUnion_activePatterns_linearRegion {m n : ℕ} (c : ANNChain m n) :
    (⋃ pat ∈ activePatterns c, linearRegion c pat) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨activePatternOf c x, ?_, mem_linearRegion_activePatternOf c x⟩
  rw [activePatterns, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, ⟨x, mem_linearRegion_activePatternOf c x⟩⟩

/-- Euclidean input-space partition (`\eqref{partition}`) for `Φ : ANN`. -/
theorem iUnion_activePatterns_euclidLinearRegion {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) :
    (⋃ pat ∈ activePatterns Φ.chain, euclidLinearRegion Φ hin pat) = Set.univ := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨activePatternOf Φ.chain (castVec hin x.ofLp), ?_,
    mem_linearRegion_activePatternOf Φ.chain (castVec hin x.ofLp)⟩
  rw [activePatterns, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, ⟨castVec hin x.ofLp, mem_linearRegion_activePatternOf _ _⟩⟩

end ActivationRegions

section HyperplaneAndPiecewiseAffine

/-- Diagonal `0`-`1` mask `\mathbf{\Lambda}_i` at layer `i`: `\mathbf{\Lambda}_0 = \mathbf{I}`
and for `1 \le i \le l`, diagonal entries record the hidden-layer pattern (`inference.tex:196`). -/
noncomputable def diagMask {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (i : ℕ) :
    Matrix (Fin (c.dimAt i)) (Fin (c.dimAt i)) ℝ :=
  Matrix.diagonal fun j : Fin (c.dimAt i) ↦
    if h0 : i = 0 then 1
    else if hik : i - 1 < c.hiddenLength then
      if pat ⟨i - 1, hik⟩
          (j.cast (congrArg c.dimAt (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm)) then
        1
      else 0
    else 1

lemma diagMask_zero {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) :
    diagMask c pat 0 = 1 := by
  ext a b
  rw [diagMask, Matrix.diagonal_apply, Matrix.one_apply]
  simp

/-- Effective masked weight matrix `\tilde{\mathbf{W}}_i = \mathbf{W}_i \mathbf{\Lambda}_i`
(`inference.tex:196`). -/
noncomputable def effWeight {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (i : ℕ) :
    Matrix (Fin (c.dimAt (i + 1))) (Fin (c.dimAt i)) ℝ :=
  (c.layerAt i).weight * diagMask c pat i

lemma effWeight_zero {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) :
    effWeight c pat 0 = (c.layerAt 0).weight := by
  rw [effWeight, diagMask_zero, Matrix.mul_one]

/-- Layerwise recursion `\eqref{hyperplane1}` (`inference.tex:193-195`): for `x \in \mathcal{X}_k`,
`\mathcal{A}_0(\tilde{x}_0) = \tilde{W}_0 x + b_0` and
`\mathcal{A}_{i+1}(\tilde{x}_{i+1}) = \tilde{W}_{i+1} \mathcal{A}_i(\tilde{x}_i) + b_{i+1}`
when `i < c.hiddenLength`. -/
theorem preAct_step_mem_linearRegion {m n : ℕ} (c : ANNChain m n) (pat : Pattern c)
    {x : Fin m → ℝ} (hx : x ∈ linearRegion c pat) :
    preAct c 0 x = (effWeight c pat 0).mulVec x + (c.layerAt 0).bias ∧
      ∀ {i : ℕ}, i < c.hiddenLength →
        preAct c (i + 1) x = (effWeight c pat (i + 1)).mulVec (preAct c i x) +
          (c.layerAt (i + 1)).bias := by
  refine ⟨?_, ?_⟩
  · rw [effWeight_zero, preAct_eq_eval_layerOut, AffineLayer.eval_def, layerOut_zero]
  · intro i hi
    rw [preAct_eq_eval_layerOut, layerOut_succ_eq_multidimAct c hi, AffineLayer.eval_def,
      effWeight, ← Matrix.mulVec_mulVec]
    congr 1
    congr 1
    ext j
    have hact :
        (diagMask c pat (i + 1)).mulVec (preAct c i x) j =
          (if pat ⟨i, hi⟩ j then 1 else 0) * preAct c i x j := by
      simp [diagMask, hi, Matrix.mulVec_diagonal]
    have hmem := hx ⟨i, hi⟩ j
    rw [hact, multidimAct_apply]
    split_ifs at hmem ⊢
    · rw [one_mul, relu_eq_self_of_nonneg hmem]
    · rw [zero_mul, relu_eq_zero_of_nonpos hmem]

/-- Ordered effective weight product `\tilde{\mathbf{W}}_{a+\mathrm{len}-1} ⋯ \tilde{\mathbf{W}}_a`
from layer `a` up through `a + \mathrm{len} - 1`. -/
noncomputable def upProd {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (a : ℕ) :
    (len : ℕ) → Matrix (Fin (c.dimAt (a + len))) (Fin (c.dimAt a)) ℝ
  | 0 => 1
  | len + 1 => effWeight c pat (a + len) * upProd c pat a len

/-- Dimension-indexed effective weight product from `a` to `b` (`a ≤ b`). -/
noncomputable def upProdAt {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (a b : ℕ)
    (h : a ≤ b) : Matrix (Fin (c.dimAt b)) (Fin (c.dimAt a)) ℝ :=
  Matrix.reindex (finCongr (congrArg c.dimAt (Nat.add_sub_cancel' h))) (Equiv.refl _)
    (upProd c pat a (b - a))

private lemma upProdAt_eq_reindex_sub {m n : ℕ} (c : ANNChain m n) (pat : Pattern c)
    {a b d : ℕ} (h : a ≤ b) (hd : b - a = d) :
    upProdAt c pat a b h =
      Matrix.reindex (finCongr (congrArg c.dimAt (show a + d = b by omega)))
        (Equiv.refl _) (upProd c pat a d) := by
  subst hd
  rfl

private lemma upProdAt_add {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (a d : ℕ) :
    upProdAt c pat a (a + d) (Nat.le_add_right a d) = upProd c pat a d := by
  rw [upProdAt_eq_reindex_sub c pat (Nat.le_add_right a d) (Nat.add_sub_cancel_left a d)]
  ext i j
  rw [Matrix.reindex_apply]
  simp

lemma upProdAt_self {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (a : ℕ) :
    upProdAt c pat a a le_rfl = 1 := by
  have h0 : upProdAt c pat a a le_rfl = upProdAt c pat a (a + 0) (Nat.le_add_right a 0) := rfl
  rw [h0, upProdAt_add, upProd]

lemma upProdAt_succ {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) {a b : ℕ} (h : a ≤ b) :
    upProdAt c pat a (b + 1) (Nat.le_succ_of_le h) =
      effWeight c pat b * upProdAt c pat a b h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [upProdAt_add c pat a d]
  have hcast : upProdAt c pat a (a + d + 1) (Nat.le_succ_of_le (Nat.le_add_right a d)) =
      upProdAt c pat a (a + (d + 1)) (Nat.le_add_right a (d + 1)) := rfl
  rw [hcast, upProdAt_add c pat a (d + 1), upProd]

private lemma upProdAt_mulVec_castBias {m n : ℕ} (c : ANNChain m n) (pat : Pattern c)
    {k l b : ℕ} (hk : k ≤ b) (hkl : l + 1 = k) :
    (effWeight c pat b).mulVec
        ((upProdAt c pat k b hk).mulVec
          (castVec (congrArg c.dimAt hkl.symm) (c.layerAt l).bias)) =
      (upProdAt c pat k (b + 1) (Nat.le_succ_of_le hk)).mulVec
        (castVec (congrArg c.dimAt hkl.symm) (c.layerAt l).bias) := by
  rw [Matrix.mulVec_mulVec, ← upProdAt_succ c pat hk]

private lemma upProdAt_mulVec_castBias_congr {m n : ℕ} (c : ANNChain m n) (pat : Pattern c)
    {k k' l l' b : ℕ} (hk : k ≤ b) (hkl : l + 1 = k) (hk' : k' = k) (hl' : l' = l)
    (hk'' : k' ≤ b + 1) (hkl'' : l' + 1 = k') :
    (effWeight c pat b).mulVec
        ((upProdAt c pat k b hk).mulVec
          (castVec (congrArg c.dimAt hkl.symm) (c.layerAt l).bias)) =
      (upProdAt c pat k' (b + 1) hk'').mulVec
        (castVec (congrArg c.dimAt hkl''.symm) (c.layerAt l').bias) := by
  subst hk' hl'
  exact upProdAt_mulVec_castBias c pat hk hkl

/-- Repaired equivalent weight `\hat{\mathbf{W}}_i = \tilde{\mathbf{W}}_i ⋯ \tilde{\mathbf{W}}_0`
(`\eqref{hyperplane}`). -/
noncomputable def equivWeight {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (i : ℕ) :
    Matrix (Fin (c.dimAt (i + 1))) (Fin m) ℝ :=
  upProdAt c pat 0 (i + 1) (Nat.zero_le _)

/-- Repaired equivalent bias `\hat{\mathbf{b}}_i = \sum_{j=0}^{i-1} (\prod_{p=0}^j
\tilde{\mathbf{W}}_{i-p}) \mathbf{b}_{i-1-j} + \mathbf{b}_i` (`\eqref{hyperplane}`). -/
noncomputable def equivBias {m n : ℕ} (c : ANNChain m n) (pat : Pattern c) (i : ℕ) :
    Fin (c.dimAt (i + 1)) → ℝ :=
  (∑ j : Fin i,
    (upProdAt c pat (i - j.val) (i + 1) (by omega)).mulVec
      (castVec (by congr 1; omega) (c.layerAt (i - 1 - j.val)).bias)) +
    (c.layerAt i).bias

/-- **Repaired `\eqref{hyperplane}`**: for every `x \in \mathcal{X}_k` and every layer
`i ≤ c.hiddenLength`, `\mathcal{A}_i(\tilde{\mathbf{x}}_i) = \hat{\mathbf{W}}_i \mathbf{x} +
\hat{\mathbf{b}}_i`. -/
theorem hyperplane_repaired {m n : ℕ} (c : ANNChain m n) (pat : Pattern c)
    {x : Fin m → ℝ} (hx : x ∈ linearRegion c pat) :
    ∀ {i : ℕ}, i ≤ c.hiddenLength →
      preAct c i x = (equivWeight c pat i).mulVec x + equivBias c pat i := by
  intro i hi
  induction i with
  | zero =>
    have h0 := (preAct_step_mem_linearRegion c pat hx).1
    rw [h0]
    congr 1
    · unfold equivWeight
      rw [upProdAt_succ c pat (Nat.zero_le 0), upProdAt_self, Matrix.mul_one]
      rfl
    · simp [equivBias]
  | succ i ih =>
    have hi_lt : i < c.hiddenLength := Nat.lt_of_succ_le hi
    have ih' := ih (Nat.le_of_lt hi_lt)
    rw [(preAct_step_mem_linearRegion c pat hx).2 hi_lt, ih', Matrix.mulVec_add,
      Matrix.mulVec_mulVec]
    have hW : effWeight c pat (i + 1) * equivWeight c pat i = equivWeight c pat (i + 1) := by
      unfold equivWeight
      exact (upProdAt_succ c pat (Nat.zero_le (i + 1))).symm
    rw [hW, add_assoc (G := Fin (c.dimAt (i + 1 + 1)) → ℝ)]
    congr 1
    rw [equivBias, equivBias, Matrix.mulVec_add]
    congr 1
    rw [Fin.sum_univ_succ]
    have hcomm : ∀ (u v w z : Fin (c.dimAt (i + 1 + 1)) → ℝ),
        u = z → v = w → u + v = w + z := fun _ _ _ _ h1 h2 ↦ by subst h1 h2; exact add_comm _ _
    refine hcomm _ _ _ _ ?_ ?_
    · rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact upProdAt_mulVec_castBias_congr c pat (show i - j.val ≤ i + 1 by omega)
        (show i - 1 - j.val + 1 = i - j.val by omega)
        (by simp [Fin.val_succ])
        (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_succ]; omega)
    · have hst := upProdAt_mulVec_castBias_congr c pat (le_rfl : i + 1 ≤ i + 1) rfl
        (show i + 1 - (0 : Fin (i + 1)).val = i + 1 by simp)
        (show i + 1 - 1 - (0 : Fin (i + 1)).val = i by simp)
        (by simp) (by simp)
      rw [upProdAt_self, Matrix.one_mulVec, castVec_rfl] at hst
      exact hst

/-- Left-to-right ordered matrix product helper used to express literal `\eqref{hyperplane}`. -/
@[expose] def matProdLeft (f : ℕ → Matrix (Fin 1) (Fin 1) ℝ) :
    ℕ → Matrix (Fin 1) (Fin 1) ℝ
  | 0 => f 0
  | k + 1 => matProdLeft f k * f (k + 1)

/-- **Counterexample to literal `\eqref{hyperplane}` (`inference.tex:198`)**: on a scalar
`[1, 1, 1, 1]` network with all neurons active at `x = 0`, the literal bias term
`\tilde{W}_1 b_1 + \tilde{W}_2 \tilde{W}_1 b_0 + b_2` evaluates to `3`, whereas the actual
layer-2 output `\mathcal{A}_2(\tilde{x}_2)` (and `hyperplane_repaired`) is `4`. -/
theorem hyperplane_literal_counterexample :
    let W0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b0 : Fin 1 → ℝ := fun _ ↦ 1
    let W1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let b1 : Fin 1 → ℝ := fun _ ↦ 1
    let W2 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let b2 : Fin 1 → ℝ := fun _ ↦ 0
    let c : ANNChain 1 1 :=
      ANNChain.cons ⟨W0, b0⟩ (ANNChain.cons ⟨W1, b1⟩ (ANNChain.single ⟨W2, b2⟩))
    let pat : Pattern c := fun _ _ ↦ true
    let x : Fin 1 → ℝ := fun _ ↦ 0
    let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun k ↦ if k = 0 then W0 else if k = 1 then W1 else W2
    let b : ℕ → Fin 1 → ℝ := fun k ↦ if k = 0 then b0 else if k = 1 then b1 else b2
    let idx0 : Fin (c.dimAt (2 + 1)) :=
      ⟨0, by simp [c, ANNChain.dimAt_cons_succ, ANNChain.dimAt_single_one]⟩
    let literalRHS : Fin 1 → ℝ :=
      (W 0 * W 1 * W 2).mulVec x +
        (∑ j ∈ Finset.range 2,
          (matProdLeft (fun p ↦ W (j + 1 - p)) j).mulVec (b (2 - 1 - j))) +
        b 2
    x ∈ linearRegion c pat ∧
      preAct c 2 x idx0 = 4 ∧
      ((equivWeight c pat 2).mulVec x + equivBias c pat 2) idx0 = 4 ∧
      literalRHS 0 = 3 ∧
      literalRHS 0 ≠ preAct c 2 x idx0 := by
  intro W0 b0 W1 b1 W2 b2 c pat x W b idx0 literalRHS
  let L0 : AffineLayer 1 1 := ⟨W0, b0⟩
  let L1 : AffineLayer 1 1 := ⟨W1, b1⟩
  let L2 : AffineLayer 1 1 := ⟨W2, b2⟩
  have hrelu1 : multidimAct relu (L0.eval x) = fun _ ↦ 1 := by
    ext i
    rw [multidimAct_apply, AffineLayer.eval_def]
    simp [L0, W0, b0, x, Matrix.mulVec, dotProduct, relu_def]
  have hrelu2 : multidimAct relu (L1.eval (multidimAct relu (L0.eval x))) =
      fun _ ↦ 2 := by
    rw [hrelu1]
    ext i
    rw [multidimAct_apply, AffineLayer.eval_def]
    simp only [L1, W1, b1, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    rw [relu_eq_self_of_nonneg (by norm_num)]
    norm_num
  have hx : x ∈ linearRegion c pat := by
    intro k j
    rcases k with ⟨kv, hk⟩
    have hk2 : kv < 2 := by simpa [c, ANNChain.hiddenLength_cons, ANNChain.length_single] using hk
    obtain ⟨jv, hj⟩ := j
    interval_cases kv
    · have hdim1 : c.dimAt (0 + 1) = 1 := rfl
      have hj0 : jv = 0 := by
        change jv < c.dimAt (0 + 1) at hj
        omega
      subst hj0
      simp only [c, pat, preAct_cons_zero, ↓reduceIte]
      change 0 ≤ L0.eval x 0
      rw [AffineLayer.eval_def]
      simp [L0, W0, b0, x, Matrix.mulVec, dotProduct]
    · have hdim1 : c.dimAt (1 + 1) = 1 := rfl
      have hj0 : jv = 0 := by
        change jv < c.dimAt (1 + 1) at hj
        omega
      subst hj0
      simp only [c, pat, preAct_cons_succ, preAct_cons_zero, ↓reduceIte]
      change 0 ≤ L1.eval (multidimAct relu (L0.eval x)) 0
      rw [hrelu1, AffineLayer.eval_def]
      simp [L1, W1, b1, Matrix.mulVec, dotProduct]
  have hpre : preAct c 2 x idx0 = 4 := by
    change L2.eval (multidimAct relu (L1.eval (multidimAct relu (L0.eval x)))) 0 = 4
    rw [hrelu2, AffineLayer.eval_def]
    simp only [L2, W2, b2, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hrep : ((equivWeight c pat 2).mulVec x + equivBias c pat 2) idx0 = 4 := by
    rw [← hyperplane_repaired c pat hx (by decide : 2 ≤ c.hiddenLength)]
    exact hpre
  have hlit : literalRHS 0 = 3 := by
    simp only [literalRHS, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      matProdLeft, W, b, W0, b0, W1, b1, W2, b2, x, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  exact ⟨hx, hpre, hrep, hlit, by linarith⟩

/-- Output-dimension-cast equivalent weight `\mathbf{W}_{\mathcal{X}_k}` (`\eqref{network}`) for
pattern `pat` of `Φ`. -/
noncomputable def regionWeight {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (pat : Pattern Φ.chain) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.reindex
    (finCongr (by
      rw [ANNChain.hiddenLength_def, Nat.sub_add_cancel Φ.chain.one_le_length,
        Φ.chain.dimAt_length, hout]))
    (finCongr hin)
    (equivWeight Φ.chain pat Φ.chain.hiddenLength)

/-- Output-dimension-cast equivalent bias `\mathbf{b}_{\mathcal{X}_k}` (`\eqref{network}`) for
pattern `pat` of `Φ`. -/
noncomputable def regionBias {d : ℕ} (Φ : ANN) (_hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (pat : Pattern Φ.chain) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2
    (castVec (Eq.symm (by
      rw [ANNChain.hiddenLength_def, Nat.sub_add_cancel Φ.chain.one_le_length,
        Φ.chain.dimAt_length, hout]))
      (equivBias Φ.chain pat Φ.chain.hiddenLength))

/-- **Exact affine representation on a linear region** (`\eqref{network}`): on
`euclidLinearRegion Φ hin pat`, the ReLU DNN `Φ` equals `x ↦ W_{\mathcal{X}_k} x +
b_{\mathcal{X}_k}`. -/
theorem dnn_eq_affine_on_euclidLinearRegion {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = d) (pat : Pattern Φ.chain) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclidLinearRegion Φ hin pat) :
    Φ.realizeEuclidVec relu hin hout x =
      (regionWeight Φ hin hout pat).toEuclideanLin x + regionBias Φ hin hout pat := by
  have hrep := hyperplane_repaired Φ.chain pat hx le_rfl
  have hreal := preAct_hiddenLength_eq_realize Φ.chain (castVec hin x.ofLp)
  have hdim : Φ.chain.dimAt (Φ.chain.hiddenLength + 1) = d := by
    rw [ANNChain.hiddenLength_def, Nat.sub_add_cancel Φ.chain.one_le_length,
      Φ.chain.dimAt_length, hout]
  ext i
  simp only [ANN.realizeEuclidVec_apply, ANN.realizeAt_apply, PiLp.add_apply,
    Matrix.toLpLin_apply, regionWeight, regionBias, castVec_apply]
  have hid := congrFun (hreal.symm.trans hrep) (i.cast hdim.symm)
  simp only [Pi.add_apply, castVec_apply, Fin.cast_cast, Matrix.mulVec, dotProduct] at hid
  change Φ.realize relu (castVec hin x.ofLp) (i.cast hout.symm) =
    (∑ j : Fin Φ.inDim,
      equivWeight Φ.chain pat Φ.chain.hiddenLength (i.cast hdim.symm) j *
        x.ofLp (j.cast hin)) +
      equivBias Φ.chain pat Φ.chain.hiddenLength (i.cast hdim.symm) at hid
  rw [hid]
  congr 1
  refine Fintype.sum_equiv (finCongr hin) _ _ fun j ↦ ?_
  simp only [Matrix.reindex_apply, finCongr_symm, finCongr_apply]
  rfl

/-- **Remark `\ref{remark1}` (Piecewise linear / affine equivalence)**: every ReLU DNN `Φ`
partitions `\mathbb{R}^d` into at most `2^{\bar{d}}` closed activation regions on each of which
`Φ` is affine. -/
theorem relu_dnn_piecewise_affine {d : ℕ} (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    (activePatterns Φ.chain).card ≤ 2 ^ hiddenSize Φ ∧
      (⋃ pat ∈ activePatterns Φ.chain, euclidLinearRegion Φ hin pat) = Set.univ ∧
      ∀ pat : Pattern Φ.chain, IsClosed (euclidLinearRegion Φ hin pat) ∧
        ∀ x ∈ euclidLinearRegion Φ hin pat,
          Φ.realizeEuclidVec relu hin hout x =
            (regionWeight Φ hin hout pat).toEuclideanLin x + regionBias Φ hin hout pat := by
  refine ⟨?_, iUnion_activePatterns_euclidLinearRegion Φ hin, fun pat ↦ ⟨?_, ?_⟩⟩
  · simpa only [hiddenSizeChain_eq_hiddenSize] using card_activePatterns_le Φ.chain
  · have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ castVec hin x.ofLp :=
      (continuous_castVec hin).comp (PiLp.continuous_ofLp 2 _)
    exact (isClosed_linearRegion Φ.chain pat).preimage hcont
  · intro x hx
    exact dnn_eq_affine_on_euclidLinearRegion Φ hin hout pat hx

end HyperplaneAndPiecewiseAffine

section RiskDecompositionsAndEmpTrace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- **Approximation–generalization decomposition** (`\eqref{decom}`, `inference.tex:373-374`). -/
theorem mseLoss_sub_inf_decomp (x h : Ω → EuclideanSpace ℝ (Fin d))
    (fZ fo : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    mseLoss P x h fZ = mseLoss P x h fo + (mseLoss P x h fZ - mseLoss P x h fo) := by
  ring

/-- **Approximation error + irreducible MMSE decomposition** (`\eqref{decomp1}`,
`inference.tex:380-382`). -/
theorem mseLoss_inf_eq_approxError_add_mmse {x h : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : Measurable x) (hh : MemLp h 2 P)
    {fo : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hfo : Measurable fo)
    (hfox : MemLp (fun ω ↦ fo (x ω)) 2 P) :
    mseLoss P x h fo =
      (∫ ω, ‖fo (x ω) - mmseEstimator P x h (x ω)‖ ^ 2 ∂P) +
        mseLoss P x h (mmseEstimator P x h) :=
  orthogonal_principle hx hh hfo hfox

/-- Training sample indices `\mathcal{Z}_k = \{m \mid \mathbf{x}_m \in \mathcal{X}_k\}`
(`inference.tex:583`) assigned disjointly across `activePatterns Φ.chain`. -/
noncomputable def regionSampleIdx {d N : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (k : Pattern Φ.chain) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun m : Fin N ↦ (Z m).1 ∈ euclidDisjointRegion Φ hin k

/-- The region index sets `\mathcal{Z}_k` partition `\{1, \dots, |\mathcal{Z}|\}` so
`\sum_k |\mathcal{Z}_k| = |\mathcal{Z}|` (`inference.tex:585`). -/
theorem sum_card_regionSampleIdx {d N : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ activePatterns Φ.chain, (regionSampleIdx Φ hin Z k).card = N := by
  classical
  have hpart : (activePatterns Φ.chain).biUnion (regionSampleIdx Φ hin Z) = Finset.univ := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    refine ⟨activePatternOf Φ.chain (castVec hin (Z m).1.ofLp), ?_, ?_⟩
    · rw [activePatterns, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨castVec hin (Z m).1.ofLp,
        mem_linearRegion_activePatternOf _ _⟩⟩
    · simp only [regionSampleIdx, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_euclidDisjointRegion_iff]
  have hdisj : Set.PairwiseDisjoint (↑(activePatterns Φ.chain) : Set (Pattern Φ.chain))
      (regionSampleIdx Φ hin Z) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    simp only [regionSampleIdx, Finset.mem_filter, mem_euclidDisjointRegion_iff] at hm1 hm2
    exact hne (hm1.2.symm.trans hm2.2)
  rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fin]

/-- **Region-wise trace expression for empirical MSE** (`\eqref{empirical1}`,
`inference.tex:587-588`):
`J_Z(f) = |Z|^{-1} \sum_{k \in \mathcal{K}} \sum_{m \in \mathcal{Z}_k}
\mathrm{tr}\{(h_m - W_k x_m - b_k)(h_m - W_k x_m - b_k)^T\}`. -/
theorem empiricalLoss_eq_sum_region_trace {d N : ℕ} (Φ : ANN) (hin : Φ.inDim = d)
    (hout : Φ.outDim = d) (Z : Fin N → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    empiricalLoss Z (Φ.realizeEuclidVec relu hin hout) =
      (N : ℝ)⁻¹ * ∑ k ∈ activePatterns Φ.chain, ∑ m ∈ regionSampleIdx Φ hin Z k,
        let e : EuclideanSpace ℝ (Fin d) :=
          (Z m).2 - ((regionWeight Φ hin hout k).toEuclideanLin (Z m).1 + regionBias Φ hin hout k)
        (Matrix.vecMulVec e.ofLp e.ofLp).trace := by
  classical
  rw [empiricalLoss_def]
  congr 1
  have hpart : (activePatterns Φ.chain).biUnion (regionSampleIdx Φ hin Z) = Finset.univ := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    refine ⟨activePatternOf Φ.chain (castVec hin (Z m).1.ofLp), ?_, ?_⟩
    · rw [activePatterns, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨castVec hin (Z m).1.ofLp,
        mem_linearRegion_activePatternOf _ _⟩⟩
    · simp only [regionSampleIdx, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_euclidDisjointRegion_iff]
  have hdisj : Set.PairwiseDisjoint (↑(activePatterns Φ.chain) : Set (Pattern Φ.chain))
      (regionSampleIdx Φ hin Z) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    simp only [regionSampleIdx, Finset.mem_filter, mem_euclidDisjointRegion_iff] at hm1 hm2
    exact hne (hm1.2.symm.trans hm2.2)
  symm
  calc
    ∑ k ∈ activePatterns Φ.chain, ∑ m ∈ regionSampleIdx Φ hin Z k,
        (Matrix.vecMulVec
          ((Z m).2 - ((regionWeight Φ hin hout k).toEuclideanLin (Z m).1 +
            regionBias Φ hin hout k)).ofLp
          ((Z m).2 - ((regionWeight Φ hin hout k).toEuclideanLin (Z m).1 +
            regionBias Φ hin hout k)).ofLp).trace
      = ∑ k ∈ activePatterns Φ.chain, ∑ m ∈ regionSampleIdx Φ hin Z k,
          ‖Φ.realizeEuclidVec relu hin hout (Z m).1 - (Z m).2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        have hmem : (Z m).1 ∈ euclidLinearRegion Φ hin k :=
          euclidDisjointRegion_subset_euclidLinearRegion Φ hin k
            (Finset.mem_filter.mp hm).2
        rw [dnn_eq_affine_on_euclidLinearRegion Φ hin hout k hmem, norm_sub_rev]
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          PiLp.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, sq]
    _ = ∑ m ∈ (activePatterns Φ.chain).biUnion (regionSampleIdx Φ hin Z),
          ‖Φ.realizeEuclidVec relu hin hout (Z m).1 - (Z m).2‖ ^ 2 :=
        (Finset.sum_biUnion hdisj).symm
    _ = ∑ m : Fin N, ‖Φ.realizeEuclidVec relu hin hout (Z m).1 - (Z m).2‖ ^ 2 := by
        rw [hpart]

end RiskDecompositionsAndEmpTrace

end Papers.arxiv_1911_01918
