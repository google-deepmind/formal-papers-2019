module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bahamou, Donald Goldfarb, "A Dynamic
   Sampling Adaptive-SGD Method for Machine Learning", arXiv:1912.13357 (v2),
   https://arxiv.org/abs/1912.13357. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Optimization.SelfConcordant.MatrixBounds
import PaperLib.Optimization.SelfConcordant.Nesterov
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions, Regularity Assumptions, and Algorithms for Dynamic Sampling Adaptive-SGD

Formalizes the core definitions, standing regularity assumptions, batch-size update tests, and
adaptive-stepsize update rules from Achraf Bahamou and Donald Goldfarb, *A Dynamic Sampling
Adaptive-SGD Method for Machine Learning* (`arXiv:1912.13357v2`):

1. **Finite-sum and sub-sampled objectives, gradients, and Hessians** (`empObj`, `subObj`,
   `subGrad`, `subHessianMat`), together with local curvature norms (`localGradNorm` $\delta_k$,
   `subLocalGradNorm` $\hat{\delta}_k$), gradient inner-product pairing (`gradInner` $\rho_k$),
   local decrease ratio (`decreaseRatio` $\eta_k$), exact/sub-sampled/penalized adaptive stepsizes
   (`exactStepSize` $t_k^*$, `subStepSize` $\hat{t}_k$, `penalizedCurvature`
   $\hat{\delta}_{k,\varepsilon}$, `adaptiveStepSize` $t_{k,\varepsilon}$), and the Adaptive-SGD
   iterate map (`adaptiveSGDStep`).
2. **Standing regularity assumptions**: uniform Hessian eigenvalue bounds (`HasHessianRegularity`
   $m I \preceq \nabla^2 F(x) \preceq M I$ and condition number `conditionNumber` $\kappa = M/m$),
   uniform sub-sampled Hessian bounds (`HasSampledHessianRegularity`), iterate gradient norm bound
   (`HasGradientBound`), and standard self-concordance (`Optimization.IsSelfConcordant F 1`).
3. **Adaptive batch-size tests and algorithms**: exact and approximate acute-angle gradient tests
   (`exactAcuteAngleTest`, `approxAcuteAngleTest`, `gradBatchUpdate`), Hessian sub-sampling test
   (`exactHessianSubsamplingTest`, `hessianBatchUpdate`), combined batch-size update
   (`batchSizeUpdate`), and scale-invariant / momentum variants (`adaAdamStep`,
   `adaMomentumStep`), plus Pearlmutter's Hessian-vector product directional derivative identity.

## Main declarations

* `Papers.arxiv_1912_13357.empObj`, `subObj`, `subGrad`, `subHessianMat`.
* `Papers.arxiv_1912_13357.searchDir`, `localGradNorm`, `subLocalGradNorm`, `gradInner`,
  `decreaseRatio`, `exactStepSize`, `subStepSize`, `penalizedCurvature`, `adaptiveStepSize`,
  `adaptiveSGDStep`.
* `Papers.arxiv_1912_13357.HasHessianRegularity`, `conditionNumber`,
  `HasSampledHessianRegularity`, `HasGradientBound`.
* `Papers.arxiv_1912_13357.exactAcuteAngleTest`, `approxAcuteAngleTest`, `gradBatchUpdate`,
  `exactHessianSubsamplingTest`, `hessianBatchUpdate`, `batchSizeUpdate`, `adaAdamStep`,
  `adaMomentumStep`.
* `Papers.arxiv_1912_13357.strongConvexOn_of_hessianRegularity`,
  `grad_norm_sq_ge_of_hessianRegularity`, `approxAcuteAngleTest_iff_gradBatchUpdate_le`,
  `deriv_gradient_line_eq_hessianMat_mulVec`.

## Source correspondence

Read against `main.tex` (`arXiv:1912.13357v2`):

* Section 1 Equation `(2)` and Section 4.1 Equation `(3)` (`main.tex:242-304`):
  `empObj`, `subObj`, `subGrad`, `subHessianMat`, `searchDir`, `localGradNorm`,
  `subLocalGradNorm`, `gradInner`, `decreaseRatio`, `exactStepSize`, `subStepSize`,
  `penalizedCurvature`, `adaptiveStepSize`, `adaptiveSGDStep`.
* Section 4.1 Definition (`main.tex:306-313`): standard self-concordance ($\kappa = 2$)
  represented via `Optimization.IsSelfConcordant F 1`.
* Section 4.2 Assumptions 1–4 (`main.tex:317-336`): `HasHessianRegularity`, `conditionNumber`,
  `HasSampledHessianRegularity`, `HasGradientBound`, `Optimization.IsSelfConcordant F 1`.
* Section 4.5 Equations `(6)`–`(8)` (`main.tex:427-476`) and Section 4.6 Equations `(9)`–`(11)`
  and Algorithm 1 (`main.tex:488-515`):
  `exactAcuteAngleTest`, `approxAcuteAngleTest`, `gradBatchUpdate`,
  `exactHessianSubsamplingTest`, `hessianBatchUpdate`, `batchSizeUpdate`.
* Section 6.1 (`main.tex:580-582`): `deriv_gradient_line_eq_hessianMat_mulVec`.
* Appendix J.1 Algorithm 3 (`main.tex:911-936`) and Appendix J.2 Algorithm 4
  (`main.tex:939-960`): `adaAdamStep`, `adaMomentumStep`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open PaperLib.Optimization.FirstOrder
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Papers.arxiv_1912_13357

/-! ### 1. Finite-sum objectives, sub-sampled estimators, and adaptive stepsizes -/

section PureScalarAndVectorDefs

variable {ι α : Type*}

/-- Empirical mean objective `F_I(x) = (1 / |I|) ∑ i ∈ I, Fᵢ i x` over a finite index set `I`. -/
noncomputable def empObj (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (I : Finset α)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (I.card : ℝ)) * ∑ i ∈ I, Fᵢ i x

theorem empObj_def (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (I : Finset α)
    (x : EuclideanSpace ℝ ι) :
    empObj Fᵢ I x = (1 / (I.card : ℝ)) * ∑ i ∈ I, Fᵢ i x := rfl

/-- Sub-sampled objective `F_S(x) = (1 / |S|) ∑ i ∈ S, Fᵢ i x` on batch `S`. -/
noncomputable def subObj (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (S : Finset α)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, Fᵢ i x

theorem subObj_def (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (S : Finset α)
    (x : EuclideanSpace ℝ ι) :
    subObj Fᵢ S x = (1 / (S.card : ℝ)) * ∑ i ∈ S, Fᵢ i x := rfl

/-- Search direction `d = -g` opposite to a gradient estimate `g`. -/
def searchDir (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := -g

theorem searchDir_def (g : EuclideanSpace ℝ ι) : searchDir g = -g := rfl

@[simp]
theorem searchDir_zero : searchDir (0 : EuclideanSpace ℝ ι) = 0 := neg_zero

/-- Local decrease ratio `η = ρ / δ`. -/
noncomputable def decreaseRatio (ρ δ : ℝ) : ℝ := ρ / δ

theorem decreaseRatio_def (ρ δ : ℝ) : decreaseRatio ρ δ = ρ / δ := rfl

/-- Exact adaptive step size `t* = ρ / ((ρ + δ) δ)` using true curvature `δ`. -/
noncomputable def exactStepSize (ρ δ : ℝ) : ℝ := ρ / ((ρ + δ) * δ)

theorem exactStepSize_def (ρ δ : ℝ) : exactStepSize ρ δ = ρ / ((ρ + δ) * δ) := rfl

/-- Sub-sampled adaptive step size `t̂ = ρ / ((ρ + δ̂) δ̂)` using estimated curvature `δ̂`. -/
noncomputable def subStepSize (ρ δ_hat : ℝ) : ℝ := ρ / ((ρ + δ_hat) * δ_hat)

theorem subStepSize_def (ρ δ_hat : ℝ) : subStepSize ρ δ_hat = ρ / ((ρ + δ_hat) * δ_hat) := rfl

/-- Penalized curvature estimate `δ̂_ε = δ̂ / √(1 - ε)`. -/
noncomputable def penalizedCurvature (δ_hat ε : ℝ) : ℝ := δ_hat / Real.sqrt (1 - ε)

theorem penalizedCurvature_def (δ_hat ε : ℝ) :
    penalizedCurvature δ_hat ε = δ_hat / Real.sqrt (1 - ε) := rfl

/-- Penalized adaptive step size `t_{k,ε} = ρ / ((ρ + δ̂_ε) δ̂_ε)`. -/
noncomputable def adaptiveStepSize (ρ δ_hat ε : ℝ) : ℝ :=
  let δ_eps := penalizedCurvature δ_hat ε
  ρ / ((ρ + δ_eps) * δ_eps)

theorem adaptiveStepSize_def (ρ δ_hat ε : ℝ) :
    adaptiveStepSize ρ δ_hat ε =
      let δ_eps := penalizedCurvature δ_hat ε
      ρ / ((ρ + δ_eps) * δ_eps) := rfl

end PureScalarAndVectorDefs

section FiniteDimDefs

variable {ι α : Type*} [Fintype ι]

/-- Gradient inner-product pairing `ρ = ⟪g_k, g⟫` between sampled and full gradients. -/
noncomputable def gradInner (g_k g : EuclideanSpace ℝ ι) : ℝ := ⟪g_k, g⟫_ℝ

theorem gradInner_def (g_k g : EuclideanSpace ℝ ι) : gradInner g_k g = ⟪g_k, g⟫_ℝ := rfl

/-- Sub-sampled gradient `g_S(x) = (1 / |S|) ∑ i ∈ S, ∇Fᵢ(x)` on batch `S`. -/
noncomputable def subGrad (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (S : Finset α)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / (S.card : ℝ)) • ∑ i ∈ S, gradient (Fᵢ i) x

theorem subGrad_def (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (S : Finset α)
    (x : EuclideanSpace ℝ ι) :
    subGrad Fᵢ S x = (1 / (S.card : ℝ)) • ∑ i ∈ S, gradient (Fᵢ i) x := rfl

/-- Sub-sampled local Hessian norm `δ̂ = √(gᵀ H g)` induced by a Hessian estimate `H`. -/
noncomputable def subLocalGradNorm (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (g.ofLp ⬝ᵥ (H *ᵥ g.ofLp))

theorem subLocalGradNorm_def (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    subLocalGradNorm H g = Real.sqrt (g.ofLp ⬝ᵥ (H *ᵥ g.ofLp)) := rfl

theorem subLocalGradNorm_nonneg (H : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    0 ≤ subLocalGradNorm H g :=
  Real.sqrt_nonneg _

/-- Single Adaptive-SGD iterate update `x + t_{k,ε} (-g_k)`. -/
noncomputable def adaptiveSGDStep (x g_k g : EuclideanSpace ℝ ι) (H_k : Matrix ι ι ℝ)
    (ε : ℝ) : EuclideanSpace ℝ ι :=
  let ρ := gradInner g_k g
  let δ_hat := subLocalGradNorm H_k g_k
  x + adaptiveStepSize ρ δ_hat ε • searchDir g_k

theorem adaptiveSGDStep_def (x g_k g : EuclideanSpace ℝ ι) (H_k : Matrix ι ι ℝ)
    (ε : ℝ) :
    adaptiveSGDStep x g_k g H_k ε =
      let ρ := gradInner g_k g
      let δ_hat := subLocalGradNorm H_k g_k
      x + adaptiveStepSize ρ δ_hat ε • searchDir g_k := rfl

end FiniteDimDefs

section HessianDefs

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Sub-sampled Hessian matrix `G_X(x) = (1 / |X|) ∑ i ∈ X, ∇²Fᵢ(x)` on batch `X`. -/
noncomputable def subHessianMat (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (X : Finset α)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 / (X.card : ℝ)) • ∑ i ∈ X, hessianMat (Fᵢ i) x

theorem subHessianMat_def (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (X : Finset α)
    (x : EuclideanSpace ℝ ι) :
    subHessianMat Fᵢ X x = (1 / (X.card : ℝ)) • ∑ i ∈ X, hessianMat (Fᵢ i) x := rfl

/-- Exact local Hessian norm `δ = √(gᵀ ∇²F(x) g)` along `g` at `x`. -/
noncomputable def localGradNorm (F : EuclideanSpace ℝ ι → ℝ)
    (x g : EuclideanSpace ℝ ι) : ℝ :=
  hessianLocalNorm F x g

theorem localGradNorm_def (F : EuclideanSpace ℝ ι → ℝ) (x g : EuclideanSpace ℝ ι) :
    localGradNorm F x g = hessianLocalNorm F x g := rfl

theorem localGradNorm_nonneg (F : EuclideanSpace ℝ ι → ℝ) (x g : EuclideanSpace ℝ ι) :
    0 ≤ localGradNorm F x g :=
  hessianLocalNorm_nonneg F x g

end HessianDefs

/-! ### 2. Standing regularity assumptions (Section 4.2, Assumptions 1–4) -/

section ScalarAndGradAssumptions

variable {ι : Type*}

/-- Condition number `κ = M / m` associated with Hessian spectral bounds `m ≤ M`. -/
noncomputable def conditionNumber (m M : ℝ) : ℝ := M / m

theorem conditionNumber_def (m M : ℝ) : conditionNumber m M = M / m := rfl

theorem conditionNumber_pos {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    0 < conditionNumber m M :=
  div_pos hM hm

/-- Assumption 3 (Gradient regularity): `0 < γ` and `‖∇F(x_k)‖ ≤ γ` along the iterate sequence
`xseq : ℕ → EuclideanSpace ℝ ι`. -/
def HasGradientBound [Fintype ι] (F : EuclideanSpace ℝ ι → ℝ)
    (xseq : ℕ → EuclideanSpace ℝ ι) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ k : ℕ, ‖gradient F (xseq k)‖ ≤ γ

theorem hasGradientBound_def [Fintype ι] (F : EuclideanSpace ℝ ι → ℝ)
    (xseq : ℕ → EuclideanSpace ℝ ι) (γ : ℝ) :
    HasGradientBound F xseq γ = (0 < γ ∧ ∀ k : ℕ, ‖gradient F (xseq k)‖ ≤ γ) := rfl

end ScalarAndGradAssumptions

section HessianAssumptions

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- Assumption 1 (Hessian regularity): `0 < m ≤ M` and `m I ≼ ∇²F(x) ≼ M I` for every
`x ∈ EuclideanSpace ℝ ι`. -/
def HasHessianRegularity (F : EuclideanSpace ℝ ι → ℝ) (m M : ℝ) : Prop :=
  0 < m ∧ m ≤ M ∧
    ∀ x : EuclideanSpace ℝ ι,
      (m • (1 : Matrix ι ι ℝ)) ≤ hessianMat F x ∧
        hessianMat F x ≤ (M • (1 : Matrix ι ι ℝ))

theorem hasHessianRegularity_def (F : EuclideanSpace ℝ ι → ℝ) (m M : ℝ) :
    HasHessianRegularity F m M =
      (0 < m ∧ m ≤ M ∧
        ∀ x : EuclideanSpace ℝ ι,
          (m • (1 : Matrix ι ι ℝ)) ≤ hessianMat F x ∧
            hessianMat F x ≤ (M • (1 : Matrix ι ι ℝ))) := rfl

/-- Assumption 2 (Uniform sampled Hessian regularity): `0 ≤ M` and `0 ≼ ∇²F_S(x) ≼ M I`
for every batch `S` and `x ∈ EuclideanSpace ℝ ι`. -/
def HasSampledHessianRegularity (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ (S : Finset α) (x : EuclideanSpace ℝ ι),
    (0 : Matrix ι ι ℝ) ≤ subHessianMat Fᵢ S x ∧
      subHessianMat Fᵢ S x ≤ (M • (1 : Matrix ι ι ℝ))

theorem hasSampledHessianRegularity_def (Fᵢ : α → EuclideanSpace ℝ ι → ℝ) (M : ℝ) :
    HasSampledHessianRegularity Fᵢ M =
      (0 ≤ M ∧ ∀ (S : Finset α) (x : EuclideanSpace ℝ ι),
        (0 : Matrix ι ι ℝ) ≤ subHessianMat Fᵢ S x ∧
          subHessianMat Fᵢ S x ≤ (M • (1 : Matrix ι ι ℝ))) := rfl

/-- Quadratic form bounds `m ‖v‖² ≤ vᵀ ∇²F(x) v ≤ M ‖v‖²` implied by `HasHessianRegularity`. -/
theorem hessian_quadForm_bounds_of_regularity {F : EuclideanSpace ℝ ι → ℝ} {m M : ℝ}
    (hreg : HasHessianRegularity F m M) (x v : EuclideanSpace ℝ ι) :
    m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (hessianMat F x *ᵥ v.ofLp) ∧
      v.ofLp ⬝ᵥ (hessianMat F x *ᵥ v.ofLp) ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨_, _, hbounds⟩ := hreg
  have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hlow := Matrix.dotProduct_mulVec_le_of_loewner (hbounds x).1 v.ofLp
  have hhigh := Matrix.dotProduct_mulVec_le_of_loewner (hbounds x).2 v.ofLp
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq]
    at hlow hhigh
  exact ⟨hlow, hhigh⟩

/-- Under `HasHessianRegularity F m M` and `ContDiff ℝ 2 F`, `hessianMat F x` is positive
definite at every point `x`. -/
theorem posDef_hessianMat_of_regularity {F : EuclideanSpace ℝ ι → ℝ} {m M : ℝ}
    (hf : ContDiff ℝ 2 F) (hreg : HasHessianRegularity F m M) (x : EuclideanSpace ℝ ι) :
    (hessianMat F x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_hessianMat (hf.contDiffAt (x := x))) fun u hu ↦ ?_
  rw [star_trivial]
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hv : v ≠ 0 := fun hv0 ↦ hu (by simpa [v] using congrArg WithLp.ofLp hv0)
  have hlow := (hessian_quadForm_bounds_of_regularity hreg x v).1
  have hm_pos : 0 < m := hreg.1
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hmul_pos : 0 < m * ‖v‖ ^ 2 := mul_pos hm_pos hv_pos
  simpa [v] using hmul_pos.trans_le hlow

/-- Under `HasHessianRegularity F m M` and `ContDiff ℝ 2 F`, `F` is `m`-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_of_hessianRegularity {F : EuclideanSpace ℝ ι → ℝ} {m M : ℝ}
    (hf : ContDiff ℝ 2 F) (hreg : HasHessianRegularity F m M) :
    StrongConvexOn Set.univ m F := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf.differentiable (by norm_num) x).hasGradientAt)]
  intro x _ y _
  set v : EuclideanSpace ℝ ι := y - x
  set φ : ℝ → ℝ := fun t ↦ F (x + t • v)
  have hγ : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt φ ⟪v, gradient F (x + t • v)⟫_ℝ t := fun t _ ↦ by
    have hd := (hf.differentiable (by norm_num) (x + t • v)).hasGradientAt.hasFDerivAt
    simpa only [φ, Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t (hγ t)
  have hgrad_cont : Continuous (gradient F) := by
    have hd1 : Continuous (fderiv ℝ F) := (hf.fderiv_right (m := 1) (by norm_num)).continuous
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp hd1
  have hφ_cont : Continuous fun t : ℝ ↦ ⟪v, gradient F (x + t • v)⟫_ℝ :=
    continuous_const.inner
      (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hftc : F y - F x = ∫ t in (0 : ℝ)..1, ⟪v, gradient F (x + t • v)⟫_ℝ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
      (hφ_cont.intervalIntegrable (μ := volume) 0 1)
    simpa [φ, v] using h.symm
  have hinner_eq : ∀ t : ℝ,
      ⟪v, gradient F (x + t • v)⟫_ℝ =
        ⟪gradient F x, v⟫_ℝ +
          t * (v.ofLp ⬝ᵥ (averageHessianMat F x (x + t • v) *ᵥ v.ofLp)) := fun t ↦ by
    have hgt := gradient_ofLp_eq_add_averageHessianMat_mulVec hf x (x + t • v)
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hgt,
      add_sub_cancel_left, dotProduct_add, WithLp.ofLp_smul, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hline_min : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient F x, v⟫_ℝ + t * (m * ‖v‖ ^ 2) ≤ ⟪v, gradient F (x + t • v)⟫_ℝ := fun t ht ↦ by
    rw [hinner_eq t]
    have hlow_t : (m • (1 : Matrix ι ι ℝ)) ≤ averageHessianMat F x (x + t • v) := by
      have hconst_int :
          ∫ _s in (0 : ℝ)..1, (m • (1 : Matrix ι ι ℝ)) = m • (1 : Matrix ι ι ℝ) := by
        simp
      rw [← hconst_int, averageHessianMat_def]
      exact Matrix.intervalIntegral_mono_loewner continuousOn_const
        ((continuous_hessianMat hf).comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
        fun s _ ↦ (hreg.2.2 (x + s • (x + t • v - x))).1
    have hqt : m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (averageHessianMat F x (x + t • v) *ᵥ v.ofLp) := by
      have hle := Matrix.dotProduct_mulVec_le_of_loewner hlow_t v.ofLp
      have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm_sq]
        using hle
    exact add_le_add_right (mul_le_mul_of_nonneg_left hqt ht.1) _
  have hint_id : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable (μ := volume) 0 1)]
    norm_num
  have hint_lhs :
      ∫ t in (0 : ℝ)..1, (⟪gradient F x, v⟫_ℝ + t * (m * ‖v‖ ^ 2)) =
        ⟪gradient F x, v⟫_ℝ + m / 2 * ‖v‖ ^ 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ ⟪gradient F x, v⟫_ℝ) volume 0 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun t : ℝ ↦ t * (m * ‖v‖ ^ 2)) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_mul_const, hint_id]
    norm_num; ring
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable
      (μ := volume) 0 1)
    (hφ_cont.intervalIntegrable (μ := volume) 0 1) hline_min
  dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at hmono
  rw [hint_lhs, ← hftc] at hmono
  linarith

/-- Polyak–Łojasiewicz inequality `‖∇F(x)‖² ≥ 2 m (F(x) - F(x^*))` for `m`-strongly convex `F`
at a global minimizer `x^*`. -/
theorem grad_norm_sq_ge_of_hessianRegularity {F : EuclideanSpace ℝ ι → ℝ} {m M : ℝ}
    (hf : ContDiff ℝ 2 F) (hreg : HasHessianRegularity F m M)
    {xstar : EuclideanSpace ℝ ι} (hxstar : IsMinOn F Set.univ xstar)
    (x : EuclideanSpace ℝ ι) :
    2 * m * (F x - F xstar) ≤ ‖gradient F x‖ ^ 2 := by
  have hsc := strongConvexOn_of_hessianRegularity hf hreg
  have hmin : F xstar ≤ F x := hxstar (mem_univ x)
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hf.differentiable (by norm_num) z).hasGradientAt)] at hsc
  have htan := hsc x (mem_univ x) xstar (mem_univ xstar)
  have hcs : -⟪gradient F x, xstar - x⟫_ℝ ≤ ‖gradient F x‖ * ‖xstar - x‖ := by
    rw [← inner_neg_right]
    exact (real_inner_le_norm (gradient F x) (-(xstar - x))).trans_eq (by rw [norm_neg])
  have hm_pos : 0 < m := hreg.1
  have hsq_nonneg : 0 ≤ (‖gradient F x‖ - m * ‖xstar - x‖) ^ 2 := sq_nonneg _
  nlinarith

end HessianAssumptions

/-! ### 3. Batch-size tests, adaptive algorithms, and Hessian-vector product identity -/

section BatchStrategies

variable {ι α Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Normalized projection residual `‖g_k / ‖g_k‖ - ((g_kᵀ g) / (‖g_k‖ ‖g‖²)) g‖²` in the
acute-angle test (Section 4.5, Equation `(6)`, using the intended `‖g_k‖ ‖g‖²` denominator as in
Equations `(7)` and `(17)`). -/
noncomputable def acuteAngleResidualSq (g_k g : EuclideanSpace ℝ ι) : ℝ :=
  ‖(1 / ‖g_k‖) • g_k - (⟪g_k, g⟫_ℝ / (‖g_k‖ * ‖g‖ ^ 2)) • g‖ ^ 2

theorem acuteAngleResidualSq_def (g_k g : EuclideanSpace ℝ ι) :
    acuteAngleResidualSq g_k g =
      ‖(1 / ‖g_k‖) • g_k - (⟪g_k, g⟫_ℝ / (‖g_k‖ * ‖g‖ ^ 2)) • g‖ ^ 2 := rfl

theorem acuteAngleResidualSq_nonneg (g_k g : EuclideanSpace ℝ ι) :
    0 ≤ acuteAngleResidualSq g_k g :=
  sq_nonneg _

/-- Exact acute-angle test (Section 4.5, Equation `(6)`):
`𝔼[‖g_k / ‖g_k‖ - ((g_kᵀ g) / (‖g_k‖ ‖g‖²)) g‖²] ≤ p ν²`. -/
def exactAcuteAngleTest (μ : Measure Ω) (g_k : Ω → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι) (p ν : ℝ) : Prop :=
  ∫ ω, acuteAngleResidualSq (g_k ω) g ∂μ ≤ p * ν ^ 2

theorem exactAcuteAngleTest_def (μ : Measure Ω) (g_k : Ω → EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι) (p ν : ℝ) :
    exactAcuteAngleTest μ g_k g p ν =
      (∫ ω, acuteAngleResidualSq (g_k ω) g ∂μ ≤ p * ν ^ 2) := rfl

/-- Sample variance numerator in the approximate acute-angle test
(Section 4.5, Equation `(7)`). -/
noncomputable def approxAcuteAngleSum (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i ∈ S, ‖(1 / ‖g_k‖) • gᵢ i -
    (⟪gᵢ i, g_avg⟫_ℝ / (‖g_k‖ * ‖g_avg‖ ^ 2)) • g_avg‖ ^ 2

theorem approxAcuteAngleSum_def (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) :
    approxAcuteAngleSum gᵢ S g_k g_avg =
      ∑ i ∈ S, ‖(1 / ‖g_k‖) • gᵢ i -
        (⟪gᵢ i, g_avg⟫_ℝ / (‖g_k‖ * ‖g_avg‖ ^ 2)) • g_avg‖ ^ 2 := rfl

/-- Approximate acute-angle test (Section 4.5, Equation `(7)`). -/
def approxAcuteAngleTest (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) (p ν : ℝ) : Prop :=
  (1 / (S.card : ℝ)) * (approxAcuteAngleSum gᵢ S g_k g_avg / ((S.card : ℝ) - 1)) ≤ p * ν ^ 2

theorem approxAcuteAngleTest_def (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) (p ν : ℝ) :
    approxAcuteAngleTest gᵢ S g_k g_avg p ν =
      ((1 / (S.card : ℝ)) *
        (approxAcuteAngleSum gᵢ S g_k g_avg / ((S.card : ℝ) - 1)) ≤ p * ν ^ 2) := rfl

/-- Gradient batch-size update formula `|S^g_{k+1}|` (Section 4.5, Equation `(8)`). -/
noncomputable def gradBatchUpdate (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) (p ν : ℝ) : ℝ :=
  approxAcuteAngleSum gᵢ S g_k g_avg / (((S.card : ℝ) - 1) * p * ν ^ 2)

theorem gradBatchUpdate_def (gᵢ : α → EuclideanSpace ℝ ι) (S : Finset α)
    (g_k g_avg : EuclideanSpace ℝ ι) (p ν : ℝ) :
    gradBatchUpdate gᵢ S g_k g_avg p ν =
      approxAcuteAngleSum gᵢ S g_k g_avg / (((S.card : ℝ) - 1) * p * ν ^ 2) := rfl

/-- The approximate acute-angle test holds iff the updated batch size `|S^g_{k+1}| ≤ |S_k|`. -/
theorem approxAcuteAngleTest_iff_gradBatchUpdate_le {gᵢ : α → EuclideanSpace ℝ ι}
    {S : Finset α} {g_k g_avg : EuclideanSpace ℝ ι} {p ν : ℝ}
    (hS : 1 < S.card) (hp : 0 < p) (hν : 0 < ν) :
    approxAcuteAngleTest gᵢ S g_k g_avg p ν ↔
      gradBatchUpdate gᵢ S g_k g_avg p ν ≤ (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (1 : ℝ) < (S.card : ℝ) := Nat.one_lt_cast.mpr hS
    linarith
  have hpν_pos : 0 < p * ν ^ 2 := mul_pos hp (sq_pos_of_pos hν)
  have hden_pos : 0 < ((S.card : ℝ) - 1) * p * ν ^ 2 := by
    rw [mul_assoc]
    exact mul_pos hsub_pos hpν_pos
  have hrew :
      (1 / (S.card : ℝ)) * (approxAcuteAngleSum gᵢ S g_k g_avg / ((S.card : ℝ) - 1)) =
        approxAcuteAngleSum gᵢ S g_k g_avg / ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    field_simp [hcard_pos.ne', hsub_pos.ne']
  rw [approxAcuteAngleTest_def, gradBatchUpdate_def, hrew,
    div_le_iff₀ (mul_pos hcard_pos hsub_pos), div_le_iff₀ hden_pos]
  constructor <;> intro h <;> nlinarith

/-- Exact Hessian sub-sampling test (Section 4.6, Equation `(10)`):
`𝔼[(δ̂_k² - δ_k²)²] ≤ p ε² δ_k⁴`. -/
def exactHessianSubsamplingTest (μ : Measure Ω) (δ_hat : Ω → ℝ) (δ p ε : ℝ) : Prop :=
  ∫ ω, (δ_hat ω ^ 2 - δ ^ 2) ^ 2 ∂μ ≤ p * ε ^ 2 * δ ^ 4

theorem exactHessianSubsamplingTest_def (μ : Measure Ω) (δ_hat : Ω → ℝ) (δ p ε : ℝ) :
    exactHessianSubsamplingTest μ δ_hat δ p ε =
      (∫ ω, (δ_hat ω ^ 2 - δ ^ 2) ^ 2 ∂μ ≤ p * ε ^ 2 * δ ^ 4) := rfl

/-- Hessian batch-size update formula `|S^h_{k+1}|` (Section 4.6, Equation `(11)`). -/
noncomputable def hessianBatchUpdate (δ_hat_i : α → ℝ) (S : Finset α)
    (δ_hat p ε : ℝ) : ℝ :=
  (1 / (ε ^ 2 * ((S.card : ℝ) - 1))) *
    ((∑ i ∈ S, (δ_hat_i i ^ 2 - δ_hat ^ 2) ^ 2) / (p * δ_hat ^ 4))

theorem hessianBatchUpdate_def (δ_hat_i : α → ℝ) (S : Finset α) (δ_hat p ε : ℝ) :
    hessianBatchUpdate δ_hat_i S δ_hat p ε =
      (1 / (ε ^ 2 * ((S.card : ℝ) - 1))) *
        ((∑ i ∈ S, (δ_hat_i i ^ 2 - δ_hat ^ 2) ^ 2) / (p * δ_hat ^ 4)) := rfl

/-- Algorithm 1 (Section 4.6) target batch size `N_{k+1} = max(|S^g_{k+1}|, |S^h_{k+1}|)`. -/
noncomputable def batchSizeUpdate (sg sh : ℝ) : ℝ := max sg sh

theorem batchSizeUpdate_def (sg sh : ℝ) : batchSizeUpdate sg sh = max sg sh := rfl

end BatchStrategies

section AdaptiveVariants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single Ada-ADAM step (Algorithm 3, Appendix J.1). -/
noncomputable def adaAdamStep (β₁ β₂ ε' ε : ℝ) (k : ℕ)
    (x g_k m_prev v_prev : EuclideanSpace ℝ ι) (H_k : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let m_tilde := β₁ • m_prev + (1 - β₁) • g_k
  let m_hat := (1 / (1 - β₁ ^ (k + 1))) • m_tilde
  let v_tilde : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ β₂ * v_prev.ofLp i + (1 - β₂) * g_k.ofLp i ^ 2
  let v_hat : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ v_tilde.ofLp i / (1 - β₂ ^ (k + 1))
  let d_hat : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun i ↦ -(m_hat.ofLp i / (Real.sqrt (v_hat.ofLp i) + ε'))
  let ρ_hat := -⟪d_hat, g_k⟫_ℝ
  let δ_hat := subLocalGradNorm H_k d_hat
  let t_eps := adaptiveStepSize ρ_hat δ_hat ε
  (x + t_eps • d_hat, m_tilde, v_tilde)

/-- Single Ada-SGD with momentum step (Algorithm 4, Appendix J.2). -/
noncomputable def adaMomentumStep (β₁ ε : ℝ) (x g_k v_prev : EuclideanSpace ℝ ι)
    (H_k : Matrix ι ι ℝ) : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let v_curr := β₁ • v_prev + g_k
  let d_hat := -v_curr
  let ρ_hat := -⟪d_hat, g_k⟫_ℝ
  let δ_hat := subLocalGradNorm H_k d_hat
  let t_eps := adaptiveStepSize ρ_hat δ_hat ε
  (x + t_eps • d_hat, v_curr)

/-- Pearlmutter's Hessian-vector product identity (Section 6.1, `main.tex:581-582`):
`∂/∂r ∇F(w + r v)|_{r=0} = ∇²F(w) v`. -/
theorem deriv_gradient_line_eq_hessianMat_mulVec {F : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 F) (w v : EuclideanSpace ℝ ι) :
    (deriv (fun r : ℝ ↦ gradient F (w + r • v)) 0).ofLp =
      hessianMat F w *ᵥ v.ofLp := by
  have hγ : HasDerivAt (fun r : ℝ ↦ w + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hg := (hf.contDiffAt (x := w + (0 : ℝ) • v)).hasDerivAt_gradient_comp hγ
  simp only [zero_smul, add_zero] at hg
  rw [hg.deriv, hessianMat_mulVec]

end AdaptiveVariants

end Papers.arxiv_1912_13357
