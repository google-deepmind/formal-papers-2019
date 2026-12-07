module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changqing Xu, Kaijie Xu, "Random Tensors and their Normal Distributions", arXiv:1908.01131 (v3),
https://arxiv.org/abs/1908.01131. Original paper copyright (c) 2019 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Papers.arxiv_1908_01131.GaussianMatrices
public import Papers.arxiv_1908_01131.TensorMoments

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Standard Normally Distributed (SND) Random Tensors

Formalizes the first half of Section 4 of Changqing Xu and Kaijie Xu, *Random Tensors and their
Normal Distributions* (`arXiv:1908.01131v3`), covering third-order and general $m$-order standard
normally distributed (SND) random tensors, mode fibers and unfoldings, characteristic functions,
Lebesgue probability densities, and the third-order multilinear unit-evaluation counterexample
under standard Lean axioms.

## Main declarations

* `tensor3Fiber1`, `tensor3Fiber2`, `tensor3Fiber3`, `IsSNDTensor3`, `tensor3Vec`:
  mode fibers, third-order SND random tensors, and flattened vectorization.
* `isSNDTensor3_iff_forall_modeUnfold`, `forall_modeUnfold_isSNDMatrix_iff_stdGaussian`,
  `isSNDTensor3_iff_stdGaussian`, `isSNDTensor3_iff_isStdNormalVec_tensor3Vec`,
  `isSNDTensor3_iff_iid_entries`, `IsSNDTensor3.hasLaw_eval_unit`,
  `IsSNDTensor3.hasLaw_assocPoly_unit`, `isSNDTensor3_iff_frobenius_unit`, `brahmaguptaTensor3`,
  `brahmaguptaTensor3_hasLaw_eval_unit`, `brahmaguptaTensor3_not_isSNDTensor3`,
  `brahmaguptaHypercube3`, `brahmaguptaHypercube3_hasLaw_assocPoly_unit`,
  `brahmaguptaHypercube3_not_isSNDTensor`.
* `tensorModeFiber`, `IsSNDTensor`, `isSNDTensor_iff_forall_modeFiber`,
  `isSNDTensor_three_iff_isSNDTensor3`, `tensorCharFun`, `sndTensorPDF`,
  `IsSNDTensor.tensorCharFun_eq`, `IsSNDTensor.map_ofLp_eq_withDensity`.

## Source correspondence

* `main.tex`, Section 4 (lines 868–988):
  - Definition 4.1 (lines 875–883) -> `tensor3Fiber1`, `tensor3Fiber2`, `tensor3Fiber3`,
    `IsSNDTensor3`
  - Theorem 4.2 (lines 885–914), hypercubic remark (lines 916–917), and Corollary 4.3
    (lines 919–921) -> `isSNDTensor3_iff_forall_modeUnfold`,
    `forall_modeUnfold_isSNDMatrix_iff_stdGaussian`, `isSNDTensor3_iff_stdGaussian`,
    `isSNDTensor3_iff_isStdNormalVec_tensor3Vec`, `isSNDTensor3_iff_iid_entries`,
    `IsSNDTensor3.hasLaw_eval_unit`, `IsSNDTensor3.hasLaw_assocPoly_unit`,
    `isSNDTensor3_iff_frobenius_unit`, `brahmaguptaTensor3`, `brahmaguptaHypercube3`
  - $m$-order SND tensors, density, and Theorem 4.8 (lines 942–944, 969–988) -> `tensorModeFiber`,
    `IsSNDTensor`, `isSNDTensor_iff_forall_modeFiber`, `tensorCharFun`, `sndTensorPDF`,
    `IsSNDTensor.tensorCharFun_eq`, `IsSNDTensor.map_ofLp_eq_withDensity`

## Formalization Notes

* Theorem 4.2(5) -> (1) (`main.tex` lines 892, 906–914) and hypercubic remark (`main.tex` lines
  916–917): multilinear contraction normality
  $\mathcal{X} \times_1 \alpha^{(1)} \times_2 \alpha^{(2)} \times_3 \alpha^{(3)} \sim
  \mathcal{N}(0, 1)$ for unit vectors $\alpha^{(r)} \in S^{n_r - 1}$ (and cubic polynomial
  normality $\mathcal{A}\mathbf{x}^3 \sim \mathcal{N}(0, 1)$ for unit $\mathbf{x} \in S^{n-1}$) do
  not imply SND when $n_1, n_2, n_3 \ge 2$ (`brahmaguptaTensor3_hasLaw_eval_unit`,
  `brahmaguptaTensor3_not_isSNDTensor3`, `brahmaguptaHypercube3_hasLaw_assocPoly_unit`,
  `brahmaguptaHypercube3_not_isSNDTensor`); testing inner products against all unit-Frobenius-norm
  tensors restores equivalence (`isSNDTensor3_iff_frobenius_unit`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Complex PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Kronecker MatrixOrder

namespace Papers.arxiv_1908_01131

section Tensor3Fibers

variable {n₁ n₂ n₃ : ℕ}

/-- Mode-1 fiber $A(:, j, k) \in \mathbb{R}^{n_1}$ of $\mathcal{A} \in
\mathbb{R}^{n_1 \times n_2 \times n_3}$. -/
def tensor3Fiber1 (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (j : Fin n₂) (k : Fin n₃) :
    EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 (fun i ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k))
theorem tensor3Fiber1_def (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (j : Fin n₂) (k : Fin n₃) :
    tensor3Fiber1 𝒜 j k = WithLp.toLp 2
      (fun i ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)) := rfl
@[simp, grind =] theorem tensor3Fiber1_apply (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (j : Fin n₂)
    (k : Fin n₃) (i : Fin n₁) : tensor3Fiber1 𝒜 j k i =
      𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl

/-- Mode-2 fiber $A(i, :, k) \in \mathbb{R}^{n_2}$ of $\mathcal{A} \in
\mathbb{R}^{n_1 \times n_2 \times n_3}$. -/
def tensor3Fiber2 (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁) (k : Fin n₃) :
    EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 (fun j ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k))
theorem tensor3Fiber2_def (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁) (k : Fin n₃) :
    tensor3Fiber2 𝒜 i k = WithLp.toLp 2
      (fun j ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)) := rfl
@[simp, grind =] theorem tensor3Fiber2_apply (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁)
    (k : Fin n₃) (j : Fin n₂) : tensor3Fiber2 𝒜 i k j =
      𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl

/-- Mode-3 fiber $A(i, j, :) \in \mathbb{R}^{n_3}$ of $\mathcal{A} \in
\mathbb{R}^{n_1 \times n_2 \times n_3}$. -/
def tensor3Fiber3 (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁) (j : Fin n₂) :
    EuclideanSpace ℝ (Fin n₃) :=
  WithLp.toLp 2 (fun k ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k))
theorem tensor3Fiber3_def (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁) (j : Fin n₂) :
    tensor3Fiber3 𝒜 i j = WithLp.toLp 2
      (fun k ↦ 𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)) := rfl
@[simp, grind =] theorem tensor3Fiber3_apply (𝒜 : RealTensor 3 ![n₁, n₂, n₃]) (i : Fin n₁)
    (j : Fin n₂) (k : Fin n₃) : tensor3Fiber3 𝒜 i j k =
      𝒜 (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := rfl

/-- Third-order standard normal distribution $\mathcal{A} \sim
\mathcal{N}(0, I_{n_1}, I_{n_2}, I_{n_3})$ characterized by i.i.d. standard normal mode-1, mode-2,
and mode-3 fibers. -/
def IsSNDTensor3 {Ω : Type*} [MeasurableSpace Ω]
    (𝒜 : Ω → RealTensor 3 ![n₁, n₂, n₃]) (P : Measure Ω) : Prop :=
  (ProbabilityTheory.iIndepFun (fun (p : Fin n₂ × Fin n₃) ω ↦ tensor3Fiber1 (𝒜 ω) p.1 p.2) P ∧
    ∀ (j : Fin n₂) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber1 (𝒜 ω) j k) P) ∧
  (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₃) ω ↦ tensor3Fiber2 (𝒜 ω) p.1 p.2) P ∧
    ∀ (i : Fin n₁) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber2 (𝒜 ω) i k) P) ∧
  (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₂) ω ↦ tensor3Fiber3 (𝒜 ω) p.1 p.2) P ∧
    ∀ (i : Fin n₁) (j : Fin n₂), IsStdNormalVec (fun ω ↦ tensor3Fiber3 (𝒜 ω) i j) P)
theorem isSNDTensor3_def {Ω : Type*} [MeasurableSpace Ω]
    (𝒜 : Ω → RealTensor 3 ![n₁, n₂, n₃]) (P : Measure Ω) : IsSNDTensor3 𝒜 P =
      ((ProbabilityTheory.iIndepFun (fun (p : Fin n₂ × Fin n₃) ω ↦ tensor3Fiber1 (𝒜 ω) p.1 p.2) P ∧
        ∀ (j : Fin n₂) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber1 (𝒜 ω) j k) P) ∧
      (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₃) ω ↦ tensor3Fiber2 (𝒜 ω) p.1 p.2) P ∧
        ∀ (i : Fin n₁) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber2 (𝒜 ω) i k) P) ∧
      (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₂) ω ↦ tensor3Fiber3 (𝒜 ω) p.1 p.2) P ∧
        ∀ (i : Fin n₁) (j : Fin n₂), IsStdNormalVec (fun ω ↦ tensor3Fiber3 (𝒜 ω) i j) P)) := rfl
@[simp, grind =] theorem isSNDTensor3_iff {Ω : Type*} [MeasurableSpace Ω]
    (𝒜 : Ω → RealTensor 3 ![n₁, n₂, n₃]) (P : Measure Ω) : IsSNDTensor3 𝒜 P ↔
      (ProbabilityTheory.iIndepFun (fun (p : Fin n₂ × Fin n₃) ω ↦ tensor3Fiber1 (𝒜 ω) p.1 p.2) P ∧
        ∀ (j : Fin n₂) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber1 (𝒜 ω) j k) P) ∧
      (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₃) ω ↦ tensor3Fiber2 (𝒜 ω) p.1 p.2) P ∧
        ∀ (i : Fin n₁) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber2 (𝒜 ω) i k) P) ∧
      (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₂) ω ↦ tensor3Fiber3 (𝒜 ω) p.1 p.2) P ∧
        ∀ (i : Fin n₁) (j : Fin n₂), IsStdNormalVec (fun ω ↦ tensor3Fiber3 (𝒜 ω) i j) P) := Iff.rfl

end Tensor3Fibers

/-! ### General $m$-order SND tensors, mode fibers, and coordinate/unfolding equivalences -/

section GeneralSNDTensor

/-- Mode-$k$ fiber $a[k, J] \in \mathbb{R}^{d_k}$ of $\mathcal{A} \in
\mathbb{R}^{d_1 \times \cdots \times d_m}$, defined as column $J$ of `RealTensor.modeUnfold 𝒜 k`. -/
def tensorModeFiber {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d) (k : Fin m)
    (J : RealTensor.ModeRestIdx d k) : EuclideanSpace ℝ (Fin (d k)) :=
  WithLp.toLp 2 (fun i ↦ RealTensor.modeUnfold 𝒜 k i J)
theorem tensorModeFiber_def {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d) (k : Fin m)
    (J : RealTensor.ModeRestIdx d k) :
    tensorModeFiber 𝒜 k J = WithLp.toLp 2 (fun i ↦ RealTensor.modeUnfold 𝒜 k i J) := rfl
@[simp, grind =] theorem tensorModeFiber_apply {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d)
    (k : Fin m) (J : RealTensor.ModeRestIdx d k) (i : Fin (d k)) :
    tensorModeFiber 𝒜 k J i = RealTensor.modeUnfold 𝒜 k i J := rfl

/-- `tensorModeFiber 𝒜 k J` agrees with column `J` of `RealTensor.modeUnfold 𝒜 k`. -/
theorem tensorModeFiber_eq_matCol {m : ℕ} {d : Fin m → ℕ} (𝒜 : RealTensor m d) (k : Fin m)
    (J : RealTensor.ModeRestIdx d k) :
    tensorModeFiber 𝒜 k J = matCol (RealTensor.modeUnfold 𝒜 k) J := by ext i; simp

/-- $m$-order standard normal distribution $\mathcal{X} \sim
\mathcal{N}_{\mathrm{I}}(0, I_{d_1}, \dots, I_{d_m})$, defined via `stdGaussian` on
`RealTensor m d`. -/
def IsSNDTensor {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    (𝒳 : Ω → RealTensor m d) (P : Measure Ω) : Prop :=
  HasLaw 𝒳 (stdGaussian (RealTensor m d)) P
theorem isSNDTensor_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    (𝒳 : Ω → RealTensor m d) (P : Measure Ω) :
    IsSNDTensor 𝒳 P = HasLaw 𝒳 (stdGaussian (RealTensor m d)) P := rfl
@[simp, grind =] theorem isSNDTensor_iff {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    (𝒳 : Ω → RealTensor m d) (P : Measure Ω) :
    IsSNDTensor 𝒳 P ↔ HasLaw 𝒳 (stdGaussian (RealTensor m d)) P := Iff.rfl

theorem IsSNDTensor.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m d} {P : Measure Ω} (h : IsSNDTensor 𝒳 P) : IsProbabilityMeasure P :=
  HasLaw.isProbabilityMeasure h
theorem IsSNDTensor.aemeasurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m d} {P : Measure Ω} (h : IsSNDTensor 𝒳 P) : AEMeasurable 𝒳 P :=
  HasLaw.aemeasurable h

private theorem isProbabilityMeasure_of_iIndepFun' {Ω ι : Type*} [MeasurableSpace Ω]
    {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)} {f : ∀ i, Ω → β i} {P : Measure Ω}
    (hf : ProbabilityTheory.iIndepFun f P) : IsProbabilityMeasure P :=
  ⟨by simpa using hf.meas_biInter (S := ∅) (s := fun _ ↦ Set.univ) (by simp)⟩

private theorem map_ofLp_stdGaussian' (ι : Type*) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map (ofLp (p := 2)) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id

/-- An $m$-order random tensor is SND iff all entries $\mathcal{X}_I$ are i.i.d.
$\mathcal{N}(0, 1)$. -/
theorem isSNDTensor_iff_iid_entries {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}
    {𝒳 : Ω → RealTensor m d} {P : Measure Ω} : IsSNDTensor 𝒳 P ↔
      ProbabilityTheory.iIndepFun (fun (I : (k : Fin m) → Fin (d k)) ω ↦ 𝒳 ω I) P ∧
        ∀ I : (k : Fin m) → Fin (d k), HasLaw (fun ω ↦ 𝒳 ω I) (gaussianReal 0 1) P := by
  have hOfLp : MeasurePreserving
      (ofLp (p := 2) : RealTensor m d → ((k : Fin m) → Fin (d k)) → ℝ)
      (stdGaussian (RealTensor m d)) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_ofLp_stdGaussian' _⟩
  have hToLp : MeasurePreserving
      (toLp 2 : (((k : Fin m) → Fin (d k)) → ℝ) → RealTensor m d)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian (RealTensor m d)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  constructor
  · intro hSND; have hProb : IsProbabilityMeasure P := hSND.isProbabilityMeasure
    have hPi := hOfLp.fun_comp_hasLaw hSND
    have hMarg := fun I ↦ (measurePreserving_eval _ I).fun_comp_hasLaw hPi
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hMarg).mpr hPi, hMarg⟩
  · rintro ⟨hInd, hMarg⟩
    have hProb : IsProbabilityMeasure P := isProbabilityMeasure_of_iIndepFun' hInd
    exact (hToLp.fun_comp_hasLaw (hInd.hasLaw_pi hMarg)).congr (ae_of_all P fun _ ↦ rfl)

/-- Mode-$k$ column-stacking vectorization of `RealTensor.modeUnfold 𝒜 k` as a linear isometry. -/
noncomputable def modeUnfoldVecEquiv (m : ℕ) (d : Fin m → ℕ) (k : Fin m) :
    RealTensor m d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (RealTensor.ModeRestIdx d k × Fin (d k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((RealTensor.modeEquivSplit d k).trans
      (Equiv.prodComm (Fin (d k)) (RealTensor.ModeRestIdx d k)))
@[simp, grind =] theorem modeUnfoldVecEquiv_apply {m : ℕ} {d : Fin m → ℕ} (k : Fin m)
    (𝒜 : RealTensor m d) : modeUnfoldVecEquiv m d k 𝒜 = matVec (RealTensor.modeUnfold 𝒜 k) := by
  ext ⟨J, i⟩; change 𝒜 ((RealTensor.modeEquivSplit d k).symm (i, J)) =
    matVec (RealTensor.modeUnfold 𝒜 k) (J, i)
  rw [matVec_apply, RealTensor.modeUnfold_apply]

/-- Mode-$k$ unfolding `RealTensor.modeUnfold (𝒳 ω) k` is an SND matrix iff `𝒳` is SND. -/
theorem isSNDMatrix_modeUnfold_iff_isSNDTensor {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} {𝒳 : Ω → RealTensor m d} {P : Measure Ω} (k : Fin m) :
    IsSNDMatrix (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k) P ↔ IsSNDTensor 𝒳 P := by
  rw [isSNDMatrix_iff_isStdNormalVec_matVec, isStdNormalVec_iff, isSNDTensor_iff]
  let e := modeUnfoldVecEquiv m d k
  have he : MeasurePreserving e (stdGaussian _) (stdGaussian _) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  have he_symm : MeasurePreserving e.symm (stdGaussian _) (stdGaussian _) :=
    ⟨e.symm.continuous.measurable, stdGaussian_map e.symm⟩
  exact ⟨fun h ↦ (he_symm.fun_comp_hasLaw (h.congr (ae_of_all P fun ω ↦
      (modeUnfoldVecEquiv_apply k (𝒳 ω)).symm))).congr
      (ae_of_all P fun ω ↦ (e.symm_apply_apply (𝒳 ω)).symm),
    fun h ↦ (he.fun_comp_hasLaw h).congr (ae_of_all P fun ω ↦ modeUnfoldVecEquiv_apply k (𝒳 ω))⟩

private def uncurryModeFiberEquiv {m : ℕ} (d : Fin m → ℕ) (k : Fin m) :
    (RealTensor.ModeRestIdx d k → Fin (d k) → ℝ) ≃ᵐ (((r : Fin m) → Fin (d r)) → ℝ) where
  toFun g I := g (RealTensor.modeEquivSplit d k I).2 (RealTensor.modeEquivSplit d k I).1
  invFun f J i := f ((RealTensor.modeEquivSplit d k).symm (i, J))
  left_inv g := by
    ext J i; dsimp only; have h := (RealTensor.modeEquivSplit d k).apply_symm_apply (i, J)
    rw [congr_arg Prod.fst h, congr_arg Prod.snd h]
  right_inv f := by ext I; dsimp only; rw [Prod.mk.eta, Equiv.symm_apply_apply]
  measurable_toFun := Measurable.of_eval fun I ↦
    (measurable_pi_apply (RealTensor.modeEquivSplit d k I).1).comp
      (measurable_pi_apply (RealTensor.modeEquivSplit d k I).2)
  measurable_invFun := Measurable.of_eval fun J ↦ Measurable.of_eval fun i ↦
    measurable_pi_apply ((RealTensor.modeEquivSplit d k).symm (i, J))

private theorem measurePreserving_uncurryModeFiberEquiv {m : ℕ} (d : Fin m → ℕ) (k : Fin m)
    (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (uncurryModeFiberEquiv d k)
      (Measure.pi fun _ : RealTensor.ModeRestIdx d k ↦ Measure.pi fun _ : Fin (d k) ↦ ν)
      (Measure.pi fun _ : (r : Fin m) → Fin (d r) ↦ ν) := by
  refine ⟨(uncurryModeFiberEquiv d k).measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [(uncurryModeFiberEquiv d k).map_apply]
  have hpre : (uncurryModeFiberEquiv d k) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun J : RealTensor.ModeRestIdx d k ↦
        Set.univ.pi (fun i : Fin (d k) ↦ s ((RealTensor.modeEquivSplit d k).symm (i, J)))) := by
    ext g; simp only [Set.mem_preimage, Set.mem_univ_pi, uncurryModeFiberEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun h J i ↦ ?_, fun h I ↦ ?_⟩
    · have h1 := h ((RealTensor.modeEquivSplit d k).symm (i, J))
      have he := (RealTensor.modeEquivSplit d k).apply_symm_apply (i, J)
      rwa [congr_arg Prod.fst he, congr_arg Prod.snd he] at h1
    · simpa [Prod.mk.eta, Equiv.symm_apply_apply] using
        h (RealTensor.modeEquivSplit d k I).2 (RealTensor.modeEquivSplit d k I).1
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]; rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv
    ((Equiv.prodComm (RealTensor.ModeRestIdx d k) (Fin (d k))).trans
      (RealTensor.modeEquivSplit d k).symm)
    (fun p : RealTensor.ModeRestIdx d k × Fin (d k) ↦
      ν (s ((RealTensor.modeEquivSplit d k).symm (p.2, p.1))))
    (fun I : (r : Fin m) → Fin (d r) ↦ ν (s I)) fun _ ↦ rfl

/-- Along any mode $k$, the mode-$k$ fibers `tensorModeFiber (𝒳 ω) k J` are i.i.d.
$\mathcal{N}_{d_k}(0, I_{d_k})$ iff $\mathcal{X}$ is SND. -/
theorem iIndepFun_tensorModeFiber_iff_isSNDTensor {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} {𝒳 : Ω → RealTensor m d} {P : Measure Ω} (k : Fin m) :
    (ProbabilityTheory.iIndepFun (fun J ω ↦ tensorModeFiber (𝒳 ω) k J) P ∧
      ∀ J : RealTensor.ModeRestIdx d k, IsStdNormalVec (fun ω ↦ tensorModeFiber (𝒳 ω) k J) P) ↔
      IsSNDTensor 𝒳 P := by
  have hToLpF : MeasurePreserving (toLp 2 : (Fin (d k) → ℝ) → EuclideanSpace ℝ (Fin (d k)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian _) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hOfLpF : MeasurePreserving (ofLp (p := 2) : EuclideanSpace ℝ (Fin (d k)) → (Fin (d k) → ℝ))
      (stdGaussian _) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_ofLp_stdGaussian' _⟩
  have hToLpT : MeasurePreserving (toLp 2 : (((r : Fin m) → Fin (d r)) → ℝ) → RealTensor m d)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian _) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hOfLpT : MeasurePreserving (ofLp (p := 2) : RealTensor m d → ((r : Fin m) → Fin (d r)) → ℝ)
      (stdGaussian _) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_ofLp_stdGaussian' _⟩
  have hUncurry := measurePreserving_uncurryModeFiberEquiv d k (gaussianReal 0 1)
  constructor
  · rintro ⟨hInd, hMarg⟩
    have hProb : IsProbabilityMeasure P := isProbabilityMeasure_of_iIndepFun' hInd
    have hFibPi : ∀ J : RealTensor.ModeRestIdx d k,
        HasLaw (fun ω (i : Fin (d k)) ↦ RealTensor.modeUnfold (𝒳 ω) k i J)
          (Measure.pi fun _ : Fin (d k) ↦ gaussianReal 0 1) P :=
      fun J ↦ hOfLpF.fun_comp_hasLaw (hMarg J)
    have hIndPi := hInd.comp (fun _ ↦ ofLp (p := 2)) (fun _ ↦ by fun_prop)
    have hFlat : HasLaw (fun ω (I : (r : Fin m) → Fin (d r)) ↦ 𝒳 ω I)
        (Measure.pi fun _ : (r : Fin m) → Fin (d r) ↦ gaussianReal 0 1) P :=
      (hUncurry.fun_comp_hasLaw (hIndPi.hasLaw_pi hFibPi)).congr (ae_of_all P fun ω ↦ by
        ext I; dsimp [uncurryModeFiberEquiv]; rw [Prod.mk.eta, Equiv.symm_apply_apply])
    exact (hToLpT.fun_comp_hasLaw hFlat).congr (ae_of_all P fun ω ↦ by ext I; rfl)
  · intro hSND; have hProb : IsProbabilityMeasure P := hSND.isProbabilityMeasure
    have hNested : HasLaw (fun ω (J : RealTensor.ModeRestIdx d k) (i : Fin (d k)) ↦
        RealTensor.modeUnfold (𝒳 ω) k i J)
      (Measure.pi fun _ ↦ Measure.pi fun _ ↦ gaussianReal 0 1) P :=
      (hUncurry.symm.fun_comp_hasLaw (hOfLpT.fun_comp_hasLaw hSND)).congr (ae_of_all P fun _ ↦ rfl)
    have hFibPi := fun J ↦ (measurePreserving_eval _ J).fun_comp_hasLaw hNested
    exact ⟨((iIndepFun_iff_hasLaw_pi_pi hFibPi).mpr hNested).comp (fun _ ↦ toLp 2)
      (fun _ ↦ by fun_prop), fun J ↦ hToLpF.fun_comp_hasLaw (hFibPi J)⟩

/-- For $m > 0$, $\mathcal{X}$ is SND iff along every mode $k$ its mode-$k$ fibers are i.i.d.
$\mathcal{N}_{d_k}(0, I_{d_k})$. -/
theorem isSNDTensor_iff_forall_modeFiber {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} (hm : 0 < m) {P : Measure Ω} {𝒳 : Ω → RealTensor m d} :
    IsSNDTensor 𝒳 P ↔ ∀ k : Fin m,
      ProbabilityTheory.iIndepFun (fun J ω ↦ tensorModeFiber (𝒳 ω) k J) P ∧
        ∀ J : RealTensor.ModeRestIdx d k, IsStdNormalVec (fun ω ↦ tensorModeFiber (𝒳 ω) k J) P :=
  ⟨fun h k ↦ (iIndepFun_tensorModeFiber_iff_isSNDTensor k).mpr h,
    fun h ↦ (iIndepFun_tensorModeFiber_iff_isSNDTensor ⟨0, hm⟩).mp (h ⟨0, hm⟩)⟩

/-- For $m > 0$, $\mathcal{X}$ is SND iff every mode-$k$ matricization is an SND random matrix. -/
theorem isSNDTensor_iff_forall_modeUnfold {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} (hm : 0 < m) {P : Measure Ω} {𝒳 : Ω → RealTensor m d} :
    IsSNDTensor 𝒳 P ↔ ∀ k : Fin m, IsSNDMatrix (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) k) P :=
  ⟨fun h k ↦ (isSNDMatrix_modeUnfold_iff_isSNDTensor k).mpr h,
    fun h ↦ (isSNDMatrix_modeUnfold_iff_isSNDTensor ⟨0, hm⟩).mp (h ⟨0, hm⟩)⟩

/-- Multilinear evaluation of an SND tensor on unit vectors has law $\mathcal{N}(0, 1)$. -/
theorem IsSNDTensor.hasLaw_eval_unit {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} {𝒳 : Ω → RealTensor m d} {P : Measure Ω} (h : IsSNDTensor 𝒳 P)
    {α : (r : Fin m) → EuclideanSpace ℝ (Fin (d r))}
    (hα : ∀ r : Fin m, α r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d r))) 1) :
    HasLaw (fun ω ↦ RealTensor.eval (𝒳 ω) α) (gaussianReal 0 1) P := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNorm : RealTensor.outerProd α ∈ Metric.sphere (0 : RealTensor m d) 1 :=
    mem_sphere_zero_iff_norm.mpr
      (RealTensor.norm_outerProd_eq_one fun r ↦ mem_sphere_zero_iff_norm.mp (hα r))
  exact ((isStdNormalVec_iff_unit_inner h.aemeasurable).mp h _ hNorm).congr
    (ae_of_all P fun ω ↦ by dsimp only; rw [RealTensor.eval_def, real_inner_comm])

/-- Sharp Frobenius-unit characterization of $m$-order SND tensors. -/
theorem isSNDTensor_iff_frobenius_unit {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {d : Fin m → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒳 : Ω → RealTensor m d} (hX : AEMeasurable 𝒳 P) : IsSNDTensor 𝒳 P ↔
      ∀ ℬ ∈ Metric.sphere (0 : RealTensor m d) 1,
        HasLaw (fun ω ↦ ⟪ℬ, 𝒳 ω⟫) (gaussianReal 0 1) P :=
  isStdNormalVec_iff_unit_inner hX

end GeneralSNDTensor

/-! ### Third-order SND equivalence theorems, hypercubic corollary, and counterexample -/

section ThirdOrderEquivalences

variable {Ω : Type*} [MeasurableSpace Ω] {n₁ n₂ n₃ : ℕ}

private def modeRest3Equiv0 (n₁ n₂ n₃ : ℕ) :
    Fin n₂ × Fin n₃ ≃ RealTensor.ModeRestIdx ![n₁, n₂, n₃] 0 where
  toFun p s := match s with
    | ⟨⟨0, _⟩, hs⟩ => absurd rfl hs | ⟨⟨1, _⟩, _⟩ => p.1 | ⟨⟨2, _⟩, _⟩ => p.2
  invFun J := (J ⟨1, by decide⟩, J ⟨2, by decide⟩)
  left_inv _ := rfl
  right_inv J := by funext ⟨r, hr⟩; fin_cases r <;> first | exact absurd rfl hr | rfl

private def modeRest3Equiv1 (n₁ n₂ n₃ : ℕ) :
    Fin n₁ × Fin n₃ ≃ RealTensor.ModeRestIdx ![n₁, n₂, n₃] 1 where
  toFun p s := match s with
    | ⟨⟨0, _⟩, _⟩ => p.1 | ⟨⟨1, _⟩, hs⟩ => absurd rfl hs | ⟨⟨2, _⟩, _⟩ => p.2
  invFun J := (J ⟨0, by decide⟩, J ⟨2, by decide⟩)
  left_inv _ := rfl
  right_inv J := by funext ⟨r, hr⟩; fin_cases r <;> first | exact absurd rfl hr | rfl

private def modeRest3Equiv2 (n₁ n₂ n₃ : ℕ) :
    Fin n₁ × Fin n₂ ≃ RealTensor.ModeRestIdx ![n₁, n₂, n₃] 2 where
  toFun p s := match s with
    | ⟨⟨0, _⟩, _⟩ => p.1 | ⟨⟨1, _⟩, _⟩ => p.2 | ⟨⟨2, _⟩, hs⟩ => absurd rfl hs
  invFun J := (J ⟨0, by decide⟩, J ⟨1, by decide⟩)
  left_inv _ := rfl
  right_inv J := by funext ⟨r, hr⟩; fin_cases r <;> first | exact absurd rfl hr | rfl

private theorem tensor3Fiber1_eq_modeFiber (𝒜 : RealTensor 3 ![n₁, n₂, n₃])
    (j : Fin n₂) (k : Fin n₃) : tensor3Fiber1 𝒜 j k =
      (tensorModeFiber 𝒜 0 (modeRest3Equiv0 n₁ n₂ n₃ (j, k)) : EuclideanSpace ℝ (Fin n₁)) := by
  ext i; refine congr_arg (fun I ↦ 𝒜 I) ((RealTensor.modeEquivSplit ![n₁, n₂, n₃] 0).injective ?_)
  rw [Equiv.apply_symm_apply]; refine Prod.ext rfl (funext fun ⟨r, hr⟩ ↦ ?_)
  fin_cases r <;> first | exact absurd rfl hr | rfl

private theorem tensor3Fiber2_eq_modeFiber (𝒜 : RealTensor 3 ![n₁, n₂, n₃])
    (i : Fin n₁) (k : Fin n₃) : tensor3Fiber2 𝒜 i k =
      (tensorModeFiber 𝒜 1 (modeRest3Equiv1 n₁ n₂ n₃ (i, k)) : EuclideanSpace ℝ (Fin n₂)) := by
  ext j; refine congr_arg (fun I ↦ 𝒜 I) ((RealTensor.modeEquivSplit ![n₁, n₂, n₃] 1).injective ?_)
  rw [Equiv.apply_symm_apply]; refine Prod.ext rfl (funext fun ⟨r, hr⟩ ↦ ?_)
  fin_cases r <;> first | exact absurd rfl hr | rfl

private theorem tensor3Fiber3_eq_modeFiber (𝒜 : RealTensor 3 ![n₁, n₂, n₃])
    (i : Fin n₁) (j : Fin n₂) : tensor3Fiber3 𝒜 i j =
      (tensorModeFiber 𝒜 2 (modeRest3Equiv2 n₁ n₂ n₃ (i, j)) : EuclideanSpace ℝ (Fin n₃)) := by
  ext k; refine congr_arg (fun I ↦ 𝒜 I) ((RealTensor.modeEquivSplit ![n₁, n₂, n₃] 2).injective ?_)
  rw [Equiv.apply_symm_apply]; refine Prod.ext rfl (funext fun ⟨r, hr⟩ ↦ ?_)
  fin_cases r <;> first | exact absurd rfl hr | rfl

private theorem iIndepFun_reindex_and_forall_iff {ι κ β : Type*} [MeasurableSpace β]
    (e : ι ≃ κ) {f : κ → Ω → β} {q : (Ω → β) → Prop} {P : Measure Ω} :
    (ProbabilityTheory.iIndepFun (fun i ↦ f (e i)) P ∧ ∀ i, q (f (e i))) ↔
      (ProbabilityTheory.iIndepFun f P ∧ ∀ k, q (f k)) := by
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.precomp e.injective⟩
    ⟨fun h k ↦ by simpa using h (e.symm k), fun h i ↦ h (e i)⟩
  have he : f = fun k ↦ (fun i ↦ f (e i)) (e.symm k) := by funext k; simp
  rw [he]; exact h.precomp e.symm.injective

/-- For third-order random tensors, `IsSNDTensor` coincides unconditionally with `IsSNDTensor3`. -/
theorem isSNDTensor_three_iff_isSNDTensor3 {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω} :
    IsSNDTensor 𝒳 P ↔ IsSNDTensor3 𝒳 P := by
  let g0 : RealTensor.ModeRestIdx ![n₁, n₂, n₃] 0 → Ω → EuclideanSpace ℝ (Fin n₁) :=
    fun J ω ↦ tensorModeFiber (𝒳 ω) 0 J
  let g1 : RealTensor.ModeRestIdx ![n₁, n₂, n₃] 1 → Ω → EuclideanSpace ℝ (Fin n₂) :=
    fun J ω ↦ tensorModeFiber (𝒳 ω) 1 J
  let g2 : RealTensor.ModeRestIdx ![n₁, n₂, n₃] 2 → Ω → EuclideanSpace ℝ (Fin n₃) :=
    fun J ω ↦ tensorModeFiber (𝒳 ω) 2 J
  have h0 : (ProbabilityTheory.iIndepFun (fun (p : Fin n₂ × Fin n₃) ω ↦
        tensor3Fiber1 (𝒳 ω) p.1 p.2) P ∧
      ∀ (j : Fin n₂) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber1 (𝒳 ω) j k) P) ↔
      IsSNDTensor 𝒳 P := by
    simp_rw [tensor3Fiber1_eq_modeFiber]
    exact (and_congr Iff.rfl Prod.forall').symm.trans <|
      (iIndepFun_reindex_and_forall_iff (modeRest3Equiv0 n₁ n₂ n₃) (f := g0)
        (q := fun Y ↦ IsStdNormalVec Y P)).trans (iIndepFun_tensorModeFiber_iff_isSNDTensor 0)
  have h1 : (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₃) ω ↦
        tensor3Fiber2 (𝒳 ω) p.1 p.2) P ∧
      ∀ (i : Fin n₁) (k : Fin n₃), IsStdNormalVec (fun ω ↦ tensor3Fiber2 (𝒳 ω) i k) P) ↔
      IsSNDTensor 𝒳 P := by
    simp_rw [tensor3Fiber2_eq_modeFiber]
    exact (and_congr Iff.rfl Prod.forall').symm.trans <|
      (iIndepFun_reindex_and_forall_iff (modeRest3Equiv1 n₁ n₂ n₃) (f := g1)
        (q := fun Y ↦ IsStdNormalVec Y P)).trans (iIndepFun_tensorModeFiber_iff_isSNDTensor 1)
  have h2 : (ProbabilityTheory.iIndepFun (fun (p : Fin n₁ × Fin n₂) ω ↦
        tensor3Fiber3 (𝒳 ω) p.1 p.2) P ∧
      ∀ (i : Fin n₁) (j : Fin n₂), IsStdNormalVec (fun ω ↦ tensor3Fiber3 (𝒳 ω) i j) P) ↔
      IsSNDTensor 𝒳 P := by
    simp_rw [tensor3Fiber3_eq_modeFiber]
    exact (and_congr Iff.rfl Prod.forall').symm.trans <|
      (iIndepFun_reindex_and_forall_iff (modeRest3Equiv2 n₁ n₂ n₃) (f := g2)
        (q := fun Y ↦ IsStdNormalVec Y P)).trans (iIndepFun_tensorModeFiber_iff_isSNDTensor 2)
  rw [isSNDTensor3_iff, h0, h1, h2]; tauto

theorem IsSNDTensor3.isSNDTensor {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω}
    (h : IsSNDTensor3 𝒳 P) : IsSNDTensor 𝒳 P := isSNDTensor_three_iff_isSNDTensor3.mpr h
theorem IsSNDTensor3.isProbabilityMeasure {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω}
    (h : IsSNDTensor3 𝒳 P) : IsProbabilityMeasure P := h.isSNDTensor.isProbabilityMeasure
theorem IsSNDTensor3.aemeasurable {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω}
    (h : IsSNDTensor3 𝒳 P) : AEMeasurable 𝒳 P := h.isSNDTensor.aemeasurable

/-- Equivalence `(1) ↔ (2)`: $\mathcal{X}$ is SND iff every mode unfolding $\mathcal{X}[l]$ is an
SND random matrix. -/
theorem isSNDTensor3_iff_forall_modeUnfold {P : Measure Ω} {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} :
    IsSNDTensor3 𝒳 P ↔ ∀ l : Fin 3, IsSNDMatrix (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) l) P := by
  rw [← isSNDTensor_three_iff_isSNDTensor3, isSNDTensor_iff_forall_modeUnfold (by omega)]

/-- Equivalence `(2) ↔ (3)` on `RealTensor`: all three mode unfoldings are SND matrices iff
$\mathcal{X}$ has standard Gaussian law on `RealTensor 3 ![n₁, n₂, n₃]`. -/
theorem forall_modeUnfold_isSNDMatrix_iff_stdGaussian {P : Measure Ω}
    {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} :
    (∀ l : Fin 3, IsSNDMatrix (fun ω ↦ RealTensor.modeUnfold (𝒳 ω) l) P) ↔
      HasLaw 𝒳 (stdGaussian (RealTensor 3 ![n₁, n₂, n₃])) P :=
  (isSNDTensor_iff_forall_modeUnfold (by omega)).symm

/-- Equivalence `(1) ↔ (3)` on `RealTensor`: `IsSNDTensor3 𝒳 P` holds iff $\mathcal{X}$ has
standard Gaussian law on `RealTensor 3 ![n₁, n₂, n₃]`. -/
theorem isSNDTensor3_iff_stdGaussian {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω} :
    IsSNDTensor3 𝒳 P ↔ HasLaw 𝒳 (stdGaussian (RealTensor 3 ![n₁, n₂, n₃])) P :=
  isSNDTensor_three_iff_isSNDTensor3.symm

/-- Product-tuple splitting of `(r : Fin 3) → Fin (![n₁, n₂, n₃] r)`. -/
def tensor3IdxEquivProd (n₁ n₂ n₃ : ℕ) :
    ((r : Fin 3) → Fin (![n₁, n₂, n₃] r)) ≃ (Fin n₁ × Fin n₂) × Fin n₃ where
  toFun I := ((I 0, I 1), I 2)
  invFun p r := match r with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2
  left_inv I := by funext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- Canonical index equivalence between `(r : Fin 3) → Fin (![n₁, n₂, n₃] r)` and
`Fin (n₁ * n₂ * n₃)`. -/
def tensor3IdxEquivFin (n₁ n₂ n₃ : ℕ) :
    ((r : Fin 3) → Fin (![n₁, n₂, n₃] r)) ≃ Fin (n₁ * n₂ * n₃) :=
  (tensor3IdxEquivProd n₁ n₂ n₃).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin n₃))).trans finProdFinEquiv)

/-- Flattened vectorization $\mathrm{vec}(\mathcal{A}) \in \mathbb{R}^{n_1 n_2 n_3}$ of a
third-order tensor as a linear isometry. -/
noncomputable def tensor3Vec {n₁ n₂ n₃ : ℕ} :
    RealTensor 3 ![n₁, n₂, n₃] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n₁ * n₂ * n₃)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (tensor3IdxEquivFin n₁ n₂ n₃)

/-- Flattened `Fin (n₁ * n₂ * n₃)` version of `(1) ↔ (3)`: $\mathcal{X}$ is SND iff
$\mathrm{vec}(\mathcal{X}) \sim \mathcal{N}_{n_1 n_2 n_3}(0, I_{n_1 n_2 n_3})$. -/
theorem isSNDTensor3_iff_isStdNormalVec_tensor3Vec
    {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω} :
    IsSNDTensor3 𝒳 P ↔ IsStdNormalVec (fun ω ↦ tensor3Vec (𝒳 ω)) P := by
  rw [← isSNDTensor_three_iff_isSNDTensor3, isSNDTensor_iff, isStdNormalVec_iff]
  have he : MeasurePreserving (tensor3Vec (n₁ := n₁) (n₂ := n₂) (n₃ := n₃))
      (stdGaussian _) (stdGaussian _) := ⟨tensor3Vec.continuous.measurable, stdGaussian_map _⟩
  have he_symm : MeasurePreserving (tensor3Vec (n₁ := n₁) (n₂ := n₂) (n₃ := n₃)).symm
      (stdGaussian _) (stdGaussian _) :=
    ⟨tensor3Vec.symm.continuous.measurable, stdGaussian_map _⟩
  exact ⟨fun h ↦ he.fun_comp_hasLaw h, fun h ↦
    (he_symm.fun_comp_hasLaw h).congr (ae_of_all P fun ω ↦ (tensor3Vec.symm_apply_apply _).symm)⟩

/-- Equivalence `(1) ↔ (4)`: $\mathcal{X}$ is SND iff all entries $\mathcal{X}_{ijk}$ are i.i.d.
$\mathcal{N}(0, 1)$. -/
theorem isSNDTensor3_iff_iid_entries {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω} :
    IsSNDTensor3 𝒳 P ↔
      ProbabilityTheory.iIndepFun
        (fun (I : (r : Fin 3) → Fin (![n₁, n₂, n₃] r)) ω ↦ 𝒳 ω I) P ∧
      ∀ I : (r : Fin 3) → Fin (![n₁, n₂, n₃] r),
        HasLaw (fun ω ↦ 𝒳 ω I) (gaussianReal 0 1) P := by
  rw [← isSNDTensor_three_iff_isSNDTensor3, isSNDTensor_iff_iid_entries]

/-- Implication `(1) → (5)`: if $\mathcal{X}$ is SND and each $\alpha^{(r)} \in S^{n_r - 1}$, then
$\mathcal{X} \times_1 \alpha^{(1)} \times_2 \alpha^{(2)} \times_3 \alpha^{(3)} \sim
\mathcal{N}(0, 1)$. -/
theorem IsSNDTensor3.hasLaw_eval_unit {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} {P : Measure Ω}
    (h : IsSNDTensor3 𝒳 P) {α : (r : Fin 3) → EuclideanSpace ℝ (Fin (![n₁, n₂, n₃] r))}
    (hα : ∀ r : Fin 3, α r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (![n₁, n₂, n₃] r))) 1) :
    HasLaw (fun ω ↦ RealTensor.eval (𝒳 ω) α) (gaussianReal 0 1) P :=
  h.isSNDTensor.hasLaw_eval_unit hα

/-- Index equivalence between `Fin 3 → Fin n` and `(r : Fin 3) → Fin (![n, n, n] r)`. -/
def hypercube3IdxEquiv (n : ℕ) :
    (Fin 3 → Fin n) ≃ ((r : Fin 3) → Fin (![n, n, n] r)) where
  toFun I r := match r with | ⟨0, _⟩ => I 0 | ⟨1, _⟩ => I 1 | ⟨2, _⟩ => I 2
  invFun J r := match r with | ⟨0, _⟩ => J 0 | ⟨1, _⟩ => J 1 | ⟨2, _⟩ => J 2
  left_inv I := by funext r; fin_cases r <;> rfl
  right_inv J := by funext r; fin_cases r <;> rfl

/-- Canonical linear isometry between `HypercubeTensor 3 n` and `RealTensor 3 ![n, n, n]`. -/
noncomputable def hypercube3Equiv (n : ℕ) : HypercubeTensor 3 n ≃ₗᵢ[ℝ] RealTensor 3 ![n, n, n] :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (hypercube3IdxEquiv n)

/-- For any hypercubic SND tensor $\mathcal{A} \in \mathcal{T}_{m;n}$ and $\mathbf{x} \in S^{n-1}$,
$\mathcal{A}\mathbf{x}^m \sim \mathcal{N}(0, 1)$. -/
theorem IsSNDTensor.hasLaw_assocPoly_unit {m n : ℕ} {𝒜 : Ω → HypercubeTensor m n} {P : Measure Ω}
    (h : IsSNDTensor 𝒜 P) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasLaw (fun ω ↦ assocPoly (𝒜 ω) x) (gaussianReal 0 1) P := by
  simpa [assocPoly_def] using h.hasLaw_eval_unit (α := fun _ : Fin m ↦ x) (fun _ ↦ hx)

/-- Hypercubic third-order polynomial corollary: if `hypercube3Equiv n (𝒜 ω)` is SND and
$\mathbf{x} \in S^{n-1}$, then $\mathcal{A}\mathbf{x}^3 \sim \mathcal{N}(0, 1)$. -/
theorem IsSNDTensor3.hasLaw_assocPoly_unit {n : ℕ} {𝒜 : Ω → HypercubeTensor 3 n} {P : Measure Ω}
    (h : IsSNDTensor3 (fun ω ↦ hypercube3Equiv n (𝒜 ω)) P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasLaw (fun ω ↦ assocPoly (𝒜 ω) x) (gaussianReal 0 1) P := by
  have he : MeasurePreserving (hypercube3Equiv n).symm (stdGaussian _) (stdGaussian _) :=
    ⟨(hypercube3Equiv n).symm.continuous.measurable, stdGaussian_map (hypercube3Equiv n).symm⟩
  have hSND : IsSNDTensor 𝒜 P :=
    (he.fun_comp_hasLaw h.isSNDTensor).congr
      (ae_of_all P fun ω ↦ ((hypercube3Equiv n).symm_apply_apply (𝒜 ω)).symm)
  exact hSND.hasLaw_assocPoly_unit hx

/-- Sharp Frobenius-unit characterization of third-order SND tensors. -/
theorem isSNDTensor3_iff_frobenius_unit {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒳 : Ω → RealTensor 3 ![n₁, n₂, n₃]} (hX : AEMeasurable 𝒳 P) : IsSNDTensor3 𝒳 P ↔
      ∀ ℬ ∈ Metric.sphere (0 : RealTensor 3 ![n₁, n₂, n₃]) 1,
        HasLaw (fun ω ↦ ⟪ℬ, 𝒳 ω⟫) (gaussianReal 0 1) P := by
  rw [← isSNDTensor_three_iff_isSNDTensor3, isSNDTensor_iff_frobenius_unit hX]

private theorem sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ I : Fin 3 → Fin 2, f I) = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      f (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun I : Fin 3 → Fin 2 ↦ ((I 0, I 1), I 2)
      invFun := fun p r ↦ match r with | ⟨0, _⟩ => p.1.1 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.2
      left_inv := fun I ↦ by funext r; fin_cases r <;> rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun I ↦ congr_arg f (by funext r; fin_cases r <;> rfl)

/-- Explicit $2 \times 2 \times 2$ random tensor driven by $z \sim \mathcal{N}_4(0, I_4)$ whose
frontal slices are `brahmaguptaMatrix` on $(z_0, z_1)$ and $(z_2, z_3)$. -/
noncomputable def brahmaguptaTensor3 (z : EuclideanSpace ℝ (Fin 4)) : RealTensor 3 ![2, 2, 2] :=
  hypercube3Equiv 2 <| WithLp.toLp 2 fun I : Fin 3 → Fin 2 ↦
    if I 2 = 0 then brahmaguptaMatrix (WithLp.toLp 2 ![z 0, z 1]) (I 0) (I 1)
    else brahmaguptaMatrix (WithLp.toLp 2 ![z 2, z 3]) (I 0) (I 1)

@[fun_prop] theorem measurable_brahmaguptaTensor3 : Measurable brahmaguptaTensor3 := by
  have hm01 : Measurable (fun z : EuclideanSpace ℝ (Fin 4) ↦
      (WithLp.toLp 2 ![z 0, z 1] : EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp <| Measurable.of_eval fun r : Fin 2 ↦ by
      rcases r with ⟨_ | ⟨_ | _⟩, hr⟩ <;>
        first | omega | exact (PiLp.continuous_apply 2 _ _).measurable
  have hm23 : Measurable (fun z : EuclideanSpace ℝ (Fin 4) ↦
      (WithLp.toLp 2 ![z 2, z 3] : EuclideanSpace ℝ (Fin 2))) :=
    (PiLp.continuous_toLp 2 _).measurable.comp <| Measurable.of_eval fun r : Fin 2 ↦ by
      rcases r with ⟨_ | ⟨_ | _⟩, hr⟩ <;>
        first | omega | exact (PiLp.continuous_apply 2 _ _).measurable
  refine (hypercube3Equiv 2).continuous.measurable.comp <|
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun I : Fin 3 → Fin 2 ↦ ?_)
  by_cases hk : I 2 = 0 <;> simp only [hk, ↓reduceIte]
  · exact (Matrix.measurable_apply (i := I 0) (j := I 1)).comp
      (measurable_brahmaguptaMatrix.comp hm01)
  · exact (Matrix.measurable_apply (i := I 0) (j := I 1)).comp
      (measurable_brahmaguptaMatrix.comp hm23)

/-- Every unit-sphere multilinear contraction of `brahmaguptaTensor3` has law $\mathcal{N}(0, 1)$
under `stdGaussian (EuclideanSpace ℝ (Fin 4))`. -/
theorem brahmaguptaTensor3_hasLaw_eval_unit
    (α : (r : Fin 3) → EuclideanSpace ℝ (Fin (![2, 2, 2] r)))
    (hα : ∀ r : Fin 3, α r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (![2, 2, 2] r))) 1) :
    HasLaw (fun z ↦ RealTensor.eval (brahmaguptaTensor3 z) α) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let α₀ : EuclideanSpace ℝ (Fin 2) := α 0; let α₁ : EuclideanSpace ℝ (Fin 2) := α 1
  let α₂ : EuclideanSpace ℝ (Fin 2) := α 2
  have h0 : ‖α₀‖ = 1 := mem_sphere_zero_iff_norm.mp (hα 0)
  have h1 : ‖α₁‖ = 1 := mem_sphere_zero_iff_norm.mp (hα 1)
  have h2 : ‖α₂‖ = 1 := mem_sphere_zero_iff_norm.mp (hα 2)
  have hsq0 : (α₀ 0) ^ 2 + (α₀ 1) ^ 2 = 1 := by
    have h : ‖α₀‖ ^ 2 = 1 ^ 2 := by rw [h0]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hsq1 : (α₁ 0) ^ 2 + (α₁ 1) ^ 2 = 1 := by
    have h : ‖α₁‖ ^ 2 = 1 ^ 2 := by rw [h1]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hsq2 : (α₂ 0) ^ 2 + (α₂ 1) ^ 2 = 1 := by
    have h : ‖α₂‖ ^ 2 = 1 ^ 2 := by rw [h2]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  let a : ℝ := α₀ 0 * α₁ 0 + α₀ 1 * α₁ 1; let b : ℝ := α₀ 0 * α₁ 1 - α₀ 1 * α₁ 0
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![α₂ 0 * a, α₂ 0 * b, α₂ 1 * a, α₂ 1 * b]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    calc (α₂ 0 * a) ^ 2 + (α₂ 0 * b) ^ 2 + (α₂ 1 * a) ^ 2 + (α₂ 1 * b) ^ 2
      _ = ((α₂ 0) ^ 2 + (α₂ 1) ^ 2) * ((α₀ 0) ^ 2 + (α₀ 1) ^ 2) * ((α₁ 0) ^ 2 + (α₁ 1) ^ 2) := by
        dsimp [a, b]; ring
      _ = 1 ^ 2 := by rw [hsq2, hsq0, hsq1]; norm_num
  have hStd : IsStdNormalVec (id : EuclideanSpace ℝ (Fin 4) → _) (stdGaussian _) := HasLaw.id
  refine ((isStdNormalVec_iff_unit_inner measurable_id.aemeasurable).mp hStd u hu).congr
    (ae_of_all _ fun z ↦ ?_)
  dsimp only [id_eq]
  rw [RealTensor.eval_eq_sum, ← Equiv.sum_comp (hypercube3IdxEquiv 2), sum_fin3_fin2]
  have hterm : ∀ (i j k : Fin 2),
      brahmaguptaTensor3 z (hypercube3IdxEquiv 2
        (fun r ↦ match r with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k)) *
      (∏ r : Fin 3, α r (hypercube3IdxEquiv 2
        (fun s ↦ match s with | ⟨0, _⟩ => i | ⟨1, _⟩ => j | ⟨2, _⟩ => k) r)) =
      (if k = 0 then brahmaguptaMatrix (WithLp.toLp 2 ![z 0, z 1]) i j
        else brahmaguptaMatrix (WithLp.toLp 2 ![z 2, z 3]) i j) *
        (α₀ i * α₁ j * α₂ k) := fun i j k ↦ by
    rw [Fin.prod_univ_three]; refine congr_arg₂ (· * ·) ?_ rfl
    change (WithLp.toLp 2 (fun I : Fin 3 → Fin 2 ↦
      if I 2 = 0 then brahmaguptaMatrix (WithLp.toLp 2 ![z 0, z 1]) (I 0) (I 1)
      else brahmaguptaMatrix (WithLp.toLp 2 ![z 2, z 3]) (I 0) (I 1)) : HypercubeTensor 3 2)
        ((hypercube3IdxEquiv 2).symm (hypercube3IdxEquiv 2 _)) = _
    rw [Equiv.symm_apply_apply]
  simp_rw [hterm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    Fin.sum_univ_two, ↓reduceIte, one_ne_zero, u, a, b, brahmaguptaMatrix_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `brahmaguptaTensor3` is not a third-order SND tensor under
`stdGaussian (EuclideanSpace ℝ (Fin 4))`, refuting the converse `(5) → (1)`. -/
theorem brahmaguptaTensor3_not_isSNDTensor3 :
    ¬ IsSNDTensor3 brahmaguptaTensor3 (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  intro hSND
  let ℬ₀ : HypercubeTensor 3 2 := WithLp.toLp 2 fun I : Fin 3 → Fin 2 ↦
    if I 2 = 0 ∧ I 0 = I 1 then (1 / Real.sqrt 2 : ℝ) else 0
  let ℬ : RealTensor 3 ![2, 2, 2] := hypercube3Equiv 2 ℬ₀
  have hℬ : ℬ ∈ Metric.sphere (0 : RealTensor 3 ![2, 2, 2]) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, sum_fin3_fin2]
    simp only [ℬ₀, Fin.sum_univ_two, one_ne_zero, false_and, ↓reduceIte, zero_ne_one, and_false,
      and_self]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hLaw1 := (isSNDTensor3_iff_frobenius_unit measurable_brahmaguptaTensor3.aemeasurable).mp
    hSND ℬ hℬ
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simp [u]
  have hStd : IsStdNormalVec (id : EuclideanSpace ℝ (Fin 4) → _) (stdGaussian _) := HasLaw.id
  have hZ0 : HasLaw (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) (gaussianReal 0 1) (stdGaussian _) :=
    ((isStdNormalVec_iff_unit_inner measurable_id.aemeasurable).mp hStd u hu).congr
      (ae_of_all _ fun z ↦ by dsimp only; simp [PiLp.inner_apply, Fin.sum_univ_four, u])
  have hInnerEq : ∀ z : EuclideanSpace ℝ (Fin 4),
      ⟪ℬ, brahmaguptaTensor3 z⟫ = Real.sqrt 2 * z 0 := fun z ↦ by
    dsimp only [ℬ, brahmaguptaTensor3]; rw [LinearIsometryEquiv.inner_map_map, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]; rw [sum_fin3_fin2]
    simp only [Fin.sum_univ_two, ℬ₀, brahmaguptaMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, false_and, ↓reduceIte,
      zero_ne_one, and_false, and_self, mul_zero, add_zero, zero_add]
    have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by norm_num)), Real.mul_self_sqrt (by norm_num)]
    calc z 0 * (1 / Real.sqrt 2) + z 0 * (1 / Real.sqrt 2)
      _ = (2 / Real.sqrt 2) * z 0 := by ring
      _ = Real.sqrt 2 * z 0 := by rw [h2]
  have hScale : HasLaw (fun x : ℝ ↦ Real.sqrt 2 * x) (gaussianReal 0 2) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    convert gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt 2) using 2
    · ring
    · ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hLaw2 := (hScale.comp hZ0).congr (ae_of_all _ fun z ↦ hInnerEq z)
  have hvar := congr_arg (fun m : Measure ℝ ↦ Var[id; m]) (hLaw1.map_eq.symm.trans hLaw2.map_eq)
  simp only [variance_id_gaussianReal] at hvar; norm_num at hvar

/-- Hypercubic view of `brahmaguptaTensor3` in `HypercubeTensor 3 2` ($\mathcal{T}_{3;2}$). -/
noncomputable def brahmaguptaHypercube3 (z : EuclideanSpace ℝ (Fin 4)) : HypercubeTensor 3 2 :=
  (hypercube3Equiv 2).symm (brahmaguptaTensor3 z)

/-- For every unit vector $\mathbf{x} \in S^1 \subset \mathbb{R}^2$,
$\mathcal{A}(z)\mathbf{x}^3 \sim \mathcal{N}(0, 1)$ for $\mathcal{A} =
\mathrm{brahmaguptaHypercube3}$. -/
theorem brahmaguptaHypercube3_hasLaw_assocPoly_unit (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    HasLaw (fun z ↦ assocPoly (brahmaguptaHypercube3 z) x) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  let α : (r : Fin 3) → EuclideanSpace ℝ (Fin (![2, 2, 2] r)) :=
    fun r ↦ match r with | ⟨0, _⟩ => x | ⟨1, _⟩ => x | ⟨2, _⟩ => x
  have hα : ∀ r : Fin 3, α r ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (![2, 2, 2] r))) 1 :=
    fun r ↦ by fin_cases r <;> exact hx
  refine (brahmaguptaTensor3_hasLaw_eval_unit α hα).congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [brahmaguptaHypercube3]
  rw [assocPoly_def, RealTensor.eval_eq_sum, RealTensor.eval_eq_sum,
    ← Equiv.sum_comp (hypercube3IdxEquiv 2)]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI : ((hypercube3Equiv 2).symm (brahmaguptaTensor3 z)) I =
      brahmaguptaTensor3 z (hypercube3IdxEquiv 2 I) := by
    simp [hypercube3Equiv, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [hI]; exact congr_arg _ (Finset.prod_congr rfl fun r _ ↦ by fin_cases r <;> rfl)

/-- `brahmaguptaHypercube3` is neither an `IsSNDTensor` nor an `IsSNDTensor3` under
`hypercube3Equiv 2`, refuting the literal `"if"` converse for $\mathcal{A}\mathbf{x}^3 \sim
\mathcal{N}(0, 1)$ on $S^{n-1}$ when $n = 2$. -/
theorem brahmaguptaHypercube3_not_isSNDTensor :
    ¬ IsSNDTensor brahmaguptaHypercube3 (stdGaussian (EuclideanSpace ℝ (Fin 4))) ∧
      ¬ IsSNDTensor3 (fun z ↦ hypercube3Equiv 2 (brahmaguptaHypercube3 z))
          (stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
  have heq : (fun z ↦ hypercube3Equiv 2 (brahmaguptaHypercube3 z)) = brahmaguptaTensor3 := by
    funext z; exact (hypercube3Equiv 2).apply_symm_apply (brahmaguptaTensor3 z)
  refine ⟨fun hSND ↦ ?_, fun hSND3 ↦ brahmaguptaTensor3_not_isSNDTensor3 (heq ▸ hSND3)⟩
  have he : MeasurePreserving (hypercube3Equiv 2) (stdGaussian _) (stdGaussian _) :=
    ⟨(hypercube3Equiv 2).continuous.measurable, stdGaussian_map (hypercube3Equiv 2)⟩
  have h3 : IsSNDTensor brahmaguptaTensor3 (stdGaussian (EuclideanSpace ℝ (Fin 4))) :=
    (he.fun_comp_hasLaw hSND).congr (ae_of_all _ fun z ↦ congr_fun heq z)
  exact brahmaguptaTensor3_not_isSNDTensor3 (isSNDTensor_three_iff_isSNDTensor3.mp h3)

end ThirdOrderEquivalences

/-! ### Characteristic function and Lebesgue probability density of SND tensors -/

section SNDCharFunAndDensity

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {d : Fin m → ℕ}

/-- Characteristic function $\phi_{\mathcal{X}}(\mathcal{T}) =
\mathbb{E}[\exp(\mathrm{i}\langle \mathcal{T}, \mathcal{X} \rangle)]$ of a random tensor. -/
noncomputable def tensorCharFun (𝒳 : Ω → RealTensor m d) (P : Measure Ω)
    (𝒯 : RealTensor m d) : ℂ := MeasureTheory.charFun (P.map 𝒳) 𝒯
theorem tensorCharFun_def (𝒳 : Ω → RealTensor m d) (P : Measure Ω) (𝒯 : RealTensor m d) :
    tensorCharFun 𝒳 P 𝒯 = MeasureTheory.charFun (P.map 𝒳) 𝒯 := rfl
@[simp, grind =] theorem tensorCharFun_apply (𝒳 : Ω → RealTensor m d) (P : Measure Ω)
    (𝒯 : RealTensor m d) : tensorCharFun 𝒳 P 𝒯 = MeasureTheory.charFun (P.map 𝒳) 𝒯 := rfl

/-- Expectation formula for `tensorCharFun` of an a.e.-measurable random tensor. -/
theorem tensorCharFun_eq_expect {𝒳 : Ω → RealTensor m d} {P : Measure Ω}
    (hX : AEMeasurable 𝒳 P) (𝒯 : RealTensor m d) :
    tensorCharFun 𝒳 P 𝒯 = ∫ ω, Complex.exp (↑⟪𝒯, 𝒳 ω⟫ * Complex.I) ∂P := by
  rw [tensorCharFun_def, MeasureTheory.charFun_apply,
    integral_map hX (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_); dsimp only; rw [real_inner_comm]

/-- Probability density function
$f_{\mathcal{X}}(\mathcal{T}) = (2\pi)^{-d/2} \exp(-\langle \mathcal{T}, \mathcal{T} \rangle / 2)$
($d = \prod_{k=1}^m d_k$) of an $m$-order SND random tensor. -/
noncomputable def sndTensorPDF (𝒯 : RealTensor m d) : ℝ :=
  (2 * Real.pi) ^ (- ((∏ k : Fin m, d k : ℕ) : ℝ) / 2) * Real.exp (- ⟪𝒯, 𝒯⟫ / 2)
theorem sndTensorPDF_def (𝒯 : RealTensor m d) : sndTensorPDF 𝒯 =
    (2 * Real.pi) ^ (- ((∏ k : Fin m, d k : ℕ) : ℝ) / 2) * Real.exp (- ⟪𝒯, 𝒯⟫ / 2) := rfl

/-- Characteristic function $\phi_{\mathcal{X}}(\mathcal{T}) =
\exp(-\langle \mathcal{T}, \mathcal{T} \rangle / 2)$ of an $m$-order SND random tensor. -/
theorem IsSNDTensor.tensorCharFun_eq {𝒳 : Ω → RealTensor m d} {P : Measure Ω}
    (h : IsSNDTensor 𝒳 P) (𝒯 : RealTensor m d) :
    tensorCharFun 𝒳 P 𝒯 = Complex.exp (- ↑⟪𝒯, 𝒯⟫ / 2) := by
  rw [tensorCharFun_def, h.map_eq, charFun_stdGaussian, real_inner_self_eq_norm_sq]
  push_cast; rfl

private theorem prod_gaussianPDFReal_eq_sndTensorPDF (T : ((k : Fin m) → Fin (d k)) → ℝ) :
    (∏ I : (k : Fin m) → Fin (d k), gaussianPDFReal 0 1 (T I)) =
      sndTensorPDF (WithLp.toLp 2 T) := by
  have h1 : ∀ I : (k : Fin m) → Fin (d k), gaussianPDFReal 0 1 (T I) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (- (T I) ^ 2 / 2) := fun _ ↦ by simp [gaussianPDFReal]
  simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, ← Real.exp_sum]
  rw [sndTensorPDF_def]; congr 1
  · have h2pi : 0 < 2 * Real.pi := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le, ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le]
    congr 1; ring
  · congr 1; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div,
      sq]

private theorem pi_gaussianReal_eq_withDensity' (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) = (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq fun s hs ↦ ?_; rw [withDensity_apply _ (.univ_pi hs)]
  have hInt : Integrable (fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i)) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod (fun _ ↦ integrable_gaussianPDFReal 0 1)
  have hNonneg : 0 ≤ᶠ[ae (volume : Measure (ι → ℝ))]
      fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i) :=
    ae_of_all _ fun x ↦ Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.restrict (ae_restrict_of_ae hNonneg),
    ← integral_indicator (.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → ℝ ↦ ∏ i : ι, gaussianPDFReal 0 1 (x i)) =
      fun x : ι → ℝ ↦ ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    ext x; by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]; exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) (gaussianPDFReal 0 1)).symm
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_univ_pi, not_forall] at hx; obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [integral_indicator (hs i), ← gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]
  · exact fun i _ ↦ integral_nonneg fun y ↦
      Set.indicator_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _) y

/-- Genuine Lebesgue probability density of an $m$-order SND random tensor on
`((k : Fin m) → Fin (d k)) → ℝ`. -/
theorem IsSNDTensor.map_ofLp_eq_withDensity {𝒳 : Ω → RealTensor m d} {P : Measure Ω}
    (h : IsSNDTensor 𝒳 P) : P.map (fun ω ↦ WithLp.ofLp (𝒳 ω)) =
      (volume : Measure (((k : Fin m) → Fin (d k)) → ℝ)).withDensity
        (fun T ↦ ENNReal.ofReal (sndTensorPDF (WithLp.toLp 2 T))) := by
  have hProb : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hOfLp : MeasurePreserving
      (ofLp (p := 2) : RealTensor m d → ((k : Fin m) → Fin (d k)) → ℝ)
      (stdGaussian _) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_ofLp_stdGaussian' _⟩
  rw [(hOfLp.fun_comp_hasLaw h).map_eq, pi_gaussianReal_eq_withDensity' _]
  congr 1; ext T; exact congr_arg ENNReal.ofReal (prod_gaussianPDFReal_eq_sndTensorPDF T)

end SNDCharFunAndDensity


end Papers.arxiv_1908_01131
