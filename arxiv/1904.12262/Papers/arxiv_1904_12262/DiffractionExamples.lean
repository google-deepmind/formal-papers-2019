module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Máté Matolcsi, "The Fuglede
   conjecture for convex domains is true in all dimensions", arXiv:1904.12262,
   https://arxiv.org/abs/1904.12262, DOI: https://doi.org/10.4310/acta.2022.v228.n2.a3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.PolytopeSymmetry
public import Papers.arxiv_1904_12262.Diffraction

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Fourier.PoissonSummation

/-!
# Examples of Autocorrelation, Diffraction, and Weak Tilings: Shared Utilities and Lattice Tiles

Formalization of Section 3.3 (Example 3.2) of Nir Lev and Máté Matolcsi, *The Fuglede
conjecture for convex domains is true in all dimensions* (`arXiv:1904.12262v4`), under standard
Lean axioms (Examples 3.3 and 3.4 are formalized in `TwoIntervalExample.lean`,
`QuadraticShearTiling.lean`, and `QuadraticShearExample.lean`):

1. **Shared counting-measure convolution, coordinate, and 1D Fourier utilities** (`e₁`, `e₂`,
   `equivR1`, `equivR2`, `e1CLE`, `real_schwartz_poisson`,
   `ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero`).
2. **Lattice tiles** (`hasLebesgueSpectrum_dual_of_isLatticeTile`,
   `latticeDual_truncation_conv_eq_countingOn`,
   `latticeTile_autocorrelation_diffraction_properTiling`):
   for a full lattice tile `Ω` with translation lattice `L` and dual spectrum `Λ = L^*`, the
   finite-average autocorrelation measures equal `γ = δ_Λ`, the diffraction measure is
   `σ = m(Ω) • δ_L`, and the weak tiling measure `μ = δ_{L \ {0}}` is a proper tiling measure.

## Main declarations

- `Papers.arxiv_1904_12262.e₁`, `Papers.arxiv_1904_12262.e₂`,
  `Papers.arxiv_1904_12262.equivR1`, `Papers.arxiv_1904_12262.equivR2`,
  `Papers.arxiv_1904_12262.e1CLE`
- `Papers.arxiv_1904_12262.real_schwartz_poisson`,
  `Papers.arxiv_1904_12262.ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero`
- `Papers.arxiv_1904_12262.hasLebesgueSpectrum_dual_of_isLatticeTile`
- `Papers.arxiv_1904_12262.latticeDual_truncation_conv_eq_countingOn`
- `Papers.arxiv_1904_12262.latticeTile_autocorrelation_diffraction_properTiling`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`): Section 3.3 (lines
1034–1056, Example 3.2).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Shared counting-measure convolution and lattice utilities -/

section SharedUtilities

/-- Counting measure on the negated finite set `-F` as a finite sum of Dirac masses. -/
theorem countingOn_neg_finset {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (F : Finset G) :
    countingOn (-(F : Set G)) = ∑ b ∈ F, Measure.dirac (-b) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    have hdisj : Disjoint ({-a} : Set G) (-(F : Set G)) := by
      rw [Set.disjoint_singleton_left, Set.mem_neg, neg_neg, Finset.mem_coe]; exact ha
    have hneg : -({a} ∪ (F : Set G)) = ({-a} : Set G) ∪ -(F : Set G) := by ext x; simp
    rw [Finset.coe_insert, Set.insert_eq, hneg,
      countingOn_union_disjoint hdisj F.finite_toSet.neg.measurableSet, countingOn_singleton,
      Finset.sum_insert ha, ih]

/-- Convolution with the counting measure on a negated finite set `-F`. -/
theorem conv_countingOn_neg_finset {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite μ] (F : Finset (EuclideanSpace ℝ (Fin d))) :
    μ ∗ countingOn (-(F : Set (EuclideanSpace ℝ (Fin d)))) = ∑ b ∈ F, μ.map (· - b) := by
  classical
  rw [countingOn_neg_finset]
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Measure.conv_add, Measure.conv_dirac, ih, Finset.sum_insert ha]
    simp_rw [sub_eq_add_neg]

/-- Restricting a counting measure to a measurable set `U`. -/
theorem restrict_countingOn {α : Type*} [MeasurableSpace α] (Λ : Set α) {U : Set α}
    (hU : MeasurableSet U) :
    (countingOn Λ).restrict U = countingOn (Λ ∩ U) := by
  rw [countingOn_def, countingOn_def, Measure.restrict_restrict hU, Set.inter_comm]

/-- A discrete `ℤ`-submodule of `ℝ^d` is uniformly discrete. -/
theorem isUniformlyDiscrete_submodule {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] :
    IsUniformlyDiscrete (L : Set (EuclideanSpace ℝ (Fin d))) := by
  have hopen : IsOpen ({(0 : L)} : Set L) := isOpen_discrete _
  obtain ⟨U, hU_open, hU_pre⟩ := isOpen_induced_iff.mp hopen
  have h0U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := by
    have : (0 : L) ∈ (Subtype.val ⁻¹' U : Set L) := hU_pre.symm ▸ Set.mem_singleton 0
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
  refine isUniformlyDiscrete_iff.mpr ⟨δ, hδ, fun x hx y hy hne ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmem : (⟨x - y, L.sub_mem hx hy⟩ : L) ∈ (Subtype.val ⁻¹' U : Set L) :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  rw [hU_pre, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
  exact hne (sub_eq_zero.mp hmem)

/-- A discrete `ℤ`-submodule of `ℝ^d` is closed. -/
private lemma closed_submodule_of_discrete {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] :
    IsClosed (L : Set (EuclideanSpace ℝ (Fin d))) :=
  L.toAddSubgroup.isClosed_of_discreteTopology

/-- Canonical embedding `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
def e₁ (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

/-- Definitional expansion of `e₁`. -/
theorem e₁_def (t : ℝ) : e₁ t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by unfold e₁; rfl

/-- Coordinate evaluation of `e₁`. -/
@[simp, grind =] theorem e₁_apply (t : ℝ) (i : Fin 1) : e₁ t i = t := by unfold e₁; rfl

/-- Canonical embedding `ℝ → ℝ → EuclideanSpace ℝ (Fin 2)`. -/
def e₂ (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Definitional expansion of `e₂`. -/
theorem e₂_def (x y : ℝ) : e₂ x y = WithLp.toLp 2 ![x, y] := by unfold e₂; rfl

/-- Zero-th coordinate evaluation of `e₂`. -/
@[simp, grind =] theorem e₂_apply_zero (x y : ℝ) : e₂ x y 0 = x := by unfold e₂; rfl

/-- First coordinate evaluation of `e₂`. -/
@[simp, grind =] theorem e₂_apply_one (x y : ℝ) : e₂ x y 1 = y := by unfold e₂; rfl

/-- Extensionality in `EuclideanSpace ℝ (Fin 1)`. -/
theorem e₁_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; rw [Fin.eq_zero i]; exact h

/-- Injectivity of `e₁`. -/
theorem e₁_inj : Function.Injective e₁ := fun _ _ h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simpa using h0

/-- `e₁ 0 = 0`. -/
@[simp] theorem e₁_zero : e₁ 0 = 0 := by exact e₁_ext (by simp)

/-- `e₁` preserves addition. -/
@[simp] theorem e₁_add (a b : ℝ) : e₁ (a + b) = e₁ a + e₁ b := by exact e₁_ext (by simp)

/-- `e₁` preserves subtraction. -/
@[simp] theorem e₁_sub (a b : ℝ) : e₁ (a - b) = e₁ a - e₁ b := by exact e₁_ext (by simp)

/-- `e₁` preserves negation. -/
@[simp] theorem e₁_neg (a : ℝ) : e₁ (-a) = -e₁ a := by exact e₁_ext (by simp)

/-- Extensionality in `EuclideanSpace ℝ (Fin 2)`. -/
theorem e₂_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Injectivity of `(x, y) ↦ e₂ x y`. -/
theorem e₂_inj {x₁ y₁ x₂ y₂ : ℝ} (h : e₂ x₁ y₁ = e₂ x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
   by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩

/-- `e₂ 0 0 = 0`. -/
@[simp] theorem e₂_zero : e₂ 0 0 = 0 := by exact e₂_ext (by simp) (by simp)

/-- `e₂` preserves addition. -/
@[simp] theorem e₂_add (x₁ y₁ x₂ y₂ : ℝ) : e₂ (x₁ + x₂) (y₁ + y₂) = e₂ x₁ y₁ + e₂ x₂ y₂ := by
  exact e₂_ext (by simp) (by simp)

/-- `e₂` preserves subtraction. -/
@[simp] theorem e₂_sub (x₁ y₁ x₂ y₂ : ℝ) : e₂ (x₁ - x₂) (y₁ - y₂) = e₂ x₁ y₁ - e₂ x₂ y₂ := by
  exact e₂_ext (by simp) (by simp)

/-- `e₂` preserves negation. -/
@[simp] theorem e₂_neg (x y : ℝ) : e₂ (-x) (-y) = -e₂ x y := by
  exact e₂_ext (by simp) (by simp)

/-- Measurable equivalence `EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ`. -/
def equivR1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piUnique fun _ : Fin 1 ↦ ℝ)

/-- Application of `equivR1`. -/
@[simp, grind =] theorem equivR1_apply (x : EuclideanSpace ℝ (Fin 1)) : equivR1 x = x 0 := by
  unfold equivR1; rfl

/-- Inverse application of `equivR1`. -/
@[simp, grind =] theorem equivR1_symm_apply (t : ℝ) : equivR1.symm t = e₁ t := by
  unfold equivR1 e₁; rfl

/-- `equivR1` preserves Lebesgue measure. -/
theorem measurePreserving_equivR1 : MeasurePreserving equivR1 volume volume :=
  (MeasureTheory.volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- Measurable equivalence `EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ`. -/
def equivR2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

/-- Application of `equivR2`. -/
@[simp, grind =] theorem equivR2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    equivR2 x = (x 0, x 1) := by
  unfold equivR2; rfl

/-- Inverse application of `equivR2`. -/
@[simp, grind =] theorem equivR2_symm_apply (p : ℝ × ℝ) : equivR2.symm p = e₂ p.1 p.2 := by
  unfold equivR2 e₂
  ext i; fin_cases i <;> rfl

/-- `equivR2` preserves Lebesgue measure. -/
theorem measurePreserving_equivR2 : MeasurePreserving equivR2 volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Continuous linear equivalence `EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ`. -/
def e1CLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- Application of `e1CLE`. -/
@[simp, grind =] theorem e1CLE_apply (x : EuclideanSpace ℝ (Fin 1)) : e1CLE x = x 0 := by
  unfold e1CLE; rfl

/-- Inverse application of `e1CLE`. -/
@[simp, grind =] theorem e1CLE_symm_apply (t : ℝ) : e1CLE.symm t = e₁ t := by
  apply e₁_ext
  rw [← e1CLE_apply, e1CLE.apply_symm_apply, e₁_apply]

/-- Membership characterization for `stdLattice 1`. -/
theorem mem_stdLattice_one_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ stdLattice 1 ↔ ∃ m : ℤ, x 0 = (m : ℝ) := by
  rw [stdLattice_def, ← OrthonormalBasis.coe_toBasis,
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Set.mem_range]
  exact ⟨fun h ↦ by obtain ⟨m, hm⟩ := h 0; exact ⟨m, hm.symm⟩,
    fun ⟨m, hm⟩ i ↦ by rw [Unique.eq_default i]; exact ⟨m, hm.symm⟩⟩

/-- One-dimensional Poisson summation formula for real Schwartz functions. -/
theorem real_schwartz_poisson (ψ : 𝓢(ℝ, ℂ)) (v : ℝ) :
    ∑' k : ℤ, ψ (v + k) =
      ∑' m : ℤ, 𝓕 (ψ : ℝ → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * (v * m)) := by
  let ψ₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e1CLE ψ
  have hpoiss := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis
    ψ₁ (EuclideanSpace.basisFun (Fin 1) ℝ) (e₁ v)
  rw [← stdLattice_def 1] at hpoiss
  let eℤ : ℤ ≃ stdLattice 1 :=
    { toFun := fun k ↦ ⟨e₁ k, (mem_stdLattice_one_iff (e₁ k)).mpr ⟨k, rfl⟩⟩
      invFun := fun ℓ ↦ ((mem_stdLattice_one_iff ℓ.1).mp ℓ.2).choose
      left_inv := fun k ↦ Int.cast_injective <| by
        have h := ((mem_stdLattice_one_iff (e₁ k)).mp
          ((mem_stdLattice_one_iff _).mpr ⟨k, rfl⟩)).choose_spec
        exact h.symm
      right_inv := fun ℓ ↦ Subtype.ext <| by
        ext i; rw [Unique.eq_default i]
        exact ((mem_stdLattice_one_iff ℓ.1).mp ℓ.2).choose_spec.symm }
  have heℤ_coe : ∀ k : ℤ, ((eℤ k : stdLattice 1) : EuclideanSpace ℝ (Fin 1)) = e₁ k :=
    fun _ ↦ rfl
  have hF : ∀ m : ℤ, 𝓕 (ψ₁ : EuclideanSpace ℝ (Fin 1) → ℂ) (e₁ m) = 𝓕 (ψ : ℝ → ℂ) m := fun m ↦ by
    rw [Real.fourier_eq, Real.fourier_eq, ← measurePreserving_equivR1.integral_comp']
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hinner : ⟪u, e₁ (m : ℝ)⟫_ℝ = equivR1 u * (m : ℝ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [equivR1_apply, mul_comm]
    change (Real.fourierChar (-⟪u, e₁ (m : ℝ)⟫_ℝ) : ℂ) • ψ (e1CLE u) =
      (Real.fourierChar (-⟪equivR1 u, (m : ℝ)⟫_ℝ) : ℂ) • ψ (equivR1 u)
    rw [hinner, e1CLE_apply, equivR1_apply, show ⟪u 0, (m : ℝ)⟫_ℝ = u 0 * m by simp [mul_comm]]
  rw [← eℤ.tsum_eq, ← eℤ.tsum_eq] at hpoiss
  refine (tsum_congr fun k ↦ ?_).symm.trans (hpoiss.trans (tsum_congr fun m ↦ ?_))
  · change ψ₁ (e₁ v + (eℤ k : EuclideanSpace ℝ (Fin 1))) = ψ (v + k)
    rw [heℤ_coe]; dsimp only [ψ₁]
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]; rfl
  · rw [heℤ_coe, hF m]
    have hinner : ⟪e₁ v, e₁ (m : ℝ)⟫_ℝ = v * m := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]
    rw [hinner]; push_cast; rfl

/-- Affine change of variables for set integrals over `[a, a + c)`. -/
theorem setIntegral_Ico_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c : ℝ} (hc : 0 < c) (g : ℝ → F) :
    ∫ x in Set.Ico a (a + c), g x = c • ∫ t in Set.Ico (0 : ℝ) 1, g (a + c * t) := by
  have hind : (fun t : ℝ ↦ (Set.Ico a (a + c)).indicator g (a + c * t)) =
      (Set.Ico (0 : ℝ) 1).indicator (fun t ↦ g (a + c * t)) := by
    ext t
    have hmem : a + c * t ∈ Set.Ico a (a + c) ↔ t ∈ Set.Ico (0 : ℝ) 1 := by
      simp only [Set.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [ht, hmem]
  rw [← integral_indicator measurableSet_Ico,
    ← integral_add_left_eq_self ((Set.Ico a (a + c)).indicator g) a (μ := volume)]
  have hmul := Measure.integral_comp_mul_left
    (fun u ↦ (Set.Ico a (a + c)).indicator g (a + u)) c
  rw [abs_inv, abs_of_pos hc] at hmul
  rw [show (∫ u, (Set.Ico a (a + c)).indicator g (a + u)) =
      c • ∫ t, (Set.Ico a (a + c)).indicator g (a + c * t) by
    rw [hmul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul],
    hind, integral_indicator measurableSet_Ico]

/-- Uniqueness of Fourier series on `[a, a + c)` for integrable functions. -/
theorem ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero
    {a c : ℝ} (hc : 0 < c) {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ico a (a + c)) volume)
    (hzero : ∀ k : ℤ, ∫ x in Set.Ico a (a + c),
      Complex.exp (-(2 * Real.pi * ((k : ℝ) / c) * x : ℝ) * Complex.I) * f x = 0) :
    ∀ᵐ x ∂volume.restrict (Set.Ico a (a + c)), f x = 0 := by
  have hind_int : Integrable (fun u ↦ (Set.Ico a (a + c)).indicator f (a + u)) volume :=
    ((measurePreserving_add_left volume a).integrable_comp_emb
      (measurableEmbedding_addLeft a)).mpr (hf.integrable_indicator measurableSet_Ico)
  have hint_unit : IntegrableOn (fun t : ℝ ↦ f (a + c * t)) (Set.Ico (0 : ℝ) 1) volume := by
    refine (integrable_indicator_iff measurableSet_Ico).mp ?_
    have hcomp := (integrable_comp_mul_left_iff
      (fun u ↦ (Set.Ico a (a + c)).indicator f (a + u)) hc.ne').mpr hind_int
    refine hcomp.congr (.of_forall fun t ↦ ?_)
    have hmem : a + c * t ∈ Set.Ico a (a + c) ↔ t ∈ Set.Ico (0 : ℝ) 1 := by
      simp only [Set.mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    by_cases ht : t ∈ Set.Ico (0 : ℝ) 1 <;> simp [ht, hmem]
  let F : EuclideanSpace ℝ (Fin 1) → ℂ := fun y ↦ f (a + c * Int.fract (y 0))
  have hF_eq : ∀ y ∈ unitCubeIco 1, F y = f (a + c * equivR1 y) := fun y hy ↦ by
    dsimp only [F]; rw [Int.fract_eq_self.mpr (mem_unitCubeIco_iff.mp hy 0)]; rfl
  have hint_F : IntegrableOn F (unitCubeIco 1) volume := by
    have hpre : equivR1 ⁻¹' Set.Ico (0 : ℝ) 1 = unitCubeIco 1 := by
      ext y; simp [equivR1_apply, mem_unitCubeIco_iff]
    have hmp := (measurePreserving_equivR1.integrableOn_comp_preimage
      equivR1.measurableEmbedding (s := Set.Ico (0 : ℝ) 1)).mpr hint_unit
    rw [hpre] at hmp
    exact hmp.congr_fun (fun y hy ↦ (hF_eq y hy).symm) (measurableSet_unitCubeIco 1)
  have hF_per : ∀ (l : stdLattice 1) (y : EuclideanSpace ℝ (Fin 1)),
      F (y + (l : EuclideanSpace ℝ (Fin 1))) = F y := fun l y ↦ by
    obtain ⟨m, hm⟩ := (mem_stdLattice_one_iff l.1).mp l.2
    dsimp only [F]
    rw [PiLp.add_apply, hm, Int.fract_add_intCast]
  have hF_zero : ∀ κ : ZLattice.dual (stdLattice 1),
      ∫ y in unitCubeIco 1, (Real.fourierChar (-⟪(κ : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ) : ℂ) *
        F y = 0 := fun κ ↦ by
    let v : EuclideanSpace ℝ (Fin 1) := κ.1
    have hv : v ∈ ZLattice.dual (stdLattice 1) := κ.2
    rw [dual_stdLattice 1] at hv
    obtain ⟨k, hk⟩ := (mem_stdLattice_one_iff v).mp hv
    have hcongr : ∫ y in unitCubeIco 1,
        (Real.fourierChar (-⟪(κ : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ) : ℂ) * F y =
        ∫ y in unitCubeIco 1, Complex.exp (-(2 * Real.pi * (k : ℝ) * equivR1 y : ℝ) * Complex.I) *
          f (a + c * equivR1 y) := by
      refine setIntegral_congr_fun (measurableSet_unitCubeIco 1) fun y hy ↦ ?_
      have hinner : ⟪(κ : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ = (k : ℝ) * equivR1 y := by
        change ⟪v, y⟫_ℝ = (k : ℝ) * equivR1 y
        rw [PiLp.inner_apply, Fin.sum_univ_one, hk]; simp [equivR1_apply, mul_comm]
      rw [hF_eq y hy, hinner, Real.fourierChar_apply]
      congr 2; push_cast; ring
    have hpre : equivR1 ⁻¹' Set.Ico (0 : ℝ) 1 = unitCubeIco 1 := by
      ext y; simp [equivR1_apply, mem_unitCubeIco_iff]
    rw [hcongr, ← hpre]
    let g : ℝ → ℂ :=
      fun t ↦ Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) * f (a + c * t)
    change ∫ y in equivR1 ⁻¹' Set.Ico (0 : ℝ) 1, g (equivR1 y) = 0
    rw [measurePreserving_equivR1.setIntegral_preimage_emb
      equivR1.measurableEmbedding g (Set.Ico (0 : ℝ) 1)]
    dsimp only [g]
    let w : ℂ := Complex.exp ((2 * Real.pi * (k : ℝ) * (a / c) : ℝ) * Complex.I)
    have hfac : ∀ t : ℝ,
        Complex.exp (-(2 * Real.pi * (k : ℝ) * t : ℝ) * Complex.I) * f (a + c * t) =
          w * (Complex.exp (-(2 * Real.pi * ((k : ℝ) / c) * (a + c * t) : ℝ) * Complex.I) *
            f (a + c * t)) := fun t ↦ by
      rw [← mul_assoc]; congr 1
      dsimp only [w]
      rw [← Complex.exp_add]; congr 1
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      push_cast; field_simp [hc0]; ring
    simp_rw [hfac, integral_const_mul]
    have haff := setIntegral_Ico_affine (a := a) hc (fun x ↦
      Complex.exp (-(2 * Real.pi * ((k : ℝ) / c) * x : ℝ) * Complex.I) * f x)
    rw [hzero k, Complex.real_smul] at haff
    have h0 : ∫ t in Set.Ico (0 : ℝ) 1,
        Complex.exp (-(2 * Real.pi * ((k : ℝ) / c) * (a + c * t) : ℝ) * Complex.I) *
          f (a + c * t) = 0 :=
      (mul_eq_zero.mp haff.symm).resolve_left (Complex.ofReal_ne_zero.mpr hc.ne')
    rw [h0, mul_zero]
  have haeF := ae_eq_zero_of_forall_integral_dual_eq_zero
    (isLatticeTile_unitCubeIco 1).isAddFundamentalDomain hF_per hint_F hF_zero
  have hae_unit : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) 1), f (a + c * t) = 0 := by
    have h1 : F =ᵐ[volume] 0 := haeF
    have h2 : (fun t : ℝ ↦ F (equivR1.symm t)) =ᵐ[volume] 0 :=
      measurePreserving_equivR1.symm.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem measurableSet_Ico] with t ht ht_mem
    have hf0 : F (equivR1.symm t) = f (a + c * t) := by
      dsimp only [F]; rw [equivR1_symm_apply, e₁_apply, Int.fract_eq_self.mpr ht_mem]
    rw [← hf0]; exact ht
  have hnorm_unit : ∫ t in Set.Ico (0 : ℝ) 1, ‖f (a + c * t)‖ = 0 := by
    refine integral_eq_zero_of_ae (hae_unit.mono fun t ht ↦ by simp [ht])
  have hnorm_Ico : ∫ x in Set.Ico a (a + c), ‖f x‖ = 0 := by
    rw [setIntegral_Ico_affine hc (fun x ↦ ‖f x‖), hnorm_unit, smul_zero]
  have hnorm_ae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
    hf.norm).mp hnorm_Ico
  exact hnorm_ae.mono fun x hx ↦ norm_eq_zero.mp hx

end SharedUtilities

/-! ### 2. Example 3.2: Lattice tiles -/

section Example32

variable {d : ℕ}

/-- For a full lattice tile `Ω` with translation lattice `L`, the dual lattice `ZLattice.dual L`
is a Lebesgue spectrum of `Ω`. -/
theorem hasLebesgueSpectrum_dual_of_isLatticeTile
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (htile : IsLatticeTile L Ω) :
    HasLebesgueSpectrum Ω (ZLattice.dual L : Set (EuclideanSpace ℝ (Fin d))) := by
  have h := (hasLebesgueSpectrum_vadd_dual_iff_isAddFundamentalDomain
    htile.measurableSet 0).mpr htile.isAddFundamentalDomain
  simpa only [zero_vadd] using h

/-- For a full lattice `L` with dual `Λ = ZLattice.dual L`, every ball truncation
`Λ_r = Λ ∩ B(0, r)` (`r > 0`) is nonempty and satisfies `|Λ_r|⁻¹ (δ_Λ ∗ δ_{-Λ_r}) = δ_Λ`. -/
theorem latticeDual_truncation_conv_eq_countingOn
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    {r : ℝ} (hr : 0 < r) :
    let Λ : Set (EuclideanSpace ℝ (Fin d)) := (ZLattice.dual L : Set _)
    (Λ ∩ Metric.ball 0 r).Nonempty ∧
      ((Λ ∩ Metric.ball 0 r).ncard : ℝ≥0∞)⁻¹ •
        (countingOn Λ ∗ countingOn (-(Λ ∩ Metric.ball 0 r))) = countingOn Λ := by
  classical
  let Λ : Set (EuclideanSpace ℝ (Fin d)) := (ZLattice.dual L : Set _)
  have hUD : IsUniformlyDiscrete Λ := isUniformlyDiscrete_submodule (ZLattice.dual L)
  have hcnt : Λ.Countable := countable_of_isUniformlyDiscrete hUD
  let _ : SFinite (countingOn Λ) := sfinite_countingOn_of_countable hcnt
  have hfin : (Λ ∩ Metric.ball 0 r).Finite :=
    finite_inter_ball_of_isUniformlyDiscrete hUD 0 r
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin d))) = Λ ∩ Metric.ball 0 r := hfin.coe_toFinset
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ ∩ Metric.ball 0 r :=
    ⟨(ZLattice.dual L).zero_mem, Metric.mem_ball_self hr⟩
  have hF_ne : F.Nonempty := ⟨0, hfin.mem_toFinset.mpr h0_mem⟩
  refine ⟨⟨0, h0_mem⟩, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  change (F.card : ℝ≥0∞)⁻¹ • (countingOn Λ ∗ countingOn (-(Λ ∩ Metric.ball 0 r))) = countingOn Λ
  rw [← hF_coe, conv_countingOn_neg_finset (countingOn Λ) F]
  have hterm (b : EuclideanSpace ℝ (Fin d)) (hb : b ∈ F) :
      (countingOn Λ).map (· - b) = countingOn Λ := by
    have hbΛ : b ∈ (ZLattice.dual L) := (hF_coe ▸ Finset.mem_coe.mpr hb).1
    simp_rw [sub_eq_add_neg]
    rw [map_add_const_countingOn]
    congr 1
    ext x
    simp only [Set.mem_image]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (ZLattice.dual L).add_mem hy ((ZLattice.dual L).neg_mem hbΛ),
      fun hx ↦ ⟨x + b, (ZLattice.dual L).add_mem hx hbΛ, by abel⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hF_ne.card_pos.ne') (ENNReal.natCast_ne_top _),
    one_smul]

/-- **Example 3.2**: for a bounded measurable lattice tile `Ω ⊆ ℝ^d` with
lattice `L` and dual spectrum `Λ = L^*`, all ball-averaged autocorrelations equal `γ = δ_Λ`, the
diffraction measure is `σ = m(Ω) • δ_L` by Poisson summation, and the resulting weak tiling measure
`μ = δ_{L \ {0}}` of `Ωᶜ` is a proper tiling measure. -/
theorem latticeTile_autocorrelation_diffraction_properTiling
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ω) (htile : IsLatticeTile L Ω) :
    let Λ : Set (EuclideanSpace ℝ (Fin d)) := (ZLattice.dual L : Set _)
    let γ : Measure (EuclideanSpace ℝ (Fin d)) := countingOn Λ
    let σ : Measure (EuclideanSpace ℝ (Fin d)) := volume Ω • countingOn (L : Set _)
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω)⁻¹ • σ.restrict (posDiffSet Ω)ᶜ
    HasLebesgueSpectrum Ω Λ ∧
      (∀ r : ℝ, 0 < r → (Λ ∩ Metric.ball 0 r).Nonempty ∧
        ((Λ ∩ Metric.ball 0 r).ncard : ℝ≥0∞)⁻¹ •
          (countingOn Λ ∗ countingOn (-(Λ ∩ Metric.ball 0 r))) = γ) ∧
      IsTranslationBounded γ ∧
      IsTranslationBounded σ ∧
      Measure.support γ ⊆ fourierIndicatorZeroSet Ω ∪ {0} ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U ∧
        γ.restrict U = Measure.dirac 0) ∧
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ) ∧
      σ.restrict (posDiffSet Ω) = volume Ω • Measure.dirac 0 ∧
      μ = countingOn ((L : Set _) \ {0}) ∧
      IsProperTilingMeasure Ω Ωᶜ μ := by
  intro Λ γ σ μ
  have hspec : HasLebesgueSpectrum Ω Λ := hasLebesgueSpectrum_dual_of_isLatticeTile htile
  have hUD_Λ : IsUniformlyDiscrete Λ := isUniformlyDiscrete_submodule (ZLattice.dual L)
  have hUD_L : IsUniformlyDiscrete (L : Set (EuclideanSpace ℝ (Fin d))) :=
    isUniformlyDiscrete_submodule L
  have hcnt_Λ : Λ.Countable := countable_of_isUniformlyDiscrete hUD_Λ
  have hcnt_L : (L : Set (EuclideanSpace ℝ (Fin d))).Countable :=
    countable_of_isUniformlyDiscrete hUD_L
  have hγ_tb : IsTranslationBounded γ :=
    isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD_Λ
  have hσ_tb : IsTranslationBounded σ := by
    have hL_tb := isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD_L
    have hcoe : ((volume Ω).toNNReal : ℝ≥0∞) = volume Ω :=
      ENNReal.coe_toNNReal hbdd.measure_lt_top.ne
    simpa only [σ, hcoe] using hL_tb.smul (volume Ω).toNNReal
  let _ := hγ_tb.isLocallyFiniteMeasure
  let _ := hσ_tb.isLocallyFiniteMeasure
  let _ := hγ_tb.hasTemperateGrowth
  let _ := hσ_tb.hasTemperateGrowth
  have hsupp_γ : Measure.support γ ⊆ fourierIndicatorZeroSet Ω ∪ {0} := by
    have hΛ_sub : Λ ⊆ fourierIndicatorZeroSet Ω ∪ {0} := by
      have horth := (hasLebesgueSpectrum_iff_orthogonal.mp hspec).2.2.2.1
      have hsub : Λ - Λ ⊆ fourierIndicatorZeroSet Ω ∪ {0} :=
        (pairwise_orthogonal_posExpCharLp_iff_sub_subset hbdd.measure_lt_top).mp
          fun l₁ hl₁ l₂ hl₂ hne ↦
            @horth ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ fun h ↦ hne (congrArg Subtype.val h)
      intro x hx
      exact hsub ⟨x, hx, 0, (ZLattice.dual L).zero_mem, sub_zero x⟩
    have hnull : γ Λᶜ = 0 := by
      have hopen : IsOpen (Λᶜ) := (closed_submodule_of_discrete (ZLattice.dual L)).isOpen_compl
      rw [countingOn_apply hopen.measurableSet, Set.compl_inter_self]
      simp
    exact (Measure.support_subset_of_isClosed (closed_submodule_of_discrete (ZLattice.dual L))
      (ae_iff.mpr hnull)).trans hΛ_sub
  have hγ_ball : ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ U ∧ γ.restrict U = Measure.dirac 0 := by
    obtain ⟨δ, hδ, hsep⟩ := isUniformlyDiscrete_iff.mp hUD_Λ
    refine ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    rw [show γ = countingOn Λ from rfl, restrict_countingOn Λ measurableSet_ball,
      show Λ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ = {0} by
        ext x; simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨hxΛ, hxδ⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ ⟨(ZLattice.dual L).zero_mem,
          by simpa using hδ⟩⟩
        have hle := hsep x hxΛ 0 (ZLattice.dual L).zero_mem hne
        rw [dist_zero_right] at hle; linarith,
      countingOn_singleton]
  have hFT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ := fun φ ↦ by
    have hpoiss := SchwartzMap.tsum_eq_tsum_dual_fourier φ L 0
    simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at hpoiss
    have hcov : ZLattice.covolume L volume = volume.real Ω := by
      let b := Module.Free.chooseBasis ℤ L
      have hD := ZLattice.isAddFundamentalDomain b volume
      have : Countable L :=
        (Module.Free.chooseBasis ℤ L).repr.toEquiv.countable_iff.mpr inferInstance
      have : MeasurableVAdd L (EuclideanSpace ℝ (Fin d)) :=
        inferInstanceAs (MeasurableVAdd L.toAddSubgroup _)
      have : VAddInvariantMeasure L (EuclideanSpace ℝ (Fin d)) volume :=
        inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup _ volume)
      rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hD]
      simp_rw [measureReal_def]
      rw [htile.isAddFundamentalDomain.measure_eq hD]
    have hcov_pos : (0 : ℝ) < volume.real Ω :=
      hcov ▸ ZLattice.covolume_pos L volume
    rw [hcov] at hpoiss
    have htsum_eq : (∑' m : ZLattice.dual L, 𝓕 (φ : _ → ℂ) m) =
        (volume.real Ω : ℂ) * ∑' l : L, φ l := by
      rw [hpoiss, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcov_pos.ne'), one_mul]
    let fφ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φ
    have hFφ_int : Integrable (fφ : EuclideanSpace ℝ (Fin d) → ℂ) (countingOn Λ) :=
      fφ.integrable
    have hφ_int : Integrable (φ : EuclideanSpace ℝ (Fin d) → ℂ) (countingOn (L : Set _)) := by
      let _ := (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD_L).hasTemperateGrowth
      exact φ.integrable
    have hL : ∫ t, 𝓕 φ t ∂γ = ∑' m : ZLattice.dual L, 𝓕 (φ : _ → ℂ) m := by
      change ∫ t, (fφ : EuclideanSpace ℝ (Fin d) → ℂ) t ∂countingOn Λ = _
      rw [integral_countingOn hcnt_Λ hFφ_int]
      exact tsum_congr fun m ↦ by dsimp only [fφ]; rw [SchwartzMap.fourier_coe]
    have hR : ∫ y, φ y ∂σ = (volume.real Ω : ℂ) * ∑' l : L, φ l := by
      dsimp only [σ]
      rw [integral_smul_measure, Complex.real_smul, ← Measure.real_def,
        integral_countingOn hcnt_L hφ_int]
      congr 1
    rw [hL, hR, htsum_eq]
  have hL_inter_posDiff : (L : Set (EuclideanSpace ℝ (Fin d))) ∩ posDiffSet Ω = {0} := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxL, hxpos⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸
      ⟨L.zero_mem, zero_mem_posDiffSet htile.volume_pos⟩⟩
    have hdisj : volume (((0 : L) +ᵥ Ω) ∩ ((⟨x, hxL⟩ : L) +ᵥ Ω)) = 0 :=
      htile.2.2.2.1 (fun heq ↦ hne (congrArg Subtype.val heq).symm)
    rw [Submodule.vadd_def, Submodule.coe_zero, zero_vadd, Submodule.vadd_def] at hdisj
    change volume (Ω ∩ (x +ᵥ Ω)) = 0 at hdisj
    exact (mem_posDiffSet_iff.mp hxpos).ne' hdisj
  have hσ_posDiff : σ.restrict (posDiffSet Ω) = volume Ω • Measure.dirac 0 := by
    have hopen_pos := isOpen_posDiffSet htile.measurableSet hbdd.measure_lt_top
    dsimp only [σ]
    rw [Measure.restrict_smul, restrict_countingOn (L : Set _) hopen_pos.measurableSet,
      hL_inter_posDiff, countingOn_singleton]
  have hμ_eq : μ = countingOn ((L : Set _) \ {0}) := by
    have hopen_pos := isOpen_posDiffSet htile.measurableSet hbdd.measure_lt_top
    have hcompl_inter : (L : Set (EuclideanSpace ℝ (Fin d))) ∩ (posDiffSet Ω)ᶜ =
        (L : Set _) \ {0} := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_compl_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hxL, hnpos⟩ ↦ ⟨hxL, fun h0 ↦ hnpos (h0 ▸ zero_mem_posDiffSet htile.volume_pos)⟩,
        fun ⟨hxL, hne⟩ ↦ ⟨hxL, fun hpos ↦ hne ?_⟩⟩
      exact Set.mem_singleton_iff.mp (hL_inter_posDiff ▸ ⟨hxL, hpos⟩)
    dsimp only [μ, σ]
    rw [Measure.restrict_smul,
      restrict_countingOn (L : Set _) hopen_pos.isClosed_compl.measurableSet,
      hcompl_inter, smul_smul, ENNReal.inv_mul_cancel htile.volume_pos.ne' hbdd.measure_lt_top.ne,
      one_smul]
  have hμ_proper : IsProperTilingMeasure Ω Ωᶜ μ := by
    let Λ' : Set (EuclideanSpace ℝ (Fin d)) := (L : Set _) \ {0}
    have hΛ'_cnt : Λ'.Countable := hcnt_L.mono Set.sdiff_subset
    have hΛ'_lf : IsLocallyFiniteMeasure μ := by
      rw [hμ_eq]
      exact ((isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD_L).mono
        (Measure.restrict_mono Set.sdiff_subset le_rfl)).isLocallyFiniteMeasure
    refine isProperTilingMeasure_iff.mpr ⟨isWeakTilingMeasure_iff.mpr ⟨hΛ'_lf, ?_⟩, Λ', hμ_eq⟩
    rw [hμ_eq]
    have hae_unique : ∀ᵐ x ∂volume, ∃! l : L, x ∈ (l : EuclideanSpace ℝ (Fin d)) +ᵥ Ω := by
      have hOver : volume (⋃ (l₁ : L) (l₂ : L) (_ : l₁ ≠ l₂),
          ((l₁ : EuclideanSpace ℝ (Fin d)) +ᵥ Ω) ∩
            ((l₂ : EuclideanSpace ℝ (Fin d)) +ᵥ Ω)) = 0 :=
        measure_iUnion_null fun l₁ ↦ measure_iUnion_null fun l₂ ↦
          measure_iUnion_null fun hne ↦ htile.2.2.2.1 hne
      have hcov_ae : ∀ᵐ x ∂volume, ∃ l : L, x ∈ (l : EuclideanSpace ℝ (Fin d)) +ᵥ Ω := by
        rw [ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) htile.2.2.2.2
        refine ⟨Set.mem_univ x, fun hmem ↦ ?_⟩
        obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hmem
        exact hx ⟨l, hl⟩
      filter_upwards [hcov_ae, compl_mem_ae_iff.mpr hOver] with x ⟨l, hl⟩ hno
      refine ⟨l, hl, fun l' hl' ↦ by_contra fun hne ↦ hno ?_⟩
      exact Set.mem_iUnion.mpr ⟨l', Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hne, hl', hl⟩⟩⟩
    filter_upwards [hae_unique] with x ⟨l₀, hxl₀, huniq⟩
    have hμ'_lf : IsLocallyFiniteMeasure (countingOn Λ') := hμ_eq ▸ hΛ'_lf
    rw [indicatorConv_apply,
      integral_countingOn hΛ'_cnt (integrable_indicator_sub htile.measurableSet hbdd _ x)]
    have hmem_iff (z : EuclideanSpace ℝ (Fin d)) : x - z ∈ Ω ↔ x ∈ z +ᵥ Ω := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases hxΩ : x ∈ Ω
    · have hl₀0 : l₀ = 0 := (huniq 0 (by simpa using hxΩ)).symm
      have hzero : ∀ y : Λ', Ω.indicator (fun _ ↦ (1 : ℝ)) (x - y.1) = 0 := fun ⟨y, hyL, hy0⟩ ↦
        Set.indicator_of_notMem (fun hxy ↦ hy0 <| by
          have h := huniq ⟨y, hyL⟩ ((hmem_iff y).mp hxy)
          rw [hl₀0] at h
          exact congrArg Subtype.val h) _
      simp [hxΩ, hzero]
    · have hl₀0 : (l₀ : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ hxΩ (by simpa [h0] using hxl₀)
      rw [Set.indicator_of_mem hxΩ, tsum_eq_single ⟨l₀.1, l₀.2, hl₀0⟩]
      · exact Set.indicator_of_mem ((hmem_iff l₀.1).mpr hxl₀) _
      · rintro ⟨y, hyL, _⟩ hne
        exact Set.indicator_of_notMem (fun hxy ↦ hne <| Subtype.ext <| by
          have hy_eq : (⟨y, hyL⟩ : L) = l₀ := huniq ⟨y, hyL⟩ ((hmem_iff y).mp hxy)
          exact congrArg (Subtype.val : L → _) hy_eq) _
  exact ⟨hspec, fun _ hr ↦ latticeDual_truncation_conv_eq_countingOn L hr,
    hγ_tb, hσ_tb, hsupp_γ, hγ_ball, hFT, hσ_posDiff, hμ_eq, hμ_proper⟩

end Example32

end Papers.arxiv_1904_12262

