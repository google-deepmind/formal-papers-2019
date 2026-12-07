module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Okyere, J. D. Ankamah, A. K. Hunkpe, D.
   Mensah, "Deterministic Epidemic Models For Ebola Infection With Time-dependent Controls",
   arXiv:1908.07974v2, https://arxiv.org/abs/1908.07974v2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import Papers.arxiv_1908_07974.PontryaginBolza

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Deterministic SIR and SEIR Epidemic Models

This module formalizes the unscaled and population-scaled deterministic SIR and SEIR epidemic
differential equations of Sections 2 and 3 of E. Okyere, J. D. Ankamah, A. K. Hunkpe, and D.
Mensah (`arXiv:1908.07974v2`), together with controlled Carathéodory vector fields and
integrability lemmas:

- Unscaled and scaled SIR models (`IsUnscaledSIRSolution`, `IsScaledSIRSolution`), proportional
  scaling equivalence (`isScaledSIRSolution_iff_unscaled`), and constant total proportion
  (`isScaledSIRSolution_sum_eq_one`).
- Unscaled and scaled SEIR models (`IsUnscaledSEIRSolution`, `IsScaledSEIRSolution`), proportional
  scaling equivalence (`isScaledSEIRSolution_iff_unscaled`), and constant total proportion
  (`isScaledSEIRSolution_sum_eq_one`).
- Controlled SIR and SEIR state embeddings (`sirVec`, `seirVec`), vector fields
  (`sirControlledField`, `seirControlledField`), Carathéodory trajectories
  (`IsCaratheodorySIRTraj`, `IsCaratheodorySEIRTraj`), coordinate projections, and integral
  nonnegativity criterion (`nonneg_on_Icc_of_sub_le_integral`).

## Main declarations

- `Papers.arxiv_1908_07974.IsUnscaledSIRSolution`,
  `Papers.arxiv_1908_07974.IsScaledSIRSolution`,
  `Papers.arxiv_1908_07974.isScaledSIRSolution_iff_unscaled`,
  `Papers.arxiv_1908_07974.isScaledSIRSolution_sum_eq_one`.
- `Papers.arxiv_1908_07974.IsUnscaledSEIRSolution`,
  `Papers.arxiv_1908_07974.IsScaledSEIRSolution`,
  `Papers.arxiv_1908_07974.isScaledSEIRSolution_iff_unscaled`,
  `Papers.arxiv_1908_07974.isScaledSEIRSolution_sum_eq_one`.
- `Papers.arxiv_1908_07974.sirVec`, `Papers.arxiv_1908_07974.seirVec`,
  `Papers.arxiv_1908_07974.sirControlledField`, `Papers.arxiv_1908_07974.seirControlledField`,
  `Papers.arxiv_1908_07974.IsCaratheodorySIRTraj`,
  `Papers.arxiv_1908_07974.IsCaratheodorySEIRTraj`.

## Source correspondence

- Equations `(1)`–`(3)` in Section 2.
- Equations `(19)`–`(21)` in Section 3.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Unscaled and Scaled SIR Epidemic Models (Section 2) -/

/-- Unscaled SIR differential system (Eq. `(1)`) with infection rate `ν`, recovery rate `δ`, and
constant population `N` on `[0, tf]`. -/
def IsUnscaledSIRSolution (ν δ N tf : ℝ) (S I R : ℝ → ℝ) : Prop :=
  ContinuousOn S (Icc 0 tf) ∧ ContinuousOn I (Icc 0 tf) ∧ ContinuousOn R (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    HasDerivWithinAt S (-ν * S t * I t / N) (Icc 0 tf) t ∧
    HasDerivWithinAt I (ν * S t * I t / N - δ * I t) (Icc 0 tf) t ∧
    HasDerivWithinAt R (δ * I t) (Icc 0 tf) t

/-- Proportion-scaled SIR differential system (Eq. `(3)`) with infection rate `ν` and recovery rate
`δ` on `[0, tf]`. -/
def IsScaledSIRSolution (ν δ tf : ℝ) (s i r : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 tf) ∧ ContinuousOn i (Icc 0 tf) ∧ ContinuousOn r (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    HasDerivWithinAt s (-ν * s t * i t) (Icc 0 tf) t ∧
    HasDerivWithinAt i (ν * s t * i t - δ * i t) (Icc 0 tf) t ∧
    HasDerivWithinAt r (δ * i t) (Icc 0 tf) t

/-- Proportional scaling equivalence (Eq. `(2)`): for `N > 0`, `(S, I, R)` solves the unscaled SIR
model with total population `N` if and only if `(S/N, I/N, R/N)` solves the scaled SIR model with
total proportion `1`. -/
theorem isScaledSIRSolution_iff_unscaled {ν δ N tf : ℝ} (hN : 0 < N) (S I R : ℝ → ℝ) :
    (IsScaledSIRSolution ν δ tf (fun t ↦ S t / N) (fun t ↦ I t / N) (fun t ↦ R t / N) ∧
      ∀ t ∈ Icc 0 tf, S t / N + I t / N + R t / N = 1) ↔
    (IsUnscaledSIRSolution ν δ N tf S I R ∧
      ∀ t ∈ Icc 0 tf, S t + I t + R t = N) := by
  have hN0 : N ≠ 0 := hN.ne'
  constructor
  · rintro ⟨⟨hsC, hiC, hrC, hder⟩, hsum⟩
    refine ⟨⟨?_, ?_, ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · simpa [div_mul_cancel₀ _ hN0] using hsC.mul_const N
    · simpa [div_mul_cancel₀ _ hN0] using hiC.mul_const N
    · simpa [div_mul_cancel₀ _ hN0] using hrC.mul_const N
    · obtain ⟨h1, h2, h3⟩ := hder t ht
      refine ⟨?_, ?_, ?_⟩
      · have h1' := h1.mul_const N
        simp only [div_mul_cancel₀ _ hN0] at h1'
        convert h1' using 1; field_simp [hN0]
      · have h2' := h2.mul_const N
        simp only [div_mul_cancel₀ _ hN0] at h2'
        convert h2' using 1; field_simp [hN0]
      · have h3' := h3.mul_const N
        simp only [div_mul_cancel₀ _ hN0] at h3'
        convert h3' using 1; field_simp [hN0]
    · have ht1 := hsum t ht
      field_simp [hN0] at ht1
      linarith
  · rintro ⟨⟨hSC, hIC, hRC, hder⟩, hsum⟩
    refine ⟨⟨hSC.div_const N, hIC.div_const N, hRC.div_const N, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hder t ht
      refine ⟨?_, ?_, ?_⟩
      · convert h1.div_const N using 1; field_simp [hN0]
      · convert h2.div_const N using 1; field_simp [hN0]
      · convert h3.div_const N using 1; field_simp [hN0]
    · have ht1 := hsum t ht
      field_simp [hN0]
      linarith

/-- Conservation of total population proportion `s(t) + i(t) + r(t) = 1` along any scaled SIR
solution on `[0, tf]` starting with `s(0) + i(0) + r(0) = 1`. -/
theorem isScaledSIRSolution_sum_eq_one {ν δ tf : ℝ} (htf : 0 ≤ tf) {s i r : ℝ → ℝ}
    (hsol : IsScaledSIRSolution ν δ tf s i r) (h0 : s 0 + i 0 + r 0 = 1) :
    ∀ t ∈ Icc 0 tf, s t + i t + r t = 1 := by
  rcases eq_or_lt_of_le htf with rfl | htf_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; exact h0
  · obtain ⟨_, _, _, hder⟩ := hsol
    have hconst : ∀ t ∈ Icc 0 tf, s t + i t + r t = s 0 + i 0 + r 0 := by
      intro t ht
      refine (convex_Icc 0 tf).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (E := ℝ)
        (f := fun u ↦ s u + i u + r u) ?_ ?_ ht (left_mem_Icc.mpr htf)
      · intro τ hτ
        obtain ⟨h1, h2, h3⟩ := hder τ hτ
        exact ((h1.add h2).add h3).differentiableWithinAt
      · intro τ hτ
        obtain ⟨h1, h2, h3⟩ := hder τ hτ
        have hsum : HasDerivWithinAt (fun u ↦ s u + i u + r u) 0 (Icc 0 tf) τ := by
          convert (h1.add h2).add h3 using 1; ring
        exact (hsum.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc htf_pos τ hτ)).trans (by simp)
    intro t ht
    rw [hconst t ht, h0]

/-! ### Unscaled and Scaled SEIR Epidemic Models (Section 3) -/

/-- Unscaled SEIR differential system (Eq. `(19)`) with transmission rate `ν`, infectious rate `ρ`,
recovery rate `δ`, and constant population `N` on `[0, tf]`. -/
def IsUnscaledSEIRSolution (ν ρ δ N tf : ℝ) (S E I R : ℝ → ℝ) : Prop :=
  ContinuousOn S (Icc 0 tf) ∧ ContinuousOn E (Icc 0 tf) ∧
  ContinuousOn I (Icc 0 tf) ∧ ContinuousOn R (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    HasDerivWithinAt S (-ν * S t * I t / N) (Icc 0 tf) t ∧
    HasDerivWithinAt E (ν * S t * I t / N - ρ * E t) (Icc 0 tf) t ∧
    HasDerivWithinAt I (ρ * E t - δ * I t) (Icc 0 tf) t ∧
    HasDerivWithinAt R (δ * I t) (Icc 0 tf) t

/-- Proportion-scaled SEIR differential system (Eq. `(21)`) with transmission rate `ν`, infectious
rate `ρ`, and recovery rate `δ` on `[0, tf]`. -/
def IsScaledSEIRSolution (ν ρ δ tf : ℝ) (s e i r : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 tf) ∧ ContinuousOn e (Icc 0 tf) ∧
  ContinuousOn i (Icc 0 tf) ∧ ContinuousOn r (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    HasDerivWithinAt s (-ν * s t * i t) (Icc 0 tf) t ∧
    HasDerivWithinAt e (ν * s t * i t - ρ * e t) (Icc 0 tf) t ∧
    HasDerivWithinAt i (ρ * e t - δ * i t) (Icc 0 tf) t ∧
    HasDerivWithinAt r (δ * i t) (Icc 0 tf) t

/-- Proportional scaling equivalence (Eq. `(20)`): for `N > 0`, `(S, E, I, R)` solves the unscaled
SEIR model with total population `N` if and only if `(S/N, E/N, I/N, R/N)` solves the scaled SEIR
model with total proportion `1`. -/
theorem isScaledSEIRSolution_iff_unscaled {ν ρ δ N tf : ℝ} (hN : 0 < N) (S E I R : ℝ → ℝ) :
    (IsScaledSEIRSolution ν ρ δ tf
      (fun t ↦ S t / N) (fun t ↦ E t / N) (fun t ↦ I t / N) (fun t ↦ R t / N) ∧
      ∀ t ∈ Icc 0 tf, S t / N + E t / N + I t / N + R t / N = 1) ↔
    (IsUnscaledSEIRSolution ν ρ δ N tf S E I R ∧
      ∀ t ∈ Icc 0 tf, S t + E t + I t + R t = N) := by
  have hN0 : N ≠ 0 := hN.ne'
  constructor
  · rintro ⟨⟨hsC, heC, hiC, hrC, hder⟩, hsum⟩
    refine ⟨⟨?_, ?_, ?_, ?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · simpa [div_mul_cancel₀ _ hN0] using hsC.mul_const N
    · simpa [div_mul_cancel₀ _ hN0] using heC.mul_const N
    · simpa [div_mul_cancel₀ _ hN0] using hiC.mul_const N
    · simpa [div_mul_cancel₀ _ hN0] using hrC.mul_const N
    · obtain ⟨h1, h2, h3, h4⟩ := hder t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1' := h1.mul_const N; simp only [div_mul_cancel₀ _ hN0] at h1'
        convert h1' using 1; field_simp [hN0]
      · have h2' := h2.mul_const N; simp only [div_mul_cancel₀ _ hN0] at h2'
        convert h2' using 1; field_simp [hN0]
      · have h3' := h3.mul_const N; simp only [div_mul_cancel₀ _ hN0] at h3'
        convert h3' using 1; field_simp [hN0]
      · have h4' := h4.mul_const N; simp only [div_mul_cancel₀ _ hN0] at h4'
        convert h4' using 1; field_simp [hN0]
    · have ht1 := hsum t ht
      field_simp [hN0] at ht1
      linarith
  · rintro ⟨⟨hSC, hEC, hIC, hRC, hder⟩, hsum⟩
    refine ⟨⟨hSC.div_const N, hEC.div_const N, hIC.div_const N, hRC.div_const N,
      fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hder t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert h1.div_const N using 1; field_simp [hN0]
      · convert h2.div_const N using 1; field_simp [hN0]
      · convert h3.div_const N using 1; field_simp [hN0]
      · convert h4.div_const N using 1; field_simp [hN0]
    · have ht1 := hsum t ht
      field_simp [hN0]
      linarith

/-- Conservation of total population proportion `s(t) + e(t) + i(t) + r(t) = 1` along any scaled
SEIR solution on `[0, tf]` starting with `s(0) + e(0) + i(0) + r(0) = 1`. -/
theorem isScaledSEIRSolution_sum_eq_one {ν ρ δ tf : ℝ} (htf : 0 ≤ tf) {s e i r : ℝ → ℝ}
    (hsol : IsScaledSEIRSolution ν ρ δ tf s e i r) (h0 : s 0 + e 0 + i 0 + r 0 = 1) :
    ∀ t ∈ Icc 0 tf, s t + e t + i t + r t = 1 := by
  rcases eq_or_lt_of_le htf with rfl | htf_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0; exact h0
  · obtain ⟨_, _, _, _, hder⟩ := hsol
    have hconst : ∀ t ∈ Icc 0 tf, s t + e t + i t + r t = s 0 + e 0 + i 0 + r 0 := by
      intro t ht
      refine (convex_Icc 0 tf).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (E := ℝ)
        (f := fun u ↦ s u + e u + i u + r u) ?_ ?_ ht (left_mem_Icc.mpr htf)
      · intro τ hτ
        obtain ⟨h1, h2, h3, h4⟩ := hder τ hτ
        exact (((h1.add h2).add h3).add h4).differentiableWithinAt
      · intro τ hτ
        obtain ⟨h1, h2, h3, h4⟩ := hder τ hτ
        have hsum : HasDerivWithinAt (fun u ↦ s u + e u + i u + r u) 0 (Icc 0 tf) τ := by
          convert ((h1.add h2).add h3).add h4 using 1; ring
        exact (hsum.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc htf_pos τ hτ)).trans (by simp)
    intro t ht
    rw [hconst t ht, h0]

/-! ### Controlled SIR & SEIR Vector Fields and Carathéodory Trajectories -/

/-- State vector `(s, i, r)` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def sirVec (s i r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![s, i, r]

@[simp] lemma sirVec_zero (s i r : ℝ) : sirVec s i r 0 = s := rfl
@[simp] lemma sirVec_one (s i r : ℝ) : sirVec s i r 1 = i := rfl
@[simp] lemma sirVec_two (s i r : ℝ) : sirVec s i r 2 = r := rfl

/-- State vector `(s, e, i, r)` in `EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def seirVec (s e i r : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![s, e, i, r]

@[simp] lemma seirVec_zero (s e i r : ℝ) : seirVec s e i r 0 = s := rfl
@[simp] lemma seirVec_one (s e i r : ℝ) : seirVec s e i r 1 = e := rfl
@[simp] lemma seirVec_two (s e i r : ℝ) : seirVec s e i r 2 = i := rfl
@[simp] lemma seirVec_three (s e i r : ℝ) : seirVec s e i r 3 = r := rfl

/-- Controlled SIR vector field with treatment control `u₁` and vaccination/education control
`u₂`. -/
@[expose] noncomputable def sirControlledField (ν δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  sirVec
    (-ν * x 0 * x 1 - u₂ * x 0)
    (ν * x 0 * x 1 - δ * x 1 - u₁ * x 1)
    (δ * x 1 + u₁ * x 1 + u₂ * x 0)

@[simp] lemma sirControlledField_zero (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirControlledField ν δ x u₁ u₂ 0 = -ν * x 0 * x 1 - u₂ * x 0 := rfl

@[simp] lemma sirControlledField_one (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirControlledField ν δ x u₁ u₂ 1 = ν * x 0 * x 1 - δ * x 1 - u₁ * x 1 := rfl

@[simp] lemma sirControlledField_two (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirControlledField ν δ x u₁ u₂ 2 = δ * x 1 + u₁ * x 1 + u₂ * x 0 := rfl

/-- Controlled SEIR vector field with treatment control `u₁` and vaccination/education control
`u₂`. -/
@[expose] noncomputable def seirControlledField (ν ρ δ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  seirVec
    (-ν * x 0 * x 2 - u₂ * x 0)
    (ν * x 0 * x 2 - ρ * x 1)
    (ρ * x 1 - δ * x 2 - u₁ * x 2)
    (δ * x 2 + u₁ * x 2 + u₂ * x 0)

@[simp] lemma seirControlledField_zero (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirControlledField ν ρ δ x u₁ u₂ 0 = -ν * x 0 * x 2 - u₂ * x 0 := rfl

@[simp] lemma seirControlledField_one (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirControlledField ν ρ δ x u₁ u₂ 1 = ν * x 0 * x 2 - ρ * x 1 := rfl

@[simp] lemma seirControlledField_two (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirControlledField ν ρ δ x u₁ u₂ 2 = ρ * x 1 - δ * x 2 - u₁ * x 2 := rfl

@[simp] lemma seirControlledField_three (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirControlledField ν ρ δ x u₁ u₂ 3 = δ * x 2 + u₁ * x 2 + u₂ * x 0 := rfl

/-- Carathéodory integral trajectory of the controlled SIR system on `[0, tf]`. -/
def IsCaratheodorySIRTraj (ν δ tf s₀ i₀ r₀ : ℝ) (u₁ u₂ : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn x (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    x t = sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, sirControlledField ν δ (x s) (u₁ s) (u₂ s)

lemma isCaratheodorySIRTraj_iff {ν δ tf s₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x ↔
      ContinuousOn x (Icc 0 tf) ∧
      ∀ t ∈ Icc 0 tf,
        x t = sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, sirControlledField ν δ (x s) (u₁ s) (u₂ s) :=
  Iff.rfl

lemma IsCaratheodorySIRTraj.mk {ν δ tf s₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContinuousOn x (Icc 0 tf))
    (hi : ∀ t ∈ Icc 0 tf,
      x t = sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, sirControlledField ν δ (x s) (u₁ s) (u₂ s)) :
    IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x := ⟨hc, hi⟩

lemma IsCaratheodorySIRTraj.continuousOn {ν δ tf s₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x) :
    ContinuousOn x (Icc 0 tf) := hx.1

lemma IsCaratheodorySIRTraj.eq_add_integral {ν δ tf s₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hx : IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf,
      x t = sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, sirControlledField ν δ (x s) (u₁ s) (u₂ s) :=
  hx.2

/-- Carathéodory integral trajectory of the controlled SEIR system on `[0, tf]`. -/
def IsCaratheodorySEIRTraj (ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ) (u₁ u₂ : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContinuousOn x (Icc 0 tf) ∧
  ∀ t ∈ Icc 0 tf,
    x t = seirVec s₀ e₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, seirControlledField ν ρ δ (x s) (u₁ s) (u₂ s)

lemma isCaratheodorySEIRTraj_iff {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} :
    IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x ↔
      ContinuousOn x (Icc 0 tf) ∧
      ∀ t ∈ Icc 0 tf,
        x t = seirVec s₀ e₀ i₀ r₀ +
          ∫ s in (0 : ℝ)..t, seirControlledField ν ρ δ (x s) (u₁ s) (u₂ s) :=
  Iff.rfl

lemma IsCaratheodorySEIRTraj.mk {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hc : ContinuousOn x (Icc 0 tf))
    (hi : ∀ t ∈ Icc 0 tf,
      x t = seirVec s₀ e₀ i₀ r₀ +
        ∫ s in (0 : ℝ)..t, seirControlledField ν ρ δ (x s) (u₁ s) (u₂ s)) :
    IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x := ⟨hc, hi⟩

lemma IsCaratheodorySEIRTraj.continuousOn {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x) :
    ContinuousOn x (Icc 0 tf) := hx.1

lemma IsCaratheodorySEIRTraj.eq_add_integral {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} {u₁ u₂ : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀ u₁ u₂ x) :
    ∀ t ∈ Icc 0 tf,
      x t = seirVec s₀ e₀ i₀ r₀ +
        ∫ s in (0 : ℝ)..t, seirControlledField ν ρ δ (x s) (u₁ s) (u₂ s) :=
  hx.2

/-- Continuity of the `k`-th coordinate of a continuous `EuclideanSpace ℝ (Fin d)` path. -/
lemma coord_continuousOn {d : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ}
    (hx : ContinuousOn x s) (k : Fin d) : ContinuousOn (fun t ↦ x t k) s :=
  (continuous_apply k).comp_continuousOn
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.continuous.comp_continuousOn hx)

/-- Coordinatewise evaluation of an interval integral in `EuclideanSpace ℝ (Fin d)`. -/
lemma coord_intervalIntegral {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (k : Fin d) :
    (∫ s in a..b, g s) k = ∫ s in a..b, g s k := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv
  let projK : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) k).comp
      e.toContinuousLinearMap
  exact (projK.intervalIntegral_comp_comm hg).symm

/-- Nonnegativity criterion for continuous functions controlled by a linear integral bound on
excursions below `0`. -/
lemma nonneg_on_Icc_of_sub_le_integral {tf : ℝ} (htf : 0 ≤ tf) {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 tf)) (hf0 : 0 ≤ f 0)
    (hg_int : IntegrableOn g (Icc 0 tf))
    (hstep : ∀ a b M : ℝ, 0 ≤ a → a ≤ b → b ≤ tf → f a = 0 →
      (∀ τ ∈ Icc a b, f τ ≤ 0) → (∀ τ ∈ Icc a b, -f τ ≤ M) →
      -f b ≤ M * ∫ τ in a..b, g τ) :
    ∀ t ∈ Icc 0 tf, 0 ≤ f t := by
  by_contra hneg
  push Not at hneg
  let S : Set ℝ := {t ∈ Icc 0 tf | f t < 0}
  have hS_ne : S.Nonempty := by obtain ⟨t, ht, hft⟩ := hneg; exact ⟨t, ht, hft⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t_inf : ℝ := sInf S
  have ht_inf_mem : t_inf ∈ Icc 0 tf :=
    (isClosed_Icc.closure_subset_iff.mpr fun _ (ht : _ ∈ S) ↦ ht.1) (csInf_mem_closure hS_ne hS_bdd)
  have hf_inf_le : f t_inf ≤ 0 := by
    have hmem : t_inf ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hcl : closure S ⊆ Icc 0 tf ∩ f ⁻¹' Iic 0 :=
      (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).closure_subset_iff.mpr
        fun _ (ht : _ ∈ S) ↦ ⟨ht.1, ht.2.le⟩
    exact (hcl hmem).2
  have hf_inf_ge : 0 ≤ f t_inf := by
    rcases eq_or_lt_of_le ht_inf_mem.1 with h0 | hpos
    · rw [← h0]; exact hf0
    · have h_ico : ∀ t ∈ Ico 0 t_inf, 0 ≤ f t := fun t ht ↦ by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_inf_mem.2⟩, hlt⟩) ht.2
      have hcl : t_inf ∈ closure (Ico 0 t_inf) := by
        rw [closure_Ico hpos.ne]; exact right_mem_Icc.mpr hpos.le
      have hsub : closure (Ico 0 t_inf) ⊆ Icc 0 tf ∩ f ⁻¹' Ici 0 :=
        (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).closure_subset_iff.mpr
          fun t ht ↦ ⟨⟨ht.1, ht.2.le.trans ht_inf_mem.2⟩, h_ico t ht⟩
      exact (hsub hcl).2
  have hf_inf_eq : f t_inf = 0 := le_antisymm hf_inf_le hf_inf_ge
  let G : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  have hG_cont : ContinuousOn G (Icc 0 tf) := by
    have h := intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le htf])
    rwa [uIcc_of_le htf] at h
  have hG_uc : UniformContinuousOn G (Icc 0 tf) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hG_cont
  obtain ⟨η, hη, hη_prop⟩ := Metric.uniformContinuousOn_iff.mp hG_uc (1 / 2) (by norm_num)
  obtain ⟨t₁, ht₁S, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : t_inf < t_inf + η)
  have ht_inf_lt_t₁ : t_inf < t₁ := by
    refine lt_of_le_of_ne (csInf_le hS_bdd ht₁S) ?_
    intro heq; rw [heq] at hf_inf_eq; linarith [ht₁S.2, hf_inf_eq]
  obtain ⟨r_star, hr_star_mem, hr_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht_inf_lt_t₁.le)
      (hf_cont.neg.mono (Icc_subset_Icc ht_inf_mem.1 ht₁S.1.2))
  let M : ℝ := -f r_star
  have hM_pos : 0 < M := by
    have h1 : -f t₁ ≤ -f r_star := hr_star_max (right_mem_Icc.mpr ht_inf_lt_t₁.le)
    linarith [ht₁S.2]
  have ht_inf_lt_r : t_inf < r_star := by
    refine lt_of_le_of_ne hr_star_mem.1 ?_
    intro heq; rw [heq] at hf_inf_eq; linarith [hf_inf_eq, hM_pos]
  let Z : Set ℝ := {r ∈ Icc t_inf r_star | 0 ≤ f r}
  have hZ_ne : Z.Nonempty := ⟨t_inf, left_mem_Icc.mpr ht_inf_lt_r.le, hf_inf_ge⟩
  have hZ_bdd : BddAbove Z := ⟨r_star, fun _ hr ↦ hr.1.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Icc t_inf r_star :=
    (isClosed_Icc.closure_subset_iff.mpr fun _ (hr : _ ∈ Z) ↦ hr.1) (csSup_mem_closure hZ_ne hZ_bdd)
  have ht₀_cl : t₀ ∈ closure Z := csSup_mem_closure hZ_ne hZ_bdd
  have hf_t₀_ge : 0 ≤ f t₀ := by
    have hsub : closure Z ⊆ Icc 0 tf ∩ f ⁻¹' Ici 0 :=
      (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).closure_subset_iff.mpr
        fun r (hr : r ∈ Z) ↦
          ⟨⟨ht_inf_mem.1.trans hr.1.1, hr.1.2.trans (hr_star_mem.2.trans ht₁S.1.2)⟩, hr.2⟩
    exact (hsub ht₀_cl).2
  have ht₀_lt_r : t₀ < r_star := by
    refine lt_of_le_of_ne ht₀_mem.2 ?_
    intro heq; rw [heq] at hf_t₀_ge; linarith [hf_t₀_ge, hM_pos]
  have hf_ioc : ∀ τ ∈ Ioc t₀ r_star, f τ < 0 := fun τ hτ ↦ by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (le_csSup hZ_bdd ⟨⟨ht₀_mem.1.trans hτ.1.le, hτ.2⟩, hge⟩) hτ.1
  have hf_t₀_le : f t₀ ≤ 0 := by
    have hcl : t₀ ∈ closure (Ioc t₀ r_star) := by
      rw [closure_Ioc ht₀_lt_r.ne]; exact left_mem_Icc.mpr ht₀_lt_r.le
    have hsub : closure (Ioc t₀ r_star) ⊆ Icc 0 tf ∩ f ⁻¹' Iic 0 :=
      (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).closure_subset_iff.mpr
        fun r hr ↦ ⟨⟨ht_inf_mem.1.trans (ht₀_mem.1.trans hr.1.le),
          hr.2.trans (hr_star_mem.2.trans ht₁S.1.2)⟩, (hf_ioc r hr).le⟩
    exact (hsub hcl).2
  have hf_t₀_eq : f t₀ = 0 := le_antisymm hf_t₀_le hf_t₀_ge
  have hf_icc_nonpos : ∀ τ ∈ Icc t₀ r_star, f τ ≤ 0 := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.1 with rfl | hgt
    · exact hf_t₀_le
    · exact (hf_ioc τ ⟨hgt, hτ.2⟩).le
  have hf_icc_M : ∀ τ ∈ Icc t₀ r_star, -f τ ≤ M := fun τ hτ ↦
    hr_star_max ⟨ht₀_mem.1.trans hτ.1, hτ.2.trans hr_star_mem.2⟩
  have hbound := hstep t₀ r_star M (ht_inf_mem.1.trans ht₀_mem.1) ht₀_lt_r.le
    (hr_star_mem.2.trans ht₁S.1.2) hf_t₀_eq hf_icc_nonpos hf_icc_M
  have hG_diff : ∫ τ in t₀..r_star, g τ ≤ 1 / 2 := by
    have ht₀_icc : t₀ ∈ Icc 0 tf :=
      ⟨ht_inf_mem.1.trans ht₀_mem.1, ht₀_mem.2.trans (hr_star_mem.2.trans ht₁S.1.2)⟩
    have hr_icc : r_star ∈ Icc 0 tf :=
      ⟨ht_inf_mem.1.trans hr_star_mem.1, hr_star_mem.2.trans ht₁S.1.2⟩
    have hdist : dist r_star t₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_lt_r.le)]
      linarith [ht₀_mem.1, hr_star_mem.2]
    have hGd := hη_prop r_star hr_icc t₀ ht₀_icc hdist
    rw [Real.dist_eq] at hGd
    have hadd : G t₀ + ∫ τ in t₀..r_star, g τ = G r_star :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_icc.1).mpr
          (hg_int.mono_set (Icc_subset_Icc_right ht₀_icc.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_lt_r.le).mpr
          (hg_int.mono_set (Icc_subset_Icc ht₀_icc.1 hr_icc.2)))
    have hle_abs : G r_star - G t₀ ≤ |G r_star - G t₀| := le_abs_self _
    linarith
  have hmul : M * ∫ τ in t₀..r_star, g τ ≤ M * (1 / 2) :=
    mul_le_mul_of_nonneg_left hG_diff hM_pos.le
  linarith [show M = -f r_star from rfl]

end Papers.arxiv_1908_07974
