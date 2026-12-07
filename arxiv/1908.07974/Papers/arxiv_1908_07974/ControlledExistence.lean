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

public import Papers.arxiv_1908_07974.PontryaginBolza
public import Papers.arxiv_1908_07974.CompartmentInvariance

/-!
# Controlled SIR & SEIR Jacobians, Adjoint Operators, and Global Well-Posedness

This module establishes explicit state Fréchet derivatives, Hilbert-space adjoint formulas, and
global Carathéodory trajectory existence and uniqueness on `[0, tf]` for the controlled SIR and
SEIR epidemic models of E. Okyere, J. D. Ankamah, A. K. Hunkpe, and D. Mensah
(`arXiv:1908.07974v2`):

- State Fréchet derivatives `sirFieldFDeriv` and `seirFieldFDeriv`, their continuity, and
  coordinate formulas for their Hilbert-space adjoints (`adjoint_sirFieldFDeriv_apply`,
  `adjoint_seirFieldFDeriv_apply`).
- Global existence and uniqueness of `[0, 1]^3`-valued and `[0, 1]^4`-valued Carathéodory
  trajectories (`existsUnique_caratheodorySIRTraj`, `existsUnique_caratheodorySEIRTraj`) for any
  compact `[0, 1]`-valued control space `U`.

## Main declarations

- `Papers.arxiv_1908_07974.sirFieldFDeriv`,
  `Papers.arxiv_1908_07974.hasFDerivAt_sirControlledField`,
  `Papers.arxiv_1908_07974.adjoint_sirFieldFDeriv_apply`,
  `Papers.arxiv_1908_07974.existsUnique_caratheodorySIRTraj`.
- `Papers.arxiv_1908_07974.seirFieldFDeriv`,
  `Papers.arxiv_1908_07974.hasFDerivAt_seirControlledField`,
  `Papers.arxiv_1908_07974.adjoint_seirFieldFDeriv_apply`,
  `Papers.arxiv_1908_07974.existsUnique_caratheodorySEIRTraj`.

## Source correspondence

Jacobian matrices, adjoint equations, and forward Carathéodory solutions for Sections 2.1, 2.2,
3.1, 3.2, and 3.3 in `arXiv:1908.07974v2`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_1908_07974

/-! ### Controlled SIR Jacobian and Adjoint Operator -/

private noncomputable def sirCoordProj (k : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma sirCoordProj_apply (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    sirCoordProj k v = v k := rfl

/-- Explicit state Fréchet derivative of `y ↦ sirControlledField ν δ y u₁ u₂` at `x`. -/
noncomputable def sirFieldFDeriv (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 3 ↦
      match k with
      | 0 => (-ν * x 1 - u₂) • sirCoordProj 0 + (-ν * x 0) • sirCoordProj 1
      | 1 => (ν * x 1) • sirCoordProj 0 + (ν * x 0 - δ - u₁) • sirCoordProj 1
      | 2 => u₂ • sirCoordProj 0 + (δ + u₁) • sirCoordProj 1)

@[simp]
theorem sirFieldFDeriv_apply_zero (ν δ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirFieldFDeriv ν δ x u₁ u₂ v 0 = (-ν * x 1 - u₂) * v 0 + (-ν * x 0) * v 1 := by
  simp [sirFieldFDeriv, sirCoordProj]

@[simp]
theorem sirFieldFDeriv_apply_one (ν δ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirFieldFDeriv ν δ x u₁ u₂ v 1 = (ν * x 1) * v 0 + (ν * x 0 - δ - u₁) * v 1 := by
  simp [sirFieldFDeriv, sirCoordProj]

@[simp]
theorem sirFieldFDeriv_apply_two (ν δ : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirFieldFDeriv ν δ x u₁ u₂ v 2 = u₂ * v 0 + (δ + u₁) * v 1 := by
  simp [sirFieldFDeriv, sirCoordProj]

/-- State Fréchet differentiability of `sirControlledField`. -/
theorem hasFDerivAt_sirControlledField (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    HasFDerivAt (fun y ↦ sirControlledField ν δ y u₁ u₂) (sirFieldFDeriv ν δ x u₁ u₂) x := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun k : Fin 3 ↦ sirControlledField ν δ y u₁ u₂ k)
      (ContinuousLinearMap.pi fun k : Fin 3 ↦
        match k with
        | 0 => (-ν * x 1 - u₂) • sirCoordProj 0 + (-ν * x 0) • sirCoordProj 1
        | 1 => (ν * x 1) • sirCoordProj 0 + (ν * x 0 - δ - u₁) • sirCoordProj 1
        | 2 => u₂ • sirCoordProj 0 + (δ + u₁) • sirCoordProj 1) x := by
    rw [hasFDerivAt_pi]
    intro k
    fin_cases k
    · have h0 := (((hasFDerivAt_const (-ν) x).mul (sirCoordProj 0).hasFDerivAt).mul
        (sirCoordProj 1).hasFDerivAt).sub
        ((hasFDerivAt_const u₂ x).mul (sirCoordProj 0).hasFDerivAt)
      refine h0.congr_fderiv ?_
      ext v; simp [sirCoordProj_apply]; ring
    · have h1 := ((((hasFDerivAt_const ν x).mul (sirCoordProj 0).hasFDerivAt).mul
        (sirCoordProj 1).hasFDerivAt).sub ((hasFDerivAt_const δ x).mul
          (sirCoordProj 1).hasFDerivAt)).sub ((hasFDerivAt_const u₁ x).mul
            (sirCoordProj 1).hasFDerivAt)
      refine h1.congr_fderiv ?_
      ext v; simp [sirCoordProj_apply]; ring
    · have h2 := (((hasFDerivAt_const δ x).mul (sirCoordProj 1).hasFDerivAt).add
        ((hasFDerivAt_const u₁ x).mul (sirCoordProj 1).hasFDerivAt)).add
        ((hasFDerivAt_const u₂ x).mul (sirCoordProj 0).hasFDerivAt)
      refine h2.congr_fderiv ?_
      ext v; simp [sirCoordProj_apply]; ring
  exact e.symm.hasFDerivAt.comp x hpi

theorem fderiv_sirControlledField (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    fderiv ℝ (fun y ↦ sirControlledField ν δ y u₁ u₂) x = sirFieldFDeriv ν δ x u₁ u₂ :=
  (hasFDerivAt_sirControlledField ν δ x u₁ u₂).fderiv

private lemma sirFieldFDeriv_eq_sum (ν δ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    sirFieldFDeriv ν δ x u₁ u₂ =
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)).comp
        ((-ν * x 1 - u₂) • sirCoordProj 0 + (-ν * x 0) • sirCoordProj 1) +
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 1)).comp
        ((ν * x 1) • sirCoordProj 0 + (ν * x 0 - δ - u₁) • sirCoordProj 1) +
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 2)).comp
        (u₂ • sirCoordProj 0 + (δ + u₁) • sirCoordProj 1) := by
  ext v k
  fin_cases k
  · simp [sirFieldFDeriv_apply_zero, sirCoordProj_apply]
  · simp [sirFieldFDeriv_apply_one, sirCoordProj_apply]
  · simp [sirFieldFDeriv_apply_two, sirCoordProj_apply]

/-- Joint continuity of the SIR state Jacobian `(x, u₁, u₂) ↦ sirFieldFDeriv ν δ x u₁ u₂`. -/
theorem continuous_sirFieldFDeriv (ν δ : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ sirFieldFDeriv ν δ q.1 q.2.1 q.2.2) := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ q.1 0) :=
    (sirCoordProj 0).continuous.comp continuous_fst
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ q.1 1) :=
    (sirCoordProj 1).continuous.comp continuous_fst
  have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ q.2.1) :=
    continuous_fst.comp continuous_snd
  have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ q.2.2) :=
    continuous_snd.comp continuous_snd
  have hrow0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦
      (-ν * q.1 1 - q.2.2) • sirCoordProj 0 + (-ν * q.1 0) • sirCoordProj 1) :=
    (((continuous_const.mul hc1).sub hu2).smul continuous_const).add
      ((continuous_const.mul hc0).smul continuous_const)
  have hrow1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦
      (ν * q.1 1) • sirCoordProj 0 + (ν * q.1 0 - δ - q.2.1) • sirCoordProj 1) :=
    ((continuous_const.mul hc1).smul continuous_const).add
      ((((continuous_const.mul hc0).sub continuous_const).sub hu1).smul continuous_const)
  have hrow2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦
      q.2.2 • sirCoordProj 0 + (δ + q.2.1) • sirCoordProj 1) :=
    (hu2.smul continuous_const).add ((continuous_const.add hu1).smul continuous_const)
  simp_rw [sirFieldFDeriv_eq_sum]
  let B (k : Fin 3) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) k)
  have compC (k : Fin 3)
      {g : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
      (hg : Continuous g) : Continuous (fun q ↦ (B k).comp (g q)) := by
    rw [Metric.continuous_iff]
    intro q₀ ε hε
    have hnorm : 0 < ‖B k‖ + 1 := by positivity
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuous_iff.mp hg q₀ (ε / (‖B k‖ + 1))
      (div_pos hε hnorm)
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    calc ‖(B k).comp (g q - g q₀)‖
      _ ≤ ‖B k‖ * ‖g q - g q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B k‖ + 1) * dist (g q) (g q₀) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖B k‖ + 1) * (ε / (‖B k‖ + 1)) := mul_lt_mul_of_pos_left (hδ_prop q hq) hnorm
      _ = ε := mul_div_cancel₀ ε hnorm.ne'
  exact ((compC 0 hrow0).add (compC 1 hrow1)).add (compC 2 hrow2)

/-- Explicit coordinate formulas for the Hilbert-space adjoint
`(sirFieldFDeriv ν δ x u₁ u₂).adjoint φ`. -/
theorem adjoint_sirFieldFDeriv_apply (ν δ : ℝ) (x φ : EuclideanSpace ℝ (Fin 3)) (u₁ u₂ : ℝ) :
    (sirFieldFDeriv ν δ x u₁ u₂).adjoint φ 0 = -ν * x 1 * (φ 0 - φ 1) - u₂ * (φ 0 - φ 2) ∧
    (sirFieldFDeriv ν δ x u₁ u₂).adjoint φ 1 =
      -ν * x 0 * (φ 0 - φ 1) - δ * (φ 1 - φ 2) - u₁ * (φ 1 - φ 2) ∧
    (sirFieldFDeriv ν δ x u₁ u₂).adjoint φ 2 = 0 := by
  have heval (k : Fin 3) :
      (sirFieldFDeriv ν δ x u₁ u₂).adjoint φ k =
        inner ℝ φ (sirFieldFDeriv ν δ x u₁ u₂ (WithLp.toLp 2 (Pi.single k 1))) := by
    let ek : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single k 1)
    have h1 : inner ℝ ((sirFieldFDeriv ν δ x u₁ u₂).adjoint φ) ek =
        (sirFieldFDeriv ν δ x u₁ u₂).adjoint φ k := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases k <;> simp [ek]
    rw [← h1, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0, PiLp.inner_apply, Fin.sum_univ_three]
    simp [sirFieldFDeriv_apply_zero, sirFieldFDeriv_apply_one, sirFieldFDeriv_apply_two]
    ring
  · rw [heval 1, PiLp.inner_apply, Fin.sum_univ_three]
    simp [sirFieldFDeriv_apply_zero, sirFieldFDeriv_apply_one, sirFieldFDeriv_apply_two]
    ring
  · rw [heval 2, PiLp.inner_apply, Fin.sum_univ_three]
    simp [sirFieldFDeriv_apply_zero, sirFieldFDeriv_apply_one, sirFieldFDeriv_apply_two]

/-! ### Controlled SEIR Jacobian and Adjoint Operator -/

private noncomputable def seirCoordProj (k : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).comp
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma seirCoordProj_apply (k : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) :
    seirCoordProj k v = v k := rfl

/-- Explicit state Fréchet derivative of `y ↦ seirControlledField ν ρ δ y u₁ u₂` at `x`. -/
noncomputable def seirFieldFDeriv (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k : Fin 4 ↦
      match k with
      | 0 => (-ν * x 2 - u₂) • seirCoordProj 0 + (-ν * x 0) • seirCoordProj 2
      | 1 => (ν * x 2) • seirCoordProj 0 + (-ρ) • seirCoordProj 1 + (ν * x 0) • seirCoordProj 2
      | 2 => ρ • seirCoordProj 1 + (-δ - u₁) • seirCoordProj 2
      | 3 => u₂ • seirCoordProj 0 + (δ + u₁) • seirCoordProj 2)

@[simp]
theorem seirFieldFDeriv_apply_zero (ν ρ δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirFieldFDeriv ν ρ δ x u₁ u₂ v 0 = (-ν * x 2 - u₂) * v 0 + (-ν * x 0) * v 2 := by
  simp [seirFieldFDeriv, seirCoordProj]

@[simp]
theorem seirFieldFDeriv_apply_one (ν ρ δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirFieldFDeriv ν ρ δ x u₁ u₂ v 1 = (ν * x 2) * v 0 + (-ρ) * v 1 + (ν * x 0) * v 2 := by
  simp [seirFieldFDeriv, seirCoordProj]

@[simp]
theorem seirFieldFDeriv_apply_two (ν ρ δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirFieldFDeriv ν ρ δ x u₁ u₂ v 2 = ρ * v 1 + (-δ - u₁) * v 2 := by
  simp [seirFieldFDeriv, seirCoordProj]

@[simp]
theorem seirFieldFDeriv_apply_three (ν ρ δ : ℝ) (x v : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirFieldFDeriv ν ρ δ x u₁ u₂ v 3 = u₂ * v 0 + (δ + u₁) * v 2 := by
  simp [seirFieldFDeriv, seirCoordProj]

/-- State Fréchet differentiability of `seirControlledField`. -/
theorem hasFDerivAt_seirControlledField (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    HasFDerivAt (fun y ↦ seirControlledField ν ρ δ y u₁ u₂) (seirFieldFDeriv ν ρ δ x u₁ u₂) x := by
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ fun k : Fin 4 ↦ seirControlledField ν ρ δ y u₁ u₂ k)
      (ContinuousLinearMap.pi fun k : Fin 4 ↦
        match k with
        | 0 => (-ν * x 2 - u₂) • seirCoordProj 0 + (-ν * x 0) • seirCoordProj 2
        | 1 => (ν * x 2) • seirCoordProj 0 + (-ρ) • seirCoordProj 1 + (ν * x 0) • seirCoordProj 2
        | 2 => ρ • seirCoordProj 1 + (-δ - u₁) • seirCoordProj 2
        | 3 => u₂ • seirCoordProj 0 + (δ + u₁) • seirCoordProj 2) x := by
    rw [hasFDerivAt_pi]
    intro k
    fin_cases k
    · have h0 := (((hasFDerivAt_const (-ν) x).mul (seirCoordProj 0).hasFDerivAt).mul
        (seirCoordProj 2).hasFDerivAt).sub
        ((hasFDerivAt_const u₂ x).mul (seirCoordProj 0).hasFDerivAt)
      refine h0.congr_fderiv ?_
      ext v; simp [seirCoordProj_apply]; ring
    · have h1 := (((hasFDerivAt_const ν x).mul (seirCoordProj 0).hasFDerivAt).mul
        (seirCoordProj 2).hasFDerivAt).sub
        ((hasFDerivAt_const ρ x).mul (seirCoordProj 1).hasFDerivAt)
      refine h1.congr_fderiv ?_
      ext v; simp [seirCoordProj_apply]; ring
    · have h2 := (((hasFDerivAt_const ρ x).mul (seirCoordProj 1).hasFDerivAt).sub
        ((hasFDerivAt_const δ x).mul (seirCoordProj 2).hasFDerivAt)).sub
        ((hasFDerivAt_const u₁ x).mul (seirCoordProj 2).hasFDerivAt)
      refine h2.congr_fderiv ?_
      ext v; simp [seirCoordProj_apply]; ring
    · have h3 := (((hasFDerivAt_const δ x).mul (seirCoordProj 2).hasFDerivAt).add
        ((hasFDerivAt_const u₁ x).mul (seirCoordProj 2).hasFDerivAt)).add
        ((hasFDerivAt_const u₂ x).mul (seirCoordProj 0).hasFDerivAt)
      refine h3.congr_fderiv ?_
      ext v; simp [seirCoordProj_apply]; ring
  exact e.symm.hasFDerivAt.comp x hpi

theorem fderiv_seirControlledField (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    fderiv ℝ (fun y ↦ seirControlledField ν ρ δ y u₁ u₂) x = seirFieldFDeriv ν ρ δ x u₁ u₂ :=
  (hasFDerivAt_seirControlledField ν ρ δ x u₁ u₂).fderiv

private lemma seirFieldFDeriv_eq_sum (ν ρ δ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    seirFieldFDeriv ν ρ δ x u₁ u₂ =
      ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) 0)).comp
        ((-ν * x 2 - u₂) • seirCoordProj 0 + (-ν * x 0) • seirCoordProj 2) +
      ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) 1)).comp
        ((ν * x 2) • seirCoordProj 0 + (-ρ) • seirCoordProj 1 + (ν * x 0) • seirCoordProj 2) +
      ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) 2)).comp
        (ρ • seirCoordProj 1 + (-δ - u₁) • seirCoordProj 2) +
      ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) 3)).comp
        (u₂ • seirCoordProj 0 + (δ + u₁) • seirCoordProj 2) := by
  ext v k
  fin_cases k
  · simp [seirFieldFDeriv_apply_zero, seirCoordProj_apply]
  · simp [seirFieldFDeriv_apply_one, seirCoordProj_apply]
  · simp [seirFieldFDeriv_apply_two, seirCoordProj_apply]
  · simp [seirFieldFDeriv_apply_three, seirCoordProj_apply]

/-- Joint continuity of the SEIR state Jacobian `(x, u₁, u₂) ↦ seirFieldFDeriv ν ρ δ x u₁ u₂`. -/
theorem continuous_seirFieldFDeriv (ν ρ δ : ℝ) :
    Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ seirFieldFDeriv ν ρ δ q.1 q.2.1 q.2.2) := by
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ q.1 0) :=
    (seirCoordProj 0).continuous.comp continuous_fst
  have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ q.1 2) :=
    (seirCoordProj 2).continuous.comp continuous_fst
  have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ q.2.1) :=
    continuous_fst.comp continuous_snd
  have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ q.2.2) :=
    continuous_snd.comp continuous_snd
  have hrow0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦
      (-ν * q.1 2 - q.2.2) • seirCoordProj 0 + (-ν * q.1 0) • seirCoordProj 2) :=
    (((continuous_const.mul hc2).sub hu2).smul continuous_const).add
      ((continuous_const.mul hc0).smul continuous_const)
  have hrow1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦
      (ν * q.1 2) • seirCoordProj 0 + (-ρ) • seirCoordProj 1 + (ν * q.1 0) • seirCoordProj 2) :=
    (((continuous_const.mul hc2).smul continuous_const).add continuous_const).add
      ((continuous_const.mul hc0).smul continuous_const)
  have hrow2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦
      ρ • seirCoordProj 1 + (-δ - q.2.1) • seirCoordProj 2) :=
    continuous_const.add (((continuous_const.sub hu1)).smul continuous_const)
  have hrow3 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦
      q.2.2 • seirCoordProj 0 + (δ + q.2.1) • seirCoordProj 2) :=
    (hu2.smul continuous_const).add ((continuous_const.add hu1).smul continuous_const)
  simp_rw [seirFieldFDeriv_eq_sum]
  let B (k : Fin 4) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ ℝ) k)
  have compC (k : Fin 4)
      {g : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
      (hg : Continuous g) : Continuous (fun q ↦ (B k).comp (g q)) := by
    rw [Metric.continuous_iff]
    intro q₀ ε hε
    have hnorm : 0 < ‖B k‖ + 1 := by positivity
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuous_iff.mp hg q₀ (ε / (‖B k‖ + 1))
      (div_pos hε hnorm)
    refine ⟨δ, hδ, fun q hq ↦ ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    calc ‖(B k).comp (g q - g q₀)‖
      _ ≤ ‖B k‖ * ‖g q - g q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B k‖ + 1) * dist (g q) (g q₀) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖B k‖ + 1) * (ε / (‖B k‖ + 1)) := mul_lt_mul_of_pos_left (hδ_prop q hq) hnorm
      _ = ε := mul_div_cancel₀ ε hnorm.ne'
  exact (((compC 0 hrow0).add (compC 1 hrow1)).add (compC 2 hrow2)).add (compC 3 hrow3)

/-- Explicit coordinate formulas for the Hilbert-space adjoint
`(seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ`. -/
theorem adjoint_seirFieldFDeriv_apply (ν ρ δ : ℝ) (x φ : EuclideanSpace ℝ (Fin 4)) (u₁ u₂ : ℝ) :
    (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ 0 = -ν * x 2 * (φ 0 - φ 1) - u₂ * (φ 0 - φ 3) ∧
    (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ 1 = -ρ * (φ 1 - φ 2) ∧
    (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ 2 =
      -ν * x 0 * (φ 0 - φ 1) - δ * (φ 2 - φ 3) - u₁ * (φ 2 - φ 3) ∧
    (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ 3 = 0 := by
  have heval (k : Fin 4) :
      (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ k =
        inner ℝ φ (seirFieldFDeriv ν ρ δ x u₁ u₂ (WithLp.toLp 2 (Pi.single k 1))) := by
    let ek : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single k 1)
    have h1 : inner ℝ ((seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ) ek =
        (seirFieldFDeriv ν ρ δ x u₁ u₂).adjoint φ k := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      fin_cases k <;> simp [ek]
    rw [← h1, ContinuousLinearMap.adjoint_inner_left]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heval 0, PiLp.inner_apply, Fin.sum_univ_four]
    simp [seirFieldFDeriv_apply_zero, seirFieldFDeriv_apply_one, seirFieldFDeriv_apply_two,
      seirFieldFDeriv_apply_three]
    ring
  · rw [heval 1, PiLp.inner_apply, Fin.sum_univ_four]
    simp [seirFieldFDeriv_apply_zero, seirFieldFDeriv_apply_one, seirFieldFDeriv_apply_two,
      seirFieldFDeriv_apply_three]
    ring
  · rw [heval 2, PiLp.inner_apply, Fin.sum_univ_four]
    simp [seirFieldFDeriv_apply_zero, seirFieldFDeriv_apply_one, seirFieldFDeriv_apply_two,
      seirFieldFDeriv_apply_three]
    ring
  · rw [heval 3, PiLp.inner_apply, Fin.sum_univ_four]
    simp [seirFieldFDeriv_apply_zero, seirFieldFDeriv_apply_one, seirFieldFDeriv_apply_two,
      seirFieldFDeriv_apply_three]

/-! ### Global Trajectory Existence and Uniqueness on `[0, tf]` -/

private lemma box_subset_cutoff_Ioo {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ k : Fin d, x k ∈ Icc (0 : ℝ) 1) :
    ∀ k : Fin d, x k ∈ Ioo (-(2 : ℝ)) 2 := fun k ↦
  ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩

private lemma connected_bootstrap_invariance {d : ℕ} {tf : ℝ} (htf : 0 ≤ tf)
    {x : ℝ → EuclideanSpace ℝ (Fin d)} (hx_cont : ContinuousOn x (Icc 0 tf))
    (hx0 : ∀ k : Fin d, x 0 k ∈ Icc (0 : ℝ) 1)
    (hstep : ∀ t ∈ Icc 0 tf, (∀ s ∈ Icc 0 t, ∀ k : Fin d, x s k ∈ Ioo (-(2 : ℝ)) 2) →
      ∀ s ∈ Icc 0 t, ∀ k : Fin d, x s k ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc 0 tf, ∀ k : Fin d, x t k ∈ Icc (0 : ℝ) 1 := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) tf | ∀ s ∈ Icc (0 : ℝ) t, ∀ k : Fin d, x s k ∈ Icc (0 : ℝ) 1}
  have hS_sub : S ⊆ Icc 0 tf := fun _ ht ↦ ht.1
  have hS0 : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr htf, fun s hs k ↦ by
    rw [le_antisymm hs.2 hs.1]; exact hx0 k⟩
  have hS_closed : IsClosed S := by
    rw [← closure_eq_iff_isClosed]
    refine Subset.antisymm (fun t ht ↦ ?_) subset_closure
    have ht_icc : t ∈ Icc 0 tf := (isClosed_Icc.closure_subset_iff.mpr hS_sub) ht
    refine ⟨ht_icc, fun s hs k ↦ ?_⟩
    rcases lt_or_eq_of_le hs.2 with hst | rfl
    · obtain ⟨y, hyS, hydist⟩ := Metric.mem_closure_iff.mp ht (t - s) (by linarith)
      rw [Real.dist_eq] at hydist
      have hsy : s ≤ y := by linarith [(abs_lt.mp hydist).2]
      exact hyS.2 s ⟨hs.1, hsy⟩ k
    · have hcont_k : ContinuousOn (fun r ↦ x r k) (Icc 0 tf) := coord_continuousOn hx_cont k
      have : (𝓝[Icc 0 tf] s).NeBot := nhdsWithin_neBot_of_mem ht_icc
      refine isClosed_Icc.mem_of_frequently_of_tendsto ?_ (hcont_k.continuousWithinAt ht_icc)
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨ε, hε, hεU⟩ := hU
      obtain ⟨y, hyS, hydist⟩ := Metric.mem_closure_iff.mp ht ε hε
      exact ⟨y, hεU ⟨Metric.mem_ball'.mpr hydist, hyS.1⟩, hyS.2 y ⟨hyS.1.1, le_rfl⟩ k⟩
  let Ssub : Set (Icc (0 : ℝ) tf) := Subtype.val ⁻¹' S
  have hclopen : IsClopen Ssub := by
    refine ⟨hS_closed.preimage continuous_subtype_val, ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hcont_t : ContinuousWithinAt x (Icc 0 tf) t.1 := hx_cont.continuousWithinAt t.2
    have hall_ioo : ∀ᶠ s in 𝓝[Icc 0 tf] t.1, ∀ k : Fin d, x s k ∈ Ioo (-(2 : ℝ)) 2 := by
      rw [eventually_all]
      intro k
      exact ((continuous_apply k).continuousAt.comp_continuousWithinAt
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.continuous.continuousAt
          |>.comp_continuousWithinAt hcont_t)).preimage_mem_nhdsWithin
        (isOpen_Ioo.mem_nhds (box_subset_cutoff_Ioo (ht.2 t.1 ⟨t.2.1, le_rfl⟩) k))
    rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hall_ioo
    obtain ⟨δ, hδ, hδ_ioo⟩ := hall_ioo
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
    rcases le_or_gt y.1 t.1 with hyt | hty
    · exact ⟨y.2, fun s hs k ↦ ht.2 s ⟨hs.1, hs.2.trans hyt⟩ k⟩
    · refine ⟨y.2, hstep y.1 y.2 fun s hs k ↦ ?_⟩
      rcases le_or_gt s t.1 with hst | hts
      · exact box_subset_cutoff_Ioo (ht.2 s ⟨hs.1, hst⟩) k
      · refine hδ_ioo ⟨Metric.mem_ball.mpr ?_, ⟨hs.1, hs.2.trans y.2.2⟩⟩ k
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts)]
        linarith [(abs_lt.mp hy).2, hs.2]
  have : PreconnectedSpace (Icc (0 : ℝ) tf) :=
    Subtype.preconnectedSpace (isConnected_Icc htf).isPreconnected
  have huniv : Ssub = univ := hclopen.eq_univ ⟨⟨0, left_mem_Icc.mpr htf⟩, hS0⟩
  intro t ht k
  have htS : (⟨t, ht⟩ : Icc (0 : ℝ) tf) ∈ Ssub := by rw [huniv]; trivial
  exact htS.2 t ⟨ht.1, le_rfl⟩ k

private lemma continuous_sirFieldFDeriv_of {α : Type*} [TopologicalSpace α]
    (ν δ : ℝ) {x_fn : α → EuclideanSpace ℝ (Fin 3)} {u1_fn u2_fn : α → ℝ}
    (hx : Continuous x_fn) (hu1 : Continuous u1_fn) (hu2 : Continuous u2_fn) :
    Continuous (fun a ↦ sirFieldFDeriv ν δ (x_fn a) (u1_fn a) (u2_fn a)) :=
  Continuous.comp
    (g := fun q : EuclideanSpace ℝ (Fin 3) × ℝ × ℝ ↦ sirFieldFDeriv ν δ q.1 q.2.1 q.2.2)
    (f := fun a ↦ (x_fn a, (u1_fn a, u2_fn a)))
    (continuous_sirFieldFDeriv ν δ) (hx.prodMk (hu1.prodMk hu2))

private lemma continuous_seirFieldFDeriv_of {α : Type*} [TopologicalSpace α]
    (ν ρ δ : ℝ) {x_fn : α → EuclideanSpace ℝ (Fin 4)} {u1_fn u2_fn : α → ℝ}
    (hx : Continuous x_fn) (hu1 : Continuous u1_fn) (hu2 : Continuous u2_fn) :
    Continuous (fun a ↦ seirFieldFDeriv ν ρ δ (x_fn a) (u1_fn a) (u2_fn a)) :=
  Continuous.comp
    (g := fun q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ ↦ seirFieldFDeriv ν ρ δ q.1 q.2.1 q.2.2)
    (f := fun a ↦ (x_fn a, (u1_fn a, u2_fn a)))
    (continuous_seirFieldFDeriv ν ρ δ) (hx.prodMk (hu1.prodMk hu2))

/-- Global existence and uniqueness of `[0, 1]^3`-valued Carathéodory trajectories on `[0, tf]`
for the controlled SIR model with arbitrary `[0, 1]`-valued Ekeland controls. -/
theorem existsUnique_caratheodorySIRTraj {ν δ tf s₀ i₀ r₀ : ℝ} (htf : 0 < tf)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hs₀ : 0 ≤ s₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + i₀ + r₀ = 1)
    {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (u₁_of u₂_of : U → ℝ) (hu₁_cont : Continuous u₁_of) (hu₂_cont : Continuous u₂_of)
    (hu_mem : ∀ u : U, u₁_of u ∈ Icc (0 : ℝ) 1 ∧ u₂_of u ∈ Icc (0 : ℝ) 1) :
    ∃ x_of : Dynamics.EkelandControl 0 tf U → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ u, IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀
        (fun t ↦ u₁_of (u.rep t)) (fun t ↦ u₂_of (u.rep t)) (x_of u)) ∧
      (∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin 3, x_of u t k ∈ Icc (0 : ℝ) 1) ∧
      (∀ u y, IsCaratheodorySIRTraj ν δ tf s₀ i₀ r₀
        (fun t ↦ u₁_of (u.rep t)) (fun t ↦ u₂_of (u.rep t)) y →
        EqOn y (x_of u) (Icc 0 tf)) := by
  let f_ctrl : EuclideanSpace ℝ (Fin 3) × U → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ sirControlledField ν δ q.1 (u₁_of q.2) (u₂_of q.2)
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  have hf_cont : Continuous f_ctrl := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ q.1 0) :=
      (sirCoordProj 0).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ q.1 1) :=
      (sirCoordProj 1).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ u₁_of q.2) :=
      hu₁_cont.comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ u₂_of q.2) :=
      hu₂_cont.comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc1).sub (hu2.mul hc0)
    · exact (((continuous_const.mul hc0).mul hc1).sub
        (continuous_const.mul hc1)).sub (hu1.mul hc1)
    · exact ((continuous_const.mul hc1).add (hu1.mul hc1)).add (hu2.mul hc0)
  have hf_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f_ctrl (x, u)) := by
    intro u
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_sirControlledField ν δ x (u₁_of u) (u₂_of u)).differentiableAt, ?_⟩
    have heq : fderiv ℝ (fun x ↦ f_ctrl (x, u)) =
        fun x ↦ sirFieldFDeriv ν δ x (u₁_of u) (u₂_of u) := by
      funext x; exact fderiv_sirControlledField ν δ x (u₁_of u) (u₂_of u)
    rw [heq]
    exact continuous_sirFieldFDeriv_of ν δ continuous_id continuous_const continuous_const
  have hf_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ fderiv ℝ (fun x ↦ f_ctrl (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 3) × U ↦ fderiv ℝ (fun x ↦ f_ctrl (x, q.2)) q.1) =
        fun q ↦ sirFieldFDeriv ν δ q.1 (u₁_of q.2) (u₂_of q.2) := by
      funext q; exact fderiv_sirControlledField ν δ q.1 (u₁_of q.2) (u₂_of q.2)
    rw [heq]
    exact continuous_sirFieldFDeriv_of ν δ continuous_fst
      (hu₁_cont.comp continuous_snd) (hu₂_cont.comp continuous_snd)
  rcases isEmpty_or_nonempty U with hU_empty | hU_ne
  · exact ⟨fun u ↦ (hU_empty.elim (u.rep 0)), fun u ↦ (hU_empty.elim (u.rep 0)),
      fun u ↦ (hU_empty.elim (u.rep 0)), fun u ↦ (hU_empty.elim (u.rep 0))⟩
  obtain ⟨M, L_lip, hf_reg, _⟩ := isRegularControlField_bolzaCutoff
    (L := fun _ : EuclideanSpace ℝ (Fin 3) × U ↦ (0 : ℝ)) hf_cont continuous_const
    hf_c1 (fun _ ↦ contDiff_const) hf_jac_cont (by simpa using continuous_const)
    (R := 2) zero_le_two
  let x_of (u : Dynamics.EkelandControl 0 tf U) : ℝ → EuclideanSpace ℝ (Fin 3) :=
    Dynamics.controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u
  have hx0_box : ∀ k : Fin 3, sirVec s₀ i₀ r₀ k ∈ Icc (0 : ℝ) 1 := by
    intro k; fin_cases k
    · change sirVec s₀ i₀ r₀ 0 ∈ Icc 0 1; rw [sirVec_zero]; exact ⟨hs₀, by linarith⟩
    · change sirVec s₀ i₀ r₀ 1 ∈ Icc 0 1; rw [sirVec_one]; exact ⟨hi₀, by linarith⟩
    · change sirVec s₀ i₀ r₀ 2 ∈ Icc 0 1; rw [sirVec_two]; exact ⟨hr₀, by linarith⟩
  have hx_box : ∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin 3, x_of u t k ∈ Icc (0 : ℝ) 1 := by
    intro u
    have hx_cont := Dynamics.continuousOn_controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u
    have hx_init := Dynamics.controlTraj_initial hf_reg htf.le (sirVec s₀ i₀ r₀) u
    have hx_int := Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le (sirVec s₀ i₀ r₀) u
    refine connected_bootstrap_invariance htf.le hx_cont
      (fun k ↦ by
        change (Dynamics.controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u 0).ofLp k ∈ Icc (0 : ℝ) 1
        rw [hx_init]; exact hx0_box k)
      fun t ht hioo ↦ ?_
    have htraj_t : IsCaratheodorySIRTraj ν δ t s₀ i₀ r₀
        (fun s ↦ u₁_of (u.rep s)) (fun s ↦ u₂_of (u.rep s)) (x_of u) :=
      IsCaratheodorySIRTraj.mk (hx_cont.mono (Icc_subset_Icc_right ht.2)) fun r hr ↦ by
        change Dynamics.controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u r =
          sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..r, sirControlledField ν δ (x_of u s)
            (u₁_of (u.rep s)) (u₂_of (u.rep s))
        rw [hx_int r ⟨hr.1, hr.2.trans ht.2⟩]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
        have hcut : boxCutoff 2 (x_of u s) = x_of u s :=
          boxCutoff_eq_of_mem_box fun k ↦
            ⟨(hioo s hs_t k).1.le, (hioo s hs_t k).2.le⟩
        change f_ctrl (boxCutoff 2 (x_of u s), u.rep s) = f_ctrl (x_of u s, u.rep s)
        rw [hcut]
    exact mem_box_of_isCaratheodorySIRTraj ht.1 hν hδ hs₀ hi₀ hr₀ hsum0
      ((hu₁_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
      ((hu₂_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
      (fun s _ ↦ hu_mem (u.rep s)) htraj_t
  refine ⟨x_of, fun u ↦ ?_, hx_box, fun u y hy ↦ ?_⟩
  · refine IsCaratheodorySIRTraj.mk
      (Dynamics.continuousOn_controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u) fun t ht ↦ ?_
    change Dynamics.controlTraj hf_reg htf.le (sirVec s₀ i₀ r₀) u t =
      sirVec s₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, sirControlledField ν δ (x_of u s)
        (u₁_of (u.rep s)) (u₂_of (u.rep s))
    rw [Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le (sirVec s₀ i₀ r₀) u t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_tf : s ∈ Icc 0 tf := ⟨hs.1, hs.2.trans ht.2⟩
    have hcut : boxCutoff 2 (x_of u s) = x_of u s :=
      boxCutoff_eq_of_mem_box fun k ↦
        ⟨by linarith [(hx_box u s hs_tf k).1], by linarith [(hx_box u s hs_tf k).2]⟩
    change f_ctrl (boxCutoff 2 (x_of u s), u.rep s) = f_ctrl (x_of u s, u.rep s)
    rw [hcut]
  · have hy_box := mem_box_of_isCaratheodorySIRTraj htf.le hν hδ hs₀ hi₀ hr₀ hsum0
      (hu₁_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
      (hu₂_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
      (fun s _ ↦ hu_mem (u.rep s)) hy
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg htf.le hy.continuousOn
      fun t ht ↦ ?_
    rw [hy.eq_add_integral t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_tf : s ∈ Icc 0 tf := ⟨hs.1, hs.2.trans ht.2⟩
    have hcut : boxCutoff 2 (y s) = y s :=
      boxCutoff_eq_of_mem_box fun k ↦
        ⟨by linarith [(hy_box s hs_tf k).1], by linarith [(hy_box s hs_tf k).2]⟩
    change f_ctrl (y s, u.rep s) = f_ctrl (boxCutoff 2 (y s), u.rep s)
    rw [hcut]

/-- Global existence and uniqueness of `[0, 1]^4`-valued Carathéodory trajectories on `[0, tf]`
for the controlled SEIR model with arbitrary `[0, 1]`-valued Ekeland controls. -/
theorem existsUnique_caratheodorySEIRTraj {ν ρ δ tf s₀ e₀ i₀ r₀ : ℝ} (htf : 0 < tf)
    (hν : 0 ≤ ν) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hs₀ : 0 ≤ s₀) (he₀ : 0 ≤ e₀) (hi₀ : 0 ≤ i₀) (hr₀ : 0 ≤ r₀)
    (hsum0 : s₀ + e₀ + i₀ + r₀ = 1)
    {U : Type*} [TopologicalSpace U] [CompactSpace U]
    (u₁_of u₂_of : U → ℝ) (hu₁_cont : Continuous u₁_of) (hu₂_cont : Continuous u₂_of)
    (hu_mem : ∀ u : U, u₁_of u ∈ Icc (0 : ℝ) 1 ∧ u₂_of u ∈ Icc (0 : ℝ) 1) :
    ∃ x_of : Dynamics.EkelandControl 0 tf U → ℝ → EuclideanSpace ℝ (Fin 4),
      (∀ u, IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀
        (fun t ↦ u₁_of (u.rep t)) (fun t ↦ u₂_of (u.rep t)) (x_of u)) ∧
      (∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin 4, x_of u t k ∈ Icc (0 : ℝ) 1) ∧
      (∀ u y, IsCaratheodorySEIRTraj ν ρ δ tf s₀ e₀ i₀ r₀
        (fun t ↦ u₁_of (u.rep t)) (fun t ↦ u₂_of (u.rep t)) y →
        EqOn y (x_of u) (Icc 0 tf)) := by
  let f_ctrl : EuclideanSpace ℝ (Fin 4) × U → EuclideanSpace ℝ (Fin 4) :=
    fun q ↦ seirControlledField ν ρ δ q.1 (u₁_of q.2) (u₂_of q.2)
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv
  have hf_cont : Continuous f_ctrl := by
    refine e.symm.continuous.comp (continuous_pi_iff.mpr fun k ↦ ?_)
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ q.1 0) :=
      (seirCoordProj 0).continuous.comp continuous_fst
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ q.1 1) :=
      (seirCoordProj 1).continuous.comp continuous_fst
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ q.1 2) :=
      (seirCoordProj 2).continuous.comp continuous_fst
    have hu1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ u₁_of q.2) :=
      hu₁_cont.comp continuous_snd
    have hu2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ u₂_of q.2) :=
      hu₂_cont.comp continuous_snd
    fin_cases k
    · exact ((continuous_const.mul hc0).mul hc2).sub (hu2.mul hc0)
    · exact ((continuous_const.mul hc0).mul hc2).sub (continuous_const.mul hc1)
    · exact ((continuous_const.mul hc1).sub
        (continuous_const.mul hc2)).sub (hu1.mul hc2)
    · exact ((continuous_const.mul hc2).add (hu1.mul hc2)).add (hu2.mul hc0)
  have hf_c1 : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f_ctrl (x, u)) := by
    intro u
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_seirControlledField ν ρ δ x (u₁_of u) (u₂_of u)).differentiableAt,
      ?_⟩
    have heq : fderiv ℝ (fun x ↦ f_ctrl (x, u)) =
        fun x ↦ seirFieldFDeriv ν ρ δ x (u₁_of u) (u₂_of u) := by
      funext x; exact fderiv_seirControlledField ν ρ δ x (u₁_of u) (u₂_of u)
    rw [heq]
    exact continuous_seirFieldFDeriv_of ν ρ δ continuous_id continuous_const continuous_const
  have hf_jac_cont : Continuous
      (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ fderiv ℝ (fun x ↦ f_ctrl (x, q.2)) q.1) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin 4) × U ↦ fderiv ℝ (fun x ↦ f_ctrl (x, q.2)) q.1) =
        fun q ↦ seirFieldFDeriv ν ρ δ q.1 (u₁_of q.2) (u₂_of q.2) := by
      funext q; exact fderiv_seirControlledField ν ρ δ q.1 (u₁_of q.2) (u₂_of q.2)
    rw [heq]
    exact continuous_seirFieldFDeriv_of ν ρ δ continuous_fst
      (hu₁_cont.comp continuous_snd) (hu₂_cont.comp continuous_snd)
  rcases isEmpty_or_nonempty U with hU_empty | hU_ne
  · exact ⟨fun u ↦ (hU_empty.elim (u.rep 0)), fun u ↦ (hU_empty.elim (u.rep 0)),
      fun u ↦ (hU_empty.elim (u.rep 0)), fun u ↦ (hU_empty.elim (u.rep 0))⟩
  obtain ⟨M, L_lip, hf_reg, _⟩ := isRegularControlField_bolzaCutoff
    (L := fun _ : EuclideanSpace ℝ (Fin 4) × U ↦ (0 : ℝ)) hf_cont continuous_const
    hf_c1 (fun _ ↦ contDiff_const) hf_jac_cont (by simpa using continuous_const)
    (R := 2) zero_le_two
  let x_of (u : Dynamics.EkelandControl 0 tf U) : ℝ → EuclideanSpace ℝ (Fin 4) :=
    Dynamics.controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u
  have hx0_box : ∀ k : Fin 4, seirVec s₀ e₀ i₀ r₀ k ∈ Icc (0 : ℝ) 1 := by
    intro k; fin_cases k
    · change seirVec s₀ e₀ i₀ r₀ 0 ∈ Icc 0 1; rw [seirVec_zero]; exact ⟨hs₀, by linarith⟩
    · change seirVec s₀ e₀ i₀ r₀ 1 ∈ Icc 0 1; rw [seirVec_one]; exact ⟨he₀, by linarith⟩
    · change seirVec s₀ e₀ i₀ r₀ 2 ∈ Icc 0 1; rw [seirVec_two]; exact ⟨hi₀, by linarith⟩
    · change seirVec s₀ e₀ i₀ r₀ 3 ∈ Icc 0 1; rw [seirVec_three]; exact ⟨hr₀, by linarith⟩
  have hx_box : ∀ u, ∀ t ∈ Icc 0 tf, ∀ k : Fin 4, x_of u t k ∈ Icc (0 : ℝ) 1 := by
    intro u
    have hx_cont := Dynamics.continuousOn_controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u
    have hx_init := Dynamics.controlTraj_initial hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u
    have hx_int :=
      Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u
    refine connected_bootstrap_invariance htf.le hx_cont
      (fun k ↦ by
        change
          (Dynamics.controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u 0).ofLp k ∈ Icc (0 : ℝ) 1
        rw [hx_init]; exact hx0_box k)
      fun t ht hioo ↦ ?_
    have htraj_t : IsCaratheodorySEIRTraj ν ρ δ t s₀ e₀ i₀ r₀
        (fun s ↦ u₁_of (u.rep s)) (fun s ↦ u₂_of (u.rep s)) (x_of u) :=
      IsCaratheodorySEIRTraj.mk (hx_cont.mono (Icc_subset_Icc_right ht.2)) fun r hr ↦ by
        change Dynamics.controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u r =
          seirVec s₀ e₀ i₀ r₀ + ∫ s in (0 : ℝ)..r, seirControlledField ν ρ δ (x_of u s)
            (u₁_of (u.rep s)) (u₂_of (u.rep s))
        rw [hx_int r ⟨hr.1, hr.2.trans ht.2⟩]
        congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hr.1] at hs
        have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hr.2⟩
        have hcut : boxCutoff 2 (x_of u s) = x_of u s :=
          boxCutoff_eq_of_mem_box fun k ↦
            ⟨(hioo s hs_t k).1.le, (hioo s hs_t k).2.le⟩
        change f_ctrl (boxCutoff 2 (x_of u s), u.rep s) = f_ctrl (x_of u s, u.rep s)
        rw [hcut]
    exact mem_box_of_isCaratheodorySEIRTraj ht.1 hν hρ hδ hs₀ he₀ hi₀ hr₀ hsum0
      ((hu₁_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
      ((hu₂_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep).mono_measure
        (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl))
      (fun s _ ↦ hu_mem (u.rep s)) htraj_t
  refine ⟨x_of, fun u ↦ ?_, hx_box, fun u y hy ↦ ?_⟩
  · refine IsCaratheodorySEIRTraj.mk
      (Dynamics.continuousOn_controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u) fun t ht ↦ ?_
    change Dynamics.controlTraj hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u t =
      seirVec s₀ e₀ i₀ r₀ + ∫ s in (0 : ℝ)..t, seirControlledField ν ρ δ (x_of u s)
        (u₁_of (u.rep s)) (u₂_of (u.rep s))
    rw [Dynamics.controlTraj_eq_add_intervalIntegral hf_reg htf.le (seirVec s₀ e₀ i₀ r₀) u t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_tf : s ∈ Icc 0 tf := ⟨hs.1, hs.2.trans ht.2⟩
    have hcut : boxCutoff 2 (x_of u s) = x_of u s :=
      boxCutoff_eq_of_mem_box fun k ↦
        ⟨by linarith [(hx_box u s hs_tf k).1], by linarith [(hx_box u s hs_tf k).2]⟩
    change f_ctrl (boxCutoff 2 (x_of u s), u.rep s) = f_ctrl (x_of u s, u.rep s)
    rw [hcut]
  · have hy_box := mem_box_of_isCaratheodorySEIRTraj htf.le hν hρ hδ hs₀ he₀ hi₀ hr₀ hsum0
      (hu₁_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
      (hu₂_cont.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
      (fun s _ ↦ hu_mem (u.rep s)) hy
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_reg htf.le hy.continuousOn
      fun t ht ↦ ?_
    rw [hy.eq_add_integral t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_tf : s ∈ Icc 0 tf := ⟨hs.1, hs.2.trans ht.2⟩
    have hcut : boxCutoff 2 (y s) = y s :=
      boxCutoff_eq_of_mem_box fun k ↦
        ⟨by linarith [(hy_box s hs_tf k).1], by linarith [(hy_box s hs_tf k).2]⟩
    change f_ctrl (y s, u.rep s) = f_ctrl (boxCutoff 2 (y s), u.rep s)
    rw [hcut]

end Papers.arxiv_1908_07974
