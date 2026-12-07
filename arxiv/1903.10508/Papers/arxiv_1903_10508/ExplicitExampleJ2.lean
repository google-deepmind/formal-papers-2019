module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Gromov, Amit Sever, "The
   Holographic Fishchain", arXiv:1903.10508 (v3), https://arxiv.org/abs/1903.10508, DOI:
   https://doi.org/10.1103/PhysRevLett.123.081602. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_10508.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit `J = 2` Example: Quantum Limit, Classical Solution, Action, and 4-Point Saddle

Formalization of Section 3 (`\label{test}`, `\label{examp}`, `main.tex:302-327`) of Gromov and
Sever's *The Holographic Fishchain* (`arXiv:1903.10508v3`), under standard Lean axioms:

* Exact `J = 2` quantum dispersion relation (`\label{disp}`, `main.tex:305-306`) and its genuine
  large-`ξ` classical limit (`Filter.Tendsto` along `Filter.atTop`) reproducing `\label{data}`.
* Center-of-mass null-vector ansatz (`main.tex:317-318`), nullity, pairwise inner products,
  potential branch, exact time derivative (`HasDerivAt`), orthogonality, and velocity squared.
* Global `SO(1,5)` charge matrix in block-diagonal form (`main.tex:282, 320`).
* Virasoro constraint, sign erratum disproof at `main.tex:320` (`virasoro_j2_paper_sign_false`
  and `virasoro_j2_paper_sign_false_on_virasoro`), exact `J = 2` equations of motion, and a
  concrete non-vacuous `J = 2` solution (`j2AnsatzC_eom_nonvacuous`).
* On-shell dual Lagrangian, classical action in proper time `τ` (`\label{SA}`, `main.tex:320-322`),
  and 4-point conformal cross-ratios matching the saddle-point correlator (`\label{data}`,
  `main.tex:310-313, 324-326`).
-/

public section

namespace Papers.arxiv_1903_10508

open Real Filter Topology

/-! ### 1. Exact `J = 2` quantum spectrum and classical scaling limit -/

/-- Radicand inside the outer square root of the exact `J = 2` quantum dispersion relation
(`\label{disp}`, `main.tex:305-306`), where `branch = -1` corresponds to twist `t = 2` and
`branch = 1` corresponds to twist `t = 4`. -/
noncomputable def quantumDeltaRadicand (branch S₁ xi : ℝ) : ℝ :=
  (S₁ + 1) ^ 2 + 1 + branch * (2 * Real.sqrt ((S₁ + 1) ^ 2 + 4 * xi ^ 4))

lemma quantumDeltaRadicand_def (branch S₁ xi : ℝ) :
    quantumDeltaRadicand branch S₁ xi =
      (S₁ + 1) ^ 2 + 1 + branch * (2 * Real.sqrt ((S₁ + 1) ^ 2 + 4 * xi ^ 4)) := by
  rw [quantumDeltaRadicand]

/-- Exact `J = 2` quantum scaling dimension `Δ_{t=2/4}` (`\label{disp}`, `main.tex:305-306`) as
a complex number to accommodate both real and imaginary branches of the outer square root. -/
noncomputable def quantumDelta (branch S₁ xi : ℝ) : ℂ :=
  2 + (quantumDeltaRadicand branch S₁ xi : ℂ) ^ (1 / 2 : ℂ)

lemma quantumDelta_def (branch S₁ xi : ℝ) :
    quantumDelta branch S₁ xi = 2 + (quantumDeltaRadicand branch S₁ xi : ℂ) ^ (1 / 2 : ℂ) := by
  rw [quantumDelta]

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num)]
    ring
  · rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

/-- Exact squaring identity `(Δ - 2)² = (S₁ + 1)² + 1 ± 2 √((S₁ + 1)² + 4 ξ⁴)`. -/
theorem quantumDelta_sub_two_sq (branch S₁ xi : ℝ) :
    (quantumDelta branch S₁ xi - 2) ^ 2 = (quantumDeltaRadicand branch S₁ xi : ℂ) := by
  rw [quantumDelta_def, add_sub_cancel_left, cpow_half_sq]

/-- Exact quartic algebraic relation satisfied by both twist branches `branch = ±1` of
`\label{disp}` (`main.tex:305-306`). -/
theorem quantumDelta_quartic (branch S₁ xi : ℝ) (hbranch : branch ^ 2 = 1) :
    ((quantumDelta branch S₁ xi - 2) ^ 2 - (((S₁ + 1) ^ 2 + 1 : ℝ) : ℂ)) ^ 2 =
      ((4 * ((S₁ + 1) ^ 2 + 4 * xi ^ 4) : ℝ) : ℂ) := by
  rw [quantumDelta_sub_two_sq, quantumDeltaRadicand_def]
  have hnn : 0 ≤ (S₁ + 1) ^ 2 + 4 * xi ^ 4 := by positivity
  have hreal :
      (((S₁ + 1) ^ 2 + 1 + branch * (2 * Real.sqrt ((S₁ + 1) ^ 2 + 4 * xi ^ 4))) -
        ((S₁ + 1) ^ 2 + 1)) ^ 2 = 4 * ((S₁ + 1) ^ 2 + 4 * xi ^ 4) := by
    calc
      (((S₁ + 1) ^ 2 + 1 + branch * (2 * Real.sqrt ((S₁ + 1) ^ 2 + 4 * xi ^ 4))) -
          ((S₁ + 1) ^ 2 + 1)) ^ 2
        = 4 * branch ^ 2 * (Real.sqrt ((S₁ + 1) ^ 2 + 4 * xi ^ 4)) ^ 2 := by ring
      _ = 4 * 1 * ((S₁ + 1) ^ 2 + 4 * xi ^ 4) := by rw [hbranch, Real.sq_sqrt hnn]
      _ = 4 * ((S₁ + 1) ^ 2 + 4 * xi ^ 4) := by ring
  exact_mod_cast hreal

/-- Real classical scaling limit of the `J = 2` radicand as `ξ → +∞` with `S₁ = 𝒮₁ * ξ`. -/
theorem tendsto_quantumDeltaRadicand_div_sq (branch Scl : ℝ) :
    Tendsto (fun xi : ℝ ↦ quantumDeltaRadicand branch (Scl * xi) xi / xi ^ 2)
      atTop (nhds (Scl ^ 2 + 4 * branch)) := by
  have hinv : Tendsto (fun xi : ℝ ↦ xi⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun xi : ℝ ↦ (xi⁻¹) ^ 2) atTop (nhds (0 ^ 2)) := hinv.pow 2
  have h1 : Tendsto (fun xi : ℝ ↦ (Scl + xi⁻¹) ^ 2 + (xi⁻¹) ^ 2) atTop (nhds (Scl ^ 2)) := by
    have ht := (((tendsto_const_nhds (x := Scl)).add hinv).pow 2).add hinv2
    simpa using ht
  have hinner : Tendsto (fun xi : ℝ ↦ (Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4) atTop (nhds 4) := by
    have ht := ((((tendsto_const_nhds (x := Scl)).mul hinv).add hinv2).pow 2).add
      (tendsto_const_nhds (x := (4 : ℝ)))
    simpa using ht
  have hsqrt :
      Tendsto (fun xi : ℝ ↦ Real.sqrt ((Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4))
        atTop (nhds (Real.sqrt 4)) :=
    (Real.continuous_sqrt.tendsto 4).comp hinner
  have hsqrt2 :
      Tendsto (fun xi : ℝ ↦ Real.sqrt ((Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4))
        atTop (nhds 2) := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at hsqrt
  have hcomb :
      Tendsto (fun xi : ℝ ↦
        (Scl + xi⁻¹) ^ 2 + (xi⁻¹) ^ 2 +
          branch * (2 * Real.sqrt ((Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4)))
        atTop (nhds (Scl ^ 2 + 4 * branch)) := by
    have ht := h1.add ((tendsto_const_nhds (x := branch)).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt2))
    convert ht using 1
    congr 1
    ring
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with xi hxi
  have hxi_ne : xi ≠ 0 := ne_of_gt hxi
  have hxi2_pos : 0 < xi ^ 2 := sq_pos_of_pos hxi
  have hsqrt_eq :
      Real.sqrt ((Scl * xi + 1) ^ 2 + 4 * xi ^ 4) / xi ^ 2 =
        Real.sqrt ((Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4) := by
    rw [← Real.sqrt_sq hxi2_pos.le, ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hxi_ne]
  rw [quantumDeltaRadicand_def]
  calc
    (Scl + xi⁻¹) ^ 2 + (xi⁻¹) ^ 2 +
        branch * (2 * Real.sqrt ((Scl * xi⁻¹ + (xi⁻¹) ^ 2) ^ 2 + 4))
      = ((Scl * xi + 1) ^ 2 + 1) / xi ^ 2 +
          branch * (2 * (Real.sqrt ((Scl * xi + 1) ^ 2 + 4 * xi ^ 4) / xi ^ 2)) := by
        rw [hsqrt_eq]
        congr 1
        field_simp [hxi_ne]
    _ = ((Scl * xi + 1) ^ 2 + 1 + branch * (2 * Real.sqrt ((Scl * xi + 1) ^ 2 + 4 * xi ^ 4))) /
          xi ^ 2 := by
        ring

/-- Classical scaling limit of `((Δ - 2) / ξ)²` as `ξ → +∞` with `S₁ = 𝒮₁ * ξ`. -/
theorem tendsto_quantumDelta_sub_two_div_sq (branch Scl : ℝ) :
    Tendsto (fun xi : ℝ ↦ ((quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)) ^ 2)
      atTop (nhds ((Scl ^ 2 + 4 * branch : ℝ) : ℂ)) := by
  have hC :
      Tendsto (fun xi : ℝ ↦ ((quantumDeltaRadicand branch (Scl * xi) xi / xi ^ 2 : ℝ) : ℂ))
        atTop (nhds ((Scl ^ 2 + 4 * branch : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_quantumDeltaRadicand_div_sq branch Scl)
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with xi hxi
  rw [div_pow, quantumDelta_sub_two_sq]
  push_cast
  rfl

/-- Twist `t = 2` (`branch = -1`) classical dispersion limit `((Δ - 2) / ξ)² → 𝒮₁² - 4`
(`\label{disp}`, `\label{data}`). -/
theorem tendsto_quantumDelta_twist2 (Scl : ℝ) :
    Tendsto (fun xi : ℝ ↦ ((quantumDelta (-1) (Scl * xi) xi - 2) / (xi : ℂ)) ^ 2)
      atTop (nhds ((Scl ^ 2 - 4 : ℝ) : ℂ)) := by
  have h := tendsto_quantumDelta_sub_two_div_sq (-1) Scl
  simpa [sub_eq_add_neg] using h

/-- Twist `t = 4` (`branch = +1`) classical dispersion limit `((Δ - 2) / ξ)² → 𝒮₁² + 4`
(`\label{disp}`, `\label{data}`). -/
theorem tendsto_quantumDelta_twist4 (Scl : ℝ) :
    Tendsto (fun xi : ℝ ↦ ((quantumDelta 1 (Scl * xi) xi - 2) / (xi : ℂ)) ^ 2)
      atTop (nhds ((Scl ^ 2 + 4 : ℝ) : ℂ)) := by
  have h := tendsto_quantumDelta_sub_two_div_sq 1 Scl
  simpa using h

/-- Full scaling limit `(Δ / ξ)² → 𝒮₁² + 4 * branch` as `ξ → +∞` with `S₁ = 𝒮₁ * ξ`, matching
`Δ_cl² = S_cl² ∓ 4 ξ²` (`\label{data}`, `main.tex:310-311`). -/
theorem tendsto_quantumDelta_div_sq (branch Scl : ℝ) :
    Tendsto (fun xi : ℝ ↦ (quantumDelta branch (Scl * xi) xi / (xi : ℂ)) ^ 2)
      atTop (nhds ((Scl ^ 2 + 4 * branch : ℝ) : ℂ)) := by
  have hbase := tendsto_quantumDelta_sub_two_div_sq branch Scl
  have hinvR : Tendsto (fun xi : ℝ ↦ xi⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinvC : Tendsto (fun xi : ℝ ↦ ((xi : ℂ))⁻¹) atTop (nhds 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp hinvR
  have hnorm_sq :
      Tendsto (fun xi : ℝ ↦ ‖(quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)‖ ^ 2)
        atTop (nhds ‖((Scl ^ 2 + 4 * branch : ℝ) : ℂ)‖) := by
    have h := (continuous_norm.tendsto _).comp hbase
    simpa only [Function.comp_def, norm_pow] using h
  have hnorm :
      Tendsto (fun xi : ℝ ↦ ‖(quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)‖)
        atTop (nhds (Real.sqrt ‖((Scl ^ 2 + 4 * branch : ℝ) : ℂ)‖)) := by
    have h := (Real.continuous_sqrt.tendsto _).comp hnorm_sq
    refine h.congr (fun xi ↦ ?_)
    exact Real.sqrt_sq (norm_nonneg _)
  have hcross_norm :
      Tendsto
        (fun xi : ℝ ↦ ‖(4 / (xi : ℂ)) * ((quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ))‖)
        atTop (nhds 0) := by
    have h4inv : Tendsto (fun xi : ℝ ↦ ‖(4 : ℂ) / (xi : ℂ)‖) atTop (nhds 0) := by
      have h4 : Tendsto (fun xi : ℝ ↦ (4 : ℂ) * ((xi : ℂ))⁻¹) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (4 : ℂ))).mul hinvC
      have h := (continuous_norm.tendsto (0 : ℂ)).comp h4
      simpa only [Function.comp_def, norm_zero, ← div_eq_mul_inv] using h
    have hprod := h4inv.mul hnorm
    simpa [norm_mul] using hprod
  have hcross :
      Tendsto
        (fun xi : ℝ ↦ (4 / (xi : ℂ)) * ((quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)))
        atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hcross_norm
  have htail : Tendsto (fun xi : ℝ ↦ (2 / (xi : ℂ)) ^ 2) atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := (2 : ℂ))).mul hinvC).pow 2
    simpa [div_eq_mul_inv] using h
  have hsum :
      Tendsto
        (fun xi : ℝ ↦
          ((quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)) ^ 2 +
            (4 / (xi : ℂ)) * ((quantumDelta branch (Scl * xi) xi - 2) / (xi : ℂ)) +
            (2 / (xi : ℂ)) ^ 2)
        atTop (nhds ((Scl ^ 2 + 4 * branch : ℝ) : ℂ)) := by
    simpa using (hbase.add hcross).add htail
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with xi hxi
  have hxiC : (xi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxi)
  field_simp [hxiC]
  ring

/-! ### 2. `J = 2` center-of-mass null-vector ansatz and kinematics -/

/-- Real `J = 2` center-of-mass ansatz `X_{1,2} = (r / √2) (cosh s, sinh s, ±cos φ, ∓sin φ, 0, 0)`
(`main.tex:317-318`). -/
noncomputable def j2Ansatz (r s phi : ℝ) (i : Fin 2) : Vec15 :=
  let σ : ℝ := if i = 0 then 1 else -1
  let c : ℝ := r / Real.sqrt 2
  (c * Real.cosh s,
    WithLp.toLp 2 ![c * Real.sinh s, c * (σ * Real.cos phi), c * (-σ * Real.sin phi), 0, 0])

/-- Complexified `J = 2` center-of-mass ansatz (`main.tex:317-318`). -/
noncomputable def j2AnsatzC (r s phi : ℂ) (i : Fin 2) : Vec15C :=
  let σ : ℂ := if i = 0 then 1 else -1
  let c : ℂ := r / (Real.sqrt 2 : ℂ)
  (c * Complex.cosh s,
    ![c * Complex.sinh s, c * (σ * Complex.cos phi), c * (-σ * Complex.sin phi), 0, 0])

@[simp]
lemma j2Ansatz_fst (r s phi : ℝ) (i : Fin 2) :
    (j2Ansatz r s phi i).1 = (r / Real.sqrt 2) * Real.cosh s := by
  rw [j2Ansatz]

@[simp]
lemma j2Ansatz_snd_0 (r s phi : ℝ) (i : Fin 2) :
    (j2Ansatz r s phi i).2 0 = (r / Real.sqrt 2) * Real.sinh s := by
  rw [j2Ansatz]; rfl

@[simp]
lemma j2Ansatz_snd_1 (r s phi : ℝ) (i : Fin 2) :
    (j2Ansatz r s phi i).2 1 =
      (r / Real.sqrt 2) * ((if i = 0 then (1 : ℝ) else -1) * Real.cos phi) := by
  rw [j2Ansatz]; rfl

@[simp]
lemma j2Ansatz_snd_2 (r s phi : ℝ) (i : Fin 2) :
    (j2Ansatz r s phi i).2 2 =
      (r / Real.sqrt 2) * (-(if i = 0 then (1 : ℝ) else -1) * Real.sin phi) := by
  rw [j2Ansatz]; rfl

@[simp]
lemma j2Ansatz_snd_3 (r s phi : ℝ) (i : Fin 2) : (j2Ansatz r s phi i).2 3 = 0 := by
  rw [j2Ansatz]; rfl

@[simp]
lemma j2Ansatz_snd_4 (r s phi : ℝ) (i : Fin 2) : (j2Ansatz r s phi i).2 4 = 0 := by
  rw [j2Ansatz]; rfl

@[simp]
lemma j2AnsatzC_fst (r s phi : ℂ) (i : Fin 2) :
    (j2AnsatzC r s phi i).1 = (r / (Real.sqrt 2 : ℂ)) * Complex.cosh s := by
  rw [j2AnsatzC]

@[simp]
lemma j2AnsatzC_snd_0 (r s phi : ℂ) (i : Fin 2) :
    (j2AnsatzC r s phi i).2 0 = (r / (Real.sqrt 2 : ℂ)) * Complex.sinh s := by
  rw [j2AnsatzC]; rfl

@[simp]
lemma j2AnsatzC_snd_1 (r s phi : ℂ) (i : Fin 2) :
    (j2AnsatzC r s phi i).2 1 =
      (r / (Real.sqrt 2 : ℂ)) * ((if i = 0 then (1 : ℂ) else -1) * Complex.cos phi) := by
  rw [j2AnsatzC]; rfl

@[simp]
lemma j2AnsatzC_snd_2 (r s phi : ℂ) (i : Fin 2) :
    (j2AnsatzC r s phi i).2 2 =
      (r / (Real.sqrt 2 : ℂ)) * (-(if i = 0 then (1 : ℂ) else -1) * Complex.sin phi) := by
  rw [j2AnsatzC]; rfl

@[simp]
lemma j2AnsatzC_snd_3 (r s phi : ℂ) (i : Fin 2) : (j2AnsatzC r s phi i).2 3 = 0 := by
  rw [j2AnsatzC]; rfl

@[simp]
lemma j2AnsatzC_snd_4 (r s phi : ℂ) (i : Fin 2) : (j2AnsatzC r s phi i).2 4 = 0 := by
  rw [j2AnsatzC]; rfl

private lemma ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

private lemma ofReal_sqrt_two_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

/-- Compatibility of the real and complexified `J = 2` ansatze under `realToVec15C`. -/
lemma realToVec15C_j2Ansatz (r s phi : ℝ) (i : Fin 2) :
    realToVec15C (j2Ansatz r s phi i) = j2AnsatzC r s phi i := by
  apply Prod.ext
  · simp [Complex.ofReal_cosh]
  · ext k
    fin_cases k <;> fin_cases i <;>
      simp [Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Every site of the `J = 2` complexified ansatz lies on the 6D null lightcone `X_i² = 0`. -/
theorem j2AnsatzC_null (r s phi : ℂ) (i : Fin 2) :
    lorentzFormC (j2AnsatzC r s phi i) (j2AnsatzC r s phi i) = 0 := by
  have h1 := Complex.cosh_sq_sub_sinh_sq s
  have h2 := Complex.cos_sq_add_sin_sq phi
  fin_cases i <;>
    simp only [Fin.reduceFinMk, lorentzFormC_apply, Fin.sum_univ_five, j2AnsatzC_fst,
      j2AnsatzC_snd_0, j2AnsatzC_snd_1, j2AnsatzC_snd_2, j2AnsatzC_snd_3, j2AnsatzC_snd_4,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
    linear_combination ((r / (Real.sqrt 2 : ℂ)) ^ 2) * (h2 - h1)

/-- Real nullity `X_i² = 0` for `j2Ansatz`. -/
theorem j2Ansatz_null (r s phi : ℝ) (i : Fin 2) :
    TauCeti.lorentzForm (j2Ansatz r s phi i) (j2Ansatz r s phi i) = 0 := by
  have hC := j2AnsatzC_null (r : ℂ) (s : ℂ) (phi : ℂ) i
  rw [← realToVec15C_j2Ansatz, lorentzFormC_realToVec15C] at hC
  exact_mod_cast hC

/-- Pairwise inner product `-X_1 · X_2 = r²` for the `J = 2` ansatz. -/
theorem j2AnsatzC_inner_01 (r s phi : ℂ) :
    -lorentzFormC (j2AnsatzC r s phi 0) (j2AnsatzC r s phi 1) = r ^ 2 := by
  have h1 := Complex.cosh_sq_sub_sinh_sq s
  have h2 := Complex.cos_sq_add_sin_sq phi
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := ofReal_sqrt_two_sq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  simp only [lorentzFormC_apply, Fin.sum_univ_five, j2AnsatzC_fst, j2AnsatzC_snd_0,
    j2AnsatzC_snd_1, j2AnsatzC_snd_2, j2AnsatzC_snd_3, j2AnsatzC_snd_4, ↓reduceIte,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  field_simp [hne]
  rw [hsq]
  linear_combination r ^ 2 * (h1 + h2)

/-- Pairwise inner product `-X_2 · X_1 = r²`. -/
theorem j2AnsatzC_inner_10 (r s phi : ℂ) :
    -lorentzFormC (j2AnsatzC r s phi 1) (j2AnsatzC r s phi 0) = r ^ 2 := by
  rw [lorentzFormC_comm, j2AnsatzC_inner_01]

/-- Nearest-neighbor inner product `-X_i · X_{i+1} = r²` for all `i : Fin 2`. -/
theorem j2AnsatzC_inner_next (r s phi : ℂ) (i : Fin 2) :
    -lorentzFormC (j2AnsatzC r s phi i) (j2AnsatzC r s phi (i + 1)) = r ^ 2 := by
  fin_cases i
  · exact j2AnsatzC_inner_01 r s phi
  · exact j2AnsatzC_inner_10 r s phi

/-- Real nearest-neighbor inner product `-X_i · X_{i+1} = r²`. -/
theorem j2Ansatz_inner_next (r s phi : ℝ) (i : Fin 2) :
    -TauCeti.lorentzForm (j2Ansatz r s phi i) (j2Ansatz r s phi (i + 1)) = r ^ 2 := by
  have hC := j2AnsatzC_inner_next (r : ℂ) (s : ℂ) (phi : ℂ) i
  rw [← realToVec15C_j2Ansatz, ← realToVec15C_j2Ansatz, lorentzFormC_realToVec15C] at hC
  exact_mod_cast hC

/-- Both signed branches `ℒ = ε * 2 / r²` (`ε = ±1`) satisfy `IsPotentialBranch` on `j2AnsatzC`. -/
theorem j2AnsatzC_isPotentialBranch (ε r s phi : ℂ) (hε : ε ^ 2 = 1) (hr : r ≠ 0) :
    IsPotentialBranch (ε * 2 / r ^ 2) (j2AnsatzC r s phi) := by
  rw [isPotentialBranch_def, Fin.prod_univ_two]
  have h0 := j2AnsatzC_inner_01 r s phi
  have h1 := j2AnsatzC_inner_10 r s phi
  change ((ε * 2 / r ^ 2) / 2) ^ 2 *
    ((-lorentzFormC (j2AnsatzC r s phi 0) (j2AnsatzC r s phi 1)) *
      (-lorentzFormC (j2AnsatzC r s phi 1) (j2AnsatzC r s phi 0))) = 1
  rw [h0, h1]
  field_simp [hr]
  exact hε

/-- On the real `J = 2` ansatz with `r ≠ 0`, the positive potential branch equals `2 / r²`. -/
theorem fishchainPotential_j2Ansatz (r s phi : ℝ) (hr : r ≠ 0) :
    fishchainPotential (j2Ansatz r s phi) = 2 / r ^ 2 := by
  rw [fishchainPotential_def, Fin.prod_univ_two]
  have h0 := j2Ansatz_inner_next r s phi 0
  have h1 := j2Ansatz_inner_next r s phi 1
  change 2 * ((-TauCeti.lorentzForm (j2Ansatz r s phi 0) (j2Ansatz r s phi (0 + 1))) ^
      (-(1 : ℝ) / (2 : ℝ)) *
    (-TauCeti.lorentzForm (j2Ansatz r s phi 1) (j2Ansatz r s phi (1 + 1))) ^
      (-(1 : ℝ) / (2 : ℝ))) = 2 / r ^ 2
  rw [h0, h1, ← Real.rpow_add (sq_pos_of_ne_zero hr),
    show -(1 : ℝ) / (2 : ℝ) + -(1 : ℝ) / (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    div_eq_mul_inv]

/-- Velocity vector `Ẋ_i` for the real `J = 2` ansatz. -/
noncomputable def j2AnsatzVel (r s phi dr ds dphi : ℝ) (i : Fin 2) : Vec15 :=
  let σ : ℝ := if i = 0 then 1 else -1
  let s2 : ℝ := Real.sqrt 2
  ((dr * Real.cosh s + r * ds * Real.sinh s) / s2,
    WithLp.toLp 2
      ![(dr * Real.sinh s + r * ds * Real.cosh s) / s2,
        σ * (dr * Real.cos phi - r * dphi * Real.sin phi) / s2,
        -σ * (dr * Real.sin phi + r * dphi * Real.cos phi) / s2, 0, 0])

/-- Velocity vector `Ẋ_i` for the complexified `J = 2` ansatz. -/
noncomputable def j2AnsatzVelC (r s phi dr ds dphi : ℂ) (i : Fin 2) : Vec15C :=
  let σ : ℂ := if i = 0 then 1 else -1
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  ((dr * Complex.cosh s + r * ds * Complex.sinh s) / s2,
    ![(dr * Complex.sinh s + r * ds * Complex.cosh s) / s2,
      σ * (dr * Complex.cos phi - r * dphi * Complex.sin phi) / s2,
      -σ * (dr * Complex.sin phi + r * dphi * Complex.cos phi) / s2, 0, 0])

@[simp]
lemma j2AnsatzVel_fst (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).1 =
      (dr * Real.cosh s + r * ds * Real.sinh s) / Real.sqrt 2 := by
  rw [j2AnsatzVel]

@[simp]
lemma j2AnsatzVel_snd_0 (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).2 0 =
      (dr * Real.sinh s + r * ds * Real.cosh s) / Real.sqrt 2 := by
  rw [j2AnsatzVel]; rfl

@[simp]
lemma j2AnsatzVel_snd_1 (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).2 1 =
      (if i = 0 then (1 : ℝ) else -1) *
        (dr * Real.cos phi - r * dphi * Real.sin phi) / Real.sqrt 2 := by
  rw [j2AnsatzVel]; rfl

@[simp]
lemma j2AnsatzVel_snd_2 (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).2 2 =
      -(if i = 0 then (1 : ℝ) else -1) *
        (dr * Real.sin phi + r * dphi * Real.cos phi) / Real.sqrt 2 := by
  rw [j2AnsatzVel]; rfl

@[simp]
lemma j2AnsatzVel_snd_3 (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).2 3 = 0 := by
  rw [j2AnsatzVel]; rfl

@[simp]
lemma j2AnsatzVel_snd_4 (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    (j2AnsatzVel r s phi dr ds dphi i).2 4 = 0 := by
  rw [j2AnsatzVel]; rfl

@[simp]
lemma j2AnsatzVelC_fst (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).1 =
      (dr * Complex.cosh s + r * ds * Complex.sinh s) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzVelC]

@[simp]
lemma j2AnsatzVelC_snd_0 (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).2 0 =
      (dr * Complex.sinh s + r * ds * Complex.cosh s) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzVelC]; rfl

@[simp]
lemma j2AnsatzVelC_snd_1 (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).2 1 =
      (if i = 0 then (1 : ℂ) else -1) *
        (dr * Complex.cos phi - r * dphi * Complex.sin phi) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzVelC]; rfl

@[simp]
lemma j2AnsatzVelC_snd_2 (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).2 2 =
      -(if i = 0 then (1 : ℂ) else -1) *
        (dr * Complex.sin phi + r * dphi * Complex.cos phi) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzVelC]; rfl

@[simp]
lemma j2AnsatzVelC_snd_3 (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).2 3 = 0 := by
  rw [j2AnsatzVelC]; rfl

@[simp]
lemma j2AnsatzVelC_snd_4 (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    (j2AnsatzVelC r s phi dr ds dphi i).2 4 = 0 := by
  rw [j2AnsatzVelC]; rfl

/-- Compatibility of real and complexified velocities under `realToVec15C`. -/
lemma realToVec15C_j2AnsatzVel (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    realToVec15C (j2AnsatzVel r s phi dr ds dphi i) =
      j2AnsatzVelC r s phi dr ds dphi i := by
  apply Prod.ext
  · simp [Complex.ofReal_cosh, Complex.ofReal_sinh]
  · ext k
    fin_cases k <;> fin_cases i <;>
      simp [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma hasDerivAt_complex_cosh_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ Complex.cosh (f u)) (Complex.sinh (f t) * f') t := by
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    HasDerivAt.scomp t (Complex.hasDerivAt_cosh (f t)) hf

private lemma hasDerivAt_complex_sinh_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ Complex.sinh (f u)) (Complex.cosh (f t) * f') t := by
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    HasDerivAt.scomp t (Complex.hasDerivAt_sinh (f t)) hf

private lemma hasDerivAt_complex_cos_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ Complex.cos (f u)) (-Complex.sin (f t) * f') t := by
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    HasDerivAt.scomp t (Complex.hasDerivAt_cos (f t)) hf

private lemma hasDerivAt_complex_sin_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ Complex.sin (f u)) (Complex.cos (f t) * f') t := by
  simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
    HasDerivAt.scomp t (Complex.hasDerivAt_sin (f t)) hf

/-- `j2AnsatzVelC` is the exact time derivative (`HasDerivAt`) of
`t ↦ j2AnsatzC (r t) (s t) (phi t)`. -/
theorem hasDerivAt_j2AnsatzC {r s phi : ℝ → ℂ} {dr ds dphi : ℂ} {t : ℝ}
    (hr : HasDerivAt r dr t) (hs : HasDerivAt s ds t) (hphi : HasDerivAt phi dphi t)
    (i : Fin 2) :
    HasDerivAt (fun u ↦ j2AnsatzC (r u) (s u) (phi u) i)
      (j2AnsatzVelC (r t) (s t) (phi t) dr ds dphi i) t := by
  set s2 : ℂ := (Real.sqrt 2 : ℂ)
  set σ : ℂ := if i = 0 then 1 else -1
  have hrc : HasDerivAt (fun u ↦ r u / s2) (dr / s2) t := hr.div_const s2
  have hfst :
      HasDerivAt (fun u ↦ (j2AnsatzC (r u) (s u) (phi u) i).1)
        (j2AnsatzVelC (r t) (s t) (phi t) dr ds dphi i).1 t := by
    have h := hrc.mul (hasDerivAt_complex_cosh_comp hs)
    convert h using 1
    · ext u; simp [s2]
    · simp only [j2AnsatzVelC_fst, s2]; ring
  have hsnd :
      HasDerivAt (fun u ↦ (j2AnsatzC (r u) (s u) (phi u) i).2)
        (j2AnsatzVelC (r t) (s t) (phi t) dr ds dphi i).2 t := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · have h := hrc.mul (hasDerivAt_complex_sinh_comp hs)
      convert h using 1
      · ext u; simp [s2]
      · simp only [Fin.reduceFinMk, j2AnsatzVelC_snd_0, s2]; ring
    · have h := hrc.mul ((hasDerivAt_complex_cos_comp hphi).const_mul σ)
      convert h using 1
      · ext u; simp [s2, σ]
      · simp only [Fin.reduceFinMk, j2AnsatzVelC_snd_1, s2, σ]; ring
    · have h := hrc.mul ((hasDerivAt_complex_sin_comp hphi).const_mul (-σ))
      convert h using 1
      · ext u; simp [s2, σ]
      · simp only [Fin.reduceFinMk, j2AnsatzVelC_snd_2, s2, σ]; ring
    · convert hasDerivAt_const t (0 : ℂ) using 1 <;> simp
    · convert hasDerivAt_const t (0 : ℂ) using 1 <;> simp
  exact hfst.prodMk hsnd

/-- Orthogonality `X_i · Ẋ_i = 0` on the `J = 2` ansatz. -/
theorem j2AnsatzC_orth_vel (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    lorentzFormC (j2AnsatzC r s phi i) (j2AnsatzVelC r s phi dr ds dphi i) = 0 := by
  have h1 := Complex.cosh_sq_sub_sinh_sq s
  have h2 := Complex.cos_sq_add_sin_sq phi
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  fin_cases i <;>
    simp only [Fin.reduceFinMk, lorentzFormC_apply, Fin.sum_univ_five, j2AnsatzC_fst,
      j2AnsatzC_snd_0, j2AnsatzC_snd_1, j2AnsatzC_snd_2, j2AnsatzC_snd_3, j2AnsatzC_snd_4,
      j2AnsatzVelC_fst, j2AnsatzVelC_snd_0, j2AnsatzVelC_snd_1, j2AnsatzVelC_snd_2,
      j2AnsatzVelC_snd_3, j2AnsatzVelC_snd_4, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
    (field_simp [hne]; linear_combination r * dr * (h2 - h1))

/-- Velocity squared `Ẋ_i² = (r² / 2) (ṡ² + φ̇²)` on the `J = 2` ansatz. -/
theorem j2AnsatzC_vel_sq (r s phi dr ds dphi : ℂ) (i : Fin 2) :
    lorentzFormC (j2AnsatzVelC r s phi dr ds dphi i)
      (j2AnsatzVelC r s phi dr ds dphi i) = (r ^ 2 / 2) * (ds ^ 2 + dphi ^ 2) := by
  have h1 := Complex.cosh_sq_sub_sinh_sq s
  have h2 := Complex.cos_sq_add_sin_sq phi
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := ofReal_sqrt_two_sq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  fin_cases i <;>
    simp only [Fin.reduceFinMk, lorentzFormC_apply, Fin.sum_univ_five,
      j2AnsatzVelC_fst, j2AnsatzVelC_snd_0, j2AnsatzVelC_snd_1, j2AnsatzVelC_snd_2,
      j2AnsatzVelC_snd_3, j2AnsatzVelC_snd_4, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] <;>
    (field_simp [hne]; rw [hsq];
      linear_combination (2 * (dr ^ 2 + r ^ 2 * dphi ^ 2)) * h2 +
        (2 * (r ^ 2 * ds ^ 2 - dr ^ 2)) * h1)

/-- Real velocity squared `Ẋ_i² = (r² / 2) (ṡ² + φ̇²)` on `j2AnsatzVel`. -/
theorem j2Ansatz_vel_sq (r s phi dr ds dphi : ℝ) (i : Fin 2) :
    TauCeti.lorentzForm (j2AnsatzVel r s phi dr ds dphi i)
      (j2AnsatzVel r s phi dr ds dphi i) = (r ^ 2 / 2) * (ds ^ 2 + dphi ^ 2) := by
  have hC := j2AnsatzC_vel_sq (r : ℂ) s phi dr ds dphi i
  rw [← realToVec15C_j2AnsatzVel, lorentzFormC_realToVec15C] at hC
  exact_mod_cast hC

/-! ### 3. Conserved global `SO(1,5)` charges (`main.tex:282, 320`) -/

/-- Classical dilatation charge `𝒟 = i r² ṡ` (`main.tex:320`). -/
def j2ChargeD (r ds : ℂ) : ℂ := Complex.I * r ^ 2 * ds

/-- Classical spin charge `𝒮₁ = r² φ̇` (`main.tex:320`). -/
def j2ChargeS1 (r dphi : ℂ) : ℂ := r ^ 2 * dphi

lemma j2ChargeD_def (r ds : ℂ) : j2ChargeD r ds = Complex.I * r ^ 2 * ds := by rw [j2ChargeD]

lemma j2ChargeS1_def (r dphi : ℂ) : j2ChargeS1 r dphi = r ^ 2 * dphi := by rw [j2ChargeS1]

/-- Block-diagonal `SO(1,5)` charge matrix of `main.tex:282` with `𝒬^{-1,0} = i 𝒟`,
`𝒬^{1,2} = 𝒮₁`, and `𝒬^{3,4} = 0` (`Fin 6` indices `0..5` correspond to `-1, 0, 1, 2, 3, 4`). -/
def j2BlockChargeMat (D S1 : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, Complex.I * D, 0, 0, 0, 0;
     -(Complex.I * D), 0, 0, 0, 0, 0;
     0, 0, 0, S1, 0, 0;
     0, 0, -S1, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0]

lemma j2BlockChargeMat_def (D S1 : ℂ) :
    j2BlockChargeMat D S1 =
      !![0, Complex.I * D, 0, 0, 0, 0;
         -(Complex.I * D), 0, 0, 0, 0, 0;
         0, 0, 0, S1, 0, 0;
         0, 0, -S1, 0, 0, 0;
         0, 0, 0, 0, 0, 0;
         0, 0, 0, 0, 0, 0] := by
  rw [j2BlockChargeMat]

private lemma vec15CEquivFin6_val (X : Vec15C) :
    vec15CEquivFin6 X 0 = X.1 ∧
    vec15CEquivFin6 X 1 = X.2 0 ∧
    vec15CEquivFin6 X 2 = X.2 1 ∧
    vec15CEquivFin6 X 3 = X.2 2 ∧
    vec15CEquivFin6 X 4 = X.2 3 ∧
    vec15CEquivFin6 X 5 = X.2 4 :=
  ⟨vec15CEquivFin6_zero X, vec15CEquivFin6_succ X 0, vec15CEquivFin6_succ X 1,
    vec15CEquivFin6_succ X 2, vec15CEquivFin6_succ X 3, vec15CEquivFin6_succ X 4⟩

/-- The total `SO(1,5)` charge matrix on the `J = 2` ansatz is exactly the block-diagonal matrix
`𝒬^{-1,0} = i 𝒟 = -r² ṡ`, `𝒬^{1,2} = 𝒮₁ = r² φ̇`, `𝒬^{3,4} = 0` (`main.tex:282, 320`). -/
theorem totalChargeMatC_j2AnsatzC (r s phi dr ds dphi : ℂ) :
    totalChargeMatC (j2AnsatzC r s phi) (j2AnsatzVelC r s phi dr ds dphi) =
      j2BlockChargeMat (j2ChargeD r ds) (j2ChargeS1 r dphi) := by
  have h1 := Complex.cosh_sq_sub_sinh_sq s
  have h2 := Complex.cos_sq_add_sin_sq phi
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := ofReal_sqrt_two_sq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  rw [totalChargeMatC_def, j2BlockChargeMat_def, j2ChargeD_def, j2ChargeS1_def]
  ext M N
  simp only [Matrix.sum_apply, Fin.sum_univ_two, chargeMatC_apply]
  fin_cases M <;> fin_cases N <;>
    simp only [Fin.reduceFinMk, vec15CEquivFin6_val,
      j2AnsatzC_fst, j2AnsatzC_snd_0, j2AnsatzC_snd_1, j2AnsatzC_snd_2,
      j2AnsatzC_snd_3, j2AnsatzC_snd_4,
      j2AnsatzVelC_fst, j2AnsatzVelC_snd_0, j2AnsatzVelC_snd_1, j2AnsatzVelC_snd_2,
      j2AnsatzVelC_snd_3, j2AnsatzVelC_snd_4, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    first
    | ring1
    | (field_simp [hne]; rw [hsq]; linear_combination -(2 * r ^ 2 * ds) * h1 -
        (2 * r ^ 2 * ds) * Complex.I_sq)
    | (field_simp [hne]; rw [hsq]; linear_combination (2 * r ^ 2 * ds) * h1 +
        (2 * r ^ 2 * ds) * Complex.I_sq)
    | (field_simp [hne]; rw [hsq]; linear_combination (2 * r ^ 2 * dphi) * h2)
    | (field_simp [hne]; rw [hsq]; linear_combination -(2 * r ^ 2 * dphi) * h2)

lemma totalChargeMatC_j2AnsatzC_01 (r s phi dr ds dphi : ℂ) :
    totalChargeMatC (j2AnsatzC r s phi) (j2AnsatzVelC r s phi dr ds dphi) 0 1 =
      Complex.I * j2ChargeD r ds := by
  rw [totalChargeMatC_j2AnsatzC, j2BlockChargeMat_def]
  simp

lemma totalChargeMatC_j2AnsatzC_23 (r s phi dr ds dphi : ℂ) :
    totalChargeMatC (j2AnsatzC r s phi) (j2AnsatzVelC r s phi dr ds dphi) 2 3 =
      j2ChargeS1 r dphi := by
  rw [totalChargeMatC_j2AnsatzC, j2BlockChargeMat_def]
  simp

lemma totalChargeMatC_j2AnsatzC_45 (r s phi dr ds dphi : ℂ) :
    totalChargeMatC (j2AnsatzC r s phi) (j2AnsatzVelC r s phi dr ds dphi) 4 5 = 0 := by
  rw [totalChargeMatC_j2AnsatzC, j2BlockChargeMat_def]
  simp

/-! ### 4. Virasoro constraint, `main.tex:320` erratum, `J = 2` EOM, and non-vacuity -/

/-- The Virasoro constraint `Ẋ_i² = ε * 2 / r²` on the `J = 2` ansatz is equivalent to
`r⁴ (ṡ² + φ̇²) = 4 ε`. -/
theorem virasoro_j2_iff_coords (ε r s phi dr ds dphi : ℂ) (hr : r ≠ 0) (i : Fin 2) :
    lorentzFormC (j2AnsatzVelC r s phi dr ds dphi i)
        (j2AnsatzVelC r s phi dr ds dphi i) = ε * 2 / r ^ 2 ↔
      r ^ 4 * (ds ^ 2 + dphi ^ 2) = ε * 4 := by
  rw [j2AnsatzC_vel_sq]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  constructor
  · intro h
    have hmul : (r ^ 2 / 2) * (ds ^ 2 + dphi ^ 2) * (2 * r ^ 2) = (ε * 2 / r ^ 2) * (2 * r ^ 2) :=
      congrArg (· * (2 * r ^ 2)) h
    field_simp [hr2] at hmul
    linear_combination hmul
  · intro h
    field_simp [hr2]
    linear_combination h

/-- Exact algebraic relation `𝒮₁² - 𝒟² = r⁴ (ṡ² + φ̇²)` from `𝒟 = i r² ṡ` and `𝒮₁ = r² φ̇`. -/
theorem j2Charge_diff_sq (r ds dphi : ℂ) :
    j2ChargeS1 r dphi ^ 2 - j2ChargeD r ds ^ 2 = r ^ 4 * (ds ^ 2 + dphi ^ 2) := by
  rw [j2ChargeD_def, j2ChargeS1_def]
  calc
    (r ^ 2 * dphi) ^ 2 - (Complex.I * r ^ 2 * ds) ^ 2
      = r ^ 4 * dphi ^ 2 - Complex.I ^ 2 * r ^ 4 * ds ^ 2 := by ring
    _ = r ^ 4 * (ds ^ 2 + dphi ^ 2) := by rw [Complex.I_sq]; ring

/-- The Virasoro constraint on the `J = 2` ansatz is equivalent to `𝒮₁² - 𝒟² = 4 ε`
(matching `main.tex:326` and `\label{data}`). -/
theorem virasoro_j2_iff_charges (ε r s phi dr ds dphi : ℂ) (hr : r ≠ 0) (i : Fin 2) :
    lorentzFormC (j2AnsatzVelC r s phi dr ds dphi i)
        (j2AnsatzVelC r s phi dr ds dphi i) = ε * 2 / r ^ 2 ↔
      j2ChargeS1 r dphi ^ 2 - j2ChargeD r ds ^ 2 = ε * 4 := by
  rw [virasoro_j2_iff_coords ε r s phi dr ds dphi hr i, j2Charge_diff_sq]

/-- Exact characterization of when the literal sign in `main.tex:320`
(`r⁴ (ṡ² + φ̇²) = 𝒟² + 𝒮₁²`) holds: if and only if `r = 0` or `ṡ = 0`. -/
theorem virasoro_j2_paper_sign_iff (r ds dphi : ℂ) :
    r ^ 4 * (ds ^ 2 + dphi ^ 2) = j2ChargeD r ds ^ 2 + j2ChargeS1 r dphi ^ 2 ↔
      r = 0 ∨ ds = 0 := by
  rw [j2ChargeD_def, j2ChargeS1_def]
  have hsub :
      r ^ 4 * (ds ^ 2 + dphi ^ 2) - ((Complex.I * r ^ 2 * ds) ^ 2 + (r ^ 2 * dphi) ^ 2) =
        2 * r ^ 4 * ds ^ 2 := by
    calc
      r ^ 4 * (ds ^ 2 + dphi ^ 2) - ((Complex.I * r ^ 2 * ds) ^ 2 + (r ^ 2 * dphi) ^ 2)
        = r ^ 4 * ds ^ 2 - Complex.I ^ 2 * r ^ 4 * ds ^ 2 := by ring
      _ = 2 * r ^ 4 * ds ^ 2 := by rw [Complex.I_sq]; ring
  constructor
  · intro h
    have h0 : 2 * r ^ 4 * ds ^ 2 = 0 := by rw [← hsub, h, sub_self]
    rcases mul_eq_zero.mp h0 with h2r | hds2
    · rcases mul_eq_zero.mp h2r with h2 | hr4
      · norm_num at h2
      · exact Or.inl ((pow_eq_zero_iff (by norm_num)).mp hr4)
    · exact Or.inr ((pow_eq_zero_iff (by norm_num)).mp hds2)
  · rintro (rfl | rfl) <;> ring

/-- Sign erratum disproof for `main.tex:320`: with `𝒟 = i r² ṡ` and `𝒮₁ = r² φ̇`, the printed
equality `r⁴ (ṡ² + φ̇²) = 𝒟² + 𝒮₁²` is false (the correct sign is `𝒮₁² - 𝒟²`, as written at
`main.tex:326`). -/
theorem virasoro_j2_paper_sign_false :
    ¬ ∀ r ds dphi : ℂ,
        r ^ 4 * (ds ^ 2 + dphi ^ 2) = j2ChargeD r ds ^ 2 + j2ChargeS1 r dphi ^ 2 := by
  intro h
  have h1 := (virasoro_j2_paper_sign_iff 1 1 0).mp (h 1 1 0)
  norm_num at h1

/-- Even on a genuine `r ≠ 0` state satisfying the `ε = 1` Virasoro constraint `Ẋ_i² = 2 / r²`,
`𝒟² + 𝒮₁² ≠ 4` (while `𝒮₁² - 𝒟² = 4`). -/
theorem virasoro_j2_paper_sign_false_on_virasoro :
    ∃ r s phi dr ds dphi : ℂ,
      r ≠ 0 ∧
      (∀ i : Fin 2,
        lorentzFormC (j2AnsatzVelC r s phi dr ds dphi i)
          (j2AnsatzVelC r s phi dr ds dphi i) = 2 / r ^ 2) ∧
      j2ChargeS1 r dphi ^ 2 - j2ChargeD r ds ^ 2 = 4 ∧
      j2ChargeD r ds ^ 2 + j2ChargeS1 r dphi ^ 2 ≠ 4 := by
  refine ⟨1, 0, 0, 0, 2, 0, one_ne_zero, ?_, ?_, ?_⟩
  · intro i
    rw [j2AnsatzC_vel_sq]
    norm_num
  · rw [j2ChargeS1_def, j2ChargeD_def]
    calc
      (1 ^ 2 * (0 : ℂ)) ^ 2 - (Complex.I * 1 ^ 2 * 2) ^ 2
        = -4 * Complex.I ^ 2 := by ring
      _ = 4 := by rw [Complex.I_sq]; norm_num
  · rw [j2ChargeS1_def, j2ChargeD_def]
    have hval : (Complex.I * 1 ^ 2 * 2) ^ 2 + (1 ^ 2 * (0 : ℂ)) ^ 2 = -4 := by
      calc
        (Complex.I * 1 ^ 2 * 2) ^ 2 + (1 ^ 2 * (0 : ℂ)) ^ 2
          = 4 * Complex.I ^ 2 := by ring
        _ = -4 := by rw [Complex.I_sq]; norm_num
    rw [hval]
    norm_num

/-- Acceleration vector `Ẍ_i` for the complexified `J = 2` ansatz. -/
noncomputable def j2AnsatzAccelC (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) : Vec15C :=
  let σ : ℂ := if i = 0 then 1 else -1
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  (((ddr + r * ds ^ 2) * Complex.cosh s + (2 * dr * ds + r * dds) * Complex.sinh s) / s2,
    ![((ddr + r * ds ^ 2) * Complex.sinh s + (2 * dr * ds + r * dds) * Complex.cosh s) / s2,
      σ * ((ddr - r * dphi ^ 2) * Complex.cos phi -
        (2 * dr * dphi + r * ddphi) * Complex.sin phi) / s2,
      -σ * ((ddr - r * dphi ^ 2) * Complex.sin phi +
        (2 * dr * dphi + r * ddphi) * Complex.cos phi) / s2, 0, 0])

@[simp]
lemma j2AnsatzAccelC_fst (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).1 =
      ((ddr + r * ds ^ 2) * Complex.cosh s +
        (2 * dr * ds + r * dds) * Complex.sinh s) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzAccelC]

@[simp]
lemma j2AnsatzAccelC_snd_0 (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).2 0 =
      ((ddr + r * ds ^ 2) * Complex.sinh s +
        (2 * dr * ds + r * dds) * Complex.cosh s) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzAccelC]; rfl

@[simp]
lemma j2AnsatzAccelC_snd_1 (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).2 1 =
      (if i = 0 then (1 : ℂ) else -1) *
        ((ddr - r * dphi ^ 2) * Complex.cos phi -
          (2 * dr * dphi + r * ddphi) * Complex.sin phi) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzAccelC]; rfl

@[simp]
lemma j2AnsatzAccelC_snd_2 (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).2 2 =
      -(if i = 0 then (1 : ℂ) else -1) *
        ((ddr - r * dphi ^ 2) * Complex.sin phi +
          (2 * dr * dphi + r * ddphi) * Complex.cos phi) / (Real.sqrt 2 : ℂ) := by
  rw [j2AnsatzAccelC]; rfl

@[simp]
lemma j2AnsatzAccelC_snd_3 (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).2 3 = 0 := by
  rw [j2AnsatzAccelC]; rfl

@[simp]
lemma j2AnsatzAccelC_snd_4 (r s phi dr ds dphi ddr dds ddphi : ℂ) (i : Fin 2) :
    (j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i).2 4 = 0 := by
  rw [j2AnsatzAccelC]; rfl

/-- `j2AnsatzAccelC` is the exact time derivative (`HasDerivAt`) of `j2AnsatzVelC`. -/
theorem hasDerivAt_j2AnsatzVelC {r s phi dr ds dphi : ℝ → ℂ} {ddr dds ddphi : ℂ} {t : ℝ}
    (hr : HasDerivAt r (dr t) t) (hs : HasDerivAt s (ds t) t) (hphi : HasDerivAt phi (dphi t) t)
    (hdr : HasDerivAt dr ddr t) (hds : HasDerivAt ds dds t) (hdphi : HasDerivAt dphi ddphi t)
    (i : Fin 2) :
    HasDerivAt (fun u ↦ j2AnsatzVelC (r u) (s u) (phi u) (dr u) (ds u) (dphi u) i)
      (j2AnsatzAccelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) ddr dds ddphi i) t := by
  set s2 : ℂ := (Real.sqrt 2 : ℂ)
  set σ : ℂ := if i = 0 then 1 else -1
  have hcosh := hasDerivAt_complex_cosh_comp hs
  have hsinh := hasDerivAt_complex_sinh_comp hs
  have hcos := hasDerivAt_complex_cos_comp hphi
  have hsin := hasDerivAt_complex_sin_comp hphi
  have hrds := hr.mul hds
  have hrdphi := hr.mul hdphi
  have hfst :
      HasDerivAt (fun u ↦ (j2AnsatzVelC (r u) (s u) (phi u) (dr u) (ds u) (dphi u) i).1)
        (j2AnsatzAccelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) ddr dds ddphi i).1 t := by
    have h := ((hdr.mul hcosh).add (hrds.mul hsinh)).div_const s2
    convert h using 1
    · ext u; simp [s2]
    · simp only [j2AnsatzAccelC_fst, Pi.mul_apply, s2]; ring
  have hsnd :
      HasDerivAt (fun u ↦ (j2AnsatzVelC (r u) (s u) (phi u) (dr u) (ds u) (dphi u) i).2)
        (j2AnsatzAccelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) ddr dds ddphi i).2 t := by
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · have h := ((hdr.mul hsinh).add (hrds.mul hcosh)).div_const s2
      convert h using 1
      · ext u; simp [s2]
      · simp only [Fin.reduceFinMk, j2AnsatzAccelC_snd_0, Pi.mul_apply, s2]; ring
    · have h := (((hdr.mul hcos).sub (hrdphi.mul hsin)).const_mul σ).div_const s2
      convert h using 1
      · ext u; simp [s2, σ]
      · simp only [Fin.reduceFinMk, j2AnsatzAccelC_snd_1, Pi.mul_apply, s2, σ]; ring
    · have h := (((hdr.mul hsin).add (hrdphi.mul hcos)).const_mul (-σ)).div_const s2
      convert h using 1
      · ext u; simp [s2, σ]
      · simp only [Fin.reduceFinMk, j2AnsatzAccelC_snd_2, Pi.mul_apply, s2, σ]; ring
    · convert hasDerivAt_const t (0 : ℂ) using 1 <;> simp
    · convert hasDerivAt_const t (0 : ℂ) using 1 <;> simp
  exact hfst.prodMk hsnd

/-- Pointwise complexified `J = 2` fishchain equation of motion (`\label{eomX}`, `main.tex:267`):
under charge conservation `r s̈ + 2 ṙ ṡ = 0`, `r φ̈ + 2 ṙ φ̇ = 0` and the Virasoro constraint
`r⁴ (ṡ² + φ̇²) = 4 ε`, the acceleration satisfies `Ẍ_i = 2 η X_i - (ℒ/2)(X_{i+1}/(X_{i+1}·X_i)
+ X_{i-1}/(X_i·X_{i-1}))` with `ℒ = 2 ε / r²` and `η = (r̈ / r + (ṡ² - φ̇²) / 2) / 2`. -/
theorem j2AnsatzC_eom_pointwise (ε r s phi dr ds dphi ddr dds ddphi : ℂ)
    (hr : r ≠ 0) (hs_cons : r * dds + 2 * dr * ds = 0)
    (hphi_cons : r * ddphi + 2 * dr * dphi = 0)
    (hvir : r ^ 4 * (ds ^ 2 + dphi ^ 2) = ε * 4) (i : Fin 2) :
    let Lval : ℂ := ε * 2 / r ^ 2
    let eta : ℂ := (ddr / r + (ds ^ 2 - dphi ^ 2) / 2) / 2
    j2AnsatzAccelC r s phi dr ds dphi ddr dds ddphi i =
      (2 * eta) • j2AnsatzC r s phi i -
        (Lval / 2) •
          ((lorentzFormC (j2AnsatzC r s phi (i + 1)) (j2AnsatzC r s phi i))⁻¹ •
              j2AnsatzC r s phi (i + 1) +
            (lorentzFormC (j2AnsatzC r s phi i) (j2AnsatzC r s phi (i - 1)))⁻¹ •
              j2AnsatzC r s phi (i - 1)) := by
  intro Lval eta
  have h10 : lorentzFormC (j2AnsatzC r s phi 1) (j2AnsatzC r s phi 0) = -(r ^ 2) := by
    have h := j2AnsatzC_inner_10 r s phi; linear_combination -h
  have h01 : lorentzFormC (j2AnsatzC r s phi 0) (j2AnsatzC r s phi 1) = -(r ^ 2) := by
    have h := j2AnsatzC_inner_01 r s phi; linear_combination -h
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  have hds_c : 2 * dr * ds + r * dds = 0 := by linear_combination hs_cons
  have hdphi_c : 2 * dr * dphi + r * ddphi = 0 := by linear_combination hphi_cons
  apply Prod.ext
  · fin_cases i <;>
      simp only [Fin.reduceFinMk, Prod.fst_sub, Prod.smul_fst, Prod.fst_add, smul_eq_mul,
        j2AnsatzAccelC_fst, j2AnsatzC_fst, hds_c, zero_mul, add_zero,
        Fin.reduceAdd, Fin.reduceSub, h10, h01, Lval, eta] <;>
      (field_simp [hr, hne]; linear_combination Complex.cosh s * hvir)
  · ext k
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.reduceFinMk, Prod.snd_sub, Prod.smul_snd, Prod.snd_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, j2AnsatzAccelC_snd_0, j2AnsatzAccelC_snd_1,
        j2AnsatzAccelC_snd_2, j2AnsatzAccelC_snd_3, j2AnsatzAccelC_snd_4,
        j2AnsatzC_snd_0, j2AnsatzC_snd_1, j2AnsatzC_snd_2, j2AnsatzC_snd_3, j2AnsatzC_snd_4,
        hds_c, hdphi_c, zero_mul, add_zero, sub_zero, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Fin.reduceAdd, Fin.reduceSub,
        h10, h01, Lval, eta]
    all_goals
      simp
    all_goals
      field_simp [hr, hne]
    · linear_combination Complex.sinh s * hvir
    · linear_combination -Complex.cos phi * hvir
    · linear_combination Complex.sin phi * hvir
    · linear_combination Complex.sinh s * hvir
    · linear_combination Complex.cos phi * hvir
    · linear_combination -Complex.sin phi * hvir

/-- Full dynamical `J = 2` trajectory theorem: any smooth trajectory with `r(t) ≠ 0`,
`ṡ(t) = -i 𝒟 / r(t)²`, `φ̇(t) = 𝒮₁ / r(t)²`, and constant charges `𝒮₁² - 𝒟² = 4 ε` satisfies
the fishchain equations of motion `\label{eomX}` at every time `t : ℝ`. -/
theorem j2AnsatzC_eom_solution {ε D S1 : ℂ} {r dr s phi : ℝ → ℂ} {ddr : ℝ → ℂ}
    (hr_ne : ∀ t, r t ≠ 0)
    (hr : ∀ t, HasDerivAt r (dr t) t)
    (hdr : ∀ t, HasDerivAt dr (ddr t) t)
    (hs : ∀ t, HasDerivAt s (-Complex.I * D / r t ^ 2) t)
    (hphi : ∀ t, HasDerivAt phi (S1 / r t ^ 2) t)
    (hvir : S1 ^ 2 - D ^ 2 = ε * 4) (t : ℝ) (i : Fin 2) :
    let ds : ℝ → ℂ := fun u ↦ -Complex.I * D / r u ^ 2
    let dphi : ℝ → ℂ := fun u ↦ S1 / r u ^ 2
    let dds : ℂ := 2 * Complex.I * D * dr t / r t ^ 3
    let ddphi : ℂ := -(2 * S1 * dr t / r t ^ 3)
    let Lval : ℂ := ε * 2 / r t ^ 2
    let eta : ℂ := (ddr t / r t + (ds t ^ 2 - dphi t ^ 2) / 2) / 2
    HasDerivAt (fun u ↦ j2AnsatzC (r u) (s u) (phi u) i)
      (j2AnsatzVelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) i) t ∧
    HasDerivAt (fun u ↦ j2AnsatzVelC (r u) (s u) (phi u) (dr u) (ds u) (dphi u) i)
      (j2AnsatzAccelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) (ddr t) dds ddphi i) t ∧
    j2AnsatzAccelC (r t) (s t) (phi t) (dr t) (ds t) (dphi t) (ddr t) dds ddphi i =
      (2 * eta) • j2AnsatzC (r t) (s t) (phi t) i -
        (Lval / 2) •
          ((lorentzFormC (j2AnsatzC (r t) (s t) (phi t) (i + 1))
              (j2AnsatzC (r t) (s t) (phi t) i))⁻¹ •
              j2AnsatzC (r t) (s t) (phi t) (i + 1) +
            (lorentzFormC (j2AnsatzC (r t) (s t) (phi t) i)
              (j2AnsatzC (r t) (s t) (phi t) (i - 1)))⁻¹ •
              j2AnsatzC (r t) (s t) (phi t) (i - 1)) := by
  intro ds dphi dds ddphi Lval eta
  have hrt : r t ≠ 0 := hr_ne t
  have hr2_deriv : HasDerivAt (fun u ↦ r u ^ 2) (2 * r t * dr t) t := by
    have h := (hr t).mul (hr t)
    convert h using 1
    · ext u; simp [sq]
    · ring
  have hds_deriv : HasDerivAt ds dds t := by
    have h := (hasDerivAt_const t (-Complex.I * D)).div hr2_deriv (pow_ne_zero 2 hrt)
    convert h using 1
    simp only [dds]
    field_simp [hrt]
    ring
  have hdphi_deriv : HasDerivAt dphi ddphi t := by
    have h := (hasDerivAt_const t S1).div hr2_deriv (pow_ne_zero 2 hrt)
    convert h using 1
    simp only [ddphi]
    field_simp [hrt]
    ring
  refine ⟨hasDerivAt_j2AnsatzC (hr t) (hs t) (hphi t) i,
    hasDerivAt_j2AnsatzVelC (hr t) (hs t) (hphi t) (hdr t) hds_deriv hdphi_deriv i, ?_⟩
  have hs_cons : r t * dds + 2 * dr t * ds t = 0 := by
    simp only [ds, dds]; field_simp [hrt]; ring
  have hphi_cons : r t * ddphi + 2 * dr t * dphi t = 0 := by
    simp only [dphi, ddphi]; field_simp [hrt]; ring
  have hvir_coords : r t ^ 4 * (ds t ^ 2 + dphi t ^ 2) = ε * 4 := by
    simp only [ds, dphi]
    field_simp [hrt]
    rw [Complex.I_sq]
    linear_combination hvir
  exact j2AnsatzC_eom_pointwise ε (r t) (s t) (phi t) (dr t) (ds t) (dphi t) (ddr t)
    dds ddphi hrt hs_cons hphi_cons hvir_coords i

/-- Concrete non-vacuous `J = 2` fishchain solution (twist `t = 2`, `ε = 1`) with constant radius
`r(t) = 1 / √2`, `s(t) = √10 · t`, `φ(t) = √6 · t`, nonzero charges `𝒟 = i √10 / 2`,
`𝒮₁ = √6 / 2`, nullity, Virasoro constraint, gauge condition `η₀ + η₁ = 2`, and exact `HasDerivAt`
equations of motion for all `t : ℝ`. -/
theorem j2AnsatzC_eom_nonvacuous :
    ∃ (r s phi : ℝ → ℂ) (V A : ℝ → Fin 2 → Vec15C) (eta : Fin 2 → ℂ) (D S1 : ℂ),
      D ≠ 0 ∧ S1 ≠ 0 ∧ S1 ^ 2 - D ^ 2 = 4 ∧ (∑ i : Fin 2, eta i) = 2 ∧
      ∀ t : ℝ,
        r t ≠ 0 ∧
        IsPotentialBranch (2 / r t ^ 2) (j2AnsatzC (r t) (s t) (phi t)) ∧
        totalChargeMatC (j2AnsatzC (r t) (s t) (phi t)) (V t) = j2BlockChargeMat D S1 ∧
        ∀ i : Fin 2,
          lorentzFormC (j2AnsatzC (r t) (s t) (phi t) i)
            (j2AnsatzC (r t) (s t) (phi t) i) = 0 ∧
          lorentzFormC (V t i) (V t i) = 2 / r t ^ 2 ∧
          HasDerivAt (fun u ↦ j2AnsatzC (r u) (s u) (phi u) i) (V t i) t ∧
          HasDerivAt (fun u ↦ V u i) (A t i) t ∧
          A t i = (2 * eta i) • j2AnsatzC (r t) (s t) (phi t) i -
            ((2 / r t ^ 2) / 2) •
              ((lorentzFormC (j2AnsatzC (r t) (s t) (phi t) (i + 1))
                  (j2AnsatzC (r t) (s t) (phi t) i))⁻¹ •
                  j2AnsatzC (r t) (s t) (phi t) (i + 1) +
                (lorentzFormC (j2AnsatzC (r t) (s t) (phi t) i)
                  (j2AnsatzC (r t) (s t) (phi t) (i - 1)))⁻¹ •
                  j2AnsatzC (r t) (s t) (phi t) (i - 1)) := by
  let r0 : ℂ := (1 / Real.sqrt 2 : ℝ)
  let ds0 : ℂ := (Real.sqrt 10 : ℝ)
  let dphi0 : ℂ := (Real.sqrt 6 : ℝ)
  let D : ℂ := Complex.I * r0 ^ 2 * ds0
  let S1 : ℂ := r0 ^ 2 * dphi0
  have hr0_ne : r0 ≠ 0 := by
    simp only [r0, one_div, Complex.ofReal_inv, ne_eq, inv_eq_zero]
    exact ofReal_sqrt_two_ne_zero
  have hr0_sq : r0 ^ 2 = 1 / 2 := by
    have h : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    simp only [r0]
    rw [← Complex.ofReal_pow, h]
    push_cast
    rfl
  have hds0_sq : ds0 ^ 2 = 10 := by
    simp only [ds0]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have hdphi0_sq : dphi0 ^ 2 = 6 := by
    simp only [dphi0]
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hD_ne : D ≠ 0 := by
    simp only [D, hr0_sq]
    have h10 : ds0 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by norm_num)) h10
  have hS1_ne : S1 ≠ 0 := by
    simp only [S1, hr0_sq]
    have h6 : dphi0 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact mul_ne_zero (by norm_num) h6
  have hvir_charges : S1 ^ 2 - D ^ 2 = 4 := by
    simp only [S1, D]
    calc
      (r0 ^ 2 * dphi0) ^ 2 - (Complex.I * r0 ^ 2 * ds0) ^ 2
        = (r0 ^ 2) ^ 2 * (dphi0 ^ 2 - Complex.I ^ 2 * ds0 ^ 2) := by ring
      _ = (1 / 2) ^ 2 * (6 - (-1) * 10) := by rw [hr0_sq, hdphi0_sq, hds0_sq, Complex.I_sq]
      _ = 4 := by norm_num
  refine ⟨fun _ ↦ r0, fun t ↦ ds0 * (t : ℂ), fun t ↦ dphi0 * (t : ℂ),
    fun t ↦ j2AnsatzVelC r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0,
    fun t ↦ j2AnsatzAccelC r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0 0 0 0,
    fun _ ↦ 1, D, S1, hD_ne, hS1_ne, hvir_charges, by simp, ?_⟩
  intro t
  have hpot : IsPotentialBranch (2 / r0 ^ 2) (j2AnsatzC r0 (ds0 * t) (dphi0 * t)) := by
    simpa using j2AnsatzC_isPotentialBranch 1 r0 (ds0 * t) (dphi0 * t) (by norm_num) hr0_ne
  have hchg :
      totalChargeMatC (j2AnsatzC r0 (ds0 * t) (dphi0 * t))
        (j2AnsatzVelC r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0) = j2BlockChargeMat D S1 := by
    rw [totalChargeMatC_j2AnsatzC, j2ChargeD_def, j2ChargeS1_def]
  refine ⟨hr0_ne, hpot, hchg, fun i ↦ ?_⟩
  have hvir_i :
      lorentzFormC (j2AnsatzVelC r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0 i)
        (j2AnsatzVelC r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0 i) = 2 / r0 ^ 2 := by
    rw [j2AnsatzC_vel_sq, hr0_sq, hds0_sq, hdphi0_sq]
    norm_num
  have hs_deriv : HasDerivAt (fun u : ℝ ↦ ds0 * (u : ℂ)) ds0 t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ds0
    simpa using h
  have hphi_deriv : HasDerivAt (fun u : ℝ ↦ dphi0 * (u : ℂ)) dphi0 t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul dphi0
    simpa using h
  have hvel_deriv := hasDerivAt_j2AnsatzC (hasDerivAt_const t r0) hs_deriv hphi_deriv i
  have hacc_deriv := hasDerivAt_j2AnsatzVelC (hasDerivAt_const t r0) hs_deriv hphi_deriv
    (hasDerivAt_const t (0 : ℂ)) (hasDerivAt_const t ds0) (hasDerivAt_const t dphi0) i
  have hvir_coords : r0 ^ 4 * (ds0 ^ 2 + dphi0 ^ 2) = 1 * 4 := by
    have hr4 : r0 ^ 4 = (r0 ^ 2) ^ 2 := by ring
    rw [hr4, hr0_sq, hds0_sq, hdphi0_sq]
    norm_num
  have heom := j2AnsatzC_eom_pointwise 1 r0 (ds0 * t) (dphi0 * t) 0 ds0 dphi0 0 0 0
    hr0_ne (by ring) (by ring) hvir_coords i
  have heta : ((0 : ℂ) / r0 + (ds0 ^ 2 - dphi0 ^ 2) / 2) / 2 = 1 := by
    rw [hds0_sq, hdphi0_sq]
    norm_num
  refine ⟨j2AnsatzC_null r0 (ds0 * t) (dphi0 * t) i, hvir_i, hvel_deriv, hacc_deriv, ?_⟩
  simpa only [heta, one_mul] using heom

/-! ### 5. Classical on-shell action and proper time `τ` (`\label{SA}`, `main.tex:320-322`) -/

/-- Complexified branched dual fishchain Lagrangian density (`\label{actf}`, `main.tex:168`). -/
noncomputable def dualLagrangianBranchC {J : ℕ} (Lval : ℂ) (X V : Fin J → Vec15C)
    (eta : Fin J → ℂ) (R2 : ℂ) : ℂ :=
  ∑ i : Fin J, (-lorentzFormC (V i) (V i) / 2 - Lval / 2 -
    eta i * (lorentzFormC (X i) (X i) + R2) + R2)

lemma dualLagrangianBranchC_def {J : ℕ} (Lval : ℂ) (X V : Fin J → Vec15C)
    (eta : Fin J → ℂ) (R2 : ℂ) :
    dualLagrangianBranchC Lval X V eta R2 =
      ∑ i : Fin J, (-lorentzFormC (V i) (V i) / 2 - Lval / 2 -
        eta i * (lorentzFormC (X i) (X i) + R2) + R2) := by
  rw [dualLagrangianBranchC]

/-- On-shell complexified `J = 2` Lagrangian density equals `-4 ε / r²` (`main.tex:320`). -/
theorem dualLagrangianBranchC_j2_onShell (ε r s phi dr ds dphi : ℂ) (eta : Fin 2 → ℂ)
    (hr : r ≠ 0) (hvir : r ^ 4 * (ds ^ 2 + dphi ^ 2) = ε * 4) :
    dualLagrangianBranchC (ε * 2 / r ^ 2)
      (j2AnsatzC r s phi) (j2AnsatzVelC r s phi dr ds dphi) eta 0 = -(ε * 4 / r ^ 2) := by
  rw [dualLagrangianBranchC_def, Fin.sum_univ_two]
  have hv0 := (virasoro_j2_iff_coords ε r s phi dr ds dphi hr 0).mpr hvir
  have hv1 := (virasoro_j2_iff_coords ε r s phi dr ds dphi hr 1).mpr hvir
  rw [hv0, hv1, j2AnsatzC_null, j2AnsatzC_null]
  ring

/-- On-shell real `J = 2` dual Lagrangian (`Defs.dualLagrangian`) equals `-4 / r²`. -/
theorem dualLagrangian_j2_onShell_real (r s phi dr ds dphi : ℝ) (eta : Fin 2 → ℝ)
    (hr : r ≠ 0) (hvir : r ^ 4 * (ds ^ 2 + dphi ^ 2) = 4) :
    dualLagrangian 2 (j2Ansatz r s phi) (j2AnsatzVel r s phi dr ds dphi) eta 0 = -(4 / r ^ 2) := by
  rw [dualLagrangian_def, Fin.sum_univ_two, fishchainPotential_j2Ansatz r s phi hr,
    j2Ansatz_vel_sq, j2Ansatz_vel_sq, j2Ansatz_null, j2Ansatz_null]
  have h1 : (r ^ 2 / 2) * (ds ^ 2 + dphi ^ 2) = 2 / r ^ 2 := by
    field_simp [hr]
    linear_combination hvir
  rw [h1]
  ring

/-- Classical on-shell action in proper time `dτ = dt / r(t)²`:
`S = ξ ∫_a^b (-4 ε / r(t)²) dt = -4 ε ξ (τ(b) - τ(a))` (`\label{SA}`, `main.tex:320-322`). -/
theorem classicalAction_j2_properTime (ε xi : ℂ) {r τ : ℝ → ℂ} {a b : ℝ}
    (hτ : ∀ t ∈ Set.uIcc a b, HasDerivAt τ (1 / r t ^ 2) t)
    (hint : IntervalIntegrable (fun t ↦ -(ε * 4 / r t ^ 2)) MeasureTheory.volume a b) :
    xi * ∫ t in a..b, -(ε * 4 / r t ^ 2) = -(ε * 4 * xi * (τ b - τ a)) := by
  have hF : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u ↦ -(ε * 4) * τ u) (-(ε * 4 / r t ^ 2)) t := by
    intro t ht
    have h := (hτ t ht).const_mul (-(ε * 4))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- Coordinates in proper time `τ` (`\label{SA}`, `main.tex:322`): when `dτ/dt = 1 / r(t)²`,
`ds/dt = -i 𝒟 / r(t)²`, and `dφ/dt = 𝒮₁ / r(t)²` with zero initial values at `t = 0`, we have
`s(t) = -i 𝒟 τ(t)` and `φ(t) = 𝒮₁ τ(t)`. -/
theorem properTime_coords_j2 (D S1 : ℂ) {r s phi τ : ℝ → ℂ}
    (hτ : ∀ t, HasDerivAt τ (1 / r t ^ 2) t)
    (hs : ∀ t, HasDerivAt s (-Complex.I * D / r t ^ 2) t)
    (hphi : ∀ t, HasDerivAt phi (S1 / r t ^ 2) t)
    (hτ0 : τ 0 = 0) (hs0 : s 0 = 0) (hphi0 : phi 0 = 0) :
    ∀ t : ℝ, s t = -Complex.I * D * τ t ∧ phi t = S1 * τ t := by
  have hsf : ∀ t : ℝ, HasDerivAt (fun u ↦ s u - (-Complex.I * D) * τ u) 0 t := by
    intro t
    have h := (hs t).sub ((hτ t).const_mul (-Complex.I * D))
    convert h using 1
    ring
  have hphif : ∀ t : ℝ, HasDerivAt (fun u ↦ phi u - S1 * τ u) 0 t := by
    intro t
    have h := (hphi t).sub ((hτ t).const_mul S1)
    convert h using 1
    ring
  intro t
  have hs_eq := is_const_of_deriv_eq_zero
    (fun u ↦ (hsf u).differentiableAt) (fun u ↦ (hsf u).deriv) t 0
  have hphi_eq := is_const_of_deriv_eq_zero
    (fun u ↦ (hphif u).differentiableAt) (fun u ↦ (hphif u).deriv) t 0
  simp only [hs0, hphi0, hτ0, mul_zero, sub_zero] at hs_eq hphi_eq
  exact ⟨sub_eq_zero.mp hs_eq, sub_eq_zero.mp hphi_eq⟩

/-! ### 6. Four-point conformal cross-ratios and saddle-point reproduction (`\label{data}`) -/

/-- First 6D embedding-space conformal cross-ratio
`u = (Y₁ · Y₂)(Y₃ · Y₄) / ((Y₁ · Y₃)(Y₂ · Y₄))`. -/
noncomputable def crossRatioU (Y₁ Y₂ Y₃ Y₄ : Vec15C) : ℂ :=
  (lorentzFormC Y₁ Y₂ * lorentzFormC Y₃ Y₄) / (lorentzFormC Y₁ Y₃ * lorentzFormC Y₂ Y₄)

/-- Second 6D embedding-space conformal cross-ratio
`v = (Y₁ · Y₄)(Y₂ · Y₃) / ((Y₁ · Y₃)(Y₂ · Y₄))`. -/
noncomputable def crossRatioV (Y₁ Y₂ Y₃ Y₄ : Vec15C) : ℂ :=
  (lorentzFormC Y₁ Y₄ * lorentzFormC Y₂ Y₃) / (lorentzFormC Y₁ Y₃ * lorentzFormC Y₂ Y₄)

lemma crossRatioU_def (Y₁ Y₂ Y₃ Y₄ : Vec15C) :
    crossRatioU Y₁ Y₂ Y₃ Y₄ =
      (lorentzFormC Y₁ Y₂ * lorentzFormC Y₃ Y₄) / (lorentzFormC Y₁ Y₃ * lorentzFormC Y₂ Y₄) := by
  rw [crossRatioU]

lemma crossRatioV_def (Y₁ Y₂ Y₃ Y₄ : Vec15C) :
    crossRatioV Y₁ Y₂ Y₃ Y₄ =
      (lorentzFormC Y₁ Y₄ * lorentzFormC Y₂ Y₃) / (lorentzFormC Y₁ Y₃ * lorentzFormC Y₂ Y₄) := by
  rw [crossRatioV]

/-- Projective invariance of `crossRatioU` under independent nonzero rescalings. -/
theorem crossRatioU_smul {c₁ c₂ c₃ c₄ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hc₄ : c₄ ≠ 0) (Y₁ Y₂ Y₃ Y₄ : Vec15C) :
    crossRatioU (c₁ • Y₁) (c₂ • Y₂) (c₃ • Y₃) (c₄ • Y₄) = crossRatioU Y₁ Y₂ Y₃ Y₄ := by
  rw [crossRatioU_def, crossRatioU_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hprod : c₁ * c₂ * (c₃ * c₄) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₁ hc₂) (mul_ne_zero hc₃ hc₄)
  symm
  rw [← mul_div_mul_left _ _ hprod]
  congr 1 <;> ring

/-- Projective invariance of `crossRatioV` under independent nonzero rescalings. -/
theorem crossRatioV_smul {c₁ c₂ c₃ c₄ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hc₄ : c₄ ≠ 0) (Y₁ Y₂ Y₃ Y₄ : Vec15C) :
    crossRatioV (c₁ • Y₁) (c₂ • Y₂) (c₃ • Y₃) (c₄ • Y₄) = crossRatioV Y₁ Y₂ Y₃ Y₄ := by
  rw [crossRatioV_def, crossRatioV_def]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hprod : c₁ * c₂ * (c₃ * c₄) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc₁ hc₂) (mul_ne_zero hc₃ hc₄)
  symm
  rw [← mul_div_mul_left _ _ hprod]
  congr 1 <;> ring

private lemma j2AnsatzC_inner_origin (r₀ r₁ s phi : ℂ) (i j : Fin 2) :
    lorentzFormC (j2AnsatzC r₀ 0 0 i) (j2AnsatzC r₁ s phi j) =
      if i = j then (r₀ * r₁ / 2) * (Complex.cos phi - Complex.cosh s)
      else -(r₀ * r₁ / 2) * (Complex.cos phi + Complex.cosh s) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := ofReal_sqrt_two_sq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := ofReal_sqrt_two_ne_zero
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, lorentzFormC_apply, Fin.sum_univ_five,
      j2AnsatzC_fst, j2AnsatzC_snd_0, j2AnsatzC_snd_1, j2AnsatzC_snd_2,
      j2AnsatzC_snd_3, j2AnsatzC_snd_4, ↓reduceIte,
      Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one,
      Complex.cosh_zero, Complex.sinh_zero, Complex.cos_zero, Complex.sin_zero] <;>
    (field_simp [hne]; rw [hsq]; ring)

/-- Conformal cross-ratio `u = 4 / (cos θ - cosh ρ)²` between `X_{1,2}(0)` and `X_{1,2}(T)`
with `θ = 𝒮₁ T` and `ρ = i 𝒟 T` (`main.tex:312, 324-325`). -/
theorem crossRatioU_j2AnsatzC (r₀ r₁ D S1 T : ℂ) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hdenom : Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T) ≠ 0) :
    crossRatioU (j2AnsatzC r₀ 0 0 0) (j2AnsatzC r₀ 0 0 1)
      (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 0)
      (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 1) =
      4 / (Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T)) ^ 2 := by
  rw [crossRatioU_def]
  have h12 : lorentzFormC (j2AnsatzC r₀ 0 0 0) (j2AnsatzC r₀ 0 0 1) = -(r₀ ^ 2) := by
    have h := j2AnsatzC_inner_01 r₀ 0 0; linear_combination -h
  have h34 :
      lorentzFormC (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 0)
        (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 1) = -(r₁ ^ 2) := by
    have h := j2AnsatzC_inner_01 r₁ (-Complex.I * D * T) (S1 * T); linear_combination -h
  have hcosh : Complex.cosh (-Complex.I * D * T) = Complex.cosh (Complex.I * D * T) := by
    have hneg : -Complex.I * D * T = -(Complex.I * D * T) := by ring
    rw [hneg, Complex.cosh_neg]
  rw [h12, h34, j2AnsatzC_inner_origin, j2AnsatzC_inner_origin, hcosh]
  simp only [↓reduceIte]
  have hf : (r₀ * r₁ / 2) * (Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hr₀ hr₁) (by norm_num)) hdenom
  rw [div_eq_div_iff (mul_ne_zero hf hf) (pow_ne_zero 2 hdenom)]
  ring

/-- Conformal cross-ratio `v = (cos θ + cosh ρ)² / (cos θ - cosh ρ)²` between `X_{1,2}(0)` and
`X_{1,2}(T)` with `θ = 𝒮₁ T` and `ρ = i 𝒟 T` (`main.tex:312, 324-325`). -/
theorem crossRatioV_j2AnsatzC (r₀ r₁ D S1 T : ℂ) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0)
    (hdenom : Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T) ≠ 0) :
    crossRatioV (j2AnsatzC r₀ 0 0 0) (j2AnsatzC r₀ 0 0 1)
      (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 0)
      (j2AnsatzC r₁ (-Complex.I * D * T) (S1 * T) 1) =
      (Complex.cos (S1 * T) + Complex.cosh (Complex.I * D * T)) ^ 2 /
        (Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T)) ^ 2 := by
  rw [crossRatioV_def]
  have hcosh : Complex.cosh (-Complex.I * D * T) = Complex.cosh (Complex.I * D * T) := by
    have hneg : -Complex.I * D * T = -(Complex.I * D * T) := by ring
    rw [hneg, Complex.cosh_neg]
  rw [j2AnsatzC_inner_origin, j2AnsatzC_inner_origin, j2AnsatzC_inner_origin,
    j2AnsatzC_inner_origin, hcosh]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero]
  have hf : (r₀ * r₁ / 2) * (Complex.cos (S1 * T) - Complex.cosh (Complex.I * D * T)) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hr₀ hr₁) (by norm_num)) hdenom
  rw [div_eq_div_iff (mul_ne_zero hf hf) (pow_ne_zero 2 hdenom)]
  ring

/-- Saddle-point proper time `T² = ε (θ² + ρ²) / 4` (`main.tex:326`). -/
theorem saddlePoint_T_sq {ε D S1 T θ ρ : ℂ} (hε : ε ^ 2 = 1)
    (hθ : θ = S1 * T) (hρ : ρ = Complex.I * D * T) (hvir : S1 ^ 2 - D ^ 2 = ε * 4) :
    T ^ 2 = ε * (θ ^ 2 + ρ ^ 2) / 4 := by
  have hsum : θ ^ 2 + ρ ^ 2 = ε * 4 * T ^ 2 := by
    rw [hθ, hρ]
    calc
      (S1 * T) ^ 2 + (Complex.I * D * T) ^ 2
        = (S1 ^ 2 + Complex.I ^ 2 * D ^ 2) * T ^ 2 := by ring
      _ = (S1 ^ 2 - D ^ 2) * T ^ 2 := by rw [Complex.I_sq]; ring
      _ = ε * 4 * T ^ 2 := by rw [hvir]
  rw [hsum]
  calc
    T ^ 2 = 1 * T ^ 2 := by ring
    _ = ε ^ 2 * T ^ 2 := by rw [hε]
    _ = ε * (ε * 4 * T ^ 2) / 4 := by ring

/-- Saddle-point classical spin charge `𝒮₁² = ε · 4 θ² / (θ² + ρ²)` (`main.tex:326`). -/
theorem saddlePoint_S1_sq {ε D S1 T θ ρ : ℂ} (hε : ε ^ 2 = 1)
    (hθ : θ = S1 * T) (hρ : ρ = Complex.I * D * T) (hvir : S1 ^ 2 - D ^ 2 = ε * 4)
    (hsum : θ ^ 2 + ρ ^ 2 ≠ 0) :
    S1 ^ 2 = ε * 4 * θ ^ 2 / (θ ^ 2 + ρ ^ 2) := by
  have hT2 := saddlePoint_T_sq hε hθ hρ hvir
  have hε_ne : ε ≠ 0 := by
    intro h0; rw [h0] at hε; norm_num at hε
  have hT2_ne : T ^ 2 ≠ 0 := by
    rw [hT2]
    exact div_ne_zero (mul_ne_zero hε_ne hsum) (by norm_num)
  have hprod : S1 ^ 2 * T ^ 2 = θ ^ 2 := by rw [hθ]; ring
  have hdiv : S1 ^ 2 = θ ^ 2 / T ^ 2 := eq_div_of_mul_eq hT2_ne hprod
  rw [hdiv, hT2]
  field_simp [hε_ne, hsum]
  linear_combination -θ ^ 2 * hε

/-- Exact reproduction of the classical saddle-point data `\label{data}` (`main.tex:310`):
`S_cl² = ± 4 ξ² θ² / (θ² + ρ²)` and `Δ_cl² = S_cl² ∓ 4 ξ²`. -/
theorem saddlePoint_classical_data {ε xi D S1 T θ ρ : ℂ} (hε : ε ^ 2 = 1)
    (hθ : θ = S1 * T) (hρ : ρ = Complex.I * D * T) (hvir : S1 ^ 2 - D ^ 2 = ε * 4)
    (hsum : θ ^ 2 + ρ ^ 2 ≠ 0) :
    (xi * S1) ^ 2 = ε * 4 * xi ^ 2 * θ ^ 2 / (θ ^ 2 + ρ ^ 2) ∧
    (xi * D) ^ 2 = (xi * S1) ^ 2 - ε * 4 * xi ^ 2 := by
  have hS1 := saddlePoint_S1_sq hε hθ hρ hvir hsum
  constructor
  · calc
      (xi * S1) ^ 2 = xi ^ 2 * S1 ^ 2 := by ring
      _ = xi ^ 2 * (ε * 4 * θ ^ 2 / (θ ^ 2 + ρ ^ 2)) := by rw [hS1]
      _ = ε * 4 * xi ^ 2 * θ ^ 2 / (θ ^ 2 + ρ ^ 2) := by ring
  · linear_combination -xi ^ 2 * hvir

/-- Classical correlator action amplitude `A_cl = 2 i w` (where `w = √(θ² + ρ²)`,
`main.tex:313`). -/
def classicalActionAmp (w : ℂ) : ℂ := 2 * Complex.I * w

lemma classicalActionAmp_def (w : ℂ) : classicalActionAmp w = 2 * Complex.I * w := by
  rw [classicalActionAmp]

/-- Twist `t = 2` (`ε = +1`) saddle-point correlator exponential (`main.tex:313, 326`):
with `T = w / 2` and `S = -4 ξ T`, `e^{i S} = e^{-2 i ξ w} = e^{-ξ A_cl}`. -/
theorem correlator_exp_twist2 (xi w : ℂ) :
    let T : ℂ := w / 2
    let S : ℂ := -(4 * xi * T)
    Complex.exp (Complex.I * S) = Complex.exp (-2 * Complex.I * xi * w) ∧
    Complex.exp (Complex.I * S) = Complex.exp (-xi * classicalActionAmp w) := by
  intro T S
  rw [classicalActionAmp_def]
  constructor <;> (congr 1; simp only [S, T]; ring)

/-- Twist `t = 4` (`ε = -1`) saddle-point correlator exponential (`main.tex:313, 326`):
with `T = i w / 2` and `S = 4 ξ T`, `e^{i S} = e^{-2 ξ w} = e^{i ξ A_cl}`. -/
theorem correlator_exp_twist4 (xi w : ℂ) :
    let T : ℂ := Complex.I * w / 2
    let S : ℂ := 4 * xi * T
    Complex.exp (Complex.I * S) = Complex.exp (-2 * xi * w) ∧
    Complex.exp (Complex.I * S) = Complex.exp (Complex.I * xi * classicalActionAmp w) := by
  intro T S
  rw [classicalActionAmp_def]
  constructor
  · congr 1
    simp only [S, T]
    calc
      Complex.I * (4 * xi * (Complex.I * w / 2)) = 2 * Complex.I ^ 2 * xi * w := by ring
      _ = -2 * xi * w := by rw [Complex.I_sq]; ring
  · congr 1
    simp only [S, T]
    ring

/-- Real-parameter twist `t = 2` and `t = 4` correlator match with `w = √(θ² + ρ²)`
(`main.tex:313, 326`), verifying both `T² = ±(θ² + ρ²)/4` and `e^{i S}`. -/
theorem correlator_exp_real_params (xi θ ρ : ℝ) :
    let w : ℂ := (Real.sqrt (θ ^ 2 + ρ ^ 2) : ℂ)
    let T₂ : ℂ := w / 2
    let T₄ : ℂ := Complex.I * w / 2
    T₂ ^ 2 = ((θ : ℂ) ^ 2 + (ρ : ℂ) ^ 2) / 4 ∧
    T₄ ^ 2 = -(((θ : ℂ) ^ 2 + (ρ : ℂ) ^ 2) / 4) ∧
    Complex.exp (Complex.I * (-(4 * (xi : ℂ) * T₂))) =
      Complex.exp (-(xi : ℂ) * classicalActionAmp w) ∧
    Complex.exp (Complex.I * (4 * (xi : ℂ) * T₄)) =
      Complex.exp (Complex.I * (xi : ℂ) * classicalActionAmp w) := by
  intro w T₂ T₄
  have hw2 : w ^ 2 = (θ : ℂ) ^ 2 + (ρ : ℂ) ^ 2 := by
    have h : (Real.sqrt (θ ^ 2 + ρ ^ 2)) ^ 2 = θ ^ 2 + ρ ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp only [w]
    exact_mod_cast h
  refine ⟨?_, ?_, (correlator_exp_twist2 xi w).2, (correlator_exp_twist4 xi w).2⟩
  · simp only [T₂, div_pow, hw2]; norm_num
  · simp only [T₄, div_pow, mul_pow, Complex.I_sq, hw2]; ring

end Papers.arxiv_1903_10508
