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
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Order.Filter.Finite

/-!
# Dual Fishchain Action, Variational Equations, Virasoro Constraints, and Continuum Limit

Formalization of the embedding-space uplift, disentangled auxiliary Lagrangian, variational
Euler-Lagrange equations, Virasoro constraints, $SO(1,5)$ charge conservation, dynamical `R²`
consistency (including the Section 2 erratum at `main.tex:284`), and large-`J` continuum Taylor
limit from Gromov and Sever's *The Holographic Fishchain* (`arXiv:1903.10508v3`).
-/

public section

namespace Papers.arxiv_1903_10508

open Real Filter Function Set
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Embedding-space lightcone geometry -/

private lemma vec4_inner_eq_sum (x y : Vec4) :
    ⟪x, y⟫_ℝ = ∑ μ : Fin 4, x μ * y μ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma vec4_norm_sq_eq_sum (x : Vec4) :
    ‖x‖ ^ 2 = ∑ μ : Fin 4, x μ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec4_inner_eq_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ by ring

private lemma lorentzForm_vec15_eq (X Y : Vec15) :
    TauCeti.lorentzForm X Y =
      X.2 0 * Y.2 0 + (∑ μ : Fin 4, X.2 μ.succ * Y.2 μ.succ) - X.1 * Y.1 := by
  rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_succ, mul_comm]

private lemma lorentzForm_smul_left (c : ℝ) (X Y : Vec15) :
    TauCeti.lorentzForm (c • X) Y = c * TauCeti.lorentzForm X Y := by
  simp only [TauCeti.lorentzForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    real_inner_smul_left]
  ring

private lemma lorentzForm_smul_right (c : ℝ) (X Y : Vec15) :
    TauCeti.lorentzForm X (c • Y) = c * TauCeti.lorentzForm X Y := by
  rw [TauCeti.lorentzForm_comm, lorentzForm_smul_left, TauCeti.lorentzForm_comm]

private lemma lorentzForm_add_left (X₁ X₂ Y : Vec15) :
    TauCeti.lorentzForm (X₁ + X₂) Y =
      TauCeti.lorentzForm X₁ Y + TauCeti.lorentzForm X₂ Y := by
  simp only [TauCeti.lorentzForm_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

private lemma lorentzForm_add_right (X Y₁ Y₂ : Vec15) :
    TauCeti.lorentzForm X (Y₁ + Y₂) =
      TauCeti.lorentzForm X Y₁ + TauCeti.lorentzForm X Y₂ := by
  rw [TauCeti.lorentzForm_comm, lorentzForm_add_left,
    TauCeti.lorentzForm_comm Y₁ X, TauCeti.lorentzForm_comm Y₂ X]

private lemma real_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons,
      Real.mul_rpow (hf a (Finset.mem_cons_self _ _))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

/-- Every point on the projective lightcone lift has zero Minkowski square (`main.tex:236`). -/
theorem lorentzForm_lightconeLift_self (Xp : ℝ) (x : Vec4) :
    TauCeti.lorentzForm (lightconeLift Xp x) (lightconeLift Xp x) = 0 := by
  rw [lorentzForm_vec15_eq]
  simp only [lightconeLift_fst, lightconeLift_snd_zero, lightconeLift_snd_succ]
  have hsum : (∑ μ : Fin 4, (Xp * x μ) * (Xp * x μ)) = Xp ^ 2 * ‖x‖ ^ 2 := by
    rw [vec4_norm_sq_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hsum]
  ring

/-- The lightcone lift inverts projective lightcone projection on `X² = 0` when `X⁺ ≠ 0`. -/
theorem lightconeLift_lightconeProj {X : Vec15}
    (hnull : TauCeti.lorentzForm X X = 0) (hplus : lightconePlus X ≠ 0) :
    lightconeLift (lightconePlus X) (lightconeProj X) = X := by
  have hnull' : X.2 0 ^ 2 + (∑ μ : Fin 4, X.2 μ.succ ^ 2) - X.1 ^ 2 = 0 := by
    have h := hnull
    rw [lorentzForm_vec15_eq] at h
    simpa [pow_two] using h
  have hnorm : ‖lightconeProj X‖ ^ 2 = (X.1 - X.2 0) / lightconePlus X := by
    rw [vec4_norm_sq_eq_sum]
    simp only [lightconeProj_apply, div_pow, ← Finset.sum_div]
    have hsub : ∑ μ : Fin 4, X.2 μ.succ ^ 2 = (X.1 - X.2 0) * lightconePlus X := by
      rw [lightconePlus_def]; linarith
    rw [hsub]
    field_simp [hplus]
  refine Prod.ext ?_ (PiLp.ext fun k ↦ ?_)
  · simp only [lightconeLift_fst, hnorm]
    rw [lightconePlus_def] at hplus ⊢
    field_simp [hplus]; ring
  · cases k using Fin.cases with
    | zero =>
      simp only [lightconeLift_snd_zero, hnorm]
      rw [lightconePlus_def] at hplus ⊢
      field_simp [hplus]; ring
    | succ μ =>
      simp only [lightconeLift_snd_succ, lightconeProj_apply]
      exact mul_div_cancel₀ _ hplus

/-- Embedding-space Lorentz pairing of two lightcone lifts (`main.tex:241`). -/
theorem lorentzForm_lightconeLift_pair (Xp₁ Xp₂ : ℝ) (x₁ x₂ : Vec4) :
    -2 * TauCeti.lorentzForm (lightconeLift Xp₁ x₁) (lightconeLift Xp₂ x₂) =
      Xp₁ * Xp₂ * ‖x₁ - x₂‖ ^ 2 := by
  rw [lorentzForm_vec15_eq]
  simp only [lightconeLift_fst, lightconeLift_snd_zero, lightconeLift_snd_succ]
  have hinner : (∑ μ : Fin 4, (Xp₁ * x₁ μ) * (Xp₂ * x₂ μ)) = Xp₁ * Xp₂ * ⟪x₁, x₂⟫_ℝ := by
    rw [vec4_inner_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hinner, norm_sub_sq_real]
  ring

/-- Derivative of the projective lightcone map `x = X / X⁺` (`main.tex:236`). -/
theorem hasDerivAt_lightconeProj {X : ℝ → Vec15} {dX : Vec15} {t₀ : ℝ}
    (hd : HasDerivAt X dX t₀) (hplus : lightconePlus (X t₀) ≠ 0) :
    HasDerivAt (fun t ↦ lightconeProj (X t))
      (WithLp.toLp 2 (fun μ : Fin 4 ↦
        (dX.2 μ.succ * lightconePlus (X t₀) -
          (X t₀).2 μ.succ * lightconePlus dX) / lightconePlus (X t₀) ^ 2)) t₀ := by
  have hd_fst : HasDerivAt (fun t ↦ (X t).1) dX.1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t₀ hd
  have hd_snd : ∀ k : Fin 5, HasDerivAt (fun t ↦ (X t).2 k) (dX.2 k) t₀ := fun k ↦
    ((EuclideanSpace.proj k).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 5)))).hasFDerivAt.comp_hasDerivAt t₀ hd
  have hd_plus : HasDerivAt (fun t ↦ lightconePlus (X t)) (lightconePlus dX) t₀ := by
    have hfun : (fun t ↦ lightconePlus (X t)) = fun t ↦ (X t).2 0 + (X t).1 :=
      funext fun t ↦ lightconePlus_def (X t)
    rw [hfun, lightconePlus_def dX]
    convert (hd_snd 0).add hd_fst
  have hd_comp : ∀ μ : Fin 4, HasDerivAt (fun t ↦ lightconeProj (X t) μ)
      ((dX.2 μ.succ * lightconePlus (X t₀) -
        (X t₀).2 μ.succ * lightconePlus dX) / lightconePlus (X t₀) ^ 2) t₀ := fun μ ↦ by
    have hfun : (fun t ↦ lightconeProj (X t) μ) = fun t ↦ (X t).2 μ.succ / lightconePlus (X t) :=
      funext fun t ↦ lightconeProj_apply (X t) μ
    rw [hfun]
    exact (hd_snd μ.succ).fun_div hd_plus hplus
  exact (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t₀ (hasDerivAt_pi.mpr hd_comp)

private lemma hasDerivAt_lorentzForm_pair {X Y : ℝ → Vec15} {dX dY : Vec15} {t₀ : ℝ}
    (hX : HasDerivAt X dX t₀) (hY : HasDerivAt Y dY t₀) :
    HasDerivAt (fun t ↦ TauCeti.lorentzForm (X t) (Y t))
      (TauCeti.lorentzForm dX (Y t₀) + TauCeti.lorentzForm (X t₀) dY) t₀ := by
  have hX1 : HasDerivAt (fun t ↦ (X t).1) dX.1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t₀ hX
  have hY1 : HasDerivAt (fun t ↦ (Y t).1) dY.1 t₀ :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t₀ hY
  have h1 : HasDerivAt (fun t ↦ (X t).1 * (Y t).1) (dX.1 * (Y t₀).1 + (X t₀).1 * dY.1) t₀ := by
    convert hX1.mul hY1
  have hX2 : HasDerivAt (fun t ↦ (X t).2) dX.2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t₀ hX
  have hY2 : HasDerivAt (fun t ↦ (Y t).2) dY.2 t₀ :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t₀ hY
  have h2 : HasDerivAt (fun t ↦ ⟪(X t).2, (Y t).2⟫_ℝ)
      (⟪dX.2, (Y t₀).2⟫_ℝ + ⟪(X t₀).2, dY.2⟫_ℝ) t₀ := by
    convert (hX2.inner ℝ hY2).congr_deriv (add_comm _ _)
  have hfun : (fun t ↦ TauCeti.lorentzForm (X t) (Y t)) =
      fun t ↦ ⟪(X t).2, (Y t).2⟫_ℝ - (X t).1 * (Y t).1 :=
    funext fun t ↦ TauCeti.lorentzForm_apply (X t) (Y t)
  have hv : ⟪dX.2, (Y t₀).2⟫_ℝ + ⟪(X t₀).2, dY.2⟫_ℝ - (dX.1 * (Y t₀).1 + (X t₀).1 * dY.1) =
      TauCeti.lorentzForm dX (Y t₀) + TauCeti.lorentzForm (X t₀) dY := by
    rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]; ring
  have hsub : HasDerivAt (fun t ↦ ⟪(X t).2, (Y t).2⟫_ℝ - (X t).1 * (Y t).1)
      (TauCeti.lorentzForm dX (Y t₀) + TauCeti.lorentzForm (X t₀) dY) t₀ := by
    convert (h2.sub h1).congr_deriv hv
  rwa [hfun]

private lemma hasDerivAt_lorentzForm_self {X : ℝ → Vec15} {dX : Vec15} {t₀ : ℝ}
    (hX : HasDerivAt X dX t₀) :
    HasDerivAt (fun t ↦ TauCeti.lorentzForm (X t) (X t))
      (2 * TauCeti.lorentzForm (X t₀) dX) t₀ := by
  refine (hasDerivAt_lorentzForm_pair hX hX).congr_deriv ?_
  rw [TauCeti.lorentzForm_comm dX (X t₀)]; ring

/-- Along a null curve `X² = 0` with `X⁺ ≠ 0`, `Ẋ² = (X⁺)² ‖ẋ‖²` (`main.tex:236, 240`). -/
theorem lorentzForm_deriv_lightcone {X : ℝ → Vec15} {dX : Vec15} {t₀ : ℝ}
    (hnull : ∀ t, TauCeti.lorentzForm (X t) (X t) = 0)
    (hplus : lightconePlus (X t₀) ≠ 0) (hd : HasDerivAt X dX t₀) :
    TauCeti.lorentzForm dX dX =
      lightconePlus (X t₀) ^ 2 * ‖deriv (fun t ↦ lightconeProj (X t)) t₀‖ ^ 2 := by
  have horth : TauCeti.lorentzForm (X t₀) dX = 0 := by
    have h0 : HasDerivAt (fun t ↦ TauCeti.lorentzForm (X t) (X t)) 0 t₀ := by
      simpa [hnull] using hasDerivAt_const t₀ (0 : ℝ)
    linarith [(hasDerivAt_lorentzForm_self hd).unique h0]
  rw [(hasDerivAt_lightconeProj hd hplus).deriv]
  set Xp := lightconePlus (X t₀)
  set x := lightconeProj (X t₀)
  set dx : Vec4 := WithLp.toLp 2 (fun μ : Fin 4 ↦
    (dX.2 μ.succ * Xp - (X t₀).2 μ.succ * lightconePlus dX) / Xp ^ 2)
  have hXeq : X t₀ = lightconeLift Xp x := (lightconeLift_lightconeProj (hnull t₀) hplus).symm
  have hXμ : ∀ μ : Fin 4, (X t₀).2 μ.succ = Xp * x μ := fun μ ↦ by
    simpa [lightconeLift_snd_succ] using congrArg (fun V : Vec15 ↦ V.2 μ.succ) hXeq
  have hsucc : ∀ μ : Fin 4, dX.2 μ.succ = lightconePlus dX * x μ + Xp * dx μ := fun μ ↦ by
    have hdx : dx μ = (dX.2 μ.succ * Xp - (X t₀).2 μ.succ * lightconePlus dX) / Xp ^ 2 := rfl
    rw [hdx, hXμ]; field_simp [hplus]; ring
  have hXfst : (X t₀).1 = Xp / 2 * (1 + ‖x‖ ^ 2) := by
    simpa [lightconeLift_fst] using congrArg Prod.fst hXeq
  have hXsnd0 : (X t₀).2 0 = Xp / 2 * (1 - ‖x‖ ^ 2) := by
    simpa [lightconeLift_snd_zero] using congrArg (fun V : Vec15 ↦ V.2 0) hXeq
  have horth' : Xp / 2 * ((1 - ‖x‖ ^ 2) * dX.2 0 - (1 + ‖x‖ ^ 2) * dX.1) +
      Xp * (lightconePlus dX * ‖x‖ ^ 2 + Xp * ⟪x, dx⟫_ℝ) = 0 := by
    have h := horth
    rw [lorentzForm_vec15_eq, hXfst, hXsnd0] at h
    have hsum : (∑ μ : Fin 4, (X t₀).2 μ.succ * dX.2 μ.succ) =
        Xp * (lightconePlus dX * ‖x‖ ^ 2 + Xp * ⟪x, dx⟫_ℝ) := by
      simp_rw [hXμ, hsucc]
      rw [vec4_norm_sq_eq_sum, vec4_inner_eq_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [hsum] at h; linarith
  have hplus_dX : dX.2 0 + dX.1 = lightconePlus dX := (lightconePlus_def dX).symm
  have hdiff0 : dX.2 0 - dX.1 = -(‖x‖ ^ 2 * lightconePlus dX + 2 * Xp * ⟪x, dx⟫_ℝ) := by
    have hprod0 : Xp * ((dX.2 0 - dX.1) + (‖x‖ ^ 2 * lightconePlus dX + 2 * Xp * ⟪x, dx⟫_ℝ)) =
        0 := by
      rw [← hplus_dX] at horth' ⊢; linarith
    rcases mul_eq_zero.mp hprod0 with hXp0 | hrem
    · exact absurd hXp0 hplus
    · linarith
  have hsum_sq : (∑ μ : Fin 4, dX.2 μ.succ * dX.2 μ.succ) =
      lightconePlus dX ^ 2 * ‖x‖ ^ 2 + 2 * lightconePlus dX * Xp * ⟪x, dx⟫_ℝ +
        Xp ^ 2 * ‖dx‖ ^ 2 := by
    simp_rw [hsucc]
    rw [vec4_norm_sq_eq_sum, vec4_norm_sq_eq_sum, vec4_inner_eq_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [lorentzForm_vec15_eq, hsum_sq]
  have hsub : dX.2 0 * dX.2 0 - dX.1 * dX.1 =
      lightconePlus dX * -(‖x‖ ^ 2 * lightconePlus dX + 2 * Xp * ⟪x, dx⟫_ℝ) := by
    rw [← hdiff0, ← hplus_dX]; ring
  linear_combination hsub

/-- Equivalence of the 6D uplifted and 4D Nambu-Goto fishchain Lagrangians (`\label{Lup}`). -/
theorem nambuGotoLagrangian6D_eq_nambuGotoLagrangian4D (J : ℕ) [NeZero J] (xi : ℝ)
    {X : Fin J → ℝ → Vec15} {t₀ : ℝ}
    (hnull : ∀ i t, TauCeti.lorentzForm (X i t) (X i t) = 0)
    (hplus : ∀ i, lightconePlus (X i t₀) ≠ 0)
    (hdiff : ∀ i, DifferentiableAt ℝ (X i) t₀) :
    xi * nambuGotoLagrangian6D J (fun i ↦ X i t₀) (fun i ↦ deriv (X i) t₀) =
      nambuGotoLagrangian4D J xi (fun i ↦ lightconeProj (X i t₀))
        (fun i ↦ deriv (fun t ↦ lightconeProj (X i t)) t₀) := by
  rw [nambuGotoLagrangian6D_def, nambuGotoLagrangian4D_def]
  have hterm : ∀ i : Fin J,
      TauCeti.lorentzForm (deriv (X i) t₀) (deriv (X i) t₀) /
        (-2 * TauCeti.lorentzForm (X i t₀) (X (i + 1) t₀)) =
      (lightconePlus (X i t₀) / lightconePlus (X (i + 1) t₀)) *
        (‖deriv (fun t ↦ lightconeProj (X i t)) t₀‖ ^ 2 /
          ‖lightconeProj (X i t₀) - lightconeProj (X (i + 1) t₀)‖ ^ 2) := fun i ↦ by
    have hV := lorentzForm_deriv_lightcone (hnull i) (hplus i) (hdiff i).hasDerivAt
    have hX1 := (lightconeLift_lightconeProj (hnull i t₀) (hplus i)).symm
    have hX2 := (lightconeLift_lightconeProj (hnull (i + 1) t₀) (hplus (i + 1))).symm
    have hpair : -2 * TauCeti.lorentzForm (X i t₀) (X (i + 1) t₀) =
        lightconePlus (X i t₀) * lightconePlus (X (i + 1) t₀) *
          ‖lightconeProj (X i t₀) - lightconeProj (X (i + 1) t₀)‖ ^ 2 := by
      conv_lhs => rw [hX1, hX2]
      exact lorentzForm_lightconeLift_pair _ _ _ _
    rw [hV, hpair]
    by_cases hd : ‖lightconeProj (X i t₀) - lightconeProj (X (i + 1) t₀)‖ ^ 2 = 0
    · simp [hd]
    · field_simp [hplus i, hplus (i + 1), hd]
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hshift : ∏ i : Fin J, lightconePlus (X (i + 1) t₀) =
      ∏ i : Fin J, lightconePlus (X i t₀) :=
    Finset.prod_equiv (Equiv.addRight (1 : Fin J)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hne : (∏ i : Fin J, lightconePlus (X i t₀)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hplus i
  have hcancel : (∏ i : Fin J, lightconePlus (X i t₀) / lightconePlus (X (i + 1) t₀)) = 1 := by
    rw [Finset.prod_div_distrib, hshift, div_self hne]
  rw [hcancel, one_mul]; ring

/-! ### 2. Disentangled auxiliary Lagrangian: symmetries and extremization -/

/-- Manifest `SO(1,5)` / Lorentz invariance of `auxLagrangian6D` (`main.tex:255`). -/
theorem auxLagrangian6D_lorentz_invariant (J : ℕ) [NeZero J] (Λ : Vec15 →ₗ[ℝ] Vec15)
    (hΛ : ∀ u v : Vec15, TauCeti.lorentzForm (Λ u) (Λ v) = TauCeti.lorentzForm u v)
    (X V : Fin J → Vec15) (alpha : Fin J → ℝ) (gamma : ℝ) (eta : Fin J → ℝ) :
    auxLagrangian6D J (fun i ↦ Λ (X i)) (fun i ↦ Λ (V i)) alpha gamma eta =
      auxLagrangian6D J X V alpha gamma eta := by
  simp only [auxLagrangian6D_def, hΛ]

/-- Time-dependent local rescaling symmetry of `auxLagrangian6D` on the lightcone
(`main.tex:255`). -/
theorem auxLagrangian6D_rescaling_invariant (J : ℕ) [NeZero J]
    {X V : Fin J → Vec15} {alpha eta g dg : Fin J → ℝ} {gamma : ℝ}
    (hg : ∀ i, 0 < g i)
    (hnull : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (horth : ∀ i, TauCeti.lorentzForm (X i) (V i) = 0)
    (hpos : ∀ i, 0 ≤ -TauCeti.lorentzForm (X i) (X (i + 1))) :
    auxLagrangian6D J (fun i ↦ g i • X i) (fun i ↦ g i • V i + dg i • X i)
        (fun i ↦ g i ^ 2 * alpha i)
        (gamma * (∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ)))
        (fun i ↦ (g i ^ 2)⁻¹ * eta i) =
      auxLagrangian6D J X V alpha gamma eta ∧
      (∏ i : Fin J, alpha i = gamma ^ J →
        ∏ i : Fin J, g i ^ 2 * alpha i =
          (gamma * (∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ))) ^ J) := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hGnn : 0 ≤ ∏ k : Fin J, g k ^ 2 := Finset.prod_nonneg fun k _ ↦ sq_nonneg (g k)
  have hGpos : 0 < ∏ k : Fin J, g k ^ 2 := Finset.prod_pos fun k _ ↦ sq_pos_of_pos (hg k)
  constructor
  · have hV : ∀ i, TauCeti.lorentzForm (g i • V i + dg i • X i) (g i • V i + dg i • X i) /
        (2 * (g i ^ 2 * alpha i)) = TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) := fun i ↦ by
      have hl : TauCeti.lorentzForm (g i • V i + dg i • X i) (g i • V i + dg i • X i) =
          g i ^ 2 * TauCeti.lorentzForm (V i) (V i) := by
        rw [lorentzForm_add_left, lorentzForm_add_right, lorentzForm_add_right]
        simp only [lorentzForm_smul_left, lorentzForm_smul_right, hnull i, horth i,
          TauCeti.lorentzForm_comm (V i) (X i)]
        ring
      rw [hl]
      by_cases ha : alpha i = 0
      · simp [ha]
      · field_simp [(hg i).ne', ha]
    have hXnull : ∀ i, TauCeti.lorentzForm (g i • X i) (g i • X i) = 0 := fun i ↦ by
      rw [lorentzForm_smul_left, lorentzForm_smul_right, hnull i]; ring
    have hpot : (∏ k : Fin J,
        (-TauCeti.lorentzForm (g k • X k) (g (k + 1) • X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))) =
        (∏ k : Fin J, g k ^ 2) ^ (-(1 : ℝ) / (J : ℝ)) *
          ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
      have hfac : ∀ k : Fin J,
          (-TauCeti.lorentzForm (g k • X k) (g (k + 1) • X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) =
            (g k * g (k + 1)) ^ (-(1 : ℝ) / (J : ℝ)) *
              (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := fun k ↦ by
        have hlin : -TauCeti.lorentzForm (g k • X k) (g (k + 1) • X (k + 1)) =
            (g k * g (k + 1)) * (-TauCeti.lorentzForm (X k) (X (k + 1))) := by
          rw [lorentzForm_smul_left, lorentzForm_smul_right]; ring
        rw [hlin, Real.mul_rpow (mul_pos (hg k) (hg (k + 1))).le (hpos k)]
      simp_rw [hfac, Finset.prod_mul_distrib]
      congr 1
      have hsplit : ∀ k : Fin J, (g k * g (k + 1)) ^ (-(1 : ℝ) / (J : ℝ)) =
          g k ^ (-(1 : ℝ) / (J : ℝ)) * g (k + 1) ^ (-(1 : ℝ) / (J : ℝ)) := fun k ↦
        Real.mul_rpow (hg k).le (hg (k + 1)).le
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hshift : ∏ k : Fin J, g (k + 1) ^ (-(1 : ℝ) / (J : ℝ)) =
          ∏ k : Fin J, g k ^ (-(1 : ℝ) / (J : ℝ)) :=
        Finset.prod_equiv (Equiv.addRight (1 : Fin J)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      rw [hshift, ← Finset.prod_mul_distrib]
      have hrpow_sq : ∀ k : Fin J,
          g k ^ (-(1 : ℝ) / (J : ℝ)) * g k ^ (-(1 : ℝ) / (J : ℝ)) =
            (g k ^ 2) ^ (-(1 : ℝ) / (J : ℝ)) := fun k ↦ by
        rw [← Real.rpow_add (hg k), ← Real.rpow_natCast (g k) 2, ← Real.rpow_mul (hg k).le]
        congr 1; ring
      simp_rw [hrpow_sq]
      rw [← real_finset_prod_rpow Finset.univ _ fun k _ ↦ sq_nonneg (g k)]
    simp only [auxLagrangian6D_def, hV, hXnull, mul_zero, hnull]
    rw [hpot]
    have hgprod :
        gamma * (∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ)) *
          ((∏ k : Fin J, g k ^ 2) ^ (-(1 : ℝ) / (J : ℝ)) *
            ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))) =
          gamma * ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
      have hexp : (1 : ℝ) / (J : ℝ) + -(1 : ℝ) / (J : ℝ) = 0 := by ring
      calc _ = gamma * ((∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ)) *
              (∏ k : Fin J, g k ^ 2) ^ (-(1 : ℝ) / (J : ℝ))) *
              ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
            ring
        _ = gamma * (∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ) + -(1 : ℝ) / (J : ℝ)) *
              ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
            rw [← Real.rpow_add hGpos]
        _ = _ := by rw [hexp, Real.rpow_zero, mul_one]
    simp_rw [hgprod]
  · intro hcons
    rw [Finset.prod_mul_distrib, hcons, mul_pow,
      ← Real.rpow_natCast ((∏ k : Fin J, g k ^ 2) ^ ((1 : ℝ) / (J : ℝ))) J,
      ← Real.rpow_mul hGnn, one_div_mul_cancel hJ, Real.rpow_one]
    ring

/-- Time-reparametrization scaling of `auxLagrangian6D` (`main.tex:256`). -/
theorem auxLagrangian6D_timeReparam (J : ℕ) [NeZero J] {f' : ℝ} (hf' : 0 < f')
    (X V : Fin J → Vec15) (alpha : Fin J → ℝ) (gamma : ℝ) (eta : Fin J → ℝ) :
    auxLagrangian6D J X (fun i ↦ f'⁻¹ • V i) (fun i ↦ f'⁻¹ * alpha i) (f'⁻¹ * gamma)
        (fun i ↦ f'⁻¹ * eta i) =
      f'⁻¹ * auxLagrangian6D J X V alpha gamma eta := by
  simp only [auxLagrangian6D_def, lorentzForm_smul_left, lorentzForm_smul_right,
    mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases ha : alpha i = 0
  · simp [ha]; ring
  · field_simp [hf'.ne', ha]

/-- Cyclic translation invariance along the fishchain (`main.tex:256`). -/
theorem auxLagrangian6D_cyclic_shift (J : ℕ) [NeZero J]
    (X V : Fin J → Vec15) (alpha : Fin J → ℝ) (gamma : ℝ) (eta : Fin J → ℝ) :
    auxLagrangian6D J (fun i ↦ X (i + 1)) (fun i ↦ V (i + 1)) (fun i ↦ alpha (i + 1))
        gamma (fun i ↦ eta (i + 1)) =
      auxLagrangian6D J X V alpha gamma eta := by
  simp only [auxLagrangian6D_def]
  have hpot : (∏ k : Fin J,
      (-TauCeti.lorentzForm (X (k + 1)) (X (k + 1 + 1))) ^ (-(1 : ℝ) / (J : ℝ))) =
      ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) :=
    Finset.prod_equiv (Equiv.addRight (1 : Fin J)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  rw [hpot]
  congr 1
  exact Finset.sum_equiv (Equiv.addRight (1 : Fin J)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma nambuGotoLagrangian6D_amgm_bound (J : ℕ) [NeZero J]
    {X V : Fin J → Vec15} {alpha : Fin J → ℝ} {gamma : ℝ}
    (ha : ∀ i, 0 < alpha i) (hg : 0 < gamma) (hcons : ∏ i : Fin J, alpha i = gamma ^ J)
    (hV : ∀ i, 0 ≤ TauCeti.lorentzForm (V i) (V i))
    (hX : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1))) :
    nambuGotoLagrangian6D J X V ≤
      (∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) +
        (J : ℝ) * gamma *
          ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J)
  have hJne : (J : ℝ) ≠ 0 := hJpos.ne'
  set P : ℝ := ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))
  have hPpos : 0 < P := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hX k) _
  have hwsum : ∑ _i : Fin J, (1 : ℝ) / (J : ℝ) = 1 := by simp [Finset.sum_const, nsmul_eq_mul, hJne]
  have hAnneg : ∀ i : Fin J, 0 ≤ TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) := fun i ↦
    div_nonneg (hV i) (mul_pos two_pos (ha i)).le
  have hamgm1 := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin J ↦ (1 : ℝ) / (J : ℝ))
    (fun i ↦ TauCeti.lorentzForm (V i) (V i) / (2 * alpha i))
    (fun _ _ ↦ div_nonneg zero_le_one hJpos.le) hwsum (fun i _ ↦ hAnneg i)
  have hstep1 : (J : ℝ) *
      (∏ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) ^ ((1 : ℝ) / (J : ℝ))) ≤
      ∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) := by
    calc _ ≤ (J : ℝ) * ∑ i : Fin J,
            (1 : ℝ) / (J : ℝ) * (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) :=
          mul_le_mul_of_nonneg_left hamgm1 hJpos.le
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hJne]
  have hamgm2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1 : ℝ) / 2) (w₂ := (1 : ℝ) / 2)
    (p₁ := ∏ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) ^ ((1 : ℝ) / (J : ℝ)))
    (p₂ := gamma * P) (by norm_num) (by norm_num)
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hAnneg i) _) (mul_pos hg hPpos).le (by norm_num)
  have hVprod_nn : 0 ≤ ∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) :=
    Finset.prod_nonneg fun i _ ↦ hAnneg i
  have hXprod_pos : 0 < ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) :=
    Finset.prod_pos fun k _ ↦ hX k
  have hprod_id :
      (∏ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) ^ ((1 : ℝ) / (J : ℝ))) ^
          ((1 : ℝ) / 2) * (gamma * P) ^ ((1 : ℝ) / 2) =
      (∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
        (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) ^ ((1 : ℝ) / (2 * (J : ℝ))) := by
    rw [← real_finset_prod_rpow Finset.univ _ (fun i _ ↦ hAnneg i), ← Real.rpow_mul hVprod_nn]
    have hPpow : P = (∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1)))) ^
        (-(1 : ℝ) / (J : ℝ)) := by
      simp only [P]; rw [← real_finset_prod_rpow Finset.univ _ fun k _ ↦ (hX k).le]
    have hgammapow : (gamma * P) ^ ((1 : ℝ) / 2) =
        (gamma ^ J * (∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))))⁻¹) ^
          ((1 : ℝ) / (2 * (J : ℝ))) := by
      have hinner : gamma * P =
          (gamma ^ J * (∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))))⁻¹) ^
            ((1 : ℝ) / (J : ℝ)) := by
        rw [Real.mul_rpow (pow_nonneg hg.le J) (inv_nonneg.mpr hXprod_pos.le),
          ← Real.rpow_natCast gamma J, ← Real.rpow_mul hg.le, mul_one_div_cancel hJne,
          Real.rpow_one, Real.inv_rpow hXprod_pos.le, ← Real.rpow_neg hXprod_pos.le,
          ← neg_div, ← hPpow]
      rw [hinner, ← Real.rpow_mul (mul_nonneg (pow_nonneg hg.le J) (inv_nonneg.mpr hXprod_pos.le))]
      congr 1; ring
    rw [hgammapow]
    have hexp : (1 : ℝ) / (J : ℝ) * ((1 : ℝ) / 2) = (1 : ℝ) / (2 * (J : ℝ)) := by ring
    rw [hexp, ← Real.mul_rpow hVprod_nn
      (mul_nonneg (pow_nonneg hg.le J) (inv_nonneg.mpr hXprod_pos.le))]
    congr 1
    have h2prod : (∏ i : Fin J, (2 * alpha i)) = 2 ^ J * ∏ i : Fin J, alpha i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hneg2 : (∏ i : Fin J, (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) =
        2 ^ J * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) := by
      have hrew : ∀ i : Fin J, -2 * TauCeti.lorentzForm (X i) (X (i + 1)) =
          2 * (-TauCeti.lorentzForm (X i) (X (i + 1))) := fun _ ↦ by ring
      simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    rw [Finset.prod_div_distrib, h2prod, hcons, Finset.prod_div_distrib, hneg2]
    field_simp [pow_ne_zero J two_ne_zero, pow_ne_zero J hg.ne', hXprod_pos.ne']
  rw [nambuGotoLagrangian6D_def, ← hprod_id]
  have hstep2 := mul_le_mul_of_nonneg_left hamgm2 (mul_pos two_pos hJpos).le
  linarith

private lemma auxLagrangian6D_extremum_neg_val (J : ℕ) [NeZero J]
    {X V : Fin J → Vec15} {eta : Fin J → ℝ}
    (hnull : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hVpos : ∀ i, 0 < TauCeti.lorentzForm (V i) (V i))
    (hX : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1))) :
    ∃ (alpha : Fin J → ℝ) (gamma : ℝ),
      (∀ i, alpha i < 0) ∧ gamma < 0 ∧ ∏ i : Fin J, alpha i = gamma ^ J ∧
        auxLagrangian6D J X V alpha gamma eta = nambuGotoLagrangian6D J X V := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  set P : ℝ := ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))
  have hPpos : 0 < P := Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hX k) _
  have hrat_pos : ∀ i : Fin J,
      0 < TauCeti.lorentzForm (V i) (V i) / (-2 * TauCeti.lorentzForm (X i) (X (i + 1))) :=
    fun i ↦ div_pos (hVpos i) (by linarith [hX i])
  set u : ℝ :=
    (∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
      (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) ^ ((1 : ℝ) / (2 * (J : ℝ)))
  have hupos : 0 < u := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ hrat_pos i) _
  refine ⟨fun i ↦ -(TauCeti.lorentzForm (V i) (V i) / (2 * u)), -(u / P),
    fun i ↦ neg_lt_zero.mpr (div_pos (hVpos i) (mul_pos two_pos hupos)),
    neg_lt_zero.mpr (div_pos hupos hPpos), ?_, ?_⟩
  · have hprod : (∏ i : Fin J, (TauCeti.lorentzForm (V i) (V i) / (2 * u))) = (u / P) ^ J := by
      have hu2J : u ^ (2 * J) = ∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
            (-2 * TauCeti.lorentzForm (X i) (X (i + 1))) := by
        rw [← Real.rpow_natCast u (2 * J),
          ← Real.rpow_mul (Finset.prod_pos fun i _ ↦ hrat_pos i).le,
          Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel (by positivity), Real.rpow_one]
      have hP_J : P ^ J = (∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))))⁻¹ := by
        have hXp : 0 < ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) :=
          Finset.prod_pos fun k _ ↦ hX k
        have hPeq : P = (∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1)))) ^
            (-(1 : ℝ) / (J : ℝ)) := by
          simp only [P]; rw [← real_finset_prod_rpow Finset.univ _ fun k _ ↦ (hX k).le]
        rw [hPeq, ← Real.rpow_natCast _ J, ← Real.rpow_mul hXp.le, neg_div, neg_mul,
          one_div_mul_cancel hJne, Real.rpow_neg hXp.le, Real.rpow_one]
      have hneg2 : (∏ i : Fin J, (-2 * TauCeti.lorentzForm (X i) (X (i + 1)))) =
          2 ^ J * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1))) := by
        have hrew : ∀ i : Fin J, -2 * TauCeti.lorentzForm (X i) (X (i + 1)) =
            2 * (-TauCeti.lorentzForm (X i) (X (i + 1))) := fun _ ↦ by ring
        simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin, mul_pow, div_pow, hP_J]
      have hVprod_eq : ∏ i : Fin J, TauCeti.lorentzForm (V i) (V i) =
          u ^ (2 * J) * (2 ^ J * ∏ i : Fin J, (-TauCeti.lorentzForm (X i) (X (i + 1)))) := by
        rw [hu2J, Finset.prod_div_distrib, hneg2]
        exact (div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero J two_ne_zero)
          (Finset.prod_pos fun i _ ↦ hX i).ne')).symm
      rw [hVprod_eq, show u ^ (2 * J) = (u ^ J) ^ 2 by ring]
      field_simp [pow_ne_zero J two_ne_zero, pow_ne_zero J hupos.ne',
        (Finset.prod_pos fun i _ ↦ hX i).ne']
    rw [Finset.prod_neg, Finset.card_fin, hprod, neg_eq_neg_one_mul (u / P), mul_pow]
  · simp only [auxLagrangian6D_def, hnull, mul_zero, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hterm : ∀ i : Fin J,
        TauCeti.lorentzForm (V i) (V i) / (2 * -(TauCeti.lorentzForm (V i) (V i) / (2 * u))) =
          -u := fun i ↦ by
      have hVne : TauCeti.lorentzForm (V i) (V i) ≠ 0 := (hVpos i).ne'
      field_simp [hVne, hupos.ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hPdef : ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) =
        P := rfl
    rw [hPdef, nambuGotoLagrangian6D_def]
    change -(↑J * -u + ↑J * (-(u / P) * P)) = 2 * ↑J * u
    field_simp [hPpos.ne']; ring

/-- On the negative multiplier branch (`α_i < 0`, `γ < 0`, `∏ α_i = γ^J`), `auxLagrangian6D`
bounds `nambuGotoLagrangian6D` from above and attains it at the extremum (`main.tex:254`). -/
theorem auxLagrangian6D_extremum_neg (J : ℕ) [NeZero J]
    {X V : Fin J → Vec15} {eta : Fin J → ℝ}
    (hnull : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hV : ∀ i, 0 ≤ TauCeti.lorentzForm (V i) (V i))
    (hX : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1))) :
    (∀ (alpha : Fin J → ℝ) (gamma : ℝ),
        (∀ i, alpha i < 0) → gamma < 0 → ∏ i : Fin J, alpha i = gamma ^ J →
        nambuGotoLagrangian6D J X V ≤ auxLagrangian6D J X V alpha gamma eta) ∧
      ((∀ i, 0 < TauCeti.lorentzForm (V i) (V i)) →
        ∃ (alpha : Fin J → ℝ) (gamma : ℝ),
          (∀ i, alpha i < 0) ∧ gamma < 0 ∧ ∏ i : Fin J, alpha i = gamma ^ J ∧
            auxLagrangian6D J X V alpha gamma eta = nambuGotoLagrangian6D J X V) := by
  refine ⟨fun alpha gamma ha hg hcons ↦ ?_, fun hVpos ↦
    auxLagrangian6D_extremum_neg_val J hnull hVpos hX⟩
  have hcons' : ∏ i : Fin J, (-alpha i) = (-gamma) ^ J := by
    rw [Finset.prod_neg, Finset.card_fin, hcons, neg_eq_neg_one_mul gamma, mul_pow]
  have hbound := nambuGotoLagrangian6D_amgm_bound J
    (fun i ↦ neg_pos.mpr (ha i)) (neg_pos.mpr hg) hcons' hV hX
  have haux : auxLagrangian6D J X V alpha gamma eta =
      (∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * (-alpha i))) +
        (J : ℝ) * (-gamma) *
          ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) := by
    simp only [auxLagrangian6D_def, hnull, mul_zero, add_zero, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, neg_add]
    have hsum_eq : -∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) =
        ∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * (-alpha i)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]; ring
  linarith

/-- On the positive multiplier branch (`α_i > 0`, `γ > 0`, `∏ α_i = γ^J`), `auxLagrangian6D`
bounds `-nambuGotoLagrangian6D` from below and attains it at the extremum (`main.tex:254`). -/
theorem auxLagrangian6D_extremum_pos (J : ℕ) [NeZero J]
    {X V : Fin J → Vec15} {eta : Fin J → ℝ}
    (hnull : ∀ i, TauCeti.lorentzForm (X i) (X i) = 0)
    (hV : ∀ i, 0 ≤ TauCeti.lorentzForm (V i) (V i))
    (hX : ∀ i, 0 < -TauCeti.lorentzForm (X i) (X (i + 1))) :
    (∀ (alpha : Fin J → ℝ) (gamma : ℝ),
        (∀ i, 0 < alpha i) → 0 < gamma → ∏ i : Fin J, alpha i = gamma ^ J →
        auxLagrangian6D J X V alpha gamma eta ≤ -nambuGotoLagrangian6D J X V) ∧
      ((∀ i, 0 < TauCeti.lorentzForm (V i) (V i)) →
        ∃ (alpha : Fin J → ℝ) (gamma : ℝ),
          (∀ i, 0 < alpha i) ∧ 0 < gamma ∧ ∏ i : Fin J, alpha i = gamma ^ J ∧
            auxLagrangian6D J X V alpha gamma eta = -nambuGotoLagrangian6D J X V) := by
  constructor
  · intro alpha gamma ha hg hcons
    have hbound := nambuGotoLagrangian6D_amgm_bound J ha hg hcons hV hX
    have haux : auxLagrangian6D J X V alpha gamma eta =
        -((∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i)) +
          (J : ℝ) * gamma *
            ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))) := by
      simp only [auxLagrangian6D_def, hnull, mul_zero, add_zero, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    linarith
  · intro hVpos
    obtain ⟨alpha, gamma, ha, hg, hcons, heq⟩ := auxLagrangian6D_extremum_neg_val J hnull hVpos hX
    refine ⟨fun i ↦ -alpha i, -gamma, fun i ↦ neg_pos.mpr (ha i), neg_pos.mpr hg,
      by rw [Finset.prod_neg, Finset.card_fin, hcons, neg_eq_neg_one_mul gamma, mul_pow], ?_⟩
    have hrel : auxLagrangian6D J X V (fun i ↦ -alpha i) (-gamma) eta =
        -auxLagrangian6D J X V alpha gamma eta := by
      simp only [auxLagrangian6D_def, hnull, mul_zero, add_zero, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hsum_neg : ∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * -alpha i) =
          -∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) / (2 * alpha i) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum_neg]; ring
    rw [hrel, heq]

/-- Stationarity of `auxLagrangian6D` with respect to `α_k` at `α_i = 1, γ = 1` gives the
Virasoro constraint `V_k² = fishchainPotential X` (`\label{Virasoro}`, `main.tex:257-259`). -/
theorem auxLagrangian6D_virasoro_gauge (J : ℕ) [NeZero J]
    (X V : Fin J → Vec15) (eta : Fin J → ℝ) (k : Fin J) :
    HasDerivAt
      (fun a : ℝ ↦ auxLagrangian6D J X V (Function.update (fun _ ↦ (1 : ℝ)) k a)
        ((∏ j : Fin J, Function.update (fun _ ↦ (1 : ℝ)) k a j) ^ ((1 : ℝ) / (J : ℝ))) eta)
      ((TauCeti.lorentzForm (V k) (V k) - fishchainPotential X) / 2) 1 := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  set P : ℝ := ∏ m : Fin J, (-TauCeti.lorentzForm (X m) (X (m + 1))) ^ (-(1 : ℝ) / (J : ℝ))
  have heq : (fun a : ℝ ↦ auxLagrangian6D J X V (Function.update (fun _ ↦ (1 : ℝ)) k a)
      ((∏ j : Fin J, Function.update (fun _ ↦ (1 : ℝ)) k a j) ^ ((1 : ℝ) / (J : ℝ))) eta) =
      fun a : ℝ ↦ -(TauCeti.lorentzForm (V k) (V k) / (2 * a) +
        (∑ i ∈ Finset.univ.erase k, TauCeti.lorentzForm (V i) (V i) / 2) +
        (∑ i : Fin J, eta i * TauCeti.lorentzForm (X i) (X i)) +
        (J : ℝ) * a ^ ((1 : ℝ) / (J : ℝ)) * P) := by
    ext a
    have hprod_upd : ∏ j : Fin J, Function.update (fun _ ↦ (1 : ℝ)) k a j = a := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self,
        Finset.prod_eq_one fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _,
        mul_one]
    have hsum_V : ∑ i : Fin J, TauCeti.lorentzForm (V i) (V i) /
          (2 * Function.update (fun _ ↦ (1 : ℝ)) k a i) =
        TauCeti.lorentzForm (V k) (V k) / (2 * a) +
          ∑ i ∈ Finset.univ.erase k, TauCeti.lorentzForm (V i) (V i) / 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), mul_one]
    simp only [auxLagrangian6D_def, hprod_upd, Finset.sum_add_distrib, hsum_V, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hP : ∏ m : Fin J, (-TauCeti.lorentzForm (X m) (X (m + 1))) ^ (-(1 : ℝ) / (J : ℝ)) = P :=
      rfl
    rw [hP]; ring
  rw [heq]
  have hd1 : HasDerivAt (fun a : ℝ ↦ TauCeti.lorentzForm (V k) (V k) / (2 * a))
      (-(TauCeti.lorentzForm (V k) (V k) / 2)) 1 := by
    have hdiv : (fun a : ℝ ↦ TauCeti.lorentzForm (V k) (V k) / (2 * a)) =
        fun a : ℝ ↦ (TauCeti.lorentzForm (V k) (V k) / 2) * a⁻¹ := by ext a; ring
    rw [hdiv]
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul
      (TauCeti.lorentzForm (V k) (V k) / 2)
  have hd2 : HasDerivAt (fun a : ℝ ↦ (J : ℝ) * a ^ ((1 : ℝ) / (J : ℝ)) * P) P 1 := by
    have hrpow : HasDerivAt (fun a : ℝ ↦ a ^ ((1 : ℝ) / (J : ℝ))) ((1 : ℝ) / (J : ℝ)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)
    refine ((hrpow.const_mul (J : ℝ)).mul_const P).congr_deriv ?_
    field_simp [hJne]
  have hsum : HasDerivAt
      (fun a : ℝ ↦ TauCeti.lorentzForm (V k) (V k) / (2 * a) +
        (∑ i ∈ Finset.univ.erase k, TauCeti.lorentzForm (V i) (V i) / 2) +
        (∑ i : Fin J, eta i * TauCeti.lorentzForm (X i) (X i)) +
        (J : ℝ) * a ^ ((1 : ℝ) / (J : ℝ)) * P)
      (-(TauCeti.lorentzForm (V k) (V k) / 2) + P) 1 := by
    convert ((hd1.add_const _).add_const _).add hd2 using 1
  refine hsum.neg.congr_deriv ?_
  rw [fishchainPotential_def]
  have hP : P = ∏ m : Fin J, (-TauCeti.lorentzForm (X m) (X (m + 1))) ^ (-(1 : ℝ) / (J : ℝ)) :=
    rfl
  rw [hP]; ring

/-- Gauge-fixed dual Lagrangian at `α_i = γ = 1` on `X_i² = 0` (`main.tex:261`):
under `X̃_i(t) = (f'(t))^(-1/2) • X_i(f(t))`, the Lagrangian scales by `f'(t)`. -/
theorem gaugeFixedLagrangian_residual_symm (J : ℕ) [NeZero J]
    {X : Fin J → ℝ → Vec15} {f : ℝ → ℝ} {t : ℝ}
    (hnull : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hX : ∀ i, DifferentiableAt ℝ (X i) (f t))
    (hf : DifferentiableAt ℝ f t) (hf' : DifferentiableAt ℝ (deriv f) t) (hfpos : 0 < deriv f t)
    (hpos : ∀ i, 0 ≤ -TauCeti.lorentzForm (X i (f t)) (X (i + 1) (f t))) :
    (∑ i : Fin J,
      (-TauCeti.lorentzForm
          (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t)
          (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t) / 2 -
        fishchainPotential (fun k ↦ (deriv f t) ^ (-(1 : ℝ) / 2) • X k (f t)) / 2)) =
      deriv f t * ∑ i : Fin J,
        (-TauCeti.lorentzForm (deriv (X i) (f t)) (deriv (X i) (f t)) / 2 -
          fishchainPotential (fun k ↦ X k (f t)) / 2) := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  set w : ℝ → ℝ := fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2)
  have hw_diff : DifferentiableAt ℝ w t :=
    (hf'.hasDerivAt.rpow_const (Or.inl hfpos.ne')).differentiableAt
  have horth : ∀ i, TauCeti.lorentzForm (X i (f t)) (deriv (X i) (f t)) = 0 := fun i ↦ by
    have h0 : HasDerivAt (fun s ↦ TauCeti.lorentzForm (X i s) (X i s)) 0 (f t) := by
      simpa [hnull] using hasDerivAt_const (f t) (0 : ℝ)
    linarith [(hasDerivAt_lorentzForm_self (hX i).hasDerivAt).unique h0]
  have hVtilde : ∀ i,
      TauCeti.lorentzForm (deriv (fun s ↦ w s • X i (f s)) t)
          (deriv (fun s ↦ w s • X i (f s)) t) =
        deriv f t * TauCeti.lorentzForm (deriv (X i) (f t)) (deriv (X i) (f t)) := fun i ↦ by
    have hd : HasDerivAt (fun s ↦ w s • X i (f s))
        (w t • (deriv f t • deriv (X i) (f t)) + deriv w t • X i (f t)) t :=
      hw_diff.hasDerivAt.smul ((hX i).hasDerivAt.scomp t hf.hasDerivAt)
    rw [hd.deriv, lorentzForm_add_left, lorentzForm_add_right, lorentzForm_add_right]
    simp only [lorentzForm_smul_left, lorentzForm_smul_right, hnull i (f t), horth i,
      TauCeti.lorentzForm_comm (deriv (X i) (f t)) (X i (f t))]
    have hw_sq : (w t * deriv f t) ^ 2 = deriv f t := by
      have hwdef : w t = (deriv f t) ^ (-(1 : ℝ) / 2) := rfl
      rw [hwdef, mul_pow, ← Real.rpow_natCast (deriv f t ^ _) 2, ← Real.rpow_mul hfpos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_eq_div, div_eq_iff hfpos.ne']; ring
    calc _ = (w t * deriv f t) ^ 2 *
            TauCeti.lorentzForm (deriv (X i) (f t)) (deriv (X i) (f t)) := by ring
      _ = _ := by rw [hw_sq]
  have hw2_inv : w t ^ 2 = (deriv f t)⁻¹ := by
    have hwdef : w t = (deriv f t) ^ (-(1 : ℝ) / 2) := rfl
    rw [hwdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hfpos.le]
    norm_num [Real.rpow_neg_one]
  have hpot : fishchainPotential (fun k ↦ w t • X k (f t)) =
      deriv f t * fishchainPotential (fun k ↦ X k (f t)) := by
    simp only [fishchainPotential_def]
    have hfac : ∀ k : Fin J,
        (-TauCeti.lorentzForm (w t • X k (f t)) (w t • X (k + 1) (f t))) ^ (-(1 : ℝ) / (J : ℝ)) =
          (deriv f t) ^ ((1 : ℝ) / (J : ℝ)) *
            (-TauCeti.lorentzForm (X k (f t)) (X (k + 1) (f t))) ^ (-(1 : ℝ) / (J : ℝ)) :=
      fun k ↦ by
      have hlin : -TauCeti.lorentzForm (w t • X k (f t)) (w t • X (k + 1) (f t)) =
          (deriv f t)⁻¹ * (-TauCeti.lorentzForm (X k (f t)) (X (k + 1) (f t))) := by
        rw [lorentzForm_smul_left, lorentzForm_smul_right]
        linear_combination (-TauCeti.lorentzForm (X k (f t)) (X (k + 1) (f t))) * hw2_inv
      rw [hlin, Real.mul_rpow (inv_nonneg.mpr hfpos.le) (hpos k)]
      congr 1
      rw [← Real.rpow_neg_one (deriv f t), ← Real.rpow_mul hfpos.le]; simp [neg_div]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.rpow_natCast _ J, ← Real.rpow_mul hfpos.le, one_div_mul_cancel hJne, Real.rpow_one]
    ring
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hVtilde i, hpot]; ring

/-- Integral invariance of the gauge-fixed action under residual reparametrization
`X̃_i(t) = (f'(t))^(-1/2) • X_i(f(t))` on `X_i² = 0` (`main.tex:261`). -/
theorem integral_gaugeFixedLagrangian_residual_symm (J : ℕ) [NeZero J]
    {X : Fin J → ℝ → Vec15} {f : ℝ → ℝ} {a b : ℝ}
    (hnull : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hXC1 : ∀ i, ContDiff ℝ 1 (X i)) (hfC2 : ContDiff ℝ 2 f)
    (hfpos : ∀ t ∈ uIcc a b, 0 < deriv f t)
    (hpos : ∀ t ∈ uIcc a b, ∀ i, 0 < -TauCeti.lorentzForm (X i (f t)) (X (i + 1) (f t))) :
    (∫ t in a..b, ∑ i : Fin J,
      (-TauCeti.lorentzForm
          (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t)
          (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t) / 2 -
        fishchainPotential (fun k ↦ (deriv f t) ^ (-(1 : ℝ) / 2) • X k (f t)) / 2)) =
      ∫ s in f a..f b, ∑ i : Fin J,
        (-TauCeti.lorentzForm (deriv (X i) s) (deriv (X i) s) / 2 -
          fishchainPotential (fun k ↦ X k s) / 2) := by
  set g : ℝ → ℝ := fun s ↦ ∑ i : Fin J,
    (-TauCeti.lorentzForm (deriv (X i) s) (deriv (X i) s) / 2 -
      fishchainPotential (fun k ↦ X k s) / 2)
  have hcongr : ∀ t ∈ uIcc a b,
      (∑ i : Fin J,
        (-TauCeti.lorentzForm
            (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t)
            (deriv (fun s ↦ (deriv f s) ^ (-(1 : ℝ) / 2) • X i (f s)) t) / 2 -
          fishchainPotential (fun k ↦ (deriv f t) ^ (-(1 : ℝ) / 2) • X k (f t)) / 2)) =
      (g ∘ f) t * deriv f t := fun t ht ↦ by
    have hsc := gaugeFixedLagrangian_residual_symm J hnull
      (fun i ↦ (hXC1 i).differentiable one_ne_zero (f t))
      (hfC2.differentiable two_ne_zero t) (hfC2.differentiable_deriv_two t)
      (hfpos t ht) (fun i ↦ (hpos t ht i).le)
    dsimp only [Function.comp_apply, g]; rw [hsc]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hlor_cont : Continuous (fun p : Vec15 × Vec15 ↦ TauCeti.lorentzForm p.1 p.2) := by
    have hfun : (fun p : Vec15 × Vec15 ↦ TauCeti.lorentzForm p.1 p.2) =
        fun p ↦ inner ℝ p.1.2 p.2.2 - p.1.1 * p.2.1 :=
      funext fun p ↦ TauCeti.lorentzForm_apply p.1 p.2
    rw [hfun]
    exact ((continuous_snd.comp continuous_fst).inner (continuous_snd.comp continuous_snd)).sub
      ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
  have hg_contOn : ContinuousOn g (f '' uIcc a b) := by
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hVcont : ContinuousOn
        (fun s ↦ TauCeti.lorentzForm (deriv (X i) s) (deriv (X i) s)) (f '' uIcc a b) :=
      (hlor_cont.comp ((hXC1 i).continuous_deriv le_rfl |>.prodMk
        ((hXC1 i).continuous_deriv le_rfl))).continuousOn
    have hPcont : ContinuousOn (fun s ↦ fishchainPotential (fun k ↦ X k s)) (f '' uIcc a b) := by
      simp only [fishchainPotential_def]
      refine continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ ↦ ?_)
      have hXcont : ContinuousOn
          (fun s ↦ -TauCeti.lorentzForm (X k s) (X (k + 1) s)) (f '' uIcc a b) :=
        (hlor_cont.comp ((hXC1 k).continuous.prodMk (hXC1 (k + 1)).continuous)).neg.continuousOn
      exact hXcont.rpow_const fun s hs ↦ Or.inl (by
        rcases hs with ⟨t, ht, rfl⟩; exact (hpos t ht k).ne')
    exact (hVcont.neg.div_const 2).sub (hPcont.div_const 2)
  exact intervalIntegral.integral_comp_mul_deriv'
    (fun t _ ↦ (hfC2.differentiable two_ne_zero t).hasDerivAt)
    (hfC2.continuous_deriv one_le_two).continuousOn hg_contOn

/-! ### 3. Variational equations of motion for `dualLagrangian` -/

/-- Fishchain equations of motion `\label{eomX}` (`main.tex:267`). -/
def IsFishchainEOM {J : ℕ} [NeZero J] (X : Fin J → ℝ → Vec15)
    (eta : Fin J → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i : Fin J, deriv (fun s ↦ deriv (X i) s) t =
    (2 * eta i t) • X i t -
      (fishchainPotential (fun k ↦ X k t) / 2) •
        ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
          (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)

lemma isFishchainEOM_def {J : ℕ} [NeZero J] (X : Fin J → ℝ → Vec15)
    (eta : Fin J → ℝ → ℝ) (t : ℝ) :
    IsFishchainEOM X eta t =
      (∀ i : Fin J, deriv (fun s ↦ deriv (X i) s) t =
        (2 * eta i t) • X i t -
          (fishchainPotential (fun k ↦ X k t) / 2) •
            ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ • X (i + 1) t +
              (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ • X (i - 1) t)) := by
  rw [IsFishchainEOM]

private lemma lorentzForm_nondegenerate {u : Vec15}
    (hu : ∀ w : Vec15, TauCeti.lorentzForm u w = 0) : u = 0 := by
  refine Prod.ext ?_ ?_
  · simpa [TauCeti.lorentzForm_apply] using hu (1, 0)
  · have := hu (0, u.2)
    simpa [TauCeti.lorentzForm_apply, inner_self_eq_zero] using this

private noncomputable def lorentzCLM (X : Vec15) : Vec15 →L[ℝ] ℝ := TauCeti.lorentzForm X

private noncomputable def lorentzBilin : Vec15 →L[ℝ] Vec15 →L[ℝ] ℝ where
  toFun := lorentzCLM
  map_add' u v := ContinuousLinearMap.ext fun w ↦ lorentzForm_add_left u v w
  map_smul' c u := ContinuousLinearMap.ext fun w ↦ lorentzForm_smul_left c u w
  cont := TauCeti.lorentzForm.continuous

@[simp]
private lemma lorentzBilin_apply (u v : Vec15) : lorentzBilin u v = TauCeti.lorentzForm u v := rfl

private lemma contDiff_lorentzForm :
    ContDiff ℝ ∞ (fun p : Vec15 × Vec15 ↦ TauCeti.lorentzForm p.1 p.2) :=
  lorentzBilin.isBoundedBilinearMap.contDiff

private lemma hasFDerivAt_lorentzForm_pair (p₀ : Vec15 × Vec15) :
    HasFDerivAt (fun p : Vec15 × Vec15 ↦ TauCeti.lorentzForm p.1 p.2)
      ((lorentzCLM p₀.2).comp (ContinuousLinearMap.fst ℝ Vec15 Vec15) +
        (lorentzCLM p₀.1).comp (ContinuousLinearMap.snd ℝ Vec15 Vec15)) p₀ := by
  refine (lorentzBilin.isBoundedBilinearMap.hasFDerivAt p₀).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun uv ↦ ?_
  simp [lorentzCLM, TauCeti.lorentzForm_apply, real_inner_comm, mul_comm, add_comm]

private lemma hasFDerivAt_lorentzForm_self (X₀ : Vec15) :
    HasFDerivAt (fun X : Vec15 ↦ TauCeti.lorentzForm X X) ((2 : ℝ) • lorentzCLM X₀) X₀ := by
  have hid := (hasFDerivAt_id (𝕜 := ℝ) X₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) X₀)
  refine ((hasFDerivAt_lorentzForm_pair (X₀, X₀)).comp (f := fun x : Vec15 ↦ (x, x)) X₀
    hid).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp [lorentzCLM]; ring

private lemma contDiffAt_fishchainPotential {J : ℕ} [NeZero J] {X₀ : Fin J → Vec15}
    (hpos : ∀ k : Fin J, 0 < -TauCeti.lorentzForm (X₀ k) (X₀ (k + 1))) :
    ContDiffAt ℝ ∞ (fishchainPotential (J := J)) X₀ := by
  have hfun : fishchainPotential (J := J) =
      fun X ↦ 2 * ∏ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) :=
    funext fun X ↦ fishchainPotential_def X
  rw [hfun]
  have hfac : ∀ k : Fin J, ContDiffAt ℝ ∞
      (fun X : Fin J → Vec15 ↦ (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)))
      X₀ := fun k ↦ by
    have hk : ContDiffAt ℝ ∞
        (fun X : Fin J → Vec15 ↦ -TauCeti.lorentzForm (X k) (X (k + 1))) X₀ :=
      (contDiff_lorentzForm.contDiffAt.comp X₀
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15)
          k).contDiff.contDiffAt.prodMk
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin J ↦ Vec15) (k + 1)).contDiff.contDiffAt)).neg
    exact hk.rpow_const_of_ne (hpos k).ne'
  have hprod : ∀ s : Finset (Fin J), ContDiffAt ℝ ∞
      (fun X : Fin J → Vec15 ↦
        ∏ k ∈ s, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ))) X₀ := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using contDiffAt_const (c := (1 : ℝ))
    | cons a s ha ih =>
      simpa only [Finset.prod_cons] using (hfac a).mul ih
  exact (contDiffAt_const (c := (2 : ℝ))).mul (hprod Finset.univ)

private lemma hasFDerivAt_fishchainPotential {J : ℕ} [NeZero J] {X₀ : Fin J → Vec15}
    (hpos : ∀ k : Fin J, 0 < -TauCeti.lorentzForm (X₀ k) (X₀ (k + 1))) :
    HasFDerivAt (fishchainPotential (J := J))
      (-(fishchainPotential X₀ / (J : ℝ)) • ∑ i : Fin J,
        ((TauCeti.lorentzForm (X₀ (i + 1)) (X₀ i))⁻¹ •
            (lorentzCLM (X₀ (i + 1))).comp (ContinuousLinearMap.proj i) +
          (TauCeti.lorentzForm (X₀ i) (X₀ (i - 1)))⁻¹ •
            (lorentzCLM (X₀ (i - 1))).comp (ContinuousLinearMap.proj i))) X₀ := by
  let g : Fin J → (Fin J → Vec15) → ℝ := fun k X ↦ -TauCeti.lorentzForm (X k) (X (k + 1))
  have hopen : ∀ᶠ X in 𝓝 X₀, ∀ k : Fin J, 0 < g k X := by
    rw [Filter.eventually_all]
    intro k
    have hg_cont : Continuous (g k) :=
      Continuous.neg (f := fun X : Fin J → Vec15 ↦ TauCeti.lorentzForm (X k) (X (k + 1)))
        (contDiff_lorentzForm.continuous.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15) k).continuous.prodMk
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin J ↦ Vec15) (k + 1)).continuous))
    exact hg_cont.continuousAt.eventually (lt_mem_nhds (hpos k))
  have heq : (fun X ↦ fishchainPotential X) =ᶠ[𝓝 X₀]
      fun X ↦ 2 * Real.exp ((-(1 : ℝ) / (J : ℝ)) * ∑ k : Fin J, Real.log (g k X)) := by
    filter_upwards [hopen] with X hX
    rw [fishchainPotential_def]
    congr 1
    have hlog : ∀ k : Fin J, (-TauCeti.lorentzForm (X k) (X (k + 1))) ^ (-(1 : ℝ) / (J : ℝ)) =
        Real.exp ((-(1 : ℝ) / (J : ℝ)) * Real.log (g k X)) := fun k ↦ by
      change (g k X) ^ (-(1 : ℝ) / (J : ℝ)) = _
      rw [Real.rpow_def_of_pos (hX k), mul_comm]
    simp_rw [hlog, ← Real.exp_sum, Finset.mul_sum]
  have hdg : ∀ k : Fin J, HasFDerivAt (g k)
      (-((lorentzCLM (X₀ (k + 1))).comp (ContinuousLinearMap.proj k) +
        (lorentzCLM (X₀ k)).comp (ContinuousLinearMap.proj (k + 1)))) X₀ := fun k ↦ by
    have hp := ((hasFDerivAt_lorentzForm_pair (X₀ k, X₀ (k + 1))).comp X₀
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15) k).hasFDerivAt.prodMk
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin J ↦ Vec15) (k + 1)).hasFDerivAt)).neg
    refine hp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dX ↦ ?_
    simp [lorentzCLM]
  have hdlog : ∀ k : Fin J, HasFDerivAt (fun X ↦ Real.log (g k X))
      ((g k X₀)⁻¹ • (-((lorentzCLM (X₀ (k + 1))).comp (ContinuousLinearMap.proj k) +
        (lorentzCLM (X₀ k)).comp (ContinuousLinearMap.proj (k + 1))))) X₀ := fun k ↦
    (hdg k).log (hpos k).ne'
  have hdexp : HasFDerivAt
      (fun X ↦ 2 * Real.exp ((-(1 : ℝ) / (J : ℝ)) * ∑ k : Fin J, Real.log (g k X)))
      ((2 * Real.exp ((-(1 : ℝ) / (J : ℝ)) * ∑ k : Fin J, Real.log (g k X₀))) •
        ((-(1 : ℝ) / (J : ℝ)) • ∑ k : Fin J,
          (g k X₀)⁻¹ • (-((lorentzCLM (X₀ (k + 1))).comp (ContinuousLinearMap.proj k) +
            (lorentzCLM (X₀ k)).comp (ContinuousLinearMap.proj (k + 1)))))) X₀ := by
    have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hdlog k
    refine (((hsum.const_mul (-(1 : ℝ) / (J : ℝ))).exp).const_mul 2).congr_fderiv ?_
    simp [smul_smul, mul_assoc]
  have hexp0 : 2 * Real.exp ((-(1 : ℝ) / (J : ℝ)) * ∑ k : Fin J, Real.log (g k X₀)) =
      fishchainPotential X₀ := heq.eq_of_nhds.symm
  refine (hdexp.congr_of_eventuallyEq heq).congr_fderiv ?_
  rw [hexp0]
  refine ContinuousLinearMap.ext fun dX ↦ ?_
  simp only [smul_apply, sum_apply, neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, lorentzCLM, smul_eq_mul]
  have hterm1 : ∑ k : Fin J, (g k X₀)⁻¹ *
      -(TauCeti.lorentzForm (X₀ (k + 1)) (dX k) + TauCeti.lorentzForm (X₀ k) (dX (k + 1))) =
      ∑ i : Fin J,
        ((TauCeti.lorentzForm (X₀ (i + 1)) (X₀ i))⁻¹ * TauCeti.lorentzForm (X₀ (i + 1)) (dX i) +
          (TauCeti.lorentzForm (X₀ i) (X₀ (i - 1)))⁻¹ *
            TauCeti.lorentzForm (X₀ (i - 1)) (dX i)) := by
    have hsplit : ∑ k : Fin J, (g k X₀)⁻¹ *
        -(TauCeti.lorentzForm (X₀ (k + 1)) (dX k) + TauCeti.lorentzForm (X₀ k) (dX (k + 1))) =
        (∑ k : Fin J, (TauCeti.lorentzForm (X₀ (k + 1)) (X₀ k))⁻¹ *
          TauCeti.lorentzForm (X₀ (k + 1)) (dX k)) +
        ∑ k : Fin J, (TauCeti.lorentzForm (X₀ (k + 1)) (X₀ k))⁻¹ *
          TauCeti.lorentzForm (X₀ k) (dX (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hgdef : g k X₀ = -TauCeti.lorentzForm (X₀ (k + 1)) (X₀ k) := by
        dsimp only [g]
        rw [TauCeti.lorentzForm_comm]
      rw [hgdef, inv_neg]; ring
    rw [hsplit]
    have hshift : (∑ k : Fin J, (TauCeti.lorentzForm (X₀ (k + 1)) (X₀ k))⁻¹ *
        TauCeti.lorentzForm (X₀ k) (dX (k + 1))) =
        ∑ i : Fin J, (TauCeti.lorentzForm (X₀ i) (X₀ (i - 1)))⁻¹ *
          TauCeti.lorentzForm (X₀ (i - 1)) (dX i) :=
      Finset.sum_equiv (Equiv.addRight (1 : Fin J)) (fun _ ↦ by simp) (fun k _ ↦ by
        simp [add_sub_cancel_right])
    rw [hshift, ← Finset.sum_add_distrib]
  rw [hterm1, ← mul_assoc]
  congr 1; ring

private noncomputable def dualProjX (J : ℕ) (i : Fin J) :
    ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] Vec15 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15) i).comp
    (ContinuousLinearMap.fst ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ))

private noncomputable def dualMomentumMap (J : ℕ) :
    ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ]
      ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ :=
  -∑ i : Fin J, lorentzBilin.bilinearComp (dualProjX J i) (dualProjX J i)

@[simp]
private lemma dualMomentumMap_apply {J : ℕ}
    (v w : (Fin J → Vec15) × (Fin J → ℝ) × ℝ) :
    dualMomentumMap J v w = -∑ i : Fin J, TauCeti.lorentzForm (v.1 i) (w.1 i) := by
  simp [dualMomentumMap, dualProjX]

private noncomputable def dualLagObj (J : ℕ) [NeZero J] :
    ℝ → ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) → ℝ :=
  fun _ (q, v) ↦ dualLagrangian J q.1 v.1 q.2.1 q.2.2

private lemma contDiffAt_dualLagObj {J : ℕ} [NeZero J]
    {t₀ : ℝ} {q₀ v₀ : (Fin J → Vec15) × (Fin J → ℝ) × ℝ}
    (hpos : ∀ k : Fin J, 0 < -TauCeti.lorentzForm (q₀.1 k) (q₀.1 (k + 1))) :
    ContDiffAt ℝ 2 (uncurry (dualLagObj J)) (t₀, (q₀, v₀)) := by
  have hfun : uncurry (dualLagObj J) =
      fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        ∑ i : Fin J, (-TauCeti.lorentzForm (z.2.2.1 i) (z.2.2.1 i) / 2 -
          fishchainPotential z.2.1.1 / 2 -
          z.2.1.2.1 i * (TauCeti.lorentzForm (z.2.1.1 i) (z.2.1.1 i) + z.2.1.2.2) +
          z.2.1.2.2) :=
    funext fun z ↦ dualLagrangian_def J z.2.1.1 z.2.2.1 z.2.1.2.1 z.2.1.2.2
  rw [hfun]
  refine (ContDiffAt.sum (n := (∞ : WithTop ℕ∞)) (s := Finset.univ) fun i _ ↦ ?_).of_le (by simp)
  have hX : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.1.1) (t₀, (q₀, v₀)) :=
    contDiffAt_fst.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)
  have hV : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.2.1) (t₀, (q₀, v₀)) :=
    contDiffAt_fst.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)
  have heta : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.1.2.1 i) (t₀, (q₀, v₀)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) i).contDiff.contDiffAt.comp _
      (contDiffAt_fst.comp _ (contDiffAt_snd.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)))
  have hR2 : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.1.2.2) (t₀, (q₀, v₀)) :=
    contDiffAt_snd.comp _ (contDiffAt_snd.comp _ (contDiffAt_fst.comp _ contDiffAt_snd))
  have hVi : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.2.1 i) (t₀, (q₀, v₀)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15) i).contDiff.contDiffAt.comp _
      hV
  have hXi : ContDiffAt ℝ ∞
      (fun z : ℝ × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) × ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ↦
        z.2.1.1 i) (t₀, (q₀, v₀)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ Vec15) i).contDiff.contDiffAt.comp _
      hX
  exact ((((contDiff_lorentzForm.contDiffAt.comp _ (hVi.prodMk hVi)).neg.div_const 2).sub
    (((contDiffAt_fishchainPotential hpos).comp (t₀, (q₀, v₀)) hX).div_const 2)).sub
    (heta.mul ((contDiff_lorentzForm.contDiffAt.comp _ (hXi.prodMk hXi)).add hR2))).add hR2

private lemma fderiv_dualLagObj_vel {J : ℕ} [NeZero J] (t : ℝ)
    (q₀ v₀ : (Fin J → Vec15) × (Fin J → ℝ) × ℝ) :
    fderiv ℝ (fun u ↦ dualLagObj J t (q₀, u)) v₀ = dualMomentumMap J v₀ := by
  have hfun : (fun u : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ dualLagObj J t (q₀, u)) =
      fun u ↦ ∑ i : Fin J, (-TauCeti.lorentzForm (u.1 i) (u.1 i) / 2 -
        fishchainPotential q₀.1 / 2 -
        q₀.2.1 i * (TauCeti.lorentzForm (q₀.1 i) (q₀.1 i) + q₀.2.2) + q₀.2.2) :=
    funext fun u ↦ dualLagrangian_def J q₀.1 u.1 q₀.2.1 q₀.2.2
  have hterm : ∀ i : Fin J, HasFDerivAt
      (fun u : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ -TauCeti.lorentzForm (u.1 i) (u.1 i) / 2 -
        fishchainPotential q₀.1 / 2 -
        q₀.2.1 i * (TauCeti.lorentzForm (q₀.1 i) (q₀.1 i) + q₀.2.2) + q₀.2.2)
      (-((lorentzCLM (v₀.1 i)).comp (dualProjX J i))) v₀ := fun i ↦ by
    have hsq0 := (((hasFDerivAt_lorentzForm_self (v₀.1 i)).comp v₀
      (dualProjX J i).hasFDerivAt).neg).mul_const ((2 : ℝ)⁻¹)
    have hsq : HasFDerivAt
        (fun u : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ -TauCeti.lorentzForm (u.1 i) (u.1 i) / 2)
        (-((lorentzCLM (v₀.1 i)).comp (dualProjX J i))) v₀ := by
      have hfn : (fun u : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦
          -TauCeti.lorentzForm (u.1 i) (u.1 i) * (2 : ℝ)⁻¹) =
          fun u ↦ -TauCeti.lorentzForm (u.1 i) (u.1 i) / 2 :=
        funext fun u ↦ (div_eq_mul_inv _ _).symm
      rw [← hfn]
      refine hsq0.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [dualProjX, lorentzCLM]
    exact (((hsq.sub_const _).sub_const _).add_const _)
  have hd : HasFDerivAt (fun u ↦ dualLagObj J t (q₀, u)) (dualMomentumMap J v₀) v₀ := by
    rw [hfun]
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [dualMomentumMap_apply, dualProjX, lorentzCLM]
  exact hd.fderiv

private noncomputable def dualForceCLM {J : ℕ} [NeZero J]
    (q₀ : (Fin J → Vec15) × (Fin J → ℝ) × ℝ) :
    ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin J,
    ((-2 * q₀.2.1 i) • ((lorentzCLM (q₀.1 i)).comp (dualProjX J i)) +
    (fishchainPotential q₀.1 / 2) •
      ((TauCeti.lorentzForm (q₀.1 (i + 1)) (q₀.1 i))⁻¹ •
          ((lorentzCLM (q₀.1 (i + 1))).comp (dualProjX J i)) +
        (TauCeti.lorentzForm (q₀.1 i) (q₀.1 (i - 1)))⁻¹ •
          ((lorentzCLM (q₀.1 (i - 1))).comp (dualProjX J i))) -
    (TauCeti.lorentzForm (q₀.1 i) (q₀.1 i) + q₀.2.2) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Fin J → ℝ) ℝ).comp
          (ContinuousLinearMap.snd ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ)))) +
    (1 - q₀.2.1 i) •
      ((ContinuousLinearMap.snd ℝ (Fin J → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ))))

private lemma fderiv_dualLagObj_pos {J : ℕ} [NeZero J] (t : ℝ)
    (q₀ v₀ : (Fin J → Vec15) × (Fin J → ℝ) × ℝ)
    (hpos : ∀ k : Fin J, 0 < -TauCeti.lorentzForm (q₀.1 k) (q₀.1 (k + 1))) :
    fderiv ℝ (fun y ↦ dualLagObj J t (y, v₀)) q₀ = dualForceCLM q₀ := by
  have hfun : (fun y : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ dualLagObj J t (y, v₀)) =
      fun y ↦ ∑ i : Fin J, (-TauCeti.lorentzForm (v₀.1 i) (v₀.1 i) / 2 -
        fishchainPotential y.1 / 2 -
        y.2.1 i * (TauCeti.lorentzForm (y.1 i) (y.1 i) + y.2.2) + y.2.2) :=
    funext fun y ↦ dualLagrangian_def J y.1 v₀.1 y.2.1 y.2.2
  let pX := ContinuousLinearMap.fst ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ)
  let peta : Fin J → ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin J ↦ ℝ) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin J → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ)))
  let pR2 : ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin J → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin J → Vec15) ((Fin J → ℝ) × ℝ))
  have hpot : HasFDerivAt (fun y : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ fishchainPotential y.1 / 2)
      (-(fishchainPotential q₀.1 / (2 * (J : ℝ))) • ∑ i : Fin J,
        ((TauCeti.lorentzForm (q₀.1 (i + 1)) (q₀.1 i))⁻¹ •
            ((lorentzCLM (q₀.1 (i + 1))).comp (dualProjX J i)) +
          (TauCeti.lorentzForm (q₀.1 i) (q₀.1 (i - 1)))⁻¹ •
            ((lorentzCLM (q₀.1 (i - 1))).comp (dualProjX J i)))) q₀ := by
    have h1 := ((hasFDerivAt_fishchainPotential hpos).comp q₀ pX.hasFDerivAt).mul_const ((2 : ℝ)⁻¹)
    have hfn : (fun y : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦ fishchainPotential y.1 * (2 : ℝ)⁻¹) =
        fun y ↦ fishchainPotential y.1 / 2 :=
      funext fun y ↦ (div_eq_mul_inv _ _).symm
    rw [← hfn]
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [pX, dualProjX, Finset.sum_add_distrib]; ring
  have hterm : ∀ i : Fin J, HasFDerivAt
      (fun y : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦
        -TauCeti.lorentzForm (v₀.1 i) (v₀.1 i) / 2 - fishchainPotential y.1 / 2 -
          y.2.1 i * (TauCeti.lorentzForm (y.1 i) (y.1 i) + y.2.2) + y.2.2)
      (-(-(fishchainPotential q₀.1 / (2 * (J : ℝ))) • ∑ k : Fin J,
          ((TauCeti.lorentzForm (q₀.1 (k + 1)) (q₀.1 k))⁻¹ •
              ((lorentzCLM (q₀.1 (k + 1))).comp (dualProjX J k)) +
            (TauCeti.lorentzForm (q₀.1 k) (q₀.1 (k - 1)))⁻¹ •
              ((lorentzCLM (q₀.1 (k - 1))).comp (dualProjX J k)))) -
        ((TauCeti.lorentzForm (q₀.1 i) (q₀.1 i) + q₀.2.2) • peta i +
          q₀.2.1 i • (((2 : ℝ) • (lorentzCLM (q₀.1 i)).comp (dualProjX J i)) + pR2)) + pR2) q₀ :=
    fun i ↦ by
    have hXsq : HasFDerivAt (fun y : (Fin J → Vec15) × (Fin J → ℝ) × ℝ ↦
          TauCeti.lorentzForm (y.1 i) (y.1 i) + y.2.2)
        (((2 : ℝ) • (lorentzCLM (q₀.1 i)).comp (dualProjX J i)) + pR2) q₀ := by
      have h1 := ((hasFDerivAt_lorentzForm_self (q₀.1 i)).comp q₀
        (dualProjX J i).hasFDerivAt).add pR2.hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp [dualProjX, lorentzCLM, pR2]
    have hprod := (((hasFDerivAt_const (-TauCeti.lorentzForm (v₀.1 i) (v₀.1 i) / 2) q₀).sub
      hpot).sub ((peta i).hasFDerivAt.mul hXsq)).add pR2.hasFDerivAt
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
    simp [peta, pR2]; ring
  have hsum : HasFDerivAt (fun y ↦ dualLagObj J t (y, v₀)) (dualForceCLM q₀) q₀ := by
    rw [hfun]
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_fderiv ?_
    have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [sum_apply, add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, lorentzCLM, dualForceCLM, dualProjX, peta, pR2,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hcancel : (J : ℝ) * -(-(fishchainPotential q₀.1 / (2 * (J : ℝ))) *
        ((∑ k : Fin J, (TauCeti.lorentzForm (q₀.1 (k + 1)) (q₀.1 k))⁻¹ *
            TauCeti.lorentzForm (q₀.1 (k + 1)) (w.1 k)) +
          ∑ k : Fin J, (TauCeti.lorentzForm (q₀.1 k) (q₀.1 (k - 1)))⁻¹ *
            TauCeti.lorentzForm (q₀.1 (k - 1)) (w.1 k))) =
        ∑ i : Fin J, fishchainPotential q₀.1 / 2 *
          ((TauCeti.lorentzForm (q₀.1 (i + 1)) (q₀.1 i))⁻¹ *
              TauCeti.lorentzForm (q₀.1 (i + 1)) (w.1 i) +
            (TauCeti.lorentzForm (q₀.1 i) (q₀.1 (i - 1)))⁻¹ *
              TauCeti.lorentzForm (q₀.1 (i - 1)) (w.1 i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hJne]
    have hrest :
        (∑ x : Fin J, q₀.2.1 x * (2 * TauCeti.lorentzForm (q₀.1 x) (w.1 x) + w.2.2)) =
          (∑ i : Fin J, 2 * q₀.2.1 i * TauCeti.lorentzForm (q₀.1 i) (w.1 i)) +
          ∑ i : Fin J, q₀.2.1 i * w.2.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hneg2 : (∑ i : Fin J, -2 * q₀.2.1 i * TauCeti.lorentzForm (q₀.1 i) (w.1 i)) =
        -(∑ i : Fin J, 2 * q₀.2.1 i * TauCeti.lorentzForm (q₀.1 i) (w.1 i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1m : (∑ i : Fin J, (1 - q₀.2.1 i) * w.2.2) =
        (J : ℝ) * w.2.2 - ∑ i : Fin J, q₀.2.1 i * w.2.2 := by
      have h1 : ∀ i : Fin J, (1 - q₀.2.1 i) * w.2.2 = w.2.2 - q₀.2.1 i * w.2.2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hcancel, hrest, hneg2, h1m]; ring
  exact hsum.fderiv

private lemma dual_second_deriv_fst {J : ℕ} (X : Fin J → ℝ → Vec15) (eta : Fin J → ℝ → ℝ)
    (R2 : ℝ → ℝ) {t : ℝ}
    (hq2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ (fun i ↦ X i s, fun i ↦ eta i s, R2 s)) t) (i : Fin J) :
    (deriv (fun s ↦ deriv (fun r : ℝ ↦ (fun i ↦ X i r, fun i ↦ eta i r, R2 r)) s) t).1 i =
      deriv (fun s ↦ deriv (X i) s) t := by
  let q : ℝ → (Fin J → Vec15) × (Fin J → ℝ) × ℝ := fun s ↦ (fun i ↦ X i s, fun i ↦ eta i s, R2 s)
  have hq_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s :=
    ((hq2.of_le one_le_two).eventually (by norm_num)).mono fun s hs ↦
      hs.differentiableAt one_ne_zero
  have hderiv_ev : (fun s ↦ (deriv q s).1 i) =ᶠ[𝓝 t] fun s ↦ deriv (X i) s := by
    filter_upwards [hq_ev] with s hs
    exact (((dualProjX J i).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv).symm
  have hd_pi : deriv (fun s ↦ (deriv q s).1 i) t = (deriv (fun s ↦ deriv q s) t).1 i :=
    ((dualProjX J i).hasFDerivAt.comp_hasDerivAt t
      ((hq2.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt).deriv
  rw [← hd_pi, hderiv_ev.deriv_eq]

/-- Variational equivalence for `dualLagrangian` (`\label{actf}`, `\label{eomX}`,
`main.tex:168, 266-278`). -/
theorem isActionStationary_dualLagrangian_iff {J : ℕ} [NeZero J] {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hn' : n ≤ ∞)
    {X : Fin J → ℝ → Vec15} {eta : Fin J → ℝ → ℝ} {R2 : ℝ → ℝ} {a b : ℝ}
    (hX : ∀ t ∈ uIcc a b, ∀ i, ContDiffAt ℝ n (X i) t)
    (heta : ∀ t ∈ uIcc a b, ∀ i, ContDiffAt ℝ n (eta i) t)
    (hR2 : ∀ t ∈ uIcc a b, ContDiffAt ℝ n R2 t)
    (hpos : ∀ t ∈ uIcc a b, ∀ i, 0 < -TauCeti.lorentzForm (X i t) (X (i + 1) t)) :
    TauCeti.IsActionStationary n (fun _ (qv : ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) ×
          ((Fin J → Vec15) × (Fin J → ℝ) × ℝ)) ↦
        dualLagrangian J qv.1.1 qv.2.1 qv.1.2.1 qv.1.2.2)
      (fun t ↦ (fun i ↦ X i t, fun i ↦ eta i t, R2 t)) a b ↔
      ∀ t ∈ uIoo a b, IsFishchainEOM X eta t ∧
        (∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) = -R2 t) ∧
        ∑ i : Fin J, eta i t = (J : ℝ) := by
  let q : ℝ → (Fin J → Vec15) × (Fin J → ℝ) × ℝ := fun t ↦ (fun i ↦ X i t, fun i ↦ eta i t, R2 t)
  have hq : ∀ t ∈ uIcc a b, ContDiffAt ℝ n q t := fun t ht ↦
    (contDiffAt_pi.mpr fun i ↦ hX t ht i).prodMk
      ((contDiffAt_pi.mpr fun i ↦ heta t ht i).prodMk (hR2 t ht))
  have hL : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry (dualLagObj J)) (t, (q t, deriv q t)) :=
    fun t ht ↦ contDiffAt_dualLagObj (hpos t ht)
  change TauCeti.IsActionStationary n (dualLagObj J) q a b ↔ _
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  constructor
  · intro hEL t ht
    have ht_cc := uIoo_subset_uIcc_self ht
    have hq2 : ContDiffAt ℝ 2 q t := (hq t ht_cc).of_le hn
    have hELt := hEL t ht
    have hmom_eq : (fun s ↦ fderiv ℝ (fun u ↦ dualLagObj J s (q s, u)) (deriv q s)) =
        fun s ↦ dualMomentumMap J (deriv q s) :=
      funext fun s ↦ fderiv_dualLagObj_vel s (q s) (deriv q s)
    rw [hmom_eq, fderiv_dualLagObj_pos t (q t) (deriv q t) (hpos t ht_cc)] at hELt
    have hCLM : dualMomentumMap J (deriv (fun s ↦ deriv q s) t) = dualForceCLM (q t) :=
      ((dualMomentumMap J).hasFDerivAt.comp_hasDerivAt t
        ((hq2.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt).unique hELt
    have hd2 := dual_second_deriv_fst X eta R2 hq2
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · refine sub_eq_zero.mp (lorentzForm_nondegenerate fun w ↦ ?_)
      have hw := congrArg (fun F : ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ ↦
        F (Function.update (0 : Fin J → Vec15) i w, 0, 0)) hCLM
      have hlhs : dualMomentumMap J (deriv (fun s ↦ deriv q s) t)
          (Function.update (0 : Fin J → Vec15) i w, 0, 0) =
          -TauCeti.lorentzForm (deriv (fun s ↦ deriv (X i) s) t) w := by
        rw [dualMomentumMap_apply]
        have hterm : ∀ k : Fin J,
            TauCeti.lorentzForm ((deriv (fun s ↦ deriv q s) t).1 k)
              (Function.update (0 : Fin J → Vec15) i w k) =
            if k = i then TauCeti.lorentzForm (deriv (fun s ↦ deriv (X i) s) t) w else 0 :=
          fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp [q, hd2 k]
          · simp [hk, Function.update_of_ne]
        simp [hterm]
      have hrhs : dualForceCLM (q t) (Function.update (0 : Fin J → Vec15) i w, 0, 0) =
          -2 * eta i t * TauCeti.lorentzForm (X i t) w +
          fishchainPotential (fun k ↦ X k t) / 2 *
            ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ *
                TauCeti.lorentzForm (X (i + 1) t) w +
              (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ *
                TauCeti.lorentzForm (X (i - 1) t) w) := by
        simp only [dualForceCLM, sum_apply, add_apply, sub_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, lorentzCLM,
          dualProjX, Pi.zero_apply, mul_zero, sub_zero, add_zero, q]
        have hterm : ∀ k : Fin J,
            (-2 * eta k t *
                TauCeti.lorentzForm (X k t) (Function.update (0 : Fin J → Vec15) i w k) +
              fishchainPotential (fun j ↦ X j t) / 2 *
                ((TauCeti.lorentzForm (X (k + 1) t) (X k t))⁻¹ *
                    TauCeti.lorentzForm (X (k + 1) t)
                      (Function.update (0 : Fin J → Vec15) i w k) +
                  (TauCeti.lorentzForm (X k t) (X (k - 1) t))⁻¹ *
                    TauCeti.lorentzForm (X (k - 1) t)
                      (Function.update (0 : Fin J → Vec15) i w k))) =
            if k = i then
              -2 * eta i t * TauCeti.lorentzForm (X i t) w +
              fishchainPotential (fun j ↦ X j t) / 2 *
                ((TauCeti.lorentzForm (X (i + 1) t) (X i t))⁻¹ *
                    TauCeti.lorentzForm (X (i + 1) t) w +
                  (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ *
                    TauCeti.lorentzForm (X (i - 1) t) w)
            else 0 := fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk, Function.update_of_ne]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
        simp
      rw [hlhs, hrhs] at hw
      rw [TauCeti.lorentzForm_comm (_ - _) w, map_sub, map_sub,
        lorentzForm_smul_right, lorentzForm_smul_right, lorentzForm_add_right,
        lorentzForm_smul_right, lorentzForm_smul_right,
        TauCeti.lorentzForm_comm w (deriv (fun s ↦ deriv (X i) s) t),
        TauCeti.lorentzForm_comm w (X i t),
        TauCeti.lorentzForm_comm w (X (i + 1) t),
        TauCeti.lorentzForm_comm w (X (i - 1) t)]
      linarith
    · have hw := congrArg (fun F : ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ ↦
        F (0, Function.update (0 : Fin J → ℝ) i (1 : ℝ), 0)) hCLM
      simp only [dualMomentumMap_apply, dualForceCLM, sum_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, lorentzCLM,
        dualProjX, Pi.zero_apply, map_zero, mul_zero, add_zero, sub_zero, neg_zero,
        Finset.sum_const_zero, Function.update_apply, apply_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, q] at hw
      linarith
    · have hw := congrArg (fun F : ((Fin J → Vec15) × (Fin J → ℝ) × ℝ) →L[ℝ] ℝ ↦
        F (0, 0, (1 : ℝ))) hCLM
      simp only [dualMomentumMap_apply, dualForceCLM, sum_apply, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, lorentzCLM, dualProjX, Pi.zero_apply, map_zero, mul_zero, add_zero, sub_zero,
        neg_zero, Finset.sum_const_zero, mul_one, zero_add, q] at hw
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hw
      linarith
  · intro hcond t ht
    obtain ⟨heom, hR, heta_sum⟩ := hcond t ht
    have ht_cc := uIoo_subset_uIcc_self ht
    have hq2 : ContDiffAt ℝ 2 q t := (hq t ht_cc).of_le hn
    have hmom_eq : (fun s ↦ fderiv ℝ (fun u ↦ dualLagObj J s (q s, u)) (deriv q s)) =
        fun s ↦ dualMomentumMap J (deriv q s) :=
      funext fun s ↦ fderiv_dualLagObj_vel s (q s) (deriv q s)
    rw [hmom_eq, fderiv_dualLagObj_pos t (q t) (deriv q t) (hpos t ht_cc)]
    refine ((dualMomentumMap J).hasFDerivAt.comp_hasDerivAt t
      ((hq2.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt).congr_deriv ?_
    have hd2 := dual_second_deriv_fst X eta R2 hq2
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [dualMomentumMap_apply, dualForceCLM, sum_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, lorentzCLM, dualProjX, hd2, q]
    have hR_zero : ∀ i : Fin J, TauCeti.lorentzForm (X i t) (X i t) + R2 t = 0 := fun i ↦ by
      linarith [hR i]
    have heta_zero : (∑ i : Fin J, (1 - eta i t) * w.2.2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, heta_sum, sub_self, zero_mul]
    simp only [Finset.sum_add_distrib, hR_zero, zero_mul, sub_zero, heta_zero, add_zero]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heom i, TauCeti.lorentzForm_comm (_ - _) (w.1 i), map_sub,
      lorentzForm_smul_right, lorentzForm_smul_right, lorentzForm_add_right,
      lorentzForm_smul_right, lorentzForm_smul_right,
      TauCeti.lorentzForm_comm (w.1 i) (X i t),
      TauCeti.lorentzForm_comm (w.1 i) (X (i + 1) t),
      TauCeti.lorentzForm_comm (w.1 i) (X (i - 1) t)]
    ring

end Papers.arxiv_1903_10508
