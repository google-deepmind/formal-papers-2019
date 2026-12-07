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
public import Papers.arxiv_1903_10508.DualAction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fishchain Dynamics, Virasoro Constraints, Dynamical `R²` Evolution, and Continuum Limit

Formalization of the consequences of the fishchain equations of motion (`\label{eomX}`),
including conformal invariance of the 4D Nambu-Goto action via $SO(1,5)$, recovery of the
first Virasoro constraint (`\label{Virasoro}`), the secondary Virasoro constraint
(`\label{Vir2}`) and extraction of $\eta_i$, conservation and block-diagonal normal form of the
total $SO(1,5)$ charge $\mathcal{Q}^{MN}$, dynamical evolution of the AdS-radius multiplier
$R^2(t)$ (including the coefficient erratum at `main.tex:284` and ODE preservation of $R = 0$),
and the Section 4 large-$J$ continuum Taylor expansion (`main.tex:344`).

## Main declarations

* `Papers.arxiv_1903_10508.nambuGotoLagrangian6D_lorentz_invariant`,
  `Papers.arxiv_1903_10508.nambuGotoLagrangian4D_conformal_invariant`: global conformal
  invariance of the Nambu-Goto action via $SO(1,5)$ (`main.tex:219, 228`).
* `Papers.arxiv_1903_10508.virasoro_of_eom_and_null`: contracting Eq. (12) with `X_i`
  on `X_i² = 0` recovers Eq. (11) (`main.tex:269`).
* `Papers.arxiv_1903_10508.secondVirasoro_of_eom_and_virasoro`,
  `Papers.arxiv_1903_10508.eta_extracted_from_secondVirasoro_deriv`: secondary Virasoro
  constraint Eq. (13) and extraction of `η_i` (`main.tex:269-276`).
* `Papers.arxiv_1903_10508.hasDerivAt_totalChargeOp_zero`,
  `Papers.arxiv_1903_10508.blockDiagChargeMat`: total $SO(1,5)$ charge conservation and
  Cartan block-diagonal normal form (`main.tex:278-282`).
* `Papers.arxiv_1903_10508.rSq_second_deriv_eq_of_eom`,
  `Papers.arxiv_1903_10508.rSq_second_deriv_eq_four_mul_of_virasoro`,
  `Papers.arxiv_1903_10508.rSq_second_deriv_eq_eight_mul_of_zero_energy`,
  `Papers.arxiv_1903_10508.rSq_evolution_paper_claim_false`,
  `Papers.arxiv_1903_10508.rSq_stays_zero_of_eom_and_virasoro`: exact `R²` evolution,
  counterexample to the literal `main.tex:284` coefficients, and persistence of `R = 0`.
* `Papers.arxiv_1903_10508.continuum_limit_dot_sub_taylor`: large-$J$ AdS$_5$ continuum
  Taylor expansion (`main.tex:344`).

## Source correspondence

* `main.tex:219, 228`: `nambuGotoLagrangian6D_lorentz_invariant`,
  `nambuGotoLagrangian4D_conformal_invariant`
* `main.tex:269`: `virasoro_of_eom_and_null`
* `main.tex:269-276` (Eq. (13)): `secondVirasoro_of_eom_and_virasoro`,
  `eta_extracted_from_secondVirasoro_deriv`
* `main.tex:278-282` (Eq. (14)): `hasDerivAt_totalChargeOp_zero`, `blockDiagChargeMat`
* `main.tex:284`: `rSq_second_deriv_eq_of_eom`, `rSq_second_deriv_eq_four_mul_of_virasoro`,
  `rSq_evolution_paper_claim_false`, `rSq_stays_zero_of_eom_and_virasoro`
* `main.tex:344`: `continuum_limit_dot_sub_taylor`

## Formalization notes

* `main.tex:284`: `rSq_evolution_paper_claim_false` refutes the literal paper equations
  `2 ∂_t² R² = η_i R²` and `2 ∂_t² R² = R²`; the sharp identities are
  `∂_t² R² = 4 η_i R² - 2 (Ẋ_i² - ℒ)` (`rSq_second_deriv_eq_of_eom`), giving
  `∂_t² R² = 4 R²` under Virasoro (Eq. (11)) and `∂_t² R² = 8 R²` under zero energy
  density of Eq. (2). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1903_10508

open Real Matrix Filter Topology

/-! ### Private Lorentz differentiation helpers -/

private lemma lorentzForm_add_left' (u v w : Vec15) :
    TauCeti.lorentzForm (u + v) w = TauCeti.lorentzForm u w + TauCeti.lorentzForm v w := by
  rw [map_add]; rfl

private lemma lorentzForm_add_right' (u v w : Vec15) :
    TauCeti.lorentzForm u (v + w) = TauCeti.lorentzForm u v + TauCeti.lorentzForm u w :=
  map_add (TauCeti.lorentzForm u) v w

private lemma lorentzForm_smul_left' (c : ℝ) (u v : Vec15) :
    TauCeti.lorentzForm (c • u) v = c * TauCeti.lorentzForm u v := by
  rw [map_smul]; rfl

private lemma lorentzForm_smul_right' (c : ℝ) (u v : Vec15) :
    TauCeti.lorentzForm u (c • v) = c * TauCeti.lorentzForm u v :=
  map_smul (TauCeti.lorentzForm u) c v

private noncomputable def lorentzBilinD : Vec15 →L[ℝ] Vec15 →L[ℝ] ℝ where
  toFun u := TauCeti.lorentzForm u
  map_add' u v := ContinuousLinearMap.ext fun w ↦ lorentzForm_add_left' u v w
  map_smul' c u := ContinuousLinearMap.ext fun w ↦ lorentzForm_smul_left' c u w
  cont := TauCeti.lorentzForm.continuous

private lemma hasDerivAt_lorentzForm' {X Y : ℝ → Vec15} {X' Y' : Vec15} {t : ℝ}
    (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (Y s))
      (TauCeti.lorentzForm X' (Y t) + TauCeti.lorentzForm (X t) Y') t := by
  have hfun : (fun s ↦ TauCeti.lorentzForm (X s) (Y s)) =
      fun s ↦ inner ℝ (X s).2 (Y s).2 - (X s).1 * (Y s).1 :=
    funext fun s ↦ TauCeti.lorentzForm_apply (X s) (Y s)
  rw [hfun]
  have hfstX : HasDerivAt (fun s ↦ (X s).1) X'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t hX
  have hfstY : HasDerivAt (fun s ↦ (Y s).1) Y'.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t hY
  have hsndX : HasDerivAt (fun s ↦ (X s).2) X'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t hX
  have hsndY : HasDerivAt (fun s ↦ (Y s).2) Y'.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 5))).hasFDerivAt.comp_hasDerivAt t hY
  refine ((hsndX.inner ℝ hsndY).sub (hfstX.mul hfstY)).congr_deriv ?_
  rw [TauCeti.lorentzForm_apply, TauCeti.lorentzForm_apply]
  ring

private lemma hasDerivAt_lorentzForm_self' {X : ℝ → Vec15} {X' : Vec15} {t : ℝ}
    (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (X s))
      (2 * TauCeti.lorentzForm (X t) X') t := by
  refine (hasDerivAt_lorentzForm' hX hX).congr_deriv ?_
  rw [TauCeti.lorentzForm_comm X' (X t)]; ring

/-! ### 1. Global conformal invariance via `SO(1,5)` -/

/-- The uplifted 6D Nambu-Goto Lagrangian `\label{Lup}` is invariant under all `O(1,5)` linear
isometries of `Vec15` (`main.tex:219, 228, 240`). -/
theorem nambuGotoLagrangian6D_lorentz_invariant (J : ℕ) [NeZero J]
    (Λ : Vec15 →ₗ[ℝ] Vec15)
    (hΛ : ∀ u v : Vec15, TauCeti.lorentzForm (Λ u) (Λ v) = TauCeti.lorentzForm u v)
    (X V : Fin J → Vec15) :
    nambuGotoLagrangian6D J (fun i ↦ Λ (X i)) (fun i ↦ Λ (V i)) =
      nambuGotoLagrangian6D J X V := by
  simp only [nambuGotoLagrangian6D_def, hΛ]

/-- Global conformal invariance of the 4D Nambu-Goto fishchain Lagrangian `\label{Sng}`:
applying an `O(1,5)` isometry `Λ` to the lightcone lift of `x_i(t)` and projecting back via
`lightconeProj` preserves `nambuGotoLagrangian4D` (`main.tex:219, 228, 240`). -/
theorem nambuGotoLagrangian4D_conformal_invariant (J : ℕ) [NeZero J] (xi : ℝ)
    (Λ : Vec15 →L[ℝ] Vec15)
    (hΛ : ∀ u v : Vec15, TauCeti.lorentzForm (Λ u) (Λ v) = TauCeti.lorentzForm u v)
    {X : Fin J → ℝ → Vec15} {t₀ : ℝ}
    (hnull : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hX : ∀ i, DifferentiableAt ℝ (X i) t₀)
    (hXp : ∀ i, lightconePlus (X i t₀) ≠ 0)
    (hΛXp : ∀ i, lightconePlus (Λ (X i t₀)) ≠ 0) :
    nambuGotoLagrangian4D J xi
        (fun i ↦ lightconeProj (Λ (X i t₀)))
        (fun i ↦ deriv (fun s ↦ lightconeProj (Λ (X i s))) t₀) =
      nambuGotoLagrangian4D J xi
        (fun i ↦ lightconeProj (X i t₀))
        (fun i ↦ deriv (fun s ↦ lightconeProj (X i s)) t₀) := by
  have hnull' : ∀ i s, TauCeti.lorentzForm (Λ (X i s)) (Λ (X i s)) = 0 := fun i s ↦ by
    rw [hΛ, hnull]
  have hX' : ∀ i, DifferentiableAt ℝ (fun s ↦ Λ (X i s)) t₀ := fun i ↦
    (Λ.hasFDerivAt.comp_hasDerivAt t₀ (hX i).hasDerivAt).differentiableAt
  have hderiv' : ∀ i, deriv (fun s ↦ Λ (X i s)) t₀ = Λ (deriv (X i) t₀) := fun i ↦
    (Λ.hasFDerivAt.comp_hasDerivAt t₀ (hX i).hasDerivAt).deriv
  have hLHS := nambuGotoLagrangian6D_eq_nambuGotoLagrangian4D J xi hnull' hΛXp hX'
  have hRHS := nambuGotoLagrangian6D_eq_nambuGotoLagrangian4D J xi hnull hXp hX
  rw [← hLHS, ← hRHS]
  congr 1
  simp_rw [hderiv']
  exact nambuGotoLagrangian6D_lorentz_invariant J Λ.toLinearMap hΛ
    (fun i ↦ X i t₀) (fun i ↦ deriv (X i) t₀)

/-! ### 2. Virasoro constraints and extraction of `η_i` from `\label{eomX}` -/

/-- Contracting the equation of motion `\label{eomX}` with `X_i` on the lightcone `X_i² = 0`
recovers the first Virasoro constraint `\label{Virasoro}`: `Ẋ_i² = ℒ` (`main.tex:269`). -/
theorem virasoro_of_eom_and_null {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {t : ℝ} {i : Fin J}
    (heom : IsFishchainEOM X eta t)
    (hnull : ∀ s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hX : ContDiffAt ℝ 2 (X i) t)
    (hXp : TauCeti.lorentzForm (X (i + 1) t) (X i t) ≠ 0)
    (hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0) :
    TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) =
      fishchainPotential (fun k ↦ X k t) := by
  rw [isFishchainEOM_def] at heom
  have hX1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (X i) s :=
    ((hX.of_le one_le_two).eventually (by norm_num)).mono fun s hs ↦
      hs.differentiableAt one_ne_zero
  have horth_ev : ∀ᶠ s in 𝓝 t, TauCeti.lorentzForm (X i s) (deriv (X i) s) = 0 := by
    filter_upwards [hX1] with s hs
    have h0 : HasDerivAt (fun r ↦ TauCeti.lorentzForm (X i r) (X i r)) 0 s := by
      simpa [hnull] using hasDerivAt_const s (0 : ℝ)
    linarith [(hasDerivAt_lorentzForm_self' hs.hasDerivAt).unique h0]
  have hd_X : HasDerivAt (X i) (deriv (X i) t) t :=
    (hX.differentiableAt two_ne_zero).hasDerivAt
  have hd_V : HasDerivAt (fun s ↦ deriv (X i) s) (deriv (fun s ↦ deriv (X i) s) t) t :=
    ((hX.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd_orth : HasDerivAt (fun s ↦ TauCeti.lorentzForm (X i s) (deriv (X i) s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq horth_ev
  have hsum0 : TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) +
      TauCeti.lorentzForm (X i t) (deriv (fun s ↦ deriv (X i) s) t) = 0 :=
    (hasDerivAt_lorentzForm' hd_X hd_V).unique hd_orth
  have hcontract : TauCeti.lorentzForm (X i t) (deriv (fun s ↦ deriv (X i) s) t) =
      -fishchainPotential (fun k ↦ X k t) := by
    rw [heom i, map_sub, lorentzForm_smul_right', lorentzForm_smul_right', lorentzForm_add_right',
      lorentzForm_smul_right', lorentzForm_smul_right', hnull t,
      TauCeti.lorentzForm_comm (X i t) (X (i + 1) t)]
    field_simp [hXp, hXm]
    ring
  linarith

/-- Contracting the equation of motion `\label{eomX}` with `Ẋ_i` yields the secondary Virasoro
constraint `\label{Vir2}`, whose right-hand side `-∂_t log ℒ` is independent of the site index
`i` (`main.tex:269-273`). -/
theorem secondVirasoro_of_eom_and_virasoro {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {t : ℝ} {i : Fin J}
    (heom : IsFishchainEOM X eta t)
    (hnull : ∀ s, TauCeti.lorentzForm (X i s) (X i s) = 0)
    (hX : ContDiffAt ℝ 2 (X i) t)
    (hVir : (fun s ↦ TauCeti.lorentzForm (deriv (X i) s) (deriv (X i) s)) =ᶠ[𝓝 t]
      fun s ↦ fishchainPotential (fun k ↦ X k s))
    (hLpos : 0 < fishchainPotential (fun k ↦ X k t))
    (hXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0) :
    TauCeti.lorentzForm (deriv (X i) t) (X (i + 1) t) /
        TauCeti.lorentzForm (X i t) (X (i + 1) t) +
      TauCeti.lorentzForm (deriv (X i) t) (X (i - 1) t) /
        TauCeti.lorentzForm (X i t) (X (i - 1) t) =
      -deriv (fun s ↦ Real.log (fishchainPotential (fun k ↦ X k s))) t := by
  rw [isFishchainEOM_def] at heom
  have hd_X : HasDerivAt (X i) (deriv (X i) t) t :=
    (hX.differentiableAt two_ne_zero).hasDerivAt
  have hd_V : HasDerivAt (fun s ↦ deriv (X i) s) (deriv (fun s ↦ deriv (X i) s) t) t :=
    ((hX.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have horth : TauCeti.lorentzForm (X i t) (deriv (X i) t) = 0 := by
    have h0 : HasDerivAt (fun r ↦ TauCeti.lorentzForm (X i r) (X i r)) 0 t := by
      simpa [hnull] using hasDerivAt_const t (0 : ℝ)
    linarith [(hasDerivAt_lorentzForm_self' hd_X).unique h0]
  have hd_L : HasDerivAt (fun s ↦ fishchainPotential (fun k ↦ X k s))
      (2 * TauCeti.lorentzForm (deriv (X i) t) (deriv (fun s ↦ deriv (X i) s) t)) t :=
    (hasDerivAt_lorentzForm_self' hd_V).congr_of_eventuallyEq hVir.symm
  have hd_logL : HasDerivAt (fun s ↦ Real.log (fishchainPotential (fun k ↦ X k s)))
      (2 * TauCeti.lorentzForm (deriv (X i) t) (deriv (fun s ↦ deriv (X i) s) t) /
        fishchainPotential (fun k ↦ X k t)) t :=
    hd_L.log hLpos.ne'
  rw [hd_logL.deriv, heom i, map_sub, lorentzForm_smul_right', lorentzForm_smul_right',
    lorentzForm_add_right', lorentzForm_smul_right', lorentzForm_smul_right',
    TauCeti.lorentzForm_comm (deriv (X i) t) (X i t), horth,
    TauCeti.lorentzForm_comm (X (i + 1) t) (X i t)]
  have hLne : fishchainPotential (fun k ↦ X k t) ≠ 0 := hLpos.ne'
  field_simp [hLne, hXp, hXm]
  ring

/-- Differentiating the secondary Virasoro constraint `\label{Vir2}` with respect to `t` and
substituting `Ẍ_i` from `\label{eomX}` isolates `4 η_i(t)` linearly, uniquely determining `η_i`
in terms of `X`, `Ẋ`, and `ℒ` (`main.tex:276`). -/
theorem eta_extracted_from_secondVirasoro_deriv {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {t : ℝ} {i : Fin J}
    (heom : IsFishchainEOM X eta t)
    (hXi : ContDiffAt ℝ 2 (X i) t)
    (hXp_diff : DifferentiableAt ℝ (X (i + 1)) t)
    (hXm_diff : DifferentiableAt ℝ (X (i - 1)) t)
    (hXp : TauCeti.lorentzForm (X i t) (X (i + 1) t) ≠ 0)
    (hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0)
    {dVir2 : ℝ}
    (hVir2_deriv : HasDerivAt (fun s ↦
        TauCeti.lorentzForm (deriv (X i) s) (X (i + 1) s) /
          TauCeti.lorentzForm (X i s) (X (i + 1) s) +
        TauCeti.lorentzForm (deriv (X i) s) (X (i - 1) s) /
          TauCeti.lorentzForm (X i s) (X (i - 1) s)) dVir2 t) :
    4 * eta i t = dVir2 +
      (fishchainPotential (fun k ↦ X k t) / 2) *
        (TauCeti.lorentzForm (X (i + 1) t) (X (i + 1) t) /
            TauCeti.lorentzForm (X i t) (X (i + 1) t) ^ 2 +
          TauCeti.lorentzForm (X (i - 1) t) (X (i - 1) t) /
            TauCeti.lorentzForm (X i t) (X (i - 1) t) ^ 2 +
          2 * TauCeti.lorentzForm (X (i - 1) t) (X (i + 1) t) /
            (TauCeti.lorentzForm (X i t) (X (i + 1) t) *
              TauCeti.lorentzForm (X i t) (X (i - 1) t))) -
      ((TauCeti.lorentzForm (deriv (X i) t) (deriv (X (i + 1)) t) *
          TauCeti.lorentzForm (X i t) (X (i + 1) t) -
        TauCeti.lorentzForm (deriv (X i) t) (X (i + 1) t) *
          (TauCeti.lorentzForm (deriv (X i) t) (X (i + 1) t) +
            TauCeti.lorentzForm (X i t) (deriv (X (i + 1)) t))) /
          TauCeti.lorentzForm (X i t) (X (i + 1) t) ^ 2 +
        (TauCeti.lorentzForm (deriv (X i) t) (deriv (X (i - 1)) t) *
          TauCeti.lorentzForm (X i t) (X (i - 1) t) -
        TauCeti.lorentzForm (deriv (X i) t) (X (i - 1) t) *
          (TauCeti.lorentzForm (deriv (X i) t) (X (i - 1) t) +
            TauCeti.lorentzForm (X i t) (deriv (X (i - 1)) t))) /
          TauCeti.lorentzForm (X i t) (X (i - 1) t) ^ 2) := by
  rw [isFishchainEOM_def] at heom
  have hd_X : HasDerivAt (X i) (deriv (X i) t) t :=
    (hXi.differentiableAt two_ne_zero).hasDerivAt
  have hd_V : HasDerivAt (fun s ↦ deriv (X i) s) (deriv (fun s ↦ deriv (X i) s) t) t :=
    ((hXi.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd_p := (hasDerivAt_lorentzForm' hd_V hXp_diff.hasDerivAt).div
    (hasDerivAt_lorentzForm' hd_X hXp_diff.hasDerivAt) hXp
  have hd_m := (hasDerivAt_lorentzForm' hd_V hXm_diff.hasDerivAt).div
    (hasDerivAt_lorentzForm' hd_X hXm_diff.hasDerivAt) hXm
  have heq := (hd_p.add hd_m).unique hVir2_deriv
  have hAp : TauCeti.lorentzForm (deriv (fun s ↦ deriv (X i) s) t) (X (i + 1) t) =
      2 * eta i t * TauCeti.lorentzForm (X i t) (X (i + 1) t) -
      (fishchainPotential (fun k ↦ X k t) / 2) *
        ((TauCeti.lorentzForm (X i t) (X (i + 1) t))⁻¹ *
            TauCeti.lorentzForm (X (i + 1) t) (X (i + 1) t) +
          (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ *
            TauCeti.lorentzForm (X (i - 1) t) (X (i + 1) t)) := by
    rw [heom i, TauCeti.lorentzForm_comm (_ - _) (X (i + 1) t), map_sub,
      lorentzForm_smul_right', lorentzForm_smul_right', lorentzForm_add_right',
      lorentzForm_smul_right', lorentzForm_smul_right',
      TauCeti.lorentzForm_comm (X (i + 1) t) (X i t),
      TauCeti.lorentzForm_comm (X (i + 1) t) (X (i - 1) t)]
  have hAm : TauCeti.lorentzForm (deriv (fun s ↦ deriv (X i) s) t) (X (i - 1) t) =
      2 * eta i t * TauCeti.lorentzForm (X i t) (X (i - 1) t) -
      (fishchainPotential (fun k ↦ X k t) / 2) *
        ((TauCeti.lorentzForm (X i t) (X (i + 1) t))⁻¹ *
            TauCeti.lorentzForm (X (i - 1) t) (X (i + 1) t) +
          (TauCeti.lorentzForm (X i t) (X (i - 1) t))⁻¹ *
            TauCeti.lorentzForm (X (i - 1) t) (X (i - 1) t)) := by
    rw [heom i, TauCeti.lorentzForm_comm (_ - _) (X (i - 1) t), map_sub,
      lorentzForm_smul_right', lorentzForm_smul_right', lorentzForm_add_right',
      lorentzForm_smul_right', lorentzForm_smul_right',
      TauCeti.lorentzForm_comm (X (i + 1) t) (X i t),
      TauCeti.lorentzForm_comm (X (i - 1) t) (X i t)]
  rw [hAp, hAm] at heq
  rw [← heq]
  field_simp [hXp, hXm]
  ring

/-! ### 3. Total `SO(1,5)` charge conservation and block-diagonal normal form -/

/-- Conservation of the total `SO(1,5)` charge `𝒬 = ∑_i q_i` from the discrete continuity
equation `\label{qcons}`: `∂_t q_i = (ℒ/2)(j_{i+1} - j_i)` telescopes around the closed chain
(`main.tex:278-280`). -/
theorem hasDerivAt_totalChargeOp_zero {J : ℕ} [NeZero J]
    {X V : Fin J → ℝ → Vec15} {Lval : ℝ → ℝ} {t : ℝ}
    (hQ : ∀ i : Fin J, HasDerivAt
      (fun s ↦ (chargeOp (X i s) (V i s)).toContinuousLinearMap)
      (((Lval t / 2) • (currentOp (X i t) (X (i + 1) t) -
        currentOp (X (i - 1) t) (X i t))).toContinuousLinearMap) t) :
    HasDerivAt
      (fun s ↦ (totalChargeOp (fun k ↦ X k s) (fun k ↦ V k s)).toContinuousLinearMap)
      0 t := by
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hQ i
  have hfun : (fun s ↦ ∑ i : Fin J, (chargeOp (X i s) (V i s)).toContinuousLinearMap) =
      fun s ↦ (totalChargeOp (fun k ↦ X k s) (fun k ↦ V k s)).toContinuousLinearMap := by
    funext s
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [totalChargeOp_def]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [sum_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    LinearMap.sub_apply, zero_apply, ← Finset.smul_sum, Finset.sum_sub_distrib]
  have hshift : (∑ i : Fin J, currentOp (X (i - 1) t) (X i t) w) =
      ∑ i : Fin J, currentOp (X i t) (X (i + 1) t) w :=
    Finset.sum_equiv (Equiv.subRight (1 : Fin J)) (fun _ ↦ by simp) (fun i _ ↦ by
      simp [sub_add_cancel])
  rw [hshift, sub_self, smul_zero]

/-- Cartan block-diagonal normal form of the global `SO(1,5)` charge matrix `𝒬^{MN}` with
non-zero elements `𝒬^{-1,0} = i 𝒟`, `𝒬^{1,2} = 𝒮₁`, `𝒬^{3,4} = 𝒮₂` (`main.tex:281-282`). -/
def blockDiagChargeMat (D S₁ S₂ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, Complex.I * D, 0, 0, 0, 0;
    -Complex.I * D, 0, 0, 0, 0, 0;
    0, 0, 0, S₁, 0, 0;
    0, 0, -S₁, 0, 0, 0;
    0, 0, 0, 0, 0, S₂;
    0, 0, 0, 0, -S₂, 0]

lemma blockDiagChargeMat_def (D S₁ S₂ : ℂ) :
    blockDiagChargeMat D S₁ S₂ =
      !![0, Complex.I * D, 0, 0, 0, 0;
        -Complex.I * D, 0, 0, 0, 0, 0;
        0, 0, 0, S₁, 0, 0;
        0, 0, -S₁, 0, 0, 0;
        0, 0, 0, 0, 0, S₂;
        0, 0, 0, 0, -S₂, 0] := by
  rw [blockDiagChargeMat]

/-- `blockDiagChargeMat D S₁ S₂` is antisymmetric (`𝒬ᵀ = -𝒬`). -/
theorem blockDiagChargeMat_transpose (D S₁ S₂ : ℂ) :
    (blockDiagChargeMat D S₁ S₂)ᵀ = -blockDiagChargeMat D S₁ S₂ := by
  rw [blockDiagChargeMat_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The lowered operator `𝒬^{M}{}_N = 𝒬^{MP} η_{PN}` of `blockDiagChargeMat D S₁ S₂` is
`η`-skew-adjoint (`η (𝒬 η) + (𝒬 η)ᵀ η = 0`), placing it in `so(1,5; ℂ)`. -/
theorem blockDiagChargeMat_mem_so15 (D S₁ S₂ : ℂ) :
    eta6C * (blockDiagChargeMat D S₁ S₂ * eta6C) +
      (blockDiagChargeMat D S₁ S₂ * eta6C)ᵀ * eta6C = 0 := by
  have hetaT : eta6Cᵀ = eta6C := by rw [eta6C_def, Matrix.diagonal_transpose]
  rw [Matrix.transpose_mul, hetaT, blockDiagChargeMat_transpose, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]

/-- Quadratic Casimir trace `tr((𝒬 η)²) = -2 (𝒟² + 𝒮₁² + 𝒮₂²)` of the block-diagonal `SO(1,5)`
charge matrix (`main.tex:281-282`). -/
theorem trace_blockDiagChargeMat_mul_eta6C_sq (D S₁ S₂ : ℂ) :
    ((blockDiagChargeMat D S₁ S₂ * eta6C) * (blockDiagChargeMat D S₁ S₂ * eta6C)).trace =
      -2 * (D ^ 2 + S₁ ^ 2 + S₂ ^ 2) := by
  have hQeta : blockDiagChargeMat D S₁ S₂ * eta6C =
      !![0, Complex.I * D, 0, 0, 0, 0;
        Complex.I * D, 0, 0, 0, 0, 0;
        0, 0, 0, S₁, 0, 0;
        0, 0, -S₁, 0, 0, 0;
        0, 0, 0, 0, 0, S₂;
        0, 0, 0, 0, -S₂, 0] := by
    rw [blockDiagChargeMat_def, eta6C_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hQeta]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  linear_combination 2 * D ^ 2 * hI

/-! ### 4. Dynamical evolution of `R²(t)`, coefficient erratum (`main.tex:284`), and `R = 0` -/

/-- Exact dynamical identity obtained by contracting `\label{eomX}` with `X_i` when
`X_i(s)² = -R²(s)`: `∂_t²(R²) = 4 η_i R² - 2 (Ẋ_i² - ℒ)` (`main.tex:284`). -/
theorem rSq_second_deriv_eq_of_eom {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {R2 : ℝ → ℝ} {t : ℝ} {i : Fin J}
    (heom : IsFishchainEOM X eta t)
    (hR : ∀ s, TauCeti.lorentzForm (X i s) (X i s) = -R2 s)
    (hX : ContDiffAt ℝ 2 (X i) t)
    (hXp : TauCeti.lorentzForm (X (i + 1) t) (X i t) ≠ 0)
    (hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0) :
    deriv (fun s ↦ deriv R2 s) t =
      4 * eta i t * R2 t -
        2 * (TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) -
          fishchainPotential (fun k ↦ X k t)) := by
  rw [isFishchainEOM_def] at heom
  have hX1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (X i) s :=
    ((hX.of_le one_le_two).eventually (by norm_num)).mono fun s hs ↦
      hs.differentiableAt one_ne_zero
  have hR_eq : R2 = fun s ↦ -TauCeti.lorentzForm (X i s) (X i s) :=
    funext fun s ↦ by linarith [hR s]
  have hderivR_ev : (fun s ↦ deriv R2 s) =ᶠ[𝓝 t]
      fun s ↦ -2 * TauCeti.lorentzForm (X i s) (deriv (X i) s) := by
    filter_upwards [hX1] with s hs
    have hd : HasDerivAt R2 (-(2 * TauCeti.lorentzForm (X i s) (deriv (X i) s))) s := by
      rw [hR_eq]
      exact (hasDerivAt_lorentzForm_self' hs.hasDerivAt).neg
    rw [hd.deriv]; ring
  have hd_X : HasDerivAt (X i) (deriv (X i) t) t :=
    (hX.differentiableAt two_ne_zero).hasDerivAt
  have hd_V : HasDerivAt (fun s ↦ deriv (X i) s) (deriv (fun s ↦ deriv (X i) s) t) t :=
    ((hX.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd2 : HasDerivAt (fun s ↦ deriv R2 s)
      (-2 * (TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) +
        TauCeti.lorentzForm (X i t) (deriv (fun s ↦ deriv (X i) s) t))) t :=
    ((hasDerivAt_lorentzForm' hd_X hd_V).const_mul (-2)).congr_of_eventuallyEq hderivR_ev
  have hcontract : TauCeti.lorentzForm (X i t) (deriv (fun s ↦ deriv (X i) s) t) =
      -2 * eta i t * R2 t - fishchainPotential (fun k ↦ X k t) := by
    rw [heom i, map_sub, lorentzForm_smul_right', lorentzForm_smul_right', lorentzForm_add_right',
      lorentzForm_smul_right', lorentzForm_smul_right', hR t,
      TauCeti.lorentzForm_comm (X i t) (X (i + 1) t)]
    field_simp [hXp, hXm]
    ring
  rw [hd2.deriv, hcontract]
  ring

/-- Sharp repair of `main.tex:284` under the Virasoro constraint `\label{Virasoro}`
(`Ẋ_i² = ℒ`): `∂_t²(R²) = 4 η_i R²` at every site `i`, and summing over `i` with `∑ η_i = J`
gives `∂_t²(R²) = 4 R²`. -/
theorem rSq_second_deriv_eq_four_mul_of_virasoro {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {R2 : ℝ → ℝ} {t : ℝ}
    (heom : IsFishchainEOM X eta t)
    (hR : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = -R2 s)
    (hX : ∀ i, ContDiffAt ℝ 2 (X i) t)
    (hVir : ∀ i, TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) =
      fishchainPotential (fun k ↦ X k t))
    (heta_sum : ∑ i : Fin J, eta i t = (J : ℝ))
    (hXp : ∀ i, TauCeti.lorentzForm (X (i + 1) t) (X i t) ≠ 0) :
    (∀ i : Fin J, deriv (fun s ↦ deriv R2 s) t = 4 * eta i t * R2 t) ∧
      deriv (fun s ↦ deriv R2 s) t = 4 * R2 t := by
  have hsite : ∀ i : Fin J, deriv (fun s ↦ deriv R2 s) t = 4 * eta i t * R2 t := fun i ↦ by
    have hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0 := by
      have h := hXp (i - 1)
      rwa [sub_add_cancel] at h
    have h1 := rSq_second_deriv_eq_of_eom heom (hR i) (hX i) (hXp i) hXm
    rw [hVir i, sub_self, mul_zero, sub_zero] at h1
    exact h1
  refine ⟨hsite, ?_⟩
  have hsum : (J : ℝ) * deriv (fun s ↦ deriv R2 s) t = (J : ℝ) * (4 * R2 t) := by
    calc (J : ℝ) * deriv (fun s ↦ deriv R2 s) t
        = ∑ _i : Fin J, deriv (fun s ↦ deriv R2 s) t := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin J, 4 * eta i t * R2 t := Finset.sum_congr rfl fun i _ ↦ hsite i
      _ = 4 * (∑ i : Fin J, eta i t) * R2 t := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (J : ℝ) * (4 * R2 t) := by rw [heta_sum]; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne J)) hsum

/-- Sharp repair of `main.tex:284` under the zero-energy constraint of `\label{actf}`
(`Ẋ_i² = ℒ - 2 R²`): `∂_t²(R²) = 4 (η_i + 1) R²` at every site `i`, and summing over `i` with
`∑ η_i = J` gives `∂_t²(R²) = 8 R²`. -/
theorem rSq_second_deriv_eq_eight_mul_of_zero_energy {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {R2 : ℝ → ℝ} {t : ℝ}
    (heom : IsFishchainEOM X eta t)
    (hR : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = -R2 s)
    (hX : ∀ i, ContDiffAt ℝ 2 (X i) t)
    (hE0 : ∀ i, TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) =
      fishchainPotential (fun k ↦ X k t) - 2 * R2 t)
    (heta_sum : ∑ i : Fin J, eta i t = (J : ℝ))
    (hXp : ∀ i, TauCeti.lorentzForm (X (i + 1) t) (X i t) ≠ 0) :
    (∀ i : Fin J, deriv (fun s ↦ deriv R2 s) t = 4 * eta i t * R2 t + 4 * R2 t) ∧
      deriv (fun s ↦ deriv R2 s) t = 8 * R2 t := by
  have hsite : ∀ i : Fin J, deriv (fun s ↦ deriv R2 s) t = 4 * eta i t * R2 t + 4 * R2 t :=
    fun i ↦ by
    have hXm : TauCeti.lorentzForm (X i t) (X (i - 1) t) ≠ 0 := by
      have h := hXp (i - 1)
      rwa [sub_add_cancel] at h
    have h1 := rSq_second_deriv_eq_of_eom heom (hR i) (hX i) (hXp i) hXm
    rw [hE0 i] at h1
    linarith
  refine ⟨hsite, ?_⟩
  have hsum : (J : ℝ) * deriv (fun s ↦ deriv R2 s) t = (J : ℝ) * (8 * R2 t) := by
    calc (J : ℝ) * deriv (fun s ↦ deriv R2 s) t
        = ∑ _i : Fin J, deriv (fun s ↦ deriv R2 s) t := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin J, (4 * eta i t * R2 t + 4 * R2 t) := Finset.sum_congr rfl fun i _ ↦ hsite i
      _ = 4 * (∑ i : Fin J, eta i t) * R2 t + (J : ℝ) * (4 * R2 t) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            Finset.mul_sum, Finset.sum_mul]
      _ = (J : ℝ) * (8 * R2 t) := by rw [heta_sum]; ring
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne J)) hsum

/-- Coefficient erratum (`main.tex:284`): the literal paper claims `2 ∂_t² R² = η_i R²` and
`2 ∂_t² R² = R²` are false even when all standing assumptions (`IsFishchainEOM`, `X_i² = -R²`,
`∑ η_i = J`, `0 < -X_i · X_{i+1}`, and Virasoro `Ẋ_i² = ℒ`) hold jointly on a smooth `J = 2`
trajectory with `R²(0) = 1 > 0`. Here `2 ∂_t² R²(0) = 8 ≠ 1 = R²(0) = η_i(0) R²(0)`. -/
theorem rSq_evolution_paper_claim_false :
    ∃ (X : Fin 2 → ℝ → Vec15) (eta : Fin 2 → ℝ → ℝ) (R2 : ℝ → ℝ),
      (∀ i, ContDiff ℝ 2 (X i)) ∧
      (∀ i s, TauCeti.lorentzForm (X i s) (X i s) = -R2 s) ∧
      (0 < R2 0) ∧
      (∀ i, 0 < -TauCeti.lorentzForm (X i 0) (X (i + 1) 0)) ∧
      (∑ i : Fin 2, eta i 0 = 2) ∧
      IsFishchainEOM X eta 0 ∧
      (∀ i, TauCeti.lorentzForm (deriv (X i) 0) (deriv (X i) 0) =
        fishchainPotential (fun k ↦ X k 0)) ∧
      (∀ i, 2 * deriv (fun s ↦ deriv R2 s) 0 ≠ eta i 0 * R2 0) ∧
      (2 * deriv (fun s ↦ deriv R2 s) 0 ≠ R2 0) := by
  let a : ℝ → ℝ := fun t ↦ Real.sqrt 2 * (1 + (10 / 9 : ℝ) * t ^ 2)
  let b : ℝ → ℝ := fun t ↦ 1 + (11 / 9 : ℝ) * t ^ 2
  let ω : ℝ := Real.sqrt (2 / 3)
  let sgn : Fin 2 → ℝ := ![1, -1]
  let X : Fin 2 → ℝ → Vec15 := fun i t ↦
    (a t, WithLp.toLp 2 ![0, sgn i * b t * Real.cos (ω * t),
      sgn i * b t * Real.sin (ω * t), 0, 0])
  let eta : Fin 2 → ℝ → ℝ := fun _ _ ↦ 1
  let R2 : ℝ → ℝ := fun t ↦ a t ^ 2 - b t ^ 2
  have ha0 : a 0 = Real.sqrt 2 := by simp [a]
  have hb0 : b 0 = 1 := by simp [b]
  have hω2 : ω ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_cd : ContDiff ℝ 2 a :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
  have hb_cd : ContDiff ℝ 2 b :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hX_cd : ∀ i : Fin 2, ContDiff ℝ 2 (X i) := fun i ↦ by
    refine ha_cd.prodMk ?_
    refine (EuclideanSpace.equiv (Fin 5) ℝ).symm.contDiff.comp ?_
    refine contDiff_pi.mpr fun k ↦ ?_
    fin_cases k
    · exact contDiff_const
    · exact (contDiff_const.mul hb_cd).mul
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact (contDiff_const.mul hb_cd).mul
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const
    · exact contDiff_const
  have hX_lor : ∀ i j : Fin 2, ∀ s : ℝ,
      TauCeti.lorentzForm (X i s) (X j s) =
        -(a s ^ 2) + sgn i * sgn j * b s ^ 2 := fun i j s ↦ by
    rw [TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [X, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, add_zero, zero_add]
    have htrig := Real.sin_sq_add_cos_sq (ω * s)
    linear_combination sgn i * sgn j * b s ^ 2 * htrig
  have hR : ∀ i s, TauCeti.lorentzForm (X i s) (X i s) = -R2 s := fun i s ↦ by
    rw [hX_lor]
    have hsgn : sgn i * sgn i = 1 := by fin_cases i <;> simp [sgn]
    simp only [R2, hsgn, one_mul]; ring
  have hR0 : R2 0 = 1 := by simp [R2, ha0, hb0, hsqrt2]; norm_num
  have hpair : ∀ i : Fin 2, TauCeti.lorentzForm (X i 0) (X (i + 1) 0) = -3 := fun i ↦ by
    rw [hX_lor]
    have hsgn : sgn i * sgn (i + 1) = -1 := by fin_cases i <;> simp [sgn]
    rw [hsgn, ha0, hb0, hsqrt2]; ring
  have hpot0 : fishchainPotential (fun k ↦ X k 0) = 2 / 3 := by
    rw [fishchainPotential_def]
    simp only [Fin.prod_univ_two, Fin.isValue, show (0 : Fin 2) + 1 = 1 from rfl,
      show (1 : Fin 2) + 1 = 0 from rfl]
    have h01 := hpair 0
    have h10 := hpair 1
    simp only [Fin.isValue, show (0 : Fin 2) + 1 = 1 from rfl,
      show (1 : Fin 2) + 1 = 0 from rfl] at h01 h10
    rw [h01, h10]
    norm_num
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num [Real.rpow_neg_one]
  have hd_a : ∀ t : ℝ, HasDerivAt a (Real.sqrt 2 * (20 / 9 : ℝ) * t) t := fun t ↦ by
    have h := (((hasDerivAt_pow 2 t).const_mul (10 / 9 : ℝ)).const_add (1 : ℝ)).const_mul
      (Real.sqrt 2)
    refine h.congr_deriv ?_; ring
  have hd_b : ∀ t : ℝ, HasDerivAt b ((22 / 9 : ℝ) * t) t := fun t ↦ by
    have h := ((hasDerivAt_pow 2 t).const_mul (11 / 9 : ℝ)).const_add (1 : ℝ)
    refine h.congr_deriv ?_; ring
  have hd_c : ∀ t : ℝ, HasDerivAt (fun s ↦ b s * Real.cos (ω * s))
      ((22 / 9 : ℝ) * t * Real.cos (ω * t) - b t * ω * Real.sin (ω * t)) t := fun t ↦ by
    have h := (hd_b t).mul ((Real.hasDerivAt_cos (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω))
    refine h.congr_deriv ?_; simp; ring
  have hd_s : ∀ t : ℝ, HasDerivAt (fun s ↦ b s * Real.sin (ω * s))
      ((22 / 9 : ℝ) * t * Real.sin (ω * t) + b t * ω * Real.cos (ω * t)) t := fun t ↦ by
    have h := (hd_b t).mul ((Real.hasDerivAt_sin (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω))
    refine h.congr_deriv ?_; simp; ring
  have hd_X : ∀ i : Fin 2, ∀ t : ℝ, HasDerivAt (X i)
      (Real.sqrt 2 * (20 / 9 : ℝ) * t,
        WithLp.toLp 2 ![0,
          sgn i * ((22 / 9 : ℝ) * t * Real.cos (ω * t) - b t * ω * Real.sin (ω * t)),
          sgn i * ((22 / 9 : ℝ) * t * Real.sin (ω * t) + b t * ω * Real.cos (ω * t)),
          0, 0]) t := fun i t ↦ by
    refine (hd_a t).prodMk ?_
    have hpi : HasDerivAt
        (fun s : ℝ ↦ (![0, sgn i * b s * Real.cos (ω * s),
          sgn i * b s * Real.sin (ω * s), 0, 0] : Fin 5 → ℝ))
        (![0,
          sgn i * ((22 / 9 : ℝ) * t * Real.cos (ω * t) - b t * ω * Real.sin (ω * t)),
          sgn i * ((22 / 9 : ℝ) * t * Real.sin (ω * t) + b t * ω * Real.cos (ω * t)),
          0, 0]) t := by
      rw [hasDerivAt_pi]
      intro k
      fin_cases k
      · simpa using hasDerivAt_const t (0 : ℝ)
      · have h := (hd_c t).const_mul (sgn i)
        simpa [mul_assoc] using h
      · have h := (hd_s t).const_mul (sgn i)
        simpa [mul_assoc] using h
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simpa using hasDerivAt_const t (0 : ℝ)
    exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hpi
  have hV_eq : ∀ i : Fin 2, deriv (X i) = fun t ↦
      (Real.sqrt 2 * (20 / 9 : ℝ) * t,
        WithLp.toLp 2 ![0,
          sgn i * ((22 / 9 : ℝ) * t * Real.cos (ω * t) - b t * ω * Real.sin (ω * t)),
          sgn i * ((22 / 9 : ℝ) * t * Real.sin (ω * t) + b t * ω * Real.cos (ω * t)),
          0, 0]) := fun i ↦ funext fun t ↦ (hd_X i t).deriv
  have hVir0 : ∀ i : Fin 2, TauCeti.lorentzForm (deriv (X i) 0) (deriv (X i) 0) =
      fishchainPotential (fun k ↦ X k 0) := fun i ↦ by
    rw [hpot0, hV_eq i, TauCeti.lorentzForm_apply, EuclideanSpace.inner_eq_star_dotProduct]
    have hsgn : sgn i ^ 2 = 1 := by fin_cases i <;> simp [sgn]
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero,
      Real.cos_zero, Real.sin_zero, hb0, mul_one, add_zero, zero_add, sub_zero]
    linear_combination ω ^ 2 * hsgn + hω2
  have hd2_X0 : ∀ i : Fin 2, deriv (fun s ↦ deriv (X i) s) 0 =
      (Real.sqrt 2 * (20 / 9 : ℝ),
        WithLp.toLp 2 ![0, sgn i * (22 / 9 - ω ^ 2), 0, 0, 0]) := fun i ↦ by
    rw [hV_eq i]
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt 2 * (20 / 9 : ℝ) * t)
        (Real.sqrt 2 * (20 / 9 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt 2 * (20 / 9 : ℝ))
    have hd2_1 : HasDerivAt
        (fun t : ℝ ↦ sgn i * ((22 / 9 : ℝ) * t * Real.cos (ω * t) -
          b t * ω * Real.sin (ω * t)))
        (sgn i * (22 / 9 - ω ^ 2)) 0 := by
      have ht1 := ((hasDerivAt_id (0 : ℝ)).const_mul (22 / 9 : ℝ)).mul
        ((Real.hasDerivAt_cos (ω * 0)).comp 0 ((hasDerivAt_id 0).const_mul ω))
      have ht2 := ((hd_b 0).mul_const ω).mul
        ((Real.hasDerivAt_sin (ω * 0)).comp 0 ((hasDerivAt_id 0).const_mul ω))
      have hsub := (ht1.sub ht2).const_mul (sgn i)
      refine hsub.congr_deriv ?_
      simp only [id_eq, Function.comp_apply, mul_zero, Real.cos_zero, Real.sin_zero, hb0]
      ring
    have hd2_2 : HasDerivAt
        (fun t : ℝ ↦ sgn i * ((22 / 9 : ℝ) * t * Real.sin (ω * t) +
          b t * ω * Real.cos (ω * t))) 0 0 := by
      have ht1 := ((hasDerivAt_id (0 : ℝ)).const_mul (22 / 9 : ℝ)).mul
        ((Real.hasDerivAt_sin (ω * 0)).comp 0 ((hasDerivAt_id 0).const_mul ω))
      have ht2 := ((hd_b 0).mul_const ω).mul
        ((Real.hasDerivAt_cos (ω * 0)).comp 0 ((hasDerivAt_id 0).const_mul ω))
      have hadd := (ht1.add ht2).const_mul (sgn i)
      refine hadd.congr_deriv ?_
      simp only [id_eq, Function.comp_apply, mul_zero, Real.cos_zero, Real.sin_zero, hb0]
      ring
    have hpi : HasDerivAt
        (fun t : ℝ ↦ (![0,
          sgn i * ((22 / 9 : ℝ) * t * Real.cos (ω * t) - b t * ω * Real.sin (ω * t)),
          sgn i * ((22 / 9 : ℝ) * t * Real.sin (ω * t) + b t * ω * Real.cos (ω * t)),
          0, 0] : Fin 5 → ℝ))
        (![0, sgn i * (22 / 9 - ω ^ 2), 0, 0, 0]) 0 := by
      rw [hasDerivAt_pi]
      intro k
      fin_cases k
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · exact hd2_1
      · exact hd2_2
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact (hd1.prodMk
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        0 hpi)).deriv
  have heom0 : IsFishchainEOM X eta 0 := by
    rw [isFishchainEOM_def]
    intro i
    rw [hd2_X0 i, hpot0]
    have hpm : i - 1 = i + 1 := by fin_cases i <;> rfl
    have hpair_i : TauCeti.lorentzForm (X (i + 1) 0) (X i 0) = -3 := by
      rw [TauCeti.lorentzForm_comm]; exact hpair i
    have hsgn_shift : sgn (i + 1) = -sgn i := by fin_cases i <;> simp [sgn]
    rw [hpm, hpair_i, hpair i]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, smul_eq_mul, X, eta, ha0]
      ring
    · ext k
      simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_add, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, X, eta, hb0, mul_zero, Real.cos_zero,
        Real.sin_zero, mul_one, hsgn_shift]
      fin_cases k <;> simp [hω2]; ring
  have hfour := (rSq_second_deriv_eq_four_mul_of_virasoro heom0 hR
    (fun i ↦ (hX_cd i).contDiffAt) hVir0
    (by simp [eta]) (fun i ↦ by rw [TauCeti.lorentzForm_comm, hpair i]; norm_num)).2
  refine ⟨X, eta, R2, hX_cd, hR, by linarith [hR0],
    fun i ↦ by rw [hpair i]; norm_num, by simp [eta], heom0, hVir0, ?_, ?_⟩
  · intro i
    rw [hfour, hR0]
    simp [eta]
    norm_num
  · rw [hfour, hR0]
    norm_num

/-- Uniqueness for the homogeneous linear second-order ODE `f'' = c² f` with zero initial data
`f(t₀) = 0, f'(t₀) = 0`: `f` vanishes identically on `ℝ`. -/
theorem eq_zero_of_second_deriv_eq_sq_mul {f : ℝ → ℝ} {c t₀ : ℝ} (hc : c ≠ 0)
    (hf : ContDiff ℝ 2 f) (hode : ∀ t, deriv (fun s ↦ deriv f s) t = c ^ 2 * f t)
    (h0 : f t₀ = 0) (h0' : deriv f t₀ = 0) : ∀ t, f t = 0 := by
  have hd_f : ∀ t, HasDerivAt f (deriv f t) t := fun t ↦
    (hf.differentiable two_ne_zero t).hasDerivAt
  have hd_f' : ∀ t, HasDerivAt (deriv f) (c ^ 2 * f t) t := fun t ↦ by
    rw [← hode t]
    exact ((hf.contDiffAt.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  let g₁ : ℝ → ℝ := fun t ↦ (deriv f t - c * f t) * Real.exp (c * t)
  let g₂ : ℝ → ℝ := fun t ↦ (deriv f t + c * f t) * Real.exp (-c * t)
  have hg₁_has : ∀ t, HasDerivAt g₁ 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ deriv f s - c * f s) (c ^ 2 * f t - c * deriv f t) t :=
      (hd_f' t).sub ((hd_f t).const_mul c)
    have h2 : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * (c * 1)) t :=
      ((hasDerivAt_id t).const_mul c).exp
    refine (h1.mul h2).congr_deriv ?_; ring
  have hg₂_has : ∀ t, HasDerivAt g₂ 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ deriv f s + c * f s) (c ^ 2 * f t + c * deriv f t) t :=
      (hd_f' t).add ((hd_f t).const_mul c)
    have h2 : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c * 1)) t :=
      ((hasDerivAt_id t).const_mul (-c)).exp
    refine (h1.mul h2).congr_deriv ?_; ring
  have hg₁_const := is_const_of_deriv_eq_zero (fun t ↦ (hg₁_has t).differentiableAt)
    (fun t ↦ (hg₁_has t).deriv)
  have hg₂_const := is_const_of_deriv_eq_zero (fun t ↦ (hg₂_has t).differentiableAt)
    (fun t ↦ (hg₂_has t).deriv)
  intro t
  have h1 : deriv f t - c * f t = 0 := by
    have hg : (deriv f t - c * f t) * Real.exp (c * t) =
        (deriv f t₀ - c * f t₀) * Real.exp (c * t₀) := hg₁_const t t₀
    rw [h0, h0', mul_zero, sub_self, zero_mul] at hg
    exact (mul_eq_zero.mp hg).resolve_right (Real.exp_pos _).ne'
  have h2 : deriv f t + c * f t = 0 := by
    have hg : (deriv f t + c * f t) * Real.exp (-c * t) =
        (deriv f t₀ + c * f t₀) * Real.exp (-c * t₀) := hg₂_const t t₀
    rw [h0, h0', mul_zero, add_zero, zero_mul] at hg
    exact (mul_eq_zero.mp hg).resolve_right (Real.exp_pos _).ne'
  have h2cf : 2 * c * f t = 0 := by linarith
  exact (mul_eq_zero.mp h2cf).resolve_left (mul_ne_zero two_ne_zero hc)

/-- Consistency of the lightcone initial condition `R = 0` (`main.tex:284`): under the
equations of motion `\label{eomX}`, Virasoro constraints `\label{Virasoro}`, and gauge
condition `∑ η_i = J`, if `R²(t₀) = 0` and `(R²)'(t₀) = 0`, then `R²(t) = 0` and `X_i(t)² = 0`
for all `t ∈ ℝ`. -/
theorem rSq_stays_zero_of_eom_and_virasoro {J : ℕ} [NeZero J] {X : Fin J → ℝ → Vec15}
    {eta : Fin J → ℝ → ℝ} {R2 : ℝ → ℝ} {t₀ : ℝ}
    (hX : ∀ i, ContDiff ℝ 2 (X i)) (hR2_cd : ContDiff ℝ 2 R2)
    (heom : ∀ t, IsFishchainEOM X eta t)
    (hR : ∀ i t, TauCeti.lorentzForm (X i t) (X i t) = -R2 t)
    (hVir : ∀ i t, TauCeti.lorentzForm (deriv (X i) t) (deriv (X i) t) =
      fishchainPotential (fun k ↦ X k t))
    (heta_sum : ∀ t, ∑ i : Fin J, eta i t = (J : ℝ))
    (hXp : ∀ i t, TauCeti.lorentzForm (X (i + 1) t) (X i t) ≠ 0)
    (hinit : R2 t₀ = 0) (hinit' : deriv R2 t₀ = 0) :
    (∀ t, R2 t = 0) ∧ (∀ i t, TauCeti.lorentzForm (X i t) (X i t) = 0) := by
  have hode : ∀ t, deriv (fun s ↦ deriv R2 s) t = (2 : ℝ) ^ 2 * R2 t := fun t ↦ by
    have h4 := (rSq_second_deriv_eq_four_mul_of_virasoro (heom t) hR
      (fun i ↦ (hX i).contDiffAt) (fun i ↦ hVir i t) (heta_sum t) (fun i ↦ hXp i t)).2
    linarith
  have hzero := eq_zero_of_second_deriv_eq_sq_mul two_ne_zero hR2_cd hode hinit hinit'
  exact ⟨hzero, fun i t ↦ by rw [hR i t, hzero t, neg_zero]⟩

/-! ### 5. Section 4 large-`J` continuum limit (`main.tex:344`) -/

/-- Large-`J` continuum Taylor expansion on the AdS₅ hyperboloid `X(σ)² = -R²` (`main.tex:344`):
`X(σ) · (X(σ + ε) - X(σ)) = (1/2) ε² (X(σ) · X''(σ)) + o(ε²) = -(1/2) ε² (X'(σ) · X'(σ)) + o(ε²)`.
-/
theorem continuum_limit_dot_sub_taylor {X : ℝ → Vec15} {R2 σ : ℝ}
    (hX : ContDiffAt ℝ 2 X σ)
    (hR : ∀ s, TauCeti.lorentzForm (X s) (X s) = -R2) :
    TauCeti.lorentzForm (X σ) (deriv X σ) = 0 ∧
      TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ) =
        -TauCeti.lorentzForm (deriv X σ) (deriv X σ) ∧
      (fun ε : ℝ ↦ TauCeti.lorentzForm (X σ) (X (σ + ε) - X σ) -
        (1 / 2 : ℝ) * ε ^ 2 * TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ)) =o[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) ∧
      (fun ε : ℝ ↦ TauCeti.lorentzForm (X σ) (X (σ + ε) - X σ) -
        (-(1 / 2 : ℝ) * ε ^ 2 * TauCeti.lorentzForm (deriv X σ) (deriv X σ))) =o[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 2) := by
  have hd_X : HasDerivAt X (deriv X σ) σ := (hX.differentiableAt two_ne_zero).hasDerivAt
  have hd_V : HasDerivAt (fun s ↦ deriv X s) (deriv (fun s ↦ deriv X s) σ) σ :=
    ((hX.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have horth : TauCeti.lorentzForm (X σ) (deriv X σ) = 0 := by
    have h0 : HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (X s)) 0 σ := by
      simpa [hR] using hasDerivAt_const σ (-R2)
    linarith [(hasDerivAt_lorentzForm_self' hd_X).unique h0]
  have hX1 : ∀ᶠ s in 𝓝 σ, DifferentiableAt ℝ X s :=
    ((hX.of_le one_le_two).eventually (by norm_num)).mono fun s hs ↦
      hs.differentiableAt one_ne_zero
  have horth_ev : ∀ᶠ s in 𝓝 σ, TauCeti.lorentzForm (X s) (deriv X s) = 0 := by
    filter_upwards [hX1] with s hs
    have h0 : HasDerivAt (fun r ↦ TauCeti.lorentzForm (X r) (X r)) 0 s := by
      simpa [hR] using hasDerivAt_const s (-R2)
    linarith [(hasDerivAt_lorentzForm_self' hs.hasDerivAt).unique h0]
  have hd_orth : HasDerivAt (fun s ↦ TauCeti.lorentzForm (X s) (deriv X s)) 0 σ :=
    (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq horth_ev
  have hsec : TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ) =
      -TauCeti.lorentzForm (deriv X σ) (deriv X σ) := by
    linarith [(hasDerivAt_lorentzForm' hd_X hd_V).unique hd_orth]
  let g : ℝ → ℝ := fun ε ↦ TauCeti.lorentzForm (X σ) (X (σ + ε) - X σ)
  have hg0 : g 0 = 0 := by simp [g]
  have hdg : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt g (TauCeti.lorentzForm (X σ) (deriv X (σ + ε))) ε := by
    have hshift_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ X (σ + ε) :=
      ((continuousAt_const.add continuousAt_id).eventually (by simpa using hX1))
    filter_upwards [hshift_ev] with ε hε
    have hadd : HasDerivAt (fun r : ℝ ↦ σ + r) 1 ε := by
      simpa using (hasDerivAt_id ε).const_add σ
    have h1 : HasDerivAt (fun r : ℝ ↦ X (σ + r) - X σ) (deriv X (σ + ε)) ε := by
      have hcomp := hε.hasDerivAt.scomp ε hadd
      simpa using hcomp.sub_const (X σ)
    exact (TauCeti.lorentzForm (X σ)).hasFDerivAt.comp_hasDerivAt ε h1
  have hdg0 : deriv g 0 = 0 := by
    have h := hdg.self_of_nhds
    rw [h.deriv, add_zero, horth]
  have hdg_ev : deriv g =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ TauCeti.lorentzForm (X σ) (deriv X (σ + ε)) :=
    hdg.mono fun _ h ↦ h.deriv
  have htaylor : (fun ε : ℝ ↦ g ε -
      (1 / 2 : ℝ) * ε ^ 2 * TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ)) =o[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 2) := by
    set c : ℝ := TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ)
    let h : ℝ → ℝ := fun ε ↦ g ε - (1 / 2 : ℝ) * ε ^ 2 * c
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have hd_h : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt h (deriv g u - u * c) u := by
      filter_upwards [hdg] with u hu
      have h1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2 * c) (u * c) u := by
        have hsq := ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).mul_const c
        refine hsq.congr_deriv ?_; ring
      rw [hu.deriv]
      exact hu.sub h1
    have hd_dg0 : HasDerivAt (deriv g) c 0 := by
      have hadd : HasDerivAt (fun r : ℝ ↦ σ + r) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add σ
      have hV' : HasDerivAt (fun s ↦ deriv X s) (deriv (fun s ↦ deriv X s) σ) (σ + 0) := by
        simpa using hd_V
      have hcomp := (hV'.scomp 0 hadd).congr_deriv (one_smul ℝ _)
      exact ((TauCeti.lorentzForm (X σ)).hasFDerivAt.comp_hasDerivAt 0 hcomp).congr_of_eventuallyEq
        hdg_ev
    have ho_dg : (fun u : ℝ ↦ deriv g u - u * c) =o[𝓝 0] (fun u : ℝ ↦ u) := by
      have hlittle := hd_dg0.isLittleO
      simpa [hdg0, sub_zero, smul_eq_mul] using hlittle
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hball1 := Metric.eventually_nhds_iff.mp hd_h
    have hball2 := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp ho_dg hδ)
    rcases hball1 with ⟨r₁, hr₁, h1⟩
    rcases hball2 with ⟨r₂, hr₂, h2⟩
    refine Metric.eventually_nhds_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε ↦ ?_⟩
    have hε_r : |ε| < min r₁ r₂ := by simpa [Real.dist_eq] using hε
    have hseg_sub : ∀ u ∈ Set.uIcc (0 : ℝ) ε, dist u 0 < min r₁ r₂ := fun u hu ↦ by
      rw [Real.dist_eq, sub_zero]
      rcases Set.mem_uIcc.mp hu with ⟨hu0, huε⟩ | ⟨huε, hu0⟩
      · calc |u| = u := abs_of_nonneg hu0
          _ ≤ ε := huε
          _ ≤ |ε| := le_abs_self ε
          _ < min r₁ r₂ := hε_r
      · calc |u| = -u := abs_of_nonpos hu0
          _ ≤ -ε := neg_le_neg huε
          _ ≤ |ε| := neg_le_abs ε
          _ < min r₁ r₂ := hε_r
    have hdiff_seg : ∀ u ∈ Set.uIcc (0 : ℝ) ε, DifferentiableAt ℝ h u := fun u hu ↦
      (h1 (lt_of_lt_of_le (hseg_sub u hu) (min_le_left _ _))).differentiableAt
    have hbound_seg : ∀ u ∈ Set.uIcc (0 : ℝ) ε, ‖deriv h u‖ ≤ δ * |ε| := fun u hu ↦ by
      have hu1 := lt_of_lt_of_le (hseg_sub u hu) (min_le_left _ _)
      have hu2 := lt_of_lt_of_le (hseg_sub u hu) (min_le_right _ _)
      rw [(h1 hu1).deriv]
      have hle := h2 hu2
      have hu_le : |u| ≤ |ε| := by
        rcases Set.mem_uIcc.mp hu with ⟨hu0, huε⟩ | ⟨huε, hu0⟩
        · rw [abs_of_nonneg hu0]; exact huε.trans (le_abs_self ε)
        · rw [abs_of_nonpos hu0]; exact (neg_le_neg huε).trans (neg_le_abs ε)
      simpa [Real.norm_eq_abs] using hle.trans (mul_le_mul_of_nonneg_left hu_le hδ.le)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_seg hbound_seg
      (convex_uIcc 0 ε) Set.left_mem_uIcc Set.right_mem_uIcc
    have hres : ‖h ε‖ ≤ δ * ‖ε ^ 2‖ := by
      have hmvt' : ‖h ε‖ ≤ δ * |ε| * |ε| := by
        simpa [hh0, sub_zero, Real.norm_eq_abs] using hmvt
      have hsq : |ε| * |ε| = ‖ε ^ 2‖ := by
        rw [Real.norm_eq_abs, abs_pow, sq]
      calc ‖h ε‖ ≤ δ * |ε| * |ε| := hmvt'
        _ = δ * (|ε| * |ε|) := by ring
        _ = δ * ‖ε ^ 2‖ := by rw [hsq]
    exact hres
  refine ⟨horth, hsec, htaylor, ?_⟩
  have hfun_eq : (fun ε : ℝ ↦ TauCeti.lorentzForm (X σ) (X (σ + ε) - X σ) -
      -(1 / 2 : ℝ) * ε ^ 2 * TauCeti.lorentzForm (deriv X σ) (deriv X σ)) =
      fun ε : ℝ ↦ g ε -
        (1 / 2 : ℝ) * ε ^ 2 * TauCeti.lorentzForm (X σ) (deriv (fun s ↦ deriv X s) σ) := by
    funext ε
    dsimp only [g]
    rw [hsec]
    ring
  rw [hfun_eq]
  exact htaylor

end Papers.arxiv_1903_10508
