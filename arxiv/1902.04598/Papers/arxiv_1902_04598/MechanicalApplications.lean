module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "On the information content
   of the difference from hamiltonian evolution", arXiv:1902.04598 (v1),
   https://arxiv.org/abs/1902.04598. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_04598.BipotentialPrinciple

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Data.EReal.Operations

/-!
# Mechanical Applications: Viscosity, Elasto-Plasticity, Damage, and Unilateral Contact

This module formalizes all four mechanical applications in Section 2 (Eqs. (11)–(17),
lines 278–438) of Marius Buliga, *On the information content of the difference from hamiltonian
evolution* (`arXiv:1902.04598v1`):

1. **Viscosity and Rayleigh dissipation (Eq. (11), lines 283–301)**: for
   `Φ(q', p') = φ(q')`, computes `Φ*(q'', p'') = χ_{0}(q'') + φ*(p'')`, characterizes
   `∂Φ(q̇, ṗ) = {0} × ∂φ(q̇)`, and derives the Rayleigh viscous Hamiltonian equations.
2. **Elasto-plasticity (Eqs. (12)–(13), lines 306–350)**:
   on product state/momentum spaces `(X × X_I) × (Y × Y_I)` with `Φ(q', q'_I, p', p'_I) = φ(p'_I)`,
   computes `Φ*(q'', q''_I, p'', p''_I) = φ*(q''_I) + χ_{0}(p'') + χ_{0}(p''_I) + χ_{0}(q'')` and
   proves the general system (Eq. (12)) as well as the Hilbert-space reduction
   (`q̇ = ∂_p K(p)`, `ṗ = f(t) - σ`, `q̇_I ∈ ∂φ(σ)`, Eq. (13)).
3. **Damage (Eqs. (14)–(15), lines 357–400)**: on
   `(X × ℝ) × (Y × ℝ)` with state constraint `d ∈ [0, 1]` and rate potential
   `φ(ḋ) = χ_{[0, +∞)}(ḋ) + Y₀ ḋ`, computes `φ*(η_r) = χ_{(-∞, Y₀]}(η_r)`, characterizes
   zero information content via complementarity `0 ≤ ḋ`, `η_r ≤ Y₀`, `(η_r - Y₀) ḋ = 0`, and
   derives the damage evolution system.
4. **Unilateral contact (unnumbered display at line 409; Eqs. (16)–(17), lines 418–436)**:
   computes conjugates of cone indicators via polar cones, characterizes zero information
   content via `q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, `⟨q̇, η_p⟩ = 0`, and establishes
   polar duality between `frechetNormalCone` and `posTangentConeAt` for convex sets.
5. **Intended-domain damped harmonic oscillator witness**: instantiates the full framework on
   `ℝ × ℝ` with `H(q, p, t) = (p^2 + q^2)/2` and `φ(v) = (γ/2) v^2`.

## Main declarations

* `Papers.arxiv_1902_04598.rayleighPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_rayleighPotential`,
  `Papers.arxiv_1902_04598.mem_subdifferential_rayleighPotential_iff`.
* `Papers.arxiv_1902_04598.prodDualPairing`,
  `Papers.arxiv_1902_04598.elastoplasticPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_elastoplasticPotential`,
  `Papers.arxiv_1902_04598.elastoplastic_hilbert_reduction`.
* `Papers.arxiv_1902_04598.damageDissipationPotential`,
  `Papers.arxiv_1902_04598.fenchelConjugate_damageDissipationPotential`,
  `Papers.arxiv_1902_04598.damageInfoContent`,
  `Papers.arxiv_1902_04598.damageInfoContent_nonneg_and_eq_zero_iff`,
  `Papers.arxiv_1902_04598.damage_evolution_system`.
* `Papers.arxiv_1902_04598.polarCone`, `Papers.arxiv_1902_04598.polarConeFlip`,
  `Papers.arxiv_1902_04598.fenchelConjugate_indicatorEReal_cone`,
  `Papers.arxiv_1902_04598.unilateralContactInfoContent`,
  `Papers.arxiv_1902_04598.unilateralContactInfoContent_nonneg_and_eq_zero_iff`,
  `Papers.arxiv_1902_04598.polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex`,
  `Papers.arxiv_1902_04598.unilateralContact_evolution_system`,
  `Papers.arxiv_1902_04598.unilateralContact_evolution_system_convex`.
* `Papers.arxiv_1902_04598.dampedOscillator_witness`.

## Source correspondence

Read against `main.tex`, Section 2 (lines 278–438).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_1902_04598

/-! ### Example 2.1: Viscosity and Rayleigh Dissipation (`main.tex`, lines 283–301) -/

section RayleighDissipation

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] in
/-- Dissipation potential `Φ(q', p') = φ(q')` depending only on the state velocity `q'`
(`main.tex`, line 284). -/
def rayleighPotential (φ : X → EReal) (z' : X × Y) : EReal :=
  φ z'.1

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] in
/-- Evaluation of `rayleighPotential`. -/
@[simp, grind =]
theorem rayleighPotential_apply (φ : X → EReal) (q' : X) (p' : Y) :
    rayleighPotential φ (q', p') = φ q' := by
  rfl

/-- Conjugate formula `Φ*(q'', p'') = χ_{0}(q'') + φ*(p'')` (`main.tex`, line 288) when
`dom φ` is nonempty and `B` separates points of `X`. -/
theorem fenchelConjugate_rayleighPotential {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) {φ : X → EReal}
    (hbot : ∀ q, φ q ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (q'' : X) (p'' : Y) :
    TauCeti.fenchelConjugate (phasePairing B) (rayleighPotential φ) (q'', p'') =
      indicatorEReal ({0} : Set X) q'' + TauCeti.fenchelConjugate B φ p'' := by
  obtain ⟨q₀, hq₀_mem⟩ := hdom
  obtain ⟨_, hq₀⟩ := mem_effectiveDomain_iff.1 hq₀_mem
  have hφstar_ne_bot : TauCeti.fenchelConjugate B φ p'' ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot B hq₀ p''
  by_cases hq : q'' = 0
  · subst hq
    simp only [indicatorEReal_of_mem (mem_singleton (0 : X)), zero_add]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le (phasePairing B) fun ⟨q', p'⟩ ↦ ?_
      simp only [phasePairing_apply, map_zero, LinearMap.zero_apply, add_zero,
        rayleighPotential_apply]
      exact TauCeti.sub_le_fenchelConjugate B φ q' p''
    · refine TauCeti.fenchelConjugate_le B fun q' ↦ ?_
      have h := TauCeti.sub_le_fenchelConjugate (phasePairing B) (rayleighPotential φ)
        (q', (0 : Y)) (0, p'')
      simpa using h
  · simp only [indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
      EReal.top_add_of_ne_bot hφstar_ne_bot]
    rw [eq_top_iff]
    obtain ⟨p₁, hp₁⟩ := hsep q'' hq
    have hq0_fin : φ q₀ = ((φ q₀).toReal : EReal) :=
      (EReal.coe_toReal hq₀ (hbot q₀)).symm
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (phasePairing B)
        (x := (q₀, (0 : Y))) (by simp [rayleighPotential, hq₀]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := (|r - (B q₀ p'' - (φ q₀).toReal)| + 1) / B q'' p₁
      have ht : r < B q₀ p'' + B q'' (t • p₁) - (φ q₀).toReal := by
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₁]
        have habs := le_abs_self (r - (B q₀ p'' - (φ q₀).toReal))
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing B) (rayleighPotential φ)
        (q₀, t • p₁) (q'', p'')
      rw [phasePairing_apply, rayleighPotential_apply, hq0_fin, ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub

/-- Information content `I(z, z', z'') = φ(q') + φ*(p'') + χ_{0}(q'') - B q' p''` for
Rayleigh dissipation (`main.tex`, line 290). -/
theorem rayleighInfoContent_eq {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) {φ : X → EReal}
    (hbot : ∀ q, φ q ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (z : X × Y) (q' : X) (p' : Y) (q'' : X) (p'' : Y) :
    separableInfoContent B (rayleighPotential φ) z (q', p') (q'', p'') =
      φ q' + TauCeti.fenchelConjugate B φ p'' + indicatorEReal ({0} : Set X) q'' -
        (B q' p'' : EReal) := by
  rw [separableInfoContent_apply, fenchelConjugate_rayleighPotential hsep hbot hdom q'' p'']
  by_cases hq : q'' = 0
  · subst hq
    simp
  · obtain ⟨q₀, hq₀_mem⟩ := hdom
    obtain ⟨_, hq₀⟩ := mem_effectiveDomain_iff.1 hq₀_mem
    have hφstar_ne_bot : TauCeti.fenchelConjugate B φ p'' ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot B hq₀ p''
    rw [rayleighPotential_apply, indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
      EReal.top_add_of_ne_bot hφstar_ne_bot,
      EReal.add_top_of_ne_bot (hbot q'),
      EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hbot q', hφstar_ne_bot⟩),
      EReal.top_sub_coe, EReal.top_sub_coe]

/-- Subdifferential equivalence `(η_q, η_p) ∈ ∂Φ(dq, dp) ↔ η_q = 0 ∧ η_p ∈ ∂φ(dq)`
(`main.tex`, lines 291–300). -/
theorem mem_subdifferential_rayleighPotential_iff {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) (φ : X → EReal) (dq : X) (dp : Y) (η_q : X) (η_p : Y) :
    (η_q, η_p) ∈ TauCeti.subdifferential (phasePairing B) (rayleighPotential φ) (dq, dp) ↔
      η_q = 0 ∧ η_p ∈ TauCeti.subdifferential B φ dq := by
  by_cases hηq : η_q = 0
  · subst hηq
    simp only [true_and, TauCeti.mem_subdifferential_iff, rayleighPotential_apply,
      phasePairing_apply, map_zero, LinearMap.zero_apply, add_zero]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q' ↦ h3 (q', dp)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun ⟨q', _⟩ ↦ h3 q'⟩⟩
  · refine ⟨fun h ↦ False.elim (hηq ?_), fun ⟨h, _⟩ ↦ False.elim (hηq h)⟩
    exfalso
    obtain ⟨p', hp'⟩ := hsep η_q hηq
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (phasePairing B) h
    have htop := TauCeti.ne_top_of_mem_subdifferential (phasePairing B) h
    have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing B) h (dq, dp + p')
    have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing B) h (dq, dp - p')
    simp only [rayleighPotential_apply, Prod.mk_sub_mk, sub_self, add_sub_cancel_left,
      sub_sub_cancel_left, phasePairing_apply, map_zero, LinearMap.zero_apply, zero_add,
      map_neg] at h1 h2
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ dq = r :=
      ⟨(φ dq).toReal, (EReal.coe_toReal htop hbot).symm⟩
    rw [hr, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    exact hp' (by linarith)

/-- Rayleigh dissipation evolution equations (`main.tex:292-300`, Eq. (11),
label: `hamiltongapvis`): `q̇ = ∂_p H`, `-ṗ = ∂_q H + η_p`, `η_p ∈ ∂φ(q̇)`. -/
theorem rayleigh_evolution_system {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) (φ : X → EReal)
    {dq dpH : X} {dp dqH η_p : Y} {η_qX : X}
    (heq_q : dq = dpH + η_qX) (heq_p : -dp = dqH + η_p)
    (hsub : (η_qX, η_p) ∈ TauCeti.subdifferential (phasePairing B) (rayleighPotential φ) (dq, dp)) :
    dq = dpH ∧ -dp = dqH + η_p ∧ η_p ∈ TauCeti.subdifferential B φ dq := by
  obtain ⟨rfl, hηp⟩ := (mem_subdifferential_rayleighPotential_iff hsep φ dq dp η_qX η_p).mp hsub
  exact ⟨by simpa using heq_q, heq_p, hηp⟩

end RayleighDissipation

/-! ### Example 2.2: Elasto-Plasticity (`main.tex`, lines 306–350) -/

section ElastoPlasticity

variable {X Y X_I Y_I : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I]

/-- Direct-sum dual pairing `((q, q_I), (p, p_I)) ↦ B q p + B_I q_I p_I` on
`(X × X_I) × (Y × Y_I)` (`main.tex`, line 309). -/
def prodDualPairing (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ) :
    (X × X_I) →ₗ[ℝ] (Y × Y_I) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun q p ↦ B q.1 p.1 + B_I q.2 p.2)
    (fun q₁ q₂ p ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c q p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun q p₁ p₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c q p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

/-- Evaluation of `prodDualPairing`. -/
@[simp, grind =]
theorem prodDualPairing_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ)
    (q : X × X_I) (p : Y × Y_I) :
    prodDualPairing B B_I q p = B q.1 p.1 + B_I q.2 p.2 := by
  rfl

/-- Expanded self-duality pairing on `(X × X_I) × (Y × Y_I)` (`main.tex`, line 311). -/
theorem phasePairing_prodDualPairing_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ)
    (z' z'' : (X × X_I) × (Y × Y_I)) :
    phasePairing (prodDualPairing B B_I) z' z'' =
      B z'.1.1 z''.2.1 + B z''.1.1 z'.2.1 + B_I z'.1.2 z''.2.2 + B_I z''.1.2 z'.2.2 := by
  simp only [phasePairing_apply, prodDualPairing_apply]
  ring

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I] in
/-- Elasto-plastic dissipation potential `Φ((q', q'_I), (p', p'_I)) = φ(p'_I)` (`main.tex`,
line 313). -/
def elastoplasticPotential (φ : Y_I → EReal) (z' : (X × X_I) × (Y × Y_I)) : EReal :=
  φ z'.2.2

omit [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup X_I] [Module ℝ X_I] [AddCommGroup Y_I] [Module ℝ Y_I] in
/-- Evaluation of `elastoplasticPotential`. -/
@[simp, grind =]
theorem elastoplasticPotential_apply (φ : Y_I → EReal)
    (q' : X) (q'_I : X_I) (p' : Y) (p'_I : Y_I) :
    elastoplasticPotential (X := X) (Y := Y) (X_I := X_I) φ ((q', q'_I), (p', p'_I)) = φ p'_I := by
  rfl

/-- Conjugate formula `Φ*((q'', q''_I), (p'', p''_I)) = φ*(q''_I) + χ_{0}(p'') + χ_{0}(p''_I) +
χ_{0}(q'')` (`main.tex`, lines 320–321). -/
theorem fenchelConjugate_elastoplasticPotential {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsepX : SeparatesPointsLeft B) (hsepY : SeparatesPointsRight B)
    (hsepYI : SeparatesPointsRight B_I)
    {φ : Y_I → EReal} (hbot : ∀ p, φ p ≠ ⊥) (hdom : (effectiveDomain φ).Nonempty)
    (q'' : X) (q''_I : X_I) (p'' : Y) (p''_I : Y_I) :
    TauCeti.fenchelConjugate (phasePairing (prodDualPairing B B_I))
      (elastoplasticPotential φ) ((q'', q''_I), (p'', p''_I)) =
      TauCeti.fenchelConjugate B_I.flip φ q''_I +
        indicatorEReal ({0} : Set Y) p'' +
        indicatorEReal ({0} : Set Y_I) p''_I +
        indicatorEReal ({0} : Set X) q'' := by
  obtain ⟨p₀, hp₀_mem⟩ := hdom
  obtain ⟨_, hp₀⟩ := mem_effectiveDomain_iff.1 hp₀_mem
  have hφstar_ne_bot : TauCeti.fenchelConjugate B_I.flip φ q''_I ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot B_I.flip hp₀ q''_I
  have hp0_fin : φ p₀ = ((φ p₀).toReal : EReal) :=
    (EReal.coe_toReal hp₀ (hbot p₀)).symm
  by_cases hp : p'' = 0
  · subst hp
    by_cases hpI : p''_I = 0
    · subst hpI
      by_cases hq : q'' = 0
      · subst hq
        simp only [indicatorEReal_of_mem (mem_singleton _), add_zero]
        apply le_antisymm
        · refine TauCeti.fenchelConjugate_le (phasePairing (prodDualPairing B B_I))
            fun ⟨⟨q', q'_I⟩, ⟨p', p'_I⟩⟩ ↦ ?_
          simp only [phasePairing_prodDualPairing_apply, map_zero, LinearMap.zero_apply,
            zero_add, add_zero, elastoplasticPotential_apply]
          have h := TauCeti.sub_le_fenchelConjugate B_I.flip φ p'_I q''_I
          simpa [LinearMap.flip_apply] using h
        · refine TauCeti.fenchelConjugate_le B_I.flip fun p'_I ↦ ?_
          have h := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
            (elastoplasticPotential φ) ((0, 0), (0, p'_I)) ((0, q''_I), (0, 0))
          simpa [phasePairing_prodDualPairing_apply, LinearMap.flip_apply] using h
      · simp only [indicatorEReal_of_mem (mem_singleton _), add_zero,
          indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hq),
          EReal.add_top_of_ne_bot hφstar_ne_bot]
        rw [eq_top_iff]
        obtain ⟨p₁, hp₁⟩ := hsepX q'' hq
        refine le_of_forall_lt fun c hc ↦ ?_
        induction c using EReal.rec with
        | bot =>
          exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
            (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
            (by simp [elastoplasticPotential, hp₀]) _)
        | top => exact absurd hc (lt_irrefl ⊤)
        | coe r =>
          let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B q'' p₁
          have ht : r < B q'' (t • p₁) + B_I q''_I p₀ - (φ p₀).toReal := by
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₁]
            have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
            linarith
          have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
            (elastoplasticPotential φ) ((0, 0), (t • p₁, p₀)) ((q'', q''_I), (0, 0))
          rw [phasePairing_prodDualPairing_apply] at hsub
          simp only [map_zero, zero_add, add_zero, elastoplasticPotential_apply] at hsub
          rw [hp0_fin, ← EReal.coe_sub] at hsub
          exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub
    · simp only [indicatorEReal_of_mem (mem_singleton _), add_zero,
        indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hpI)]
      have htop_rhs : TauCeti.fenchelConjugate B_I.flip φ q''_I + ⊤ +
          indicatorEReal ({0} : Set X) q'' = ⊤ := by
        rw [EReal.add_top_of_ne_bot hφstar_ne_bot,
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _)]
      rw [htop_rhs, eq_top_iff]
      obtain ⟨q₁, hq₁⟩ := hsepYI p''_I hpI
      refine le_of_forall_lt fun c hc ↦ ?_
      induction c using EReal.rec with
      | bot =>
        exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
          (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
          (by simp [elastoplasticPotential, hp₀]) _)
      | top => exact absurd hc (lt_irrefl ⊤)
      | coe r =>
        let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B_I q₁ p''_I
        have ht : r < B_I (t • q₁) p''_I + B_I q''_I p₀ - (φ p₀).toReal := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq₁]
          have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
          linarith
        have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
          (elastoplasticPotential φ) ((0, t • q₁), (0, p₀)) ((q'', q''_I), (0, p''_I))
        rw [phasePairing_prodDualPairing_apply] at hsub
        simp only [map_zero, zero_add, add_zero, elastoplasticPotential_apply] at hsub
        rw [hp0_fin, ← EReal.coe_sub] at hsub
        exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub
  · simp only [indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hp)]
    have htop_rhs : TauCeti.fenchelConjugate B_I.flip φ q''_I + ⊤ +
        indicatorEReal ({0} : Set Y_I) p''_I + indicatorEReal ({0} : Set X) q'' = ⊤ := by
      rw [EReal.add_top_of_ne_bot hφstar_ne_bot,
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _)]
    rw [htop_rhs, eq_top_iff]
    obtain ⟨q₁, hq₁⟩ := hsepY p'' hp
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
        (phasePairing (prodDualPairing B B_I)) (x := ((0, 0), (0, p₀)))
        (by simp [elastoplasticPotential, hp₀]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := (|r - (B_I q''_I p₀ - (φ p₀).toReal)| + 1) / B q₁ p''
      have ht : r < B (t • q₁) p'' + B_I q''_I p₀ - (φ p₀).toReal := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hq₁]
        have habs := le_abs_self (r - (B_I q''_I p₀ - (φ p₀).toReal))
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (phasePairing (prodDualPairing B B_I))
        (elastoplasticPotential φ) ((t • q₁, 0), (0, p₀)) ((q'', q''_I), (p'', p''_I))
      rw [phasePairing_prodDualPairing_apply] at hsub
      simp only [map_zero, LinearMap.zero_apply, add_zero, elastoplasticPotential_apply] at hsub
      rw [hp0_fin, ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht) hsub

/-- Subdifferential characterization for the elasto-plastic potential (`main.tex:323-332`,
Eq. (12), label: `hamiltongapplas`):
`((η_q, η_qI), (η_p, η_pI)) ∈ ∂Φ((dq, dq_I), (dp, dp_I))` iff
`η_q = 0 ∧ η_p = 0 ∧ η_pI = 0 ∧ η_qI ∈ ∂φ(dp_I)`. -/
theorem mem_subdifferential_elastoplasticPotential_iff {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsepX : SeparatesPointsLeft B) (hsepY : SeparatesPointsRight B)
    (hsepYI : SeparatesPointsRight B_I)
    (φ : Y_I → EReal) (dq : X) (dq_I : X_I) (dp : Y) (dp_I : Y_I)
    (η_q : X) (η_qI : X_I) (η_p : Y) (η_pI : Y_I) :
    ((η_q, η_qI), (η_p, η_pI)) ∈
      TauCeti.subdifferential (phasePairing (prodDualPairing B B_I))
        (elastoplasticPotential φ) ((dq, dq_I), (dp, dp_I)) ↔
      η_q = 0 ∧ η_p = 0 ∧ η_pI = 0 ∧ η_qI ∈ TauCeti.subdifferential B_I.flip φ dp_I := by
  constructor
  · intro h
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
    have htop := TauCeti.ne_top_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, φ dp_I = r :=
      ⟨(φ dp_I).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hηq : η_q = 0 := by
      by_contra hne
      obtain ⟨p', hp'⟩ := hsepX η_q hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I), (dp + p', dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I), (dp - p', dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, map_neg, hr, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1 h2
      exact hp' (by linarith)
    have hηp : η_p = 0 := by
      by_contra hne
      obtain ⟨q', hq'⟩ := hsepY η_p hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq + q', dq_I), (dp, dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq - q', dq_I), (dp, dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, add_zero, map_neg, LinearMap.neg_apply, hr,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      exact hq' (by linarith)
    have hηpI : η_pI = 0 := by
      by_contra hne
      obtain ⟨q'_I, hq'_I⟩ := hsepYI η_pI hne
      have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I + q'_I), (dp, dp_I))
      have h2 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
        ((dq, dq_I - q'_I), (dp, dp_I))
      simp only [elastoplasticPotential_apply, Prod.mk_sub_mk, sub_self, Prod.fst_zero,
        Prod.snd_zero, add_sub_cancel_left, sub_sub_cancel_left, phasePairing_prodDualPairing_apply,
        map_zero, LinearMap.zero_apply, zero_add, add_zero, map_neg, LinearMap.neg_apply, hr,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
      exact hq'_I (by linarith)
    refine ⟨hηq, hηp, hηpI, ?_⟩
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hbot, htop, fun p'_I ↦ ?_⟩
    have h1 := TauCeti.add_le_of_mem_subdifferential (phasePairing (prodDualPairing B B_I)) h
      ((dq, dq_I), (dp, p'_I))
    simpa [elastoplasticPotential_apply, hηq, hηp, hηpI, phasePairing_prodDualPairing_apply,
      LinearMap.flip_apply] using h1
  · rintro ⟨rfl, rfl, rfl, hsub⟩
    rw [TauCeti.mem_subdifferential_iff] at hsub ⊢
    refine ⟨hsub.1, hsub.2.1, fun ⟨⟨q', q'_I⟩, ⟨p', p'_I⟩⟩ ↦ ?_⟩
    simpa [elastoplasticPotential_apply, phasePairing_prodDualPairing_apply,
      LinearMap.flip_apply] using hsub.2.2 p'_I

private lemma separatesPointsLeft_prodDualPairing
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsLeft B) (hsepI : SeparatesPointsLeft B_I) :
    SeparatesPointsLeft (prodDualPairing B B_I) := by
  rintro ⟨x, x_I⟩ hne
  by_cases hx : x = 0
  · have hxI : x_I ≠ 0 := fun h ↦ hne (Prod.ext hx h)
    obtain ⟨y_I, hy_I⟩ := hsepI x_I hxI
    exact ⟨(0, y_I), by simpa [hx] using hy_I⟩
  · obtain ⟨y, hy⟩ := hsep x hx
    exact ⟨(y, 0), by simpa using hy⟩

private lemma separatesPointsRight_prodDualPairing
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hsep : SeparatesPointsRight B) (hsepI : SeparatesPointsRight B_I) :
    SeparatesPointsRight (prodDualPairing B B_I) := by
  rintro ⟨y, y_I⟩ hne
  by_cases hy : y = 0
  · have hyI : y_I ≠ 0 := fun h ↦ hne (Prod.ext hy h)
    obtain ⟨x_I, hx_I⟩ := hsepI y_I hyI
    exact ⟨(0, x_I), by simpa [hy] using hx_I⟩
  · obtain ⟨x, hx⟩ := hsep y hy
    exact ⟨(x, 0), by simpa using hx⟩

private lemma representsDualLeft_inner {H_sp : Type*} [NormedAddCommGroup H_sp]
    [InnerProductSpace ℝ H_sp] [CompleteSpace H_sp] :
    RepresentsDualLeft (innerₗ H_sp) := fun L ↦
  ⟨(InnerProductSpace.toDual ℝ H_sp).symm L, fun q ↦ by
    rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩

private lemma representsDualRight_inner {H_sp : Type*} [NormedAddCommGroup H_sp]
    [InnerProductSpace ℝ H_sp] [CompleteSpace H_sp] :
    RepresentsDualRight (innerₗ H_sp) := fun G ↦
  ⟨(InnerProductSpace.toDual ℝ H_sp).symm G, fun p ↦ by
    rw [innerₗ_apply_apply, InnerProductSpace.toDual_symm_apply]⟩

private lemma representsDualLeft_prodDualPairing
    [TopologicalSpace X] [TopologicalSpace X_I]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hL : RepresentsDualLeft B) (hLI : RepresentsDualLeft B_I) :
    RepresentsDualLeft (prodDualPairing B B_I) := by
  intro L
  obtain ⟨p, hp⟩ := hL (L.comp (ContinuousLinearMap.inl ℝ X X_I))
  obtain ⟨p_I, hp_I⟩ := hLI (L.comp (ContinuousLinearMap.inr ℝ X X_I))
  refine ⟨(p, p_I), fun ⟨q, q_I⟩ ↦ ?_⟩
  have hsplit : (q, q_I) =
      ContinuousLinearMap.inl ℝ X X_I q + ContinuousLinearMap.inr ℝ X X_I q_I := by
    ext <;> simp
  have h1 := hp q
  have h2 := hp_I q_I
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  calc
    L (q, q_I) = L (ContinuousLinearMap.inl ℝ X X_I q + ContinuousLinearMap.inr ℝ X X_I q_I) := by
      rw [← hsplit]
    _ = L (q, 0) + L (0, q_I) := by
      simp only [map_add, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    _ = B q p + B_I q_I p_I := by rw [h1, h2]
    _ = prodDualPairing B B_I (q, q_I) (p, p_I) := rfl

private lemma representsDualRight_prodDualPairing
    [TopologicalSpace Y] [TopologicalSpace Y_I]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} {B_I : X_I →ₗ[ℝ] Y_I →ₗ[ℝ] ℝ}
    (hR : RepresentsDualRight B) (hRI : RepresentsDualRight B_I) :
    RepresentsDualRight (prodDualPairing B B_I) := by
  intro G
  obtain ⟨q, hq⟩ := hR (G.comp (ContinuousLinearMap.inl ℝ Y Y_I))
  obtain ⟨q_I, hq_I⟩ := hRI (G.comp (ContinuousLinearMap.inr ℝ Y Y_I))
  refine ⟨(q, q_I), fun ⟨p, p_I⟩ ↦ ?_⟩
  have hsplit : (p, p_I) =
      ContinuousLinearMap.inl ℝ Y Y_I p + ContinuousLinearMap.inr ℝ Y Y_I p_I := by
    ext <;> simp
  have h1 := hq p
  have h2 := hq_I p_I
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  calc
    G (p, p_I) = G (ContinuousLinearMap.inl ℝ Y Y_I p + ContinuousLinearMap.inr ℝ Y Y_I p_I) := by
      rw [← hsplit]
    _ = G (p, 0) + G (0, p_I) := by
      simp only [map_add, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    _ = B q p + B_I q_I p_I := by rw [h1, h2]
    _ = prodDualPairing B B_I (q, q_I) (p, p_I) := rfl

/-- Hilbert-space elasto-plastic reduction (`main.tex:323-350`, Eqs. (12)–(13),
label: `hamiltongapplas`, label: `hamiltongapst`): for the concrete Hamiltonian
`H(q, p, q_I, p_I, t) = K(p) + E(q - q_I) - ⟪q, f(t)⟫` with `σ = ∂_q E(q - q_I)`,
differentiating `H` and applying Corollary 1.4 (`maximizesLikelihood_separable_iff`) reduces
`IsDissipativeEvolution` (for `φ ∈ Γ₀` with `dp_I ∈ effectiveDomain φ`) to
`q̇ = ∂_p K(p)`, `ṗ = f(t) - σ`, `q̇_I ∈ ∂φ(σ)`. -/
theorem elastoplastic_hilbert_reduction {H_sp : Type*} [NormedAddCommGroup H_sp]
    [InnerProductSpace ℝ H_sp] [CompleteSpace H_sp]
    {φ : H_sp → EReal} (hφ : IsGammaZero φ)
    {K E : H_sp → ℝ} {f : ℝ → H_sp}
    {q q_I p p_I : ℝ → H_sp} {dq dq_I dp dp_I : H_sp} {t : ℝ}
    {k' e' : H_sp →L[ℝ] ℝ} {dpK σ : H_sp} {η : (H_sp × H_sp) × (H_sp × H_sp)}
    (hK : HasFDerivAt K k' (p t)) (hKp : ∀ v : H_sp, k' v = ⟪dpK, v⟫_ℝ)
    (hE : HasFDerivAt E e' (q t - q_I t)) (hEq : ∀ v : H_sp, e' v = ⟪v, σ⟫_ℝ)
    (hdpI : dp_I ∈ effectiveDomain φ)
    (hevol : IsDissipativeEvolution (prodDualPairing (innerₗ H_sp) (innerₗ H_sp))
      (fun z s ↦ K z.2.1 + E (z.1.1 - z.1.2) - ⟪z.1.1, f s⟫_ℝ)
      (separableLikelihood (prodDualPairing (innerₗ H_sp) (innerₗ H_sp))
        (elastoplasticPotential φ))
      (fun s ↦ (q s, q_I s)) (fun s ↦ (p s, p_I s)) (dq, dq_I) (dp, dp_I) t η) :
    dq = dpK ∧ dp = f t - σ ∧ dq_I ∈ TauCeti.subdifferential (innerₗ H_sp).flip φ σ := by
  let B_prod := prodDualPairing (innerₗ H_sp) (innerₗ H_sp)
  have hsep : SeparatesPointsLeft (innerₗ H_sp) := fun x hx ↦
    ⟨x, by simp [innerₗ_apply_apply, hx]⟩
  have hsepR : SeparatesPointsRight (innerₗ H_sp) := fun y hy ↦
    ⟨y, by simp [innerₗ_apply_apply, hy]⟩
  have hsepProdL := separatesPointsLeft_prodDualPairing hsep hsep
  have hsepProdR := separatesPointsRight_prodDualPairing hsepR hsepR
  let projQ : ((H_sp × H_sp) × (H_sp × H_sp)) →L[ℝ] H_sp :=
    (ContinuousLinearMap.fst ℝ H_sp H_sp).comp
      (ContinuousLinearMap.fst ℝ (H_sp × H_sp) (H_sp × H_sp))
  let projQI : ((H_sp × H_sp) × (H_sp × H_sp)) →L[ℝ] H_sp :=
    (ContinuousLinearMap.snd ℝ H_sp H_sp).comp
      (ContinuousLinearMap.fst ℝ (H_sp × H_sp) (H_sp × H_sp))
  let projP : ((H_sp × H_sp) × (H_sp × H_sp)) →L[ℝ] H_sp :=
    (ContinuousLinearMap.fst ℝ H_sp H_sp).comp
      (ContinuousLinearMap.snd ℝ (H_sp × H_sp) (H_sp × H_sp))
  let Lf : H_sp →L[ℝ] ℝ := innerSL ℝ (f t)
  have hK' : HasFDerivAt (fun z : (H_sp × H_sp) × (H_sp × H_sp) ↦ K z.2.1)
      (k'.comp projP) ((q t, q_I t), (p t, p_I t)) :=
    hK.comp ((q t, q_I t), (p t, p_I t)) projP.hasFDerivAt
  have hE' : HasFDerivAt (fun z : (H_sp × H_sp) × (H_sp × H_sp) ↦ E (z.1.1 - z.1.2))
      (e'.comp (projQ - projQI)) ((q t, q_I t), (p t, p_I t)) :=
    hE.comp ((q t, q_I t), (p t, p_I t)) (projQ.hasFDerivAt.sub projQI.hasFDerivAt)
  have hF' : HasFDerivAt (fun z : (H_sp × H_sp) × (H_sp × H_sp) ↦ ⟪z.1.1, f t⟫_ℝ)
      (Lf.comp projQ) ((q t, q_I t), (p t, p_I t)) := by
    have h1 := Lf.hasFDerivAt.comp ((q t, q_I t), (p t, p_I t)) projQ.hasFDerivAt
    convert h1 using 1
    ext z
    simp [Lf, projQ, real_inner_comm]
  have hH := (hK'.add hE').sub hF'
  have ⟨heq_q_prod, heq_p_prod⟩ := partial_eq_of_isDissipativeEvolution hsepProdL hsepProdR
    hevol hH (dpH := (dpK, 0)) (dqH := (σ - f t, -σ))
    (fun p' ↦ by
      simp [projQ, projQI, projP, hKp p'.1, innerₗ_apply_apply])
    (fun q' ↦ by
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, projQ, projQI, projP,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, zero_add, hEq, Lf,
        innerSL_apply_apply, prodDualPairing_apply, innerₗ_apply_apply]
      rw [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_comm (f t) q'.1]
      ring)
  have heq_q : dq = dpK + η.1.1 := congrArg Prod.fst heq_q_prod
  have heq_qI : dq_I = 0 + η.1.2 := congrArg Prod.snd heq_q_prod
  have heq_p : -dp = (σ - f t) + η.2.1 := congrArg Prod.fst heq_p_prod
  have heq_pI : -dp_I = -σ + η.2.2 := congrArg Prod.snd heq_p_prod
  have hL_prod : RepresentsDualLeft B_prod :=
    representsDualLeft_prodDualPairing representsDualLeft_inner representsDualLeft_inner
  have hR_prod : RepresentsDualRight B_prod :=
    representsDualRight_prodDualPairing representsDualRight_inner representsDualRight_inner
  have hΦ : IsGammaZero (elastoplasticPotential (X := H_sp) (Y := H_sp) (X_I := H_sp) φ) := by
    obtain ⟨p₀, hp₀⟩ := hφ.nonempty_dom
    let projPI : ((H_sp × H_sp) × (H_sp × H_sp)) →ₗ[ℝ] H_sp :=
      (LinearMap.snd ℝ H_sp H_sp).comp (LinearMap.snd ℝ (H_sp × H_sp) (H_sp × H_sp))
    exact
      { ne_bot := fun w ↦ hφ.ne_bot w.2.2
        nonempty_dom := ⟨((0, 0), (0, p₀)), by simpa [elastoplasticPotential] using hp₀⟩
        convex_epigraph := by
          simpa [elastoplasticPotential, projPI] using
            hφ.convex_epigraph.linear_preimage (projPI.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
        lowerSemicontinuous :=
          hφ.lowerSemicontinuous.comp (continuous_snd.comp continuous_snd) }
  have hdz : ((dq, dq_I), (dp, dp_I)) ∈
      effectiveDomain (elastoplasticPotential (X := H_sp) (Y := H_sp) (X_I := H_sp) φ) := by
    simpa [elastoplasticPotential] using hdpI
  have hmax : MaximizesLikelihood (separableLikelihood B_prod (elastoplasticPotential φ))
      ((q t, q_I t), (p t, p_I t)) ((dq, dq_I), (dp, dp_I)) η :=
    ((isDissipativeEvolution_def _ _ _ _ _ _ _ _ _).mp hevol).2.2.2
  have hsub := (maximizesLikelihood_separable_iff B_prod hL_prod hR_prod hΦ hdz).mp hmax
  obtain ⟨hηq, hηp, hηpI, hηqI⟩ :=
    (mem_subdifferential_elastoplasticPotential_iff hsep hsepR hsepR φ
      dq dq_I dp dp_I η.1.1 η.1.2 η.2.1 η.2.2).mp hsub
  have hdq : dq = dpK := by simpa [hηq] using heq_q
  have hdqI : η.1.2 = dq_I := by simpa using heq_qI.symm
  have hdpI_eq : dp_I = σ := by
    have : -dp_I = -σ := by simpa [hηpI] using heq_pI
    exact neg_injective this
  have hdp : dp = f t - σ := by
    have : -dp = σ - f t := by simpa [hηp] using heq_p
    calc dp = -(-dp) := (neg_neg dp).symm
      _ = -(σ - f t) := by rw [this]
      _ = f t - σ := by abel
  rw [hdqI, hdpI_eq] at hηqI
  exact ⟨hdq, hdp, hηqI⟩

end ElastoPlasticity

/-! ### Example 2.3: Damage (`main.tex`, lines 357–400) -/

section DamageModel

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Damage dissipation potential `φ(ḋ) = χ_{[0, +∞)}(ḋ) + Y₀ ḋ` with yield threshold `Y₀ : ℝ`
(`main.tex`, line 377). -/
def damageDissipationPotential (Y₀ : ℝ) (dd : ℝ) : EReal :=
  indicatorEReal (Ici (0 : ℝ)) dd + ((Y₀ * dd : ℝ) : EReal)

/-- Definitional unfolding of `damageDissipationPotential`. -/
theorem damageDissipationPotential_def (Y₀ dd : ℝ) :
    damageDissipationPotential Y₀ dd =
      indicatorEReal (Ici (0 : ℝ)) dd + ((Y₀ * dd : ℝ) : EReal) := by
  rfl

/-- Evaluation of `damageDissipationPotential` for `0 ≤ dd`. -/
theorem damageDissipationPotential_of_nonneg {Y₀ dd : ℝ} (hdd : 0 ≤ dd) :
    damageDissipationPotential Y₀ dd = ((Y₀ * dd : ℝ) : EReal) := by
  simp [damageDissipationPotential, indicatorEReal_of_mem (mem_Ici.mpr hdd)]

/-- Evaluation of `damageDissipationPotential` for `dd < 0`. -/
theorem damageDissipationPotential_of_neg {Y₀ dd : ℝ} (hdd : dd < 0) :
    damageDissipationPotential Y₀ dd = ⊤ := by
  have hnot : dd ∉ Ici (0 : ℝ) := not_le.mpr hdd
  rw [damageDissipationPotential, indicatorEReal_of_notMem hnot,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Conjugate formula `φ*(η_r) = χ_{(-∞, Y₀]}(η_r)` (`main.tex`, line 372). -/
theorem fenchelConjugate_damageDissipationPotential (Y₀ η_r : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) η_r =
      indicatorEReal (Iic Y₀) η_r := by
  by_cases hη : η_r ≤ Y₀
  · simp only [indicatorEReal_of_mem (mem_Iic.mpr hη)]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun dd ↦ ?_
      by_cases hdd : 0 ≤ dd
      · rw [damageDissipationPotential_of_nonneg hdd, LinearMap.mul_apply', ← EReal.coe_sub,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        nlinarith
      · push Not at hdd
        rw [damageDissipationPotential_of_neg hdd, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (damageDissipationPotential Y₀) 0 η_r
      simpa [damageDissipationPotential_of_nonneg le_rfl] using h0
  · push Not at hη
    have hnot : η_r ∉ Iic Y₀ := not_le.mpr hη
    simp only [indicatorEReal_of_notMem hnot]
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
        (x := (0 : ℝ)) (by simp [damageDissipationPotential_of_nonneg le_rfl]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := max 0 ((r + 1) / (η_r - Y₀))
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : r < t * η_r - Y₀ * t := by
        have hpos : 0 < η_r - Y₀ := sub_pos.mpr hη
        have hge : (r + 1) / (η_r - Y₀) ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * (η_r - Y₀) := (div_le_iff₀ hpos).mp hge
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
        (damageDissipationPotential Y₀) t η_r
      rw [damageDissipationPotential_of_nonneg ht0, LinearMap.mul_apply', ← EReal.coe_sub] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht1) hsub

/-- Subdifferential complementarity for `damageDissipationPotential`:
`η_r ∈ ∂φ(ḋ) ↔ 0 ≤ ḋ ∧ η_r ≤ Y₀ ∧ (η_r - Y₀) * ḋ = 0` (`main.tex:391-399`, Eq. (15),
label: `hamiltongapdamineq`). -/
theorem mem_subdifferential_damageDissipationPotential_iff (Y₀ dd η_r : ℝ) :
    η_r ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) dd ↔
      0 ≤ dd ∧ η_r ≤ Y₀ ∧ (η_r - Y₀) * dd = 0 := by
  by_cases hdd : 0 ≤ dd
  · simp only [hdd, true_and, TauCeti.mem_subdifferential_iff,
      damageDissipationPotential_of_nonneg hdd, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
      not_false_eq_true]
    constructor
    · intro h
      have h0 := h 0
      have h2 := h (dd + 1)
      rw [damageDissipationPotential_of_nonneg le_rfl, LinearMap.mul_apply',
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
      rw [damageDissipationPotential_of_nonneg (by linarith), LinearMap.mul_apply',
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      have hle1 : η_r ≤ Y₀ := by linarith
      have hle2 : 0 ≤ (η_r - Y₀) * dd := by linarith
      have hge2 : (η_r - Y₀) * dd ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle1) hdd
      exact ⟨hle1, le_antisymm hge2 hle2⟩
    · rintro ⟨hη, hcomp⟩ w
      by_cases hw : 0 ≤ w
      · rw [damageDissipationPotential_of_nonneg hw, LinearMap.mul_apply',
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hmul : (η_r - Y₀) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hη) hw
        linarith
      · push Not at hw
        rw [damageDissipationPotential_of_neg hw]
        exact le_top
  · push Not at hdd
    refine ⟨fun h ↦ False.elim (hdd.not_ge ?_), fun ⟨h, _⟩ ↦ False.elim (hdd.not_ge h)⟩
    have htop := TauCeti.ne_top_of_mem_subdifferential (LinearMap.mul ℝ ℝ) h
    exact False.elim (htop (damageDissipationPotential_of_neg hdd))

/-- Constrained damage information content (`main.tex`, lines 370–373):
`I = χ_{[0,1]}(d) + χ_{[0,+∞)}(ḋ) + Y₀ ḋ + χ_{(-∞,Y₀]}(η_r) + χ_{0}(η_p) + χ_{0}(η_q) +`
`χ_{0}(η_d) - ⟪(q̇, ḋ, ṗ, ṙ), (η_q, η_d, η_p, η_r)⟫`. -/
def damageInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    (z dz η : (X × ℝ) × (Y × ℝ)) : EReal :=
  indicatorEReal (Icc (0 : ℝ) 1) z.1.2 +
    damageDissipationPotential Y₀ dz.1.2 +
    indicatorEReal (Iic Y₀) η.2.2 +
    indicatorEReal ({0} : Set Y) η.2.1 +
    indicatorEReal ({0} : Set X) η.1.1 +
    indicatorEReal ({0} : Set ℝ) η.1.2 -
    (phasePairing (prodDualPairing B (LinearMap.mul ℝ ℝ)) dz η : EReal)

/-- Definitional unfolding of `damageInfoContent`. -/
theorem damageInfoContent_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    (z dz η : (X × ℝ) × (Y × ℝ)) :
    damageInfoContent B Y₀ z dz η =
      indicatorEReal (Icc (0 : ℝ) 1) z.1.2 +
        damageDissipationPotential Y₀ dz.1.2 +
        indicatorEReal (Iic Y₀) η.2.2 +
        indicatorEReal ({0} : Set Y) η.2.1 +
        indicatorEReal ({0} : Set X) η.1.1 +
        indicatorEReal ({0} : Set ℝ) η.1.2 -
        (phasePairing (prodDualPairing B (LinearMap.mul ℝ ℝ)) dz η : EReal) := by
  rfl

private lemma ereal_add6_sub_eq_top {a₁ a₂ a₃ a₄ a₅ a₆ : EReal} {c : ℝ}
    (h₁ : a₁ ≠ ⊥) (h₂ : a₂ ≠ ⊥) (h₃ : a₃ ≠ ⊥) (h₄ : a₄ ≠ ⊥) (h₅ : a₅ ≠ ⊥) (h₆ : a₆ ≠ ⊥)
    (htop : a₁ = ⊤ ∨ a₂ = ⊤ ∨ a₃ = ⊤ ∨ a₄ = ⊤ ∨ a₅ = ⊤ ∨ a₆ = ⊤) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ - (c : EReal) = ⊤ := by
  rcases htop with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [EReal.add_top_of_ne_bot, EReal.top_add_of_ne_bot, *]

/-- Nonnegativity and zero-level characterization of `damageInfoContent`
(`main.tex:391-399`, Eq. (15), label: `hamiltongapdamineq`). -/
theorem damageInfoContent_nonneg_and_eq_zero_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Y₀ : ℝ)
    (z dz η : (X × ℝ) × (Y × ℝ)) :
    0 ≤ damageInfoContent B Y₀ z dz η ∧
      (damageInfoContent B Y₀ z dz η = 0 ↔
        z.1.2 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ dz.1.2 ∧
          η.1.1 = 0 ∧ η.1.2 = 0 ∧ η.2.1 = 0 ∧
          η.2.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
            (damageDissipationPotential Y₀) dz.1.2) := by
  have hmk : indicatorEReal (Icc (0 : ℝ) 1) z.1.2 = ⊤ ∨
      damageDissipationPotential Y₀ dz.1.2 = ⊤ ∨
      indicatorEReal (Iic Y₀) η.2.2 = ⊤ ∨ indicatorEReal ({0} : Set Y) η.2.1 = ⊤ ∨
      indicatorEReal ({0} : Set X) η.1.1 = ⊤ ∨ indicatorEReal ({0} : Set ℝ) η.1.2 = ⊤ →
      damageInfoContent B Y₀ z dz η = ⊤ := fun h ↦ by
    unfold damageInfoContent
    exact ereal_add6_sub_eq_top (indicatorEReal_ne_bot _ _)
      (EReal.add_ne_bot_iff.mpr ⟨indicatorEReal_ne_bot _ _, EReal.coe_ne_bot _⟩)
      (indicatorEReal_ne_bot _ _) (indicatorEReal_ne_bot _ _)
      (indicatorEReal_ne_bot _ _) (indicatorEReal_ne_bot _ _) h
  by_cases hd : z.1.2 ∈ Icc (0 : ℝ) 1
  · by_cases hdd : 0 ≤ dz.1.2
    · by_cases hηr : η.2.2 ≤ Y₀
      · by_cases hηp : η.2.1 = 0
        · by_cases hηq : η.1.1 = 0
          · by_cases hηd : η.1.2 = 0
            · have hI : damageInfoContent B Y₀ z dz η =
                  (((Y₀ - η.2.2) * dz.1.2 : ℝ) : EReal) := by
                unfold damageInfoContent
                rw [indicatorEReal_of_mem hd, damageDissipationPotential_of_nonneg hdd,
                  indicatorEReal_of_mem hηr, indicatorEReal_of_mem (mem_singleton_iff.mpr hηp),
                  indicatorEReal_of_mem (mem_singleton_iff.mpr hηq),
                  indicatorEReal_of_mem (mem_singleton_iff.mpr hηd),
                  phasePairing_prodDualPairing_apply, hηp, hηq, hηd]
                simp only [zero_add, add_zero, map_zero, LinearMap.zero_apply,
                  LinearMap.mul_apply', ← EReal.coe_sub]
                congr 1; ring
              rw [hI]
              refine ⟨EReal.coe_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hηr) hdd), ?_⟩
              rw [EReal.coe_eq_zero,
                mem_subdifferential_damageDissipationPotential_iff Y₀ dz.1.2 η.2.2]
              simp only [hd, hdd, hηr, hηp, hηq, hηd, true_and]
              exact ⟨fun h0 ↦ by linarith, fun h0 ↦ by linarith⟩
            · rw [hmk (.inr <| .inr <| .inr <| .inr <| .inr <|
                indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hηd))]
              exact ⟨le_top, by simp [hηd]⟩
          · rw [hmk (.inr <| .inr <| .inr <| .inr <| .inl <|
              indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hηq))]
            exact ⟨le_top, by simp [hηq]⟩
        · rw [hmk (.inr <| .inr <| .inr <| .inl <|
            indicatorEReal_of_notMem (mem_singleton_iff.not.mpr hηp))]
          exact ⟨le_top, by simp [hηp]⟩
      · rw [hmk (.inr <| .inr <| .inl <| indicatorEReal_of_notMem (show η.2.2 ∉ Iic Y₀ from hηr))]
        refine ⟨le_top, ?_⟩
        simp only [EReal.top_ne_zero, false_iff, not_and]; intro _ _ _ _ _ hsub
        exact hηr ((mem_subdifferential_damageDissipationPotential_iff Y₀ dz.1.2 η.2.2).mp hsub).2.1
    · rw [hmk (.inr <| .inl <| damageDissipationPotential_of_neg (lt_of_not_ge hdd))]
      exact ⟨le_top, by simp [hdd]⟩
  · rw [hmk (.inl <| indicatorEReal_of_notMem hd)]; exact ⟨le_top, by simp [hd]⟩

end DamageModel

/-- Coupled damage evolution equations and complementarity inequations (`main.tex:364-399`,
Eqs. (14)–(15), label: `hamiltongapdam`, label: `hamiltongapdamineq`): for the concrete
Hamiltonian `H(q, p, d, r, t) = K(p) + k(r) + (1 - d) E(q) - ⟨q, f(t)⟩`, differentiating `H`
and combining `IsDissipativeEvolution` for `likelihoodOfInfoContent (damageInfoContent B Y₀)`
with `d(t) ∈ [0, 1]` and `ḋ ≥ 0` yields `q̇ = ∂_p K(p)`, `ḋ = ∂_r k(r)`,
`-ṗ = (1 - d) ∂_q E(q) - f(t)`, `-ṙ = -E(q) + η_r`, `d(t) ∈ [0, 1]`, `ḋ ≥ 0`, and
`η_r ∈ ∂φ(ḋ)`. -/
theorem damage_evolution_system
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hB : ContinuousPairing B) (hsepL : SeparatesPointsLeft B) (hsepR : SeparatesPointsRight B)
    (Y₀ : ℝ) {K : Y → ℝ} {k : ℝ → ℝ} {E : X → ℝ} {f : ℝ → Y}
    {q : ℝ → X} {d : ℝ → ℝ} {p : ℝ → Y} {r : ℝ → ℝ}
    {dq dpK : X} {dd drk dr : ℝ} {dp dqE : Y} {t : ℝ}
    {k' : Y →L[ℝ] ℝ} {e' : X →L[ℝ] ℝ} {η : (X × ℝ) × (Y × ℝ)}
    (hK : HasFDerivAt K k' (p t)) (hKp : ∀ p' : Y, k' p' = B dpK p')
    (hk : HasDerivAt k drk (r t))
    (hE : HasFDerivAt E e' (q t)) (hEq : ∀ q' : X, e' q' = B q' dqE)
    (hd : d t ∈ Icc (0 : ℝ) 1) (hdd : 0 ≤ dd)
    (hevol : IsDissipativeEvolution (prodDualPairing B (LinearMap.mul ℝ ℝ))
      (fun z s ↦ K z.2.1 + k z.2.2 + (1 - z.1.2) * E z.1.1 - B z.1.1 (f s))
      (likelihoodOfInfoContent (damageInfoContent B Y₀))
      (fun s ↦ (q s, d s)) (fun s ↦ (p s, r s)) (dq, dd) (dp, dr) t η) :
    dq = dpK ∧ dd = drk ∧ -dp = (1 - d t) • dqE - f t ∧ -dr = -E (q t) + η.2.2 ∧
      d t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ dd ∧
      η.2.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (damageDissipationPotential Y₀) dd := by
  let B_prod := prodDualPairing B (LinearMap.mul ℝ ℝ)
  have hsepMulL : SeparatesPointsLeft (LinearMap.mul ℝ ℝ) := fun x hx ↦ ⟨1, by simp [hx]⟩
  have hsepMulR : SeparatesPointsRight (LinearMap.mul ℝ ℝ) := fun y hy ↦ ⟨1, by simp [hy]⟩
  have hsepProdL := separatesPointsLeft_prodDualPairing hsepL hsepMulL
  have hsepProdR := separatesPointsRight_prodDualPairing hsepR hsepMulR
  let projQ : ((X × ℝ) × (Y × ℝ)) →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X × ℝ) (Y × ℝ))
  let projD : ((X × ℝ) × (Y × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X × ℝ) (Y × ℝ))
  let projP : ((X × ℝ) × (Y × ℝ)) →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y ℝ).comp (ContinuousLinearMap.snd ℝ (X × ℝ) (Y × ℝ))
  let projR : ((X × ℝ) × (Y × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ Y ℝ).comp (ContinuousLinearMap.snd ℝ (X × ℝ) (Y × ℝ))
  let Lf : X →L[ℝ] ℝ :=
    { toLinearMap := B.flip (f t)
      cont := hB.continuous_left (f t) }
  have hK' : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ K z.2.1)
      (k'.comp projP) ((q t, d t), (p t, r t)) :=
    hK.comp ((q t, d t), (p t, r t)) projP.hasFDerivAt
  have hk' : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ k z.2.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ drk).comp projR) ((q t, d t), (p t, r t)) :=
    hk.hasFDerivAt.comp ((q t, d t), (p t, r t)) projR.hasFDerivAt
  have h1d : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ (1 : ℝ) - z.1.2)
      (-projD) ((q t, d t), (p t, r t)) :=
    projD.hasFDerivAt.const_sub 1
  have hE' : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ E z.1.1)
      (e'.comp projQ) ((q t, d t), (p t, r t)) :=
    hE.comp ((q t, d t), (p t, r t)) projQ.hasFDerivAt
  have h_prod : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ (1 - z.1.2) * E z.1.1)
      ((1 - d t) • (e'.comp projQ) + E (q t) • (-projD)) ((q t, d t), (p t, r t)) :=
    h1d.mul hE'
  have hF' : HasFDerivAt (fun z : (X × ℝ) × (Y × ℝ) ↦ B z.1.1 (f t))
      (Lf.comp projQ) ((q t, d t), (p t, r t)) :=
    Lf.hasFDerivAt.comp ((q t, d t), (p t, r t)) projQ.hasFDerivAt
  have hH := ((hK'.add hk').add h_prod).sub hF'
  have ⟨heq_qd, heq_pr⟩ := partial_eq_of_isDissipativeEvolution hsepProdL hsepProdR
    hevol hH (dpH := (dpK, drk)) (dqH := ((1 - d t) • dqE - f t, -E (q t)))
    (fun p' ↦ by
      simp [projQ, projD, projP, projR, hKp p'.1, mul_comm])
    (fun q' ↦ by
      simp only [sub_apply, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
        projQ, projD, projP, projR, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        map_zero, zero_add, hEq, Lf, ContinuousLinearMap.coe_mk', LinearMap.flip_apply,
        smul_eq_mul, prodDualPairing_apply, LinearMap.mul_apply', map_sub, map_smul]
      ring)
  have heq_q : dq = dpK + η.1.1 := congrArg Prod.fst heq_qd
  have heq_d : dd = drk + η.1.2 := congrArg Prod.snd heq_qd
  have heq_p : -dp = ((1 - d t) • dqE - f t) + η.2.1 := congrArg Prod.fst heq_pr
  have heq_r : -dr = -E (q t) + η.2.2 := congrArg Prod.snd heq_pr
  have hη₀_zero : damageInfoContent B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr))
      ((0, 0), (0, Y₀)) = 0 := by
    rw [(damageInfoContent_nonneg_and_eq_zero_iff B Y₀ _ _ _).2]
    refine ⟨hd, hdd, rfl, rfl, rfl, ?_⟩
    rw [mem_subdifferential_damageDissipationPotential_iff]
    exact ⟨hdd, le_rfl, by ring⟩
  have hmax : MaximizesLikelihood (likelihoodOfInfoContent (damageInfoContent B Y₀))
      ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr)) η :=
    ((isDissipativeEvolution_def _ _ _ _ _ _ _ _ _).mp hevol).2.2.2
  rw [maximizesLikelihood_def] at hmax
  have hmax0 := hmax ((0, 0), (0, Y₀))
  rw [likelihoodOfInfoContent_apply, likelihoodOfInfoContent_apply, hη₀_zero,
    probOfInfoContent_zero] at hmax0
  have hI_nonneg : 0 ≤ damageInfoContent B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr)) η :=
    (damageInfoContent_nonneg_and_eq_zero_iff B Y₀ _ _ _).1
  have hle1 : probOfInfoContent
      (damageInfoContent B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr)) η) ≤ 1 :=
    (probOfInfoContent_mem_Icc hI_nonneg).2
  have hprob_eq1 : probOfInfoContent
      (damageInfoContent B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr)) η) = 1 :=
    le_antisymm hle1 hmax0
  have hzero : damageInfoContent B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr)) η = 0 :=
    (probOfInfoContent_eq_one_iff (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hI_nonneg))).mp
      hprob_eq1
  obtain ⟨hd', hdd', hηq, hηd, hηp, hsub⟩ :=
    (damageInfoContent_nonneg_and_eq_zero_iff B Y₀ ((q t, d t), (p t, r t)) ((dq, dd), (dp, dr))
      η).2.mp hzero
  exact ⟨by simpa [hηq] using heq_q, by simpa [hηd] using heq_d,
    by simpa [hηp] using heq_p, heq_r, hd', hdd', hsub⟩

/-! ### Example 2.4: Unilateral Contact (`main.tex`, lines 406–437) -/

section UnilateralContact

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Polar cone `K^∘ = {u ∈ Y | ∀ v ∈ K, B v u ≤ 0}` of a subset `K ⊆ X`. -/
def polarCone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (K : Set X) : Set Y :=
  {u : Y | ∀ v ∈ K, B v u ≤ 0}

/-- Definitional unfolding of `polarCone`. -/
theorem polarCone_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (K : Set X) :
    polarCone B K = {u : Y | ∀ v ∈ K, B v u ≤ 0} := by
  rfl

/-- Transposed polar cone `N^∘ = {v ∈ X | ∀ u ∈ N, B v u ≤ 0}` of a subset `N ⊆ Y`. -/
def polarConeFlip (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (N : Set Y) : Set X :=
  {v : X | ∀ u ∈ N, B v u ≤ 0}

/-- Definitional unfolding of `polarConeFlip`. -/
theorem polarConeFlip_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (N : Set Y) :
    polarConeFlip B N = {v : X | ∀ u ∈ N, B v u ≤ 0} := by
  rfl

/-- Positive cone property (`0 ∈ K` and `t • v ∈ K` for `t > 0`, `v ∈ K`). -/
def IsConeSet {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) : Prop :=
  (0 : E) ∈ K ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ K → t • v ∈ K

/-- Definitional unfolding of `IsConeSet`. -/
theorem isConeSet_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (K : Set E) :
    IsConeSet K ↔ (0 : E) ∈ K ∧ ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃v : E⦄, v ∈ K → t • v ∈ K := by
  exact Iff.rfl

/-- The conjugate of the indicator `χ_K` of a cone `K ⊆ X` is the indicator `χ_{K^∘}` of its
polar cone (`main.tex`, lines 409–412). -/
theorem fenchelConjugate_indicatorEReal_cone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {K : Set X}
    (hK : IsConeSet K) (u : Y) :
    TauCeti.fenchelConjugate B (indicatorEReal K) u = indicatorEReal (polarCone B K) u := by
  by_cases hu : u ∈ polarCone B K
  · simp only [indicatorEReal_of_mem hu]
    apply le_antisymm
    · refine TauCeti.fenchelConjugate_le B fun v ↦ ?_
      by_cases hv : v ∈ K
      · rw [indicatorEReal_of_mem hv, sub_zero, ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact hu v hv
      · rw [indicatorEReal_of_notMem hv, EReal.sub_top]
        exact bot_le
    · have h0 := TauCeti.sub_le_fenchelConjugate B (indicatorEReal K) 0 u
      simpa [indicatorEReal_of_mem hK.1] using h0
  · simp only [indicatorEReal_of_notMem hu]
    rw [eq_top_iff]
    simp only [polarCone, mem_ofPred_eq, not_forall, not_le] at hu
    obtain ⟨v, hvK, hvu⟩ := hu
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot =>
      exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot B
        (x := (0 : X)) (by simp [indicatorEReal_of_mem hK.1]) _)
    | top => exact absurd hc (lt_irrefl ⊤)
    | coe r =>
      let t : ℝ := max 1 ((r + 1) / B v u)
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have ht_gt : r < B (t • v) u := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hge : (r + 1) / B v u ≤ t := le_max_right _ _
        have hmul : r + 1 ≤ t * B v u := (div_le_iff₀ hvu).mp hge
        linarith
      have hsub := TauCeti.sub_le_fenchelConjugate B (indicatorEReal K) (t • v) u
      rw [indicatorEReal_of_mem (hK.2 ht_pos hvK), sub_zero] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht_gt) hsub

/-- Transposed version: `(χ_N)* = χ_{N^∘}` for any cone `N ⊆ Y`. -/
theorem fenchelConjugate_flip_indicatorEReal_cone (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {N : Set Y}
    (hN : IsConeSet N) (v : X) :
    TauCeti.fenchelConjugate B.flip (indicatorEReal N) v = indicatorEReal (polarConeFlip B N) v :=
  fenchelConjugate_indicatorEReal_cone B.flip hN v

/-- Unilateral contact information content (`main.tex`, unnumbered display at line 409):
`I(z, ż, η) = χ_M(q) + χ_{N(q|M)}(η_p) + χ_{0}(η_q) + (χ_{N(q|M)})*(q̇) - ⟪ż, η⟫`, taking value
`⊤` when `q ∉ M`. -/
def unilateralContactInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (M : Set X) (N : X → Set Y)
    (z dz η : X × Y) : EReal := by
  classical
  exact if z.1 ∈ M then
    indicatorEReal (N z.1) η.2 +
      indicatorEReal ({0} : Set X) η.1 +
      TauCeti.fenchelConjugate B.flip (indicatorEReal (N z.1)) dz.1 -
      (phasePairing B dz η : EReal)
  else ⊤

/-- Defining formula for `unilateralContactInfoContent`. -/
theorem unilateralContactInfoContent_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (M : Set X) (N : X → Set Y)
    (z dz η : X × Y) :
    unilateralContactInfoContent B M N z dz η = by
      classical
      exact if z.1 ∈ M then
        indicatorEReal (N z.1) η.2 +
          indicatorEReal ({0} : Set X) η.1 +
          TauCeti.fenchelConjugate B.flip (indicatorEReal (N z.1)) dz.1 -
          (phasePairing B dz η : EReal)
      else ⊤ := by
  rfl

/-- Under the smoothness/regularity condition `N(q | M)^∘ = T(q | M)` (`main.tex:411`),
`unilateralContactInfoContent` is nonnegative and vanishes if and only if the unilateral
contact complementarity conditions hold (`main.tex:427-436`, Eq. (17),
label: `hamiltongapcontineq`): `q ∈ M`, `q̇ ∈ T(q | M)`, `η_p ∈ N(q | M)`, `η_q = 0`, and
`⟨q̇, η_p⟩ = 0`. -/
theorem unilateralContactInfoContent_nonneg_and_eq_zero_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (M : Set X) (N : X → Set Y) (T : X → Set X)
    (hcone : ∀ q ∈ M, IsConeSet (N q))
    (hreg : ∀ q ∈ M, polarConeFlip B (N q) = T q)
    (z dz η : X × Y) :
    0 ≤ unilateralContactInfoContent B M N z dz η ∧
      (unilateralContactInfoContent B M N z dz η = 0 ↔
        z.1 ∈ M ∧ dz.1 ∈ T z.1 ∧ η.2 ∈ N z.1 ∧ η.1 = 0 ∧ B dz.1 η.2 = 0) := by
  classical
  unfold unilateralContactInfoContent
  split_ifs with hq
  · have hconj : TauCeti.fenchelConjugate B.flip (indicatorEReal (N z.1)) dz.1 =
        indicatorEReal (T z.1) dz.1 := by
      rw [fenchelConjugate_flip_indicatorEReal_cone B (hcone z.1 hq), hreg z.1 hq]
    rw [hconj]
    by_cases hηp : η.2 ∈ N z.1
    · by_cases hηq : η.1 = 0
      · by_cases hdq : dz.1 ∈ T z.1
        · rw [indicatorEReal_of_mem hηp,
            indicatorEReal_of_mem (mem_singleton_iff.mpr hηq), indicatorEReal_of_mem hdq,
            phasePairing_apply, hηq]
          simp only [map_zero, LinearMap.zero_apply, add_zero, zero_sub]
          have hnonpos : B dz.1 η.2 ≤ 0 := by
            rw [← hreg z.1 hq] at hdq
            exact hdq η.2 hηp
          refine ⟨EReal.coe_nonneg.mpr (neg_nonneg.mpr hnonpos), ?_⟩
          rw [← EReal.coe_neg, EReal.coe_eq_zero, neg_eq_zero]
          simp [hq, hdq, hηp]
        · rw [indicatorEReal_of_mem hηp,
            indicatorEReal_of_mem (mem_singleton_iff.mpr hηq), indicatorEReal_of_notMem hdq]
          simp [hdq]
      · rw [indicatorEReal_of_mem hηp,
          indicatorEReal_of_notMem hηq, zero_add,
          EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
        exact ⟨le_top, by simp [hηq]⟩
    · rw [indicatorEReal_of_notMem hηp,
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _),
        EReal.top_add_of_ne_bot (indicatorEReal_ne_bot _ _), EReal.top_sub_coe]
      exact ⟨le_top, by simp [hηp]⟩
  · exact ⟨le_top, by simp [hq]⟩

/-- In any real normed space `E`, the Fréchet normal cone `N(q | M)` is always contained in the
polar of the positive Bouligand tangent cone `T(q | M)` (`main.tex`, line 413). -/
theorem frechetNormalCone_subset_polarCone_posTangentConeAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E) (q : E) :
    frechetNormalCone M q ⊆ polarCone (evalPairing E) (posTangentConeAt M q) := by
  intro ξ hξ v hv
  simpa [evalPairing_apply] using
    apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv

/-- When `M` is convex in a real normed space `E` and `q ∈ M`, the polar of the normal cone
equals the tangent cone: `N(q | M)^∘ = T(q | M)` (`main.tex`, line 411). -/
theorem polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E}
    (hconv : Convex ℝ M) {q : E} (hq : q ∈ M) :
    polarConeFlip (evalPairing E) (frechetNormalCone M q) = posTangentConeAt M q := by
  apply le_antisymm
  · intro v hv
    rw [posTangentConeAt_eq_closure_cone_of_convex hconv hq]
    set K : Set E := {w | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ M, w = t • (y - q)}
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, y₂, hy₂, rfl⟩ a b ha hb hab
      by_cases hs : a * t₁ + b * t₂ = 0
      · have h1 : a * t₁ = 0 := by nlinarith
        have h2 : b * t₂ = 0 := by nlinarith
        refine ⟨0, le_rfl, q, hq, ?_⟩
        rw [smul_smul, smul_smul, h1, h2]
        simp
      · set s := a * t₁ + b * t₂
        have hs_pos : 0 < s := lt_of_le_of_ne (by positivity) (Ne.symm hs)
        have hy_mem : ((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ ∈ M := by
          refine hconv hy₁ hy₂ (by positivity) (by positivity) ?_
          rw [← add_div]
          exact div_self hs
        refine ⟨s, hs_pos.le, ((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂, hy_mem, ?_⟩
        have ha_eq : s * ((a * t₁) / s) = a * t₁ := mul_div_cancel₀ _ hs
        have hb_eq : s * ((b * t₂) / s) = b * t₂ := mul_div_cancel₀ _ hs
        have hsum : (a * t₁) / s + (b * t₂) / s = 1 := by
          rw [← add_div]; exact div_self hs
        calc
          a • (t₁ • (y₁ - q)) + b • (t₂ • (y₂ - q))
            = (a * t₁) • (y₁ - q) + (b * t₂) • (y₂ - q) := by rw [smul_smul, smul_smul]
          _ = (s * ((a * t₁) / s)) • (y₁ - q) + (s * ((b * t₂) / s)) • (y₂ - q) := by
            rw [ha_eq, hb_eq]
          _ = s • (((a * t₁) / s) • (y₁ - q) + ((b * t₂) / s) • (y₂ - q)) := by
            rw [smul_add, smul_smul, smul_smul]
          _ = s • (((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ -
                (((a * t₁) / s + (b * t₂) / s) • q)) := by
            congr 1
            rw [smul_sub, smul_sub, add_smul]
            abel
          _ = s • (((a * t₁) / s) • y₁ + ((b * t₂) / s) • y₂ - q) := by
            rw [hsum, one_smul]
    by_contra hvnot
    obtain ⟨ξ, u, hcone, hξv⟩ :=
      geometric_hahn_banach_closed_point hK_conv.closure isClosed_closure hvnot
    have h0mem : (0 : E) ∈ closure K :=
      subset_closure ⟨0, le_rfl, q, hq, by simp⟩
    have hu_pos : 0 < u := by
      have := hcone 0 h0mem
      simpa using this
    have hξ_norm : ξ ∈ frechetNormalCone M q := by
      rw [mem_frechetNormalCone_iff_of_convex hconv hq]
      intro x hx
      by_contra hpos
      push Not at hpos
      let t : ℝ := (u + 1) / ξ (x - q)
      have ht_pos : 0 < t := div_pos (by linarith) hpos
      have ht_mem : t • (x - q) ∈ closure K :=
        subset_closure ⟨t, ht_pos.le, x, hx, rfl⟩
      have hgt := hcone (t • (x - q)) ht_mem
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hgt
      linarith
    have hle0 : ξ v ≤ 0 := by simpa [evalPairing_apply] using hv ξ hξ_norm
    linarith
  · intro v hv ξ hξ
    simpa [evalPairing_apply] using
      apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv

/-- Unilateral contact evolution equations and complementarity conditions
(`main.tex:418-436`, Eqs. (16)–(17), label: `hamiltongapcont`, label: `hamiltongapcontineq`):
combining `q̇ = ∂_p H + η_q`, `-ṗ = ∂_q H + η_p` with `unilateralContactInfoContent = 0` under
`N(q | M)^∘ = T(q | M)` yields `q̇ = ∂_p H`, `-ṗ = ∂_q H + η_p`, `q ∈ M`, `q̇ ∈ T(q | M)`,
`η_p ∈ N(q | M)`, and `⟨q̇, η_p⟩ = 0`. -/
theorem unilateralContact_evolution_system (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (M : Set X) (N : X → Set Y) (T : X → Set X)
    (hcone : ∀ q ∈ M, IsConeSet (N q))
    (hreg : ∀ q ∈ M, polarConeFlip B (N q) = T q)
    {q dq dpH η_q : X} {p dp dqH η_p : Y}
    (heq_q : dq = dpH + η_q)
    (heq_p : -dp = dqH + η_p)
    (hzero : unilateralContactInfoContent B M N (q, p) (dq, dp) (η_q, η_p) = 0) :
    dq = dpH ∧ -dp = dqH + η_p ∧
      q ∈ M ∧ dq ∈ T q ∧ η_p ∈ N q ∧ B dq η_p = 0 := by
  obtain ⟨hqM, hdqT, hηpN, rfl, horth⟩ :=
    (unilateralContactInfoContent_nonneg_and_eq_zero_iff B M N T hcone hreg
      (q, p) (dq, dp) (η_q, η_p)).2.mp hzero
  exact ⟨by simpa using heq_q, heq_p, hqM, hdqT, hηpN, horth⟩

/-- Convex normed-space specialization of `unilateralContact_evolution_system`: when `M` is
convex in a real normed space `E`, `N(q | M)^∘ = T(q | M)` holds automatically at every `q ∈ M`
and zero unilateral contact information content yields the coupled evolution and complementarity
system (`main.tex:418-436`, Eqs. (16)–(17), label: `hamiltongapcont`,
label: `hamiltongapcontineq`). -/
theorem unilateralContact_evolution_system_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E} (hconv : Convex ℝ M)
    {q dq dpH η_q : E} {p dp dqH η_p : E →L[ℝ] ℝ}
    (heq_q : dq = dpH + η_q)
    (heq_p : -dp = dqH + η_p)
    (hzero : unilateralContactInfoContent (evalPairing E) M
      (frechetNormalCone M) (q, p) (dq, dp) (η_q, η_p) = 0) :
    dq = dpH ∧ -dp = dqH + η_p ∧
      q ∈ M ∧ dq ∈ posTangentConeAt M q ∧
      η_p ∈ frechetNormalCone M q ∧ η_p dq = 0 := by
  have hcone : ∀ x ∈ M, IsConeSet (frechetNormalCone M x) := by
    intro x hxM
    refine ⟨?_, fun _ ht _ hξ ↦ smul_mem_frechetNormalCone ht.le hξ⟩
    rw [frechetNormalCone_def]
    refine ⟨hxM, fun ε hε ↦ Filter.Eventually.of_forall fun y ↦ ?_⟩
    simp only [zero_apply]
    positivity
  have hreg : ∀ x ∈ M,
      polarConeFlip (evalPairing E) (frechetNormalCone M x) = posTangentConeAt M x :=
    fun _ hxM ↦ polarConeFlip_frechetNormalCone_eq_posTangentConeAt_of_convex hconv hxM
  simpa [evalPairing_apply] using
    unilateralContact_evolution_system (evalPairing E) M
      (frechetNormalCone M) (posTangentConeAt M)
      hcone hreg heq_q heq_p hzero

end UnilateralContact

/-! ### Intended-Domain Non-Vacuity Witness: Linearly Damped Harmonic Oscillator -/

section OscillatorWitness

/-- Quadratic Rayleigh dissipation potential `φ(v) = (γ / 2) v^2` (`γ > 0`) on `ℝ`. -/
def quadraticRayleigh (γ : ℝ) (v : ℝ) : EReal :=
  (((γ / 2) * v ^ 2 : ℝ) : EReal)

/-- Defining formula for `quadraticRayleigh`. -/
theorem quadraticRayleigh_def (γ v : ℝ) :
    quadraticRayleigh γ v = (((γ / 2) * v ^ 2 : ℝ) : EReal) := by
  rfl

/-- For `γ > 0`, `quadraticRayleigh γ` belongs to `Γ₀(ℝ)`. -/
theorem isGammaZero_quadraticRayleigh {γ : ℝ} (hγ : 0 < γ) :
    IsGammaZero (quadraticRayleigh γ) where
  ne_bot _ := EReal.coe_ne_bot _
  nonempty_dom := ⟨0, mem_effectiveDomain_iff.2 ⟨by simp [quadraticRayleigh],
    by simp [quadraticRayleigh]⟩⟩
  convex_epigraph := by
    have hconv : ConvexOn ℝ univ (fun v : ℝ ↦ (γ / 2) * v ^ 2) :=
      (Even.convexOn_pow (by decide : Even 2)).smul (by positivity)
    rw [convexOn_iff_convex_epigraph] at hconv
    simpa only [quadraticRayleigh, EReal.coe_le_coe_iff, mem_univ, true_and] using hconv
  lowerSemicontinuous :=
    (continuous_coe_real_ereal.comp (continuous_const.mul (continuous_pow 2))).lowerSemicontinuous

/-- The subdifferential of `φ(v) = (γ / 2) v^2` at `v` is `{γ * v}`. -/
theorem subdifferential_quadraticRayleigh {γ : ℝ} (hγ : 0 < γ) (v : ℝ) :
    TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (quadraticRayleigh γ) v = {γ * v} := by
  ext η
  unfold quadraticRayleigh
  simp only [TauCeti.mem_subdifferential_coe_iff, LinearMap.mul_apply', mem_singleton_iff]
  constructor
  · intro h
    have h1 := h (v + (η - γ * v) / γ)
    have hsq : 0 ≤ ((η - γ * v) ^ 2) / (2 * γ) := by positivity
    have hid : (γ / 2) * (v + (η - γ * v) / γ) ^ 2 -
        ((γ / 2) * v ^ 2 + (v + (η - γ * v) / γ - v) * η) =
        -(((η - γ * v) ^ 2) / (2 * γ)) := by
      field_simp [hγ.ne']
      ring
    have hdiff : ((η - γ * v) ^ 2) / (2 * γ) ≤ 0 := by linarith
    have hsq0 : (η - γ * v) ^ 2 = 0 := by
      have hmul : (η - γ * v) ^ 2 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hdiff (by positivity : 0 ≤ 2 * γ)
        field_simp [hγ.ne'] at this
        linarith
      exact le_antisymm hmul (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl w
    have hsq : 0 ≤ (γ / 2) * (w - v) ^ 2 := by positivity
    nlinarith

/-- Intended-domain witness: for the harmonic oscillator `H(q, p, t) = (p^2 + q^2) / 2` with
quadratic Rayleigh dissipation `φ(v) = (γ / 2) v^2` (`γ > 0`), maximizing the separable
Rayleigh likelihood yields the damped oscillator equations `q̇ = p` and `ṗ = -q - γ p`. -/
theorem dampedOscillator_witness {γ : ℝ} (hγ : 0 < γ) {q p : ℝ → ℝ} {dq dp t : ℝ}
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t)
    (hmax : MaximizesLikelihood
      (separableLikelihood (LinearMap.mul ℝ ℝ) (rayleighPotential (quadraticRayleigh γ)))
      (q t, p t) (dq, dp) (dq - p t, -dp - q t)) :
    IsDissipativeEvolution (LinearMap.mul ℝ ℝ) (fun z _ ↦ (z.2 ^ 2 + z.1 ^ 2) / 2)
      (separableLikelihood (LinearMap.mul ℝ ℝ) (rayleighPotential (quadraticRayleigh γ)))
      q p dq dp t (dq - p t, -dp - q t) ∧
      dq = p t ∧ dp = -q t - γ * p t := by
  have hsep : SeparatesPointsLeft (LinearMap.mul ℝ ℝ) := fun x hx ↦ ⟨1, by simp [hx]⟩
  have hL : RepresentsDualLeft (LinearMap.mul ℝ ℝ) := fun L ↦
    ⟨L 1, fun q ↦ by
      have hsm := L.map_smul q (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hsm
      simpa using hsm⟩
  have hR : RepresentsDualRight (LinearMap.mul ℝ ℝ) := fun G ↦
    ⟨G 1, fun p ↦ by
      have hsm := G.map_smul p (1 : ℝ)
      simp only [smul_eq_mul, mul_one] at hsm
      simpa [mul_comm] using hsm⟩
  have hγ_gz := isGammaZero_quadraticRayleigh hγ
  have hΦ : IsGammaZero (rayleighPotential (quadraticRayleigh γ) : ℝ × ℝ → EReal) :=
    { ne_bot := fun w ↦ hγ_gz.ne_bot w.1
      nonempty_dom := ⟨(0, 0), mem_effectiveDomain_iff.2 ⟨by simp [quadraticRayleigh],
        by simp [quadraticRayleigh]⟩⟩
      convex_epigraph := by
        simpa [rayleighPotential] using
          hγ_gz.convex_epigraph.linear_preimage
            ((LinearMap.fst ℝ ℝ ℝ).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      lowerSemicontinuous := hγ_gz.lowerSemicontinuous.comp continuous_fst }
  have hdz : (dq, dp) ∈ effectiveDomain (rayleighPotential (quadraticRayleigh γ)) :=
    mem_effectiveDomain_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hmem := (maximizesLikelihood_separable_iff (LinearMap.mul ℝ ℝ) hL hR hΦ hdz).mp hmax
  rw [mem_subdifferential_rayleighPotential_iff hsep, subdifferential_quadraticRayleigh hγ,
    mem_singleton_iff] at hmem
  obtain ⟨hdq, hdp⟩ := hmem
  have hdq' : dq = p t := by linarith
  have hdp' : dp = -q t - γ * p t := by
    rw [hdq'] at hdp
    linarith
  have hH1 :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, p t))).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (q t, p t)))).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, p t))).mul
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (q t, p t))))).mul_const (1 / 2 : ℝ)
  have hH : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.2 ^ 2 + z.1 ^ 2) / 2)
      ((1 / 2 : ℝ) • ((p t) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (p t) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        ((q t) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (q t) • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (q t, p t) := by
    convert hH1 using 2 with z
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨isDissipativeEvolution_of_partial_hasFDerivAt (LinearMap.mul ℝ ℝ) hq hp hH
    (fun p' ↦ by simp; ring) (fun q' ↦ by simp; ring)
    (by linarith) (by linarith) hmax, hdq', hdp'⟩

private lemma hasFDerivAt_halfSq (x : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x • ContinuousLinearMap.id ℝ ℝ) x := by
  convert ((hasFDerivAt_id x).mul (hasFDerivAt_id x)).mul_const (1 / 2 : ℝ) using 1
  · funext t; simp only [Pi.mul_apply, id_eq]; ring
  · exact ContinuousLinearMap.ext fun v ↦ by simp; ring

/-- Non-degenerate witness instantiating `elastoplastic_hilbert_reduction` on `ℝ` with
`K(p) = p^2 / 2`, `E(q) = q^2 / 2`, `f(t) = 1`, `φ(v) = v^2 / 2`, `σ = 1`, and `q̇_I = 1`. -/
example :
    ∃ η : (ℝ × ℝ) × (ℝ × ℝ),
      IsDissipativeEvolution (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
        (fun z (_ : ℝ) ↦ z.2.1 ^ 2 / 2 + (z.1.1 - z.1.2) ^ 2 / 2 - ⟪z.1.1, (1 : ℝ)⟫_ℝ)
        (separableLikelihood (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
          (elastoplasticPotential (quadraticRayleigh 1)))
        (fun s ↦ (1 + s, s)) (fun s ↦ (1, s)) (1, 1) (0, 1) 0 η ∧
      (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ).flip (quadraticRayleigh 1) 1 := by
  have hq : HasDerivAt (fun s : ℝ ↦ (1 + s, s)) (1, 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).hasFDerivAt.prodMk
      (hasDerivAt_id (0 : ℝ)).hasFDerivAt).hasDerivAt
  have hp : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ), s)) (0, 1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasFDerivAt.prodMk
      (hasDerivAt_id (0 : ℝ)).hasFDerivAt).hasDerivAt
  let pQ := ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let pQI := ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let pP := ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let z0 : (ℝ × ℝ) × (ℝ × ℝ) := ((1 + 0, (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))
  have hH : HasFDerivAt
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1 ^ 2 / 2 + (z.1.1 - z.1.2) ^ 2 / 2 - ⟪z.1.1, 1⟫_ℝ)
      (((1 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘SL pP +
        ((1 + 0 - (0 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) ∘SL (pQ - pQI) - pQ) z0 := by
    have hK := (hasFDerivAt_halfSq 1).comp z0 pP.hasFDerivAt
    have hE := (hasFDerivAt_halfSq (1 + 0 - 0)).comp z0 (pQ.hasFDerivAt.sub pQI.hasFDerivAt)
    convert (hK.add hE).sub pQ.hasFDerivAt using 1
    funext z; simp [pQ, pQI, pP]
  have hdom0 : (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))) ∈
      effectiveDomain (elastoplasticPotential (X := ℝ) (Y := ℝ) (X_I := ℝ)
        (quadraticRayleigh 1)) :=
    mem_effectiveDomain_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hI0 : separableInfoContent (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
      (elastoplasticPotential (quadraticRayleigh 1)) z0 ((1, 1), (0, 1)) ((0, 1), (0, 0)) = 0 := by
    rw [separableInfoContent_eq_zero_iff _ ⟨_, hdom0⟩,
      mem_subdifferential_elastoplasticPotential_iff
        (fun x hx ↦ ⟨1, by simp [innerₗ_apply_apply, hx]⟩)
        (fun y hy ↦ ⟨1, by simp [innerₗ_apply_apply, hy]⟩)
        (fun y hy ↦ ⟨1, by simp [innerₗ_apply_apply, hy]⟩)]
    refine ⟨rfl, rfl, rfl, ?_⟩
    have h1 : (1 : ℝ) ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (quadraticRayleigh 1) 1 :=
      (subdifferential_quadraticRayleigh one_pos 1).symm ▸ by simp
    simpa [TauCeti.mem_subdifferential_iff, innerₗ_apply_apply, LinearMap.flip_apply] using h1
  have hmax : MaximizesLikelihood
      (separableLikelihood (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
        (elastoplasticPotential (quadraticRayleigh 1))) z0 ((1, 1), (0, 1)) ((0, 1), (0, 0)) := by
    rw [maximizesLikelihood_def]; intro w''
    rw [separableLikelihood_apply, separableLikelihood_apply, hI0, probOfInfoContent_zero]
    exact (probOfInfoContent_mem_Icc (separableInfoContent_nonneg _
      (fun _ ↦ EReal.coe_ne_bot _) ⟨_, hdom0⟩ _ _ w'')).2
  have hevol : IsDissipativeEvolution (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
      (fun z (_ : ℝ) ↦ z.2.1 ^ 2 / 2 + (z.1.1 - z.1.2) ^ 2 / 2 - ⟪z.1.1, (1 : ℝ)⟫_ℝ)
      (separableLikelihood (prodDualPairing (innerₗ ℝ) (innerₗ ℝ))
        (elastoplasticPotential (quadraticRayleigh 1)))
      (fun s ↦ (1 + s, s)) (fun s ↦ (1, s)) (1, 1) (0, 1) 0 ((0, 1), (0, 0)) :=
    isDissipativeEvolution_of_partial_hasFDerivAt
      (prodDualPairing (innerₗ ℝ) (innerₗ ℝ)) hq hp hH (dpH := (1, 0)) (dqH := (0, -1))
      (fun p' ↦ by simp [pQ, pQI, pP, innerₗ_apply_apply])
      (fun q' ↦ by simp [pQ, pQI, pP, innerₗ_apply_apply]) (by simp) (by simp) hmax
  have hev := elastoplastic_hilbert_reduction (isGammaZero_quadraticRayleigh one_pos)
    (K := fun x : ℝ ↦ x ^ 2 / 2) (E := fun x : ℝ ↦ x ^ 2 / 2) (f := fun _ ↦ (1 : ℝ))
    (q := fun s ↦ 1 + s) (q_I := fun s ↦ s) (p := fun _ ↦ 1) (p_I := fun s ↦ s)
    (dq := 1) (dq_I := 1) (dp := 0) (dp_I := 1) (t := 0) (dpK := 1) (σ := 1)
    (by simpa using hasFDerivAt_halfSq 1) (fun v ↦ by simp)
    (by simpa using hasFDerivAt_halfSq (1 + 0 - 0)) (fun v ↦ by simp)
    (mem_effectiveDomain_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hevol
  exact ⟨((0, 1), (0, 0)), hevol, hev.2.2⟩

/-- Non-degenerate witness instantiating `damage_evolution_system` on `ℝ` with `Y₀ = 1`,
`K(p) = p^2 / 2`, `k(r) = r^2 / 2`, `E(q) = q^2 / 2`, `f(t) = 1`, `d(0) = 1 / 2`, and `ḋ = 1`. -/
example :
    ∃ η : (ℝ × ℝ) × (ℝ × ℝ),
      IsDissipativeEvolution (prodDualPairing (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ))
        (fun z (_ : ℝ) ↦
          z.2.1 ^ 2 / 2 + z.2.2 ^ 2 / 2 + (1 - z.1.2) * (z.1.1 ^ 2 / 2) - z.1.1 * 1)
        (likelihoodOfInfoContent (damageInfoContent (LinearMap.mul ℝ ℝ) 1))
        (fun s ↦ (1 + s, 1 / 2 + s)) (fun s ↦ (1 + (1 / 2) * s, 1 - (1 / 2) * s))
        (1, 1) (1 / 2, -(1 / 2)) 0 η ∧
      η.2.2 ∈ TauCeti.subdifferential (LinearMap.mul ℝ ℝ) (damageDissipationPotential 1) 1 := by
  have hqd : HasDerivAt (fun s : ℝ ↦ (1 + s, 1 / 2 + s)) (1, 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).hasFDerivAt.prodMk
      ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2 : ℝ)).hasFDerivAt).hasDerivAt
  have hpr : HasDerivAt (fun s : ℝ ↦ (1 + (1 / 2) * s, 1 - (1 / 2) * s)) (1 / 2, -(1 / 2)) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_add 1).hasFDerivAt.prodMk
      (((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)).const_sub 1).hasFDerivAt).hasDerivAt
  let pQ := ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let pD := ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let pP := ContinuousLinearMap.fst ℝ ℝ ℝ ∘SL ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let pR := ContinuousLinearMap.snd ℝ ℝ ℝ ∘SL ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let z0 : (ℝ × ℝ) × (ℝ × ℝ) := ((1 + 0, 1 / 2 + 0), (1 + (1 / 2) * 0, 1 - (1 / 2) * 0))
  have hH : HasFDerivAt
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
        z.2.1 ^ 2 / 2 + z.2.2 ^ 2 / 2 + (1 - z.1.2) * (z.1.1 ^ 2 / 2) - z.1.1 * 1)
      (((1 + (1 / 2) * 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘SL pP +
        ((1 - (1 / 2) * 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘SL pR +
        ((1 - pD z0) • (((1 + 0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘SL pQ) +
          ((fun x : ℝ ↦ x ^ 2 / 2) ∘ pQ) z0 • (-pD)) - pQ) z0 := by
    have hK := (hasFDerivAt_halfSq (1 + (1 / 2) * 0)).comp z0 pP.hasFDerivAt
    have hk := (hasFDerivAt_halfSq (1 - (1 / 2) * 0)).comp z0 pR.hasFDerivAt
    have hE := (hasFDerivAt_halfSq (1 + 0)).comp z0 pQ.hasFDerivAt
    convert ((hK.add hk).add ((pD.hasFDerivAt.const_sub (1 : ℝ)).mul hE)).sub pQ.hasFDerivAt
      using 1
    funext z; simp [pQ, pD, pP, pR]
  have hI0 : damageInfoContent (LinearMap.mul ℝ ℝ) 1 z0 ((1, 1), (1 / 2, -(1 / 2)))
      ((0, 0), (0, 1)) = 0 := by
    rw [(damageInfoContent_nonneg_and_eq_zero_iff (LinearMap.mul ℝ ℝ) 1 _ _ _).2]
    refine ⟨by norm_num [z0], by norm_num, rfl, rfl, rfl, ?_⟩
    rw [mem_subdifferential_damageDissipationPotential_iff]; norm_num
  have hmax : MaximizesLikelihood
      (likelihoodOfInfoContent (damageInfoContent (LinearMap.mul ℝ ℝ) 1))
      z0 ((1, 1), (1 / 2, -(1 / 2))) ((0, 0), (0, 1)) := by
    rw [maximizesLikelihood_def]; intro w''
    rw [likelihoodOfInfoContent_apply, likelihoodOfInfoContent_apply, hI0, probOfInfoContent_zero]
    exact (probOfInfoContent_mem_Icc (damageInfoContent_nonneg_and_eq_zero_iff _ _ _ _ _).1).2
  have hevol : IsDissipativeEvolution (prodDualPairing (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ))
      (fun z (_ : ℝ) ↦
        z.2.1 ^ 2 / 2 + z.2.2 ^ 2 / 2 + (1 - z.1.2) * (z.1.1 ^ 2 / 2) - z.1.1 * 1)
      (likelihoodOfInfoContent (damageInfoContent (LinearMap.mul ℝ ℝ) 1))
      (fun s ↦ (1 + s, 1 / 2 + s)) (fun s ↦ (1 + (1 / 2) * s, 1 - (1 / 2) * s))
      (1, 1) (1 / 2, -(1 / 2)) 0 ((0, 0), (0, 1)) :=
    isDissipativeEvolution_of_partial_hasFDerivAt
      (prodDualPairing (LinearMap.mul ℝ ℝ) (LinearMap.mul ℝ ℝ)) hqd hpr hH
      (dpH := (1, 1)) (dqH := (-(1 / 2), -(1 / 2)))
      (fun p' ↦ by simp [pQ, pD, pP, pR]) (fun q' ↦ by simp [pQ, pD, pP, pR, z0]; ring)
      (by ext <;> norm_num) (by ext <;> norm_num) hmax
  have hdam := damage_evolution_system
    ⟨fun _ ↦ continuous_const.mul continuous_id', fun _ ↦ continuous_id'.mul continuous_const⟩
    (fun x hx ↦ ⟨1, by simp [hx]⟩) (fun y hy ↦ ⟨1, by simp [hy]⟩) 1
    (K := fun x : ℝ ↦ x ^ 2 / 2) (k := fun x : ℝ ↦ x ^ 2 / 2) (E := fun x : ℝ ↦ x ^ 2 / 2)
    (f := fun _ ↦ (1 : ℝ)) (q := fun s ↦ 1 + s) (d := fun s ↦ 1 / 2 + s)
    (p := fun s ↦ 1 + (1 / 2) * s) (r := fun s ↦ 1 - (1 / 2) * s)
    (dq := 1) (dpK := 1) (dd := 1) (drk := 1) (dr := -(1 / 2)) (dp := 1 / 2) (dqE := 1)
    (by simpa using hasFDerivAt_halfSq (1 + (1 / 2) * 0)) (fun p' ↦ by simp)
    (by simpa using (hasFDerivAt_halfSq (1 - (1 / 2) * 0)).hasDerivAt)
    (by simpa using hasFDerivAt_halfSq (1 + 0)) (fun q' ↦ by simp)
    (by norm_num) (by norm_num) hevol
  exact ⟨((0, 0), (0, 1)), hevol, hdam.2.2.2.2.2.2⟩

end OscillatorWitness

end Papers.arxiv_1902_04598
