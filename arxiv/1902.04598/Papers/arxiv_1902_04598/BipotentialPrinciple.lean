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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1902_04598.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import TauCeti.Data.EReal.Operations

/-!
# Dissipative Hamiltonian Evolution, Bipotentials, and the Symplectic BEN Principle

This module formalizes Section 1 (lines 141–276) of Marius Buliga, *On the information content
of the difference from hamiltonian evolution* (`arXiv:1902.04598v1`):

1. **Dissipative Hamiltonian evolution (Definition 1.1, Eqs. (2)–(3))**: evolution equations
   `ż = XH(z, t) + phaseConj η` (equivalently `phaseConj ż = DH(z, t) + η`, in components
   `q̇ = ∂_p H + η_q`, `-ṗ = ∂_q H + η_p`) where the gap vector `η = (η_q, η_p)` maximizes a
   likelihood function `π(z, ż, ·)`.
2. **Information content & gap functional (Eq. (4), Definition 1.2, Eq. (5))**: the antitone
   correspondence `I(z, z', z'') = infoContent (π z) z' z''` between `[0, 1]`-valued likelihoods
   and `[0, +∞]`-valued information contents, admissibility conditions (`IsAdmissibleLikelihood`,
   built on `IsLikelihoodPair`), and global minimization of the `ℝ≥0∞`-valued Lebesgue integrated
   information content gap functional `G(c)` (preserving `+∞` rather than collapsing via
   `EReal.toReal`).
3. **Pure Hamiltonian evolution (Eq. (1))**: the Dirac-type information content
   `I(z, z', z'') = χ_{0}(z'')` forces `η = 0` and recovers conservative Hamiltonian dynamics.
4. **Bipotential characterization (Proposition 1.3, Eqs. (6)–(7))**: equivalence between
   admissible likelihoods and state-parameterized bipotentials `IsBipotentialB` (built on
   `IsBipotential`) under slice infimum attainment, together with a lifted counterexample from
   `nonAttainingLikelihood` on `ℝ × ℝ` showing that unattained strictly positive infima can
   satisfy Proposition 1.3(a)–(b) while failing attainment of the `{0, 1}` maximum in
   Definition 1.2(b).
5. **Separable bipotentials & symplectic Brezis–Ekeland–Nayroles principle (Eq. (8),
   Corollary 1.4, Eqs. (9)–(10))**: for
   `b(z, z', z'') = fenchelBipotential (phasePairing B) Φ z' z''` with `Φ ∈ Γ₀(X × Y)` and
   `ż ∈ effectiveDomain Φ`, likelihood maximization is equivalent to the subdifferential
   inclusion `η ∈ ∂Φ(ż)`.

## Main declarations

* `Papers.arxiv_1902_04598.IsWeakBipotential`, `Papers.arxiv_1902_04598.IsBipotential`,
  `Papers.arxiv_1902_04598.fenchelBipotential`,
  `Papers.arxiv_1902_04598.isBipotential_fenchelBipotential`,
  `Papers.arxiv_1902_04598.infoContent`, `Papers.arxiv_1902_04598.IsLikelihoodPair`,
  `Papers.arxiv_1902_04598.likelihoodBipotential`,
  `Papers.arxiv_1902_04598.isLikelihoodPair_iff_isBipotential`,
  `Papers.arxiv_1902_04598.nonAttainingLikelihood`.
* `Papers.arxiv_1902_04598.MaximizesLikelihood`,
  `Papers.arxiv_1902_04598.IsDissipativeEvolution`,
  `Papers.arxiv_1902_04598.IsPureHamiltonianEvolution`.
* `Papers.arxiv_1902_04598.infoContentOfLikelihood`,
  `Papers.arxiv_1902_04598.probOfInfoContent`,
  `Papers.arxiv_1902_04598.likelihoodOfInfoContent`,
  `Papers.arxiv_1902_04598.IsAdmissibleLikelihood`.
* `Papers.arxiv_1902_04598.infoContentGapIntegrand`,
  `Papers.arxiv_1902_04598.infoContentGapFunctional`,
  `Papers.arxiv_1902_04598.infoContentGapFunctional_le_of_eq_zero`,
  `Papers.arxiv_1902_04598.isDissipativeEvolution_infoContentGapFunctional_min`.
* `Papers.arxiv_1902_04598.pureHamiltonianInfoContent`,
  `Papers.arxiv_1902_04598.pureHamiltonianLikelihood`,
  `Papers.arxiv_1902_04598.isAdmissibleLikelihood_pureHamiltonian`,
  `Papers.arxiv_1902_04598.isDissipativeEvolution_pureHamiltonian_iff`.
* `Papers.arxiv_1902_04598.bipotentialOfInfoContent`,
  `Papers.arxiv_1902_04598.IsBipotentialB`,
  `Papers.arxiv_1902_04598.isBipotentialB_of_isAdmissibleLikelihood`,
  `Papers.arxiv_1902_04598.isAdmissibleLikelihood_of_isBipotentialB`,
  `Papers.arxiv_1902_04598.biposync_counterexample`.
* `Papers.arxiv_1902_04598.separableBipotential`,
  `Papers.arxiv_1902_04598.separableInfoContent`,
  `Papers.arxiv_1902_04598.separableLikelihood`,
  `Papers.arxiv_1902_04598.isBipotentialB_separableBipotential`,
  `Papers.arxiv_1902_04598.maximizesLikelihood_separable_iff`.

## Source correspondence

Read against `main.tex`, Section 1 (lines 141–276).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_1902_04598

/-! ### Bipotentials on Real Dual Pairs and Likelihood Equivalence -/

section BipotentialCore

private lemma ereal_add_coe_ne_bot (a : EReal) (r : ℝ) : a + (r : EReal) ≠ ⊥ ↔ a ≠ ⊥ := by
  induction a <;> simp

private lemma ereal_add_coe_ne_top (a : EReal) (r : ℝ) : a + (r : EReal) ≠ ⊤ ↔ a ≠ ⊤ := by
  induction a <;> simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add]

private lemma ereal_add_coe_eq_coe_iff (a : EReal) (r s : ℝ) :
    a + (r : EReal) = (s : EReal) ↔ a = ((s - r : ℝ) : EReal) := by
  induction a with
  | bot =>
    rw [EReal.bot_add]
    exact iff_of_false (EReal.coe_ne_bot _).symm (EReal.coe_ne_bot _).symm
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact iff_of_false (EReal.coe_ne_top _).symm (EReal.coe_ne_top _).symm
  | coe t =>
    simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ereal_add_coe_le_add_coe_iff (a b : EReal) (r s : ℝ) :
    a + (r : EReal) ≤ b + (s : EReal) ↔ a + ((r - s : ℝ) : EReal) ≤ b := by
  induction a with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    induction b <;> simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add]
  | coe u =>
    induction b with
    | bot => simp only [EReal.bot_add, le_bot_iff, ← EReal.coe_add, EReal.coe_ne_bot]
    | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe v =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma convex_epigraph_add_realLinear {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ {p : E × ℝ | f p.1 + ((ℓ p.1 + c : ℝ) : EReal) ≤ p.2} ↔
      Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} := by
  have key : ∀ (g : E → EReal) (m : E →ₗ[ℝ] ℝ) (k : ℝ),
      Convex ℝ {p : E × ℝ | g p.1 ≤ p.2} →
      Convex ℝ {p : E × ℝ | g p.1 + ((m p.1 + k : ℝ) : EReal) ≤ p.2} := by
    intro g m k hg
    let L : E × ℝ →ₗ[ℝ] E × ℝ :=
      (LinearMap.fst ℝ E ℝ).prod (LinearMap.snd ℝ E ℝ - m ∘ₗ LinearMap.fst ℝ E ℝ)
    convert (hg.translate_preimage_right ((0 : E), -k)).linear_preimage L using 1
    ext ⟨z, t⟩
    simp only [Set.mem_ofPred_eq, Set.preimage_ofPred_eq, Prod.fst_add, zero_add, Prod.snd_add,
      LinearMap.prod_apply, LinearMap.coe_fst, Function.prod_apply, LinearMap.sub_apply,
      LinearMap.snd_apply, LinearMap.coe_comp, Function.comp_apply, L]
    rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      ← EReal.coe_sub]
    congr! 2
    ring
  refine ⟨fun h ↦ ?_, key f ℓ c⟩
  convert key (fun z ↦ f z + ((ℓ z + c : ℝ) : EReal)) (-ℓ) (-c) h using 4 with p
  induction f p.1 with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_add, LinearMap.neg_apply, EReal.coe_eq_coe_iff]
    ring

private lemma convex_epigraph_add_ereal_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥)
    {a : EReal} (ha : a ≠ ⊥) :
    Convex ℝ {p : E × ℝ | f p.1 + a ≤ p.2} := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | top =>
    have hempty : {p : E × ℝ | f p.1 + ⊤ ≤ (p.2 : EReal)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [EReal.add_top_of_ne_bot (hbot p.1)]
      exact EReal.coe_lt_top p.2
    rw [hempty]
    exact convex_empty
  | coe r =>
    have h0 := (convex_epigraph_add_realLinear (0 : E →ₗ[ℝ] ℝ) r).2 hf
    simpa only [LinearMap.zero_apply, zero_add] using h0

private lemma lowerSemicontinuous_add_ereal_const {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥)
    {a : EReal} (ha : a ≠ ⊥) :
    LowerSemicontinuous fun x ↦ f x + a :=
  hf.add' lowerSemicontinuous_const fun x ↦ EReal.continuousAt_add (Or.inr ha) (Or.inl (hbot x))

private lemma lowerSemicontinuous_add_real_iff {E : Type*} [TopologicalSpace E]
    {f : E → EReal} {g : E → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) ↔ LowerSemicontinuous f := by
  constructor
  · intro h
    have hneg : LowerSemicontinuous (fun x ↦ f x + (g x : EReal) + ((-g x : ℝ) : EReal)) :=
      h.add' (continuous_coe_real_ereal.comp hg.neg).lowerSemicontinuous fun _ ↦
        EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    have hEq : (fun x ↦ f x + (g x : EReal) + ((-g x : ℝ) : EReal)) = f := by
      funext x
      induction f x with
      | bot => simp
      | top => simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      | coe r =>
        simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
        ring
    rwa [hEq] at hneg
  · intro hf
    exact hf.add' (continuous_coe_real_ereal.comp hg).lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

private lemma subdifferential_add_const_eq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal}
    {c : EReal} (hcbot : c ≠ ⊥) (hctop : c ≠ ⊤) (x : E) :
    TauCeti.subdifferential d (fun w ↦ f w + c) x = TauCeti.subdifferential d f x := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, c = r := ⟨c.toReal, (EReal.coe_toReal hctop hcbot).symm⟩
  ext z
  simp only [TauCeti.mem_subdifferential_iff, ne_eq, ereal_add_coe_ne_bot, ereal_add_coe_ne_top]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x' ↦ ?_))
  rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff]
  have hsub : r + d (x' - x) z - r = d (x' - x) z := by ring
  rw [hsub]

/-- A *weak bipotential* with respect to a bilinear pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` is a
function `b : E → F → EReal` satisfying `d x y ≤ b x y` and the extremal equivalences
`b x y = d x y ↔ y ∈ ∂_d b(·, y)(x) ↔ x ∈ ∂_{d.flip} b(x, ·)(y)` without imposing convexity or
lower semicontinuity. -/
def IsWeakBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  (∀ x y, (d x y : EReal) ≤ b x y) ∧
    (∀ x y, b x y = (d x y : EReal) ↔ y ∈ TauCeti.subdifferential d (fun w ↦ b w y) x) ∧
    (∀ x y, b x y = (d x y : EReal) ↔ x ∈ TauCeti.subdifferential d.flip (fun w ↦ b x w) y)

/-- Defining equivalence for `IsWeakBipotential`. -/
theorem isWeakBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsWeakBipotential d b ↔
      (∀ x y, (d x y : EReal) ≤ b x y) ∧
        (∀ x y, b x y = (d x y : EReal) ↔ y ∈ TauCeti.subdifferential d (fun w ↦ b w y) x) ∧
        (∀ x y, b x y = (d x y : EReal) ↔
          x ∈ TauCeti.subdifferential d.flip (fun w ↦ b x w) y) := by
  exact Iff.rfl

/-- A *bipotential* with respect to `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` is a weak bipotential whose slices
`w ↦ b w y` and `w ↦ b x w` are convex (on their real epigraphs) and lower semicontinuous. -/
def IsBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) : Prop :=
  (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
    (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
    (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
    (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
    IsWeakBipotential d b

/-- Defining equivalence for `IsBipotential`. -/
theorem isBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (b : E → F → EReal) :
    IsBipotential d b ↔
      (∀ y, Convex ℝ {p : E × ℝ | b p.1 y ≤ (p.2 : EReal)}) ∧
        (∀ y, LowerSemicontinuous fun x ↦ b x y) ∧
        (∀ x, Convex ℝ {p : F × ℝ | b x p.1 ≤ (p.2 : EReal)}) ∧
        (∀ x, LowerSemicontinuous fun y ↦ b x y) ∧
        IsWeakBipotential d b := by
  exact Iff.rfl

/-- The separable Fenchel bipotential `f x + f⋆ y` associated to `f : E → EReal` and a bilinear
pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`. -/
def fenchelBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (x : E) (y : F) : EReal :=
  f x + TauCeti.fenchelConjugate d f y

/-- Defining formula for `fenchelBipotential`. -/
theorem fenchelBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal)
    (x : E) (y : F) :
    fenchelBipotential d f x y = f x + TauCeti.fenchelConjugate d f y := by
  rfl

/-- **Separable Fenchel bipotential theorem.** On a real locally convex topological vector space `E`
paired with `F` via a bilinear form `d` with continuous slices `d x` representing every continuous
linear functional on `E`, if `f : E → EReal` is proper (`f ≠ ⊥` everywhere and finite somewhere),
lower semicontinuous, and has convex real epigraph, then `b_f(x, y) = f(x) + f⋆(y)` is a
bipotential with respect to `d`. -/
theorem isBipotential_fenchelBipotential {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdR : ∀ x, Continuous (d x))
    (hdRep : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, d x y = ℓ x)
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ x, f x ≠ ⊥) (hf_top : ∃ x₀, f x₀ ≠ ⊤) :
    IsBipotential d (fenchelBipotential d f) := by
  obtain ⟨x₀, hx₀⟩ := hf_top
  have hstar_ne_bot : ∀ y, TauCeti.fenchelConjugate d f y ≠ ⊥ := fun y ↦
    TauCeti.fenchelConjugate_ne_bot d hx₀ y
  have hbic : TauCeti.fenchelConjugate d.flip (TauCeti.fenchelConjugate d f) = f :=
    TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hdRep hf_conv hf_lsc hf_bot
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ ?_⟩
  · exact convex_epigraph_add_ereal_const hf_conv hf_bot (hstar_ne_bot y)
  · exact lowerSemicontinuous_add_ereal_const hf_lsc hf_bot (hstar_ne_bot y)
  · simpa only [fenchelBipotential_def, add_comm] using
      convex_epigraph_add_ereal_const (TauCeti.convex_epigraph_fenchelConjugate d f)
        hstar_ne_bot (hf_bot x)
  · simpa only [fenchelBipotential_def, add_comm] using
      lowerSemicontinuous_add_ereal_const (TauCeti.lowerSemicontinuous_fenchelConjugate d hdR f)
        hstar_ne_bot (hf_bot x)
  · exact TauCeti.le_add_fenchelConjugate d (hf_bot x) (hstar_ne_bot y)
  · constructor
    · intro heq
      have hy_top : TauCeti.fenchelConjugate d f y ≠ ⊤ := by
        intro htop
        rw [fenchelBipotential_def, htop, EReal.add_top_of_ne_bot (hf_bot x)] at heq
        exact EReal.coe_ne_top _ heq.symm
      simp only [fenchelBipotential_def]
      rw [subdifferential_add_const_eq d (hstar_ne_bot y) hy_top x]
      exact (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
    · intro hmem
      have hntop : f x + TauCeti.fenchelConjugate d f y ≠ ⊤ :=
        TauCeti.ne_top_of_mem_subdifferential d hmem
      have hy_top : TauCeti.fenchelConjugate d f y ≠ ⊤ := fun htop ↦
        hntop (by rw [htop, EReal.add_top_of_ne_bot (hf_bot x)])
      simp only [fenchelBipotential_def] at hmem ⊢
      rw [subdifferential_add_const_eq d (hstar_ne_bot y) hy_top x] at hmem
      exact (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq d).1 hmem
  · have harg : (fun w ↦ fenchelBipotential d f x w) =
        fun w ↦ TauCeti.fenchelConjugate d f w + f x := by
      funext w
      simp [fenchelBipotential_def, add_comm]
    rw [harg]
    constructor
    · intro heq
      have hx_top : f x ≠ ⊤ := by
        intro htop
        rw [fenchelBipotential_def, htop, EReal.top_add_of_ne_bot (hstar_ne_bot y)] at heq
        exact EReal.coe_ne_top _ heq.symm
      rw [subdifferential_add_const_eq d.flip (hf_bot x) hx_top y]
      have hy := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq d).2 heq
      exact TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential d hy
    · intro hmem
      have hntop : TauCeti.fenchelConjugate d f y + f x ≠ ⊤ :=
        TauCeti.ne_top_of_mem_subdifferential d.flip hmem
      have hx_top : f x ≠ ⊤ := fun htop ↦
        hntop (by rw [htop, EReal.add_top_of_ne_bot (hstar_ne_bot y)])
      rw [subdifferential_add_const_eq d.flip (hf_bot x) hx_top y] at hmem
      have hy := (TauCeti.mem_subdifferential_fenchelConjugate_iff d (congrFun hbic x)).1 hmem
      exact (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq d).1 hy

/-- Information content `I(x, y) = -ln π(x, y)` in `EReal`, guarding `π x y ≤ 0` to `⊤`. -/
def infoContent {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) : EReal :=
  if π x y ≤ 0 then ⊤ else ((-Real.log (π x y) : ℝ) : EReal)

/-- Defining formula for `infoContent`. -/
theorem infoContent_def {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y = if π x y ≤ 0 then ⊤ else ((-Real.log (π x y) : ℝ) : EReal) := by
  rfl

/-- Information content is `⊤` when `π x y ≤ 0`. -/
@[simp, grind =]
theorem infoContent_of_nonpos {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : π x y ≤ 0) : infoContent π x y = ⊤ := by
  simp [infoContent_def, h]

/-- Information content is `-Real.log (π x y)` when `0 < π x y`. -/
theorem infoContent_of_pos {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : 0 < π x y) : infoContent π x y = ((-Real.log (π x y) : ℝ) : EReal) := by
  simp [infoContent_def, not_le.2 h]

/-- Information content never takes the value `⊥`. -/
@[simp]
theorem infoContent_ne_bot {E F : Type*} (π : E → F → ℝ) (x : E) (y : F) :
    infoContent π x y ≠ ⊥ := by
  by_cases h : π x y ≤ 0 <;> simp [infoContent_def, h]

/-- Information content is `⊤` if and only if `π x y ≤ 0`. -/
@[simp, grind =]
theorem infoContent_eq_top_iff {E F : Type*} {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = ⊤ ↔ π x y ≤ 0 := by
  by_cases h : π x y ≤ 0 <;> simp [infoContent_def, h]

/-- Information content is nonnegative whenever `π x y ≤ 1`. -/
theorem infoContent_nonneg_of_le_one {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (h : π x y ≤ 1) : 0 ≤ infoContent π x y := by
  by_cases h0 : π x y ≤ 0
  · simp [h0]
  · have hpos : 0 < π x y := lt_of_not_ge h0
    rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonneg]
    exact Real.log_nonpos hpos.le h

/-- Information content vanishes if and only if `π x y = 1`. -/
@[simp, grind =]
theorem infoContent_eq_zero_iff {E F : Type*} {π : E → F → ℝ} {x : E} {y : F} :
    infoContent π x y = 0 ↔ π x y = 1 := by
  by_cases h0 : π x y ≤ 0
  · have hne : π x y ≠ 1 := by linarith
    simp [h0, hne]
  · have hpos : 0 < π x y := lt_of_not_ge h0
    rw [infoContent_of_pos hpos, ← EReal.coe_zero, EReal.coe_eq_coe_iff, neg_eq_zero,
      Real.log_eq_zero]
    refine ⟨fun hlog ↦ ?_, fun h1 ↦ by simp [h1]⟩
    rcases hlog with hlt | heq | hneg
    · exact absurd hlt hpos.ne'
    · exact heq
    · linarith

/-- Order reversal of `infoContent` on nonnegative values (possibly for two functions). -/
theorem infoContent_le_infoContent_iff {E F : Type*} {π₁ π₂ : E → F → ℝ}
    {x₁ x₂ : E} {y₁ y₂ : F} (h₁ : 0 ≤ π₁ x₁ y₁) (h₂ : 0 ≤ π₂ x₂ y₂) :
    infoContent π₁ x₁ y₁ ≤ infoContent π₂ x₂ y₂ ↔ π₂ x₂ y₂ ≤ π₁ x₁ y₁ := by
  by_cases hp₂ : π₂ x₂ y₂ = 0
  · simp only [hp₂, le_refl, infoContent_of_nonpos, le_top, true_iff]
    exact h₁
  · have hpos₂ : 0 < π₂ x₂ y₂ := lt_of_le_of_ne h₂ (Ne.symm hp₂)
    by_cases hp₁ : π₁ x₁ y₁ = 0
    · simp only [hp₁, le_refl, infoContent_of_nonpos, infoContent_of_pos hpos₂, top_le_iff,
        EReal.coe_ne_top, false_iff, not_le]
      exact hpos₂
    · have hpos₁ : 0 < π₁ x₁ y₁ := lt_of_le_of_ne h₁ (Ne.symm hp₁)
      rw [infoContent_of_pos hpos₁, infoContent_of_pos hpos₂, EReal.coe_le_coe_iff,
        neg_le_neg_iff, Real.log_le_log_iff hpos₂ hpos₁]

/-- Two-variable likelihood predicate: `π` takes values in `[0, 1]`, any existing slice
global maximum of `π` equals `0` or `1`, and `infoContent π` is convex (on its real epigraph)
and lower semicontinuous in each variable separately. -/
def IsLikelihoodPair {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (π : E → F → ℝ) : Prop :=
  (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x y, IsMaxOn (fun w ↦ π w y) Set.univ x → π x y = 0 ∨ π x y = 1) ∧
    (∀ x y, IsMaxOn (π x) Set.univ y → π x y = 0 ∨ π x y = 1) ∧
    (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
    (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
    (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
    (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y)

/-- Defining equivalence for `IsLikelihoodPair`. -/
theorem isLikelihoodPair_def {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (π : E → F → ℝ) :
    IsLikelihoodPair π ↔
      (∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x y, IsMaxOn (fun w ↦ π w y) Set.univ x → π x y = 0 ∨ π x y = 1) ∧
        (∀ x y, IsMaxOn (π x) Set.univ y → π x y = 0 ∨ π x y = 1) ∧
        (∀ y, Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)}) ∧
        (∀ y, LowerSemicontinuous fun x ↦ infoContent π x y) ∧
        (∀ x, Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)}) ∧
        (∀ x, LowerSemicontinuous fun y ↦ infoContent π x y) := by
  exact Iff.rfl

/-- The bipotential candidate `b_d(x, y) = I(x, y) + d(x, y)` associated to `π` and `d`. -/
def likelihoodBipotential {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (π : E → F → ℝ)
    (x : E) (y : F) : EReal :=
  infoContent π x y + (d x y : EReal)

/-- Defining formula for `likelihoodBipotential`. -/
theorem likelihoodBipotential_def {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (π : E → F → ℝ)
    (x : E) (y : F) :
    likelihoodBipotential d π x y = infoContent π x y + (d x y : EReal) := by
  rfl

private lemma mem_subdifferential_likelihoodBipotential_left_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] (d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) (x : E) (y : F) :
    y ∈ TauCeti.subdifferential d (fun w ↦ likelihoodBipotential d π w y) x ↔
      0 < π x y ∧ IsMaxOn (fun w ↦ π w y) Set.univ x := by
  rw [TauCeti.mem_subdifferential_iff]
  simp only [likelihoodBipotential_def, ne_eq, ereal_add_coe_ne_bot, ereal_add_coe_ne_top]
  have htop : infoContent π x y ≠ ⊤ ↔ 0 < π x y := by
    simp [infoContent_eq_top_iff, not_le]
  refine ⟨fun ⟨_, ht, hle⟩ ↦ ⟨htop.1 ht, fun w _ ↦ ?_⟩, fun ⟨hpos, hmax⟩ ↦
    ⟨infoContent_ne_bot π x y, htop.2 hpos, fun w ↦ ?_⟩⟩
  · have h₁ := hle w
    rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff,
      show d x y + d (w - x) y - d w y = 0 by rw [map_sub, LinearMap.sub_apply]; ring,
      EReal.coe_zero, add_zero] at h₁
    exact (infoContent_le_infoContent_iff (hπ x y).1 (hπ w y).1).1 h₁
  · rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff,
      show d x y + d (w - x) y - d w y = 0 by rw [map_sub, LinearMap.sub_apply]; ring,
      EReal.coe_zero, add_zero]
    exact (infoContent_le_infoContent_iff (hπ x y).1 (hπ w y).1).2 (hmax (Set.mem_univ w))

/-- **Likelihood–bipotential equivalence.** Given `π : E → F → [0, 1]` and a separately
continuous bilinear pairing `d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, `π` satisfies the likelihood axioms
(`IsLikelihoodPair π`) if and only if `b_d(x, y) = I(x, y) + d(x, y)` is a bipotential with
respect to `d`. -/
theorem isLikelihoodPair_iff_isBipotential {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {d : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hdL : ∀ y, Continuous (d.flip y)) (hdR : ∀ x, Continuous (d x))
    {π : E → F → ℝ} (hπ : ∀ x y, π x y ∈ Set.Icc (0 : ℝ) 1) :
    IsLikelihoodPair π ↔ IsBipotential d (likelihoodBipotential d π) := by
  have hconvL : ∀ y,
      Convex ℝ {p : E × ℝ | likelihoodBipotential d π p.1 y ≤ (p.2 : EReal)} ↔
        Convex ℝ {p : E × ℝ | infoContent π p.1 y ≤ (p.2 : EReal)} := fun y ↦ by
    have heq : {p : E × ℝ | likelihoodBipotential d π p.1 y ≤ (p.2 : EReal)} =
        {p : E × ℝ | infoContent π p.1 y + (((d.flip y) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      simp [likelihoodBipotential_def]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ infoContent π w y) (d.flip y) 0
  have hlscL : ∀ y,
      LowerSemicontinuous (fun x ↦ likelihoodBipotential d π x y) ↔
        LowerSemicontinuous (fun x ↦ infoContent π x y) := fun y ↦
    lowerSemicontinuous_add_real_iff (hdL y)
  have hconvR : ∀ x,
      Convex ℝ {p : F × ℝ | likelihoodBipotential d π x p.1 ≤ (p.2 : EReal)} ↔
        Convex ℝ {p : F × ℝ | infoContent π x p.1 ≤ (p.2 : EReal)} := fun x ↦ by
    have heq : {p : F × ℝ | likelihoodBipotential d π x p.1 ≤ (p.2 : EReal)} =
        {p : F × ℝ | infoContent π x p.1 + (((d x) p.1 + 0 : ℝ) : EReal) ≤ p.2} := by
      ext p
      simp [likelihoodBipotential_def]
    rw [heq]
    exact convex_epigraph_add_realLinear (f := fun w ↦ infoContent π x w) (d x) 0
  have hlscR : ∀ x,
      LowerSemicontinuous (fun y ↦ likelihoodBipotential d π x y) ↔
        LowerSemicontinuous (fun y ↦ infoContent π x y) := fun x ↦
    lowerSemicontinuous_add_real_iff (hdR x)
  have hle : ∀ x y, (d x y : EReal) ≤ likelihoodBipotential d π x y := fun x y ↦ by
    rw [likelihoodBipotential_def]
    simpa using add_le_add (infoContent_nonneg_of_le_one (hπ x y).2) le_rfl
  have heq : ∀ x y, likelihoodBipotential d π x y = (d x y : EReal) ↔ π x y = 1 := fun x y ↦ by
    rw [likelihoodBipotential_def, ereal_add_coe_eq_coe_iff, sub_self, EReal.coe_zero,
      infoContent_eq_zero_iff]
  have hsubR : ∀ x y,
      x ∈ TauCeti.subdifferential d.flip (fun w ↦ likelihoodBipotential d π x w) y ↔
        0 < π x y ∧ IsMaxOn (π x) Set.univ y := fun x y ↦ by
    have harg : (fun w ↦ likelihoodBipotential d π x w) =
        fun w ↦ likelihoodBipotential d.flip (fun u v ↦ π v u) w x := rfl
    rw [harg]
    exact mem_subdifferential_likelihoodBipotential_left_iff d.flip (fun u v ↦ hπ v u) y x
  simp only [isLikelihoodPair_def, isBipotential_def, isWeakBipotential_def]
  simp_rw [hconvL, hlscL, hconvR, hlscR, heq,
    mem_subdifferential_likelihoodBipotential_left_iff d hπ, hsubR]
  refine ⟨fun ⟨_, hmL, hmR, hcL, hsL, hcR, hsR⟩ ↦
      ⟨hcL, hsL, hcR, hsR, hle, fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hcL, hsL, hcR, hsR, _, hmL, hmR⟩ ↦
      ⟨hπ, fun x y hmax ↦ ?_, fun x y hmax ↦ ?_, hcL, hsL, hcR, hsR⟩⟩
  · refine ⟨fun h1 ↦ ⟨h1.symm ▸ zero_lt_one, fun w _ ↦ ?_⟩,
      fun ⟨hpos, hmax⟩ ↦ (hmL x y hmax).resolve_left hpos.ne'⟩
    exact (hπ w y).2.trans_eq h1.symm
  · refine ⟨fun h1 ↦ ⟨h1.symm ▸ zero_lt_one, fun w _ ↦ ?_⟩,
      fun ⟨hpos, hmax⟩ ↦ (hmR x y hmax).resolve_left hpos.ne'⟩
    exact (hπ x w).2.trans_eq h1.symm
  · by_cases hpos : 0 < π x y
    · exact Or.inr ((hmL x y).2 ⟨hpos, hmax⟩)
    · exact Or.inl (le_antisymm (not_lt.1 hpos) (hπ x y).1)
  · by_cases hpos : 0 < π x y
    · exact Or.inr ((hmR x y).2 ⟨hpos, hmax⟩)
    · exact Or.inl (le_antisymm (not_lt.1 hpos) (hπ x y).1)

/-- Non-attaining likelihood `(1 / 2) * exp(-exp(-x) - exp(-y))` on `ℝ × ℝ`. -/
def nonAttainingLikelihood (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-Real.exp (-x) - Real.exp (-y))

/-- Defining formula for `nonAttainingLikelihood`. -/
theorem nonAttainingLikelihood_def (x y : ℝ) :
    nonAttainingLikelihood x y = (1 / 2 : ℝ) * Real.exp (-Real.exp (-x) - Real.exp (-y)) := by
  rfl

private lemma nonAttainingLikelihood_mem_Icc (x y : ℝ) :
    nonAttainingLikelihood x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hexp : Real.exp (-Real.exp (-x) - Real.exp (-y)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [Real.exp_pos (-x), Real.exp_pos (-y)])
  rw [nonAttainingLikelihood_def]
  exact ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, by linarith⟩

/-- Neither slice of `nonAttainingLikelihood` attains a global maximum on `ℝ`. -/
theorem nonAttainingLikelihood_not_exists_isMaxOn :
    (∀ x y, ¬IsMaxOn (fun w ↦ nonAttainingLikelihood w y) Set.univ x) ∧
      (∀ x y, ¬IsMaxOn (nonAttainingLikelihood x) Set.univ y) := by
  refine ⟨fun x y hmax ↦ ?_, fun x y hmax ↦ ?_⟩
  · have hlt : nonAttainingLikelihood x y < nonAttainingLikelihood (x + 1) y := by
      have hexp : Real.exp (-(x + 1)) < Real.exp (-x) := Real.exp_lt_exp.2 (by linarith)
      rw [nonAttainingLikelihood_def, nonAttainingLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (x + 1))) (not_le_of_gt hlt)
  · have hlt : nonAttainingLikelihood x y < nonAttainingLikelihood x (y + 1) := by
      have hexp : Real.exp (-(y + 1)) < Real.exp (-y) := Real.exp_lt_exp.2 (by linarith)
      rw [nonAttainingLikelihood_def, nonAttainingLikelihood_def]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by norm_num)
    exact absurd (hmax (Set.mem_univ (y + 1))) (not_le_of_gt hlt)

/-- The non-attaining likelihood `(1 / 2) * exp(-exp(-x) - exp(-y))` satisfies `IsLikelihoodPair`
on `ℝ × ℝ` even though no global maximum of either slice exists. -/
theorem nonAttainingLikelihood_isLikelihoodPair :
    IsLikelihoodPair nonAttainingLikelihood := by
  have hpos : ∀ x y, 0 < nonAttainingLikelihood x y := fun x y ↦ by
    rw [nonAttainingLikelihood_def]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hinfo : ∀ x y, infoContent nonAttainingLikelihood x y =
      ((Real.log 2 + Real.exp (-x) + Real.exp (-y) : ℝ) : EReal) := by
    intro x y
    rw [infoContent_of_pos (hpos x y), nonAttainingLikelihood_def, one_div, Real.log_mul
      (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
    congr 1
    ring
  have hexp_conv : ∀ c : ℝ, Convex ℝ {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + c ≤ p.2} := by
    intro c
    have hf : ConvexOn ℝ Set.univ (fun w : ℝ ↦ Real.log 2 + Real.exp (-w) + c) := by
      have h1 : ConvexOn ℝ Set.univ (fun w : ℝ ↦ Real.exp (-w)) := by
        simpa [Function.comp_def] using convexOn_exp.comp_affineMap (-AffineMap.id ℝ ℝ)
      exact ((convexOn_const (Real.log 2) convex_univ).add h1).add
        (convexOn_const c convex_univ)
    simpa [Set.univ_inter] using hf.convex_epigraph
  refine ⟨nonAttainingLikelihood_mem_Icc,
    fun x y hmax ↦ absurd hmax (nonAttainingLikelihood_not_exists_isMaxOn.1 x y),
    fun x y hmax ↦ absurd hmax (nonAttainingLikelihood_not_exists_isMaxOn.2 x y),
    fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have heq : {p : ℝ × ℝ | infoContent nonAttainingLikelihood p.1 y ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + Real.exp (-y) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
    rw [heq]
    exact hexp_conv (Real.exp (-y))
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous
  · have heq : {p : ℝ × ℝ | infoContent nonAttainingLikelihood x p.1 ≤ (p.2 : EReal)} =
        {p : ℝ × ℝ | Real.log 2 + Real.exp (-p.1) + Real.exp (-x) ≤ p.2} := by
      ext p
      simp only [Set.mem_ofPred_eq, hinfo, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    rw [heq]
    exact hexp_conv (Real.exp (-x))
  · simp_rw [hinfo]
    exact (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous

end BipotentialCore

/-! ### Information Content and Likelihood Correspondence (Eq. (4)) -/

section InfoContentProb

/-- Probability `exp(-a)` associated to an extended-real information content `a ≥ 0`, with
`exp(-⊤) = 0`. -/
def probOfInfoContent (a : EReal) : ℝ :=
  if a = ⊤ then 0 else Real.exp (-a.toReal)

/-- Defining formula for `probOfInfoContent`. -/
theorem probOfInfoContent_def (a : EReal) :
    probOfInfoContent a = if a = ⊤ then 0 else Real.exp (-a.toReal) := by
  rfl

/-- `probOfInfoContent ⊤ = 0`. -/
@[simp]
theorem probOfInfoContent_top : probOfInfoContent ⊤ = 0 := by
  simp [probOfInfoContent]

/-- `probOfInfoContent 0 = 1`. -/
@[simp]
theorem probOfInfoContent_zero : probOfInfoContent 0 = 1 := by
  simp [probOfInfoContent]

/-- For `a ≥ 0`, `probOfInfoContent a ∈ [0, 1]`. -/
theorem probOfInfoContent_mem_Icc {a : EReal} (ha : 0 ≤ a) :
    probOfInfoContent a ∈ Icc (0 : ℝ) 1 := by
  unfold probOfInfoContent
  split_ifs with htop
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    rw [Left.neg_nonpos_iff]
    have h0 : (0 : EReal).toReal ≤ a.toReal := EReal.toReal_le_toReal ha (by simp) htop
    simpa using h0

/-- Left inverse `probOfInfoContent (infoContent π x y) = π x y` for `0 ≤ π x y`. -/
theorem probOfInfoContent_infoContent {E F : Type*} {π : E → F → ℝ} {x : E} {y : F}
    (hπ : 0 ≤ π x y) :
    probOfInfoContent (infoContent π x y) = π x y := by
  rw [infoContent_def]
  unfold probOfInfoContent
  split_ifs with hr0 htop htop
  · linarith
  · exact absurd rfl htop
  · exact absurd htop (EReal.coe_ne_top _)
  · push Not at hr0
    change Real.exp (-(-Real.log (π x y))) = π x y
    rw [neg_neg, Real.exp_log hr0]

/-- Right inverse `infoContent (fun x y ↦ probOfInfoContent (I x y)) x y = I x y`
for `I x y ≠ ⊥`. -/
theorem infoContent_probOfInfoContent {E F : Type*} {I : E → F → EReal} {x : E} {y : F}
    (hbot : I x y ≠ ⊥) :
    infoContent (fun u v ↦ probOfInfoContent (I u v)) x y = I x y := by
  rw [infoContent_def]
  unfold probOfInfoContent
  by_cases htop : I x y = ⊤
  · simp [htop]
  · simp [htop, not_le.mpr (Real.exp_pos _), EReal.coe_toReal htop hbot]

/-- For `a ≠ ⊥`, `probOfInfoContent a = 1 ↔ a = 0`. -/
theorem probOfInfoContent_eq_one_iff {a : EReal} (hbot : a ≠ ⊥) :
    probOfInfoContent a = 1 ↔ a = 0 := by
  have h1 := @infoContent_eq_zero_iff Unit Unit (fun _ _ ↦ probOfInfoContent a) () ()
  rw [infoContent_probOfInfoContent hbot] at h1
  exact h1.symm

variable {X Y : Type*}

/-- Information content `I(z, z', z'') = -ln π(z, z', z'')` associated to a likelihood `π`
(`main.tex:184-187`, Eq. (4), label: `icfun`), defined via `infoContent`. -/
def infoContentOfLikelihood (π : (X × Y) → (X × Y) → (X × Y) → ℝ) (z z' z'' : X × Y) : EReal :=
  infoContent (π z) z' z''

/-- Evaluation of `infoContentOfLikelihood`. -/
@[simp, grind =]
theorem infoContentOfLikelihood_apply (π : (X × Y) → (X × Y) → (X × Y) → ℝ) (z z' z'' : X × Y) :
    infoContentOfLikelihood π z z' z'' = infoContent (π z) z' z'' := by
  rfl

/-- Likelihood `π(z, z', z'') = exp(-I(z, z', z''))` reconstructed from an information content
function `I`. -/
def likelihoodOfInfoContent (I : (X × Y) → (X × Y) → (X × Y) → EReal) (z z' z'' : X × Y) : ℝ :=
  probOfInfoContent (I z z' z'')

/-- Evaluation of `likelihoodOfInfoContent`. -/
@[simp, grind =]
theorem likelihoodOfInfoContent_apply (I : (X × Y) → (X × Y) → (X × Y) → EReal)
    (z z' z'' : X × Y) :
    likelihoodOfInfoContent I z z' z'' = probOfInfoContent (I z z' z'') := by
  rfl

/-- A gap vector `η ∈ X × Y` maximizes the likelihood `π(z, z', ·)`
(`main.tex:172-175`, Definition 1.1, label: `mainproblem`, Eq. (3), label: `likely`). -/
def MaximizesLikelihood (π : (X × Y) → (X × Y) → (X × Y) → ℝ) (z z' η : X × Y) : Prop :=
  ∀ z'' : X × Y, π z z' z'' ≤ π z z' η

/-- Defining equivalence for `MaximizesLikelihood` (`main.tex:172-175`, Definition 1.1,
label: `mainproblem`, Eq. (3), label: `likely`). -/
theorem maximizesLikelihood_def (π : (X × Y) → (X × Y) → (X × Y) → ℝ) (z z' η : X × Y) :
    MaximizesLikelihood π z z' η ↔ ∀ z'' : X × Y, π z z' z'' ≤ π z z' η := by
  exact Iff.rfl

/-- Maximizing likelihood is equivalent to minimizing information content. -/
theorem maximizesLikelihood_iff_minimizesInfoContent
    {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    (hπ : ∀ z z' z'', 0 ≤ π z z' z'') (z z' η : X × Y) :
    MaximizesLikelihood π z z' η ↔
      ∀ z'' : X × Y, infoContentOfLikelihood π z z' η ≤ infoContentOfLikelihood π z z' z'' := by
  refine forall_congr' fun z'' ↦ ?_
  rw [infoContentOfLikelihood_apply, infoContentOfLikelihood_apply]
  exact (infoContent_le_infoContent_iff (hπ z z' η) (hπ z z' z'')).symm

end InfoContentProb

/-! ### Dissipative Hamiltonian Evolution (Definition 1.1, Eqs. (2)–(3)) -/

section DissipativeDefinitions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Dissipative Hamiltonian evolution (`main.tex:159-178`, Definition 1.1, label: `mainproblem`,
Eqs. (2)–(3), label: `hamiltongap`, label: `likely`): `(q(t), p(t))` evolves with velocity
`(dq, dp) = XH(q(t), p(t), t) + phaseConj η` (equivalently `q̇ = ∂_p H + η_q` and
`-ṗ = ∂_q H + η_p`) where `η = (η_q, η_p)` maximizes `π((q(t), p(t)), (dq, dp), ·)`.
-/
def IsDissipativeEvolution (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ → ℝ)
    (π : (X × Y) → (X × Y) → (X × Y) → ℝ)
    (q : ℝ → X) (p : ℝ → Y) (dq : X) (dp : Y) (t : ℝ) (η : X × Y) : Prop :=
  HasDerivAt q dq t ∧ HasDerivAt p dp t ∧
    IsSymplecticGradientAt B (fun z ↦ H z t) (q t, p t) (dq - η.1, dp + η.2) ∧
    MaximizesLikelihood π (q t, p t) (dq, dp) η

/-- Defining equivalence for `IsDissipativeEvolution` (`main.tex:159-178`, Definition 1.1,
label: `mainproblem`, Eqs. (2)–(3), label: `hamiltongap`, label: `likely`). -/
theorem isDissipativeEvolution_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ → ℝ)
    (π : (X × Y) → (X × Y) → (X × Y) → ℝ)
    (q : ℝ → X) (p : ℝ → Y) (dq : X) (dp : Y) (t : ℝ) (η : X × Y) :
    IsDissipativeEvolution B H π q p dq dp t η ↔
      HasDerivAt q dq t ∧ HasDerivAt p dp t ∧
        IsSymplecticGradientAt B (fun z ↦ H z t) (q t, p t) (dq - η.1, dp + η.2) ∧
        MaximizesLikelihood π (q t, p t) (dq, dp) η := by
  exact Iff.rfl

/-- Conservative (pure) Hamiltonian evolution (`main.tex:144-151`, Eq. (1), label: `hamilton`):
`(dq, dp) = XH(q(t), p(t), t)`. -/
def IsPureHamiltonianEvolution (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ → ℝ)
    (q : ℝ → X) (p : ℝ → Y) (dq : X) (dp : Y) (t : ℝ) : Prop :=
  HasDerivAt q dq t ∧ HasDerivAt p dp t ∧
    IsSymplecticGradientAt B (fun z ↦ H z t) (q t, p t) (dq, dp)

/-- Defining equivalence for `IsPureHamiltonianEvolution` (`main.tex:144-151`, Eq. (1),
label: `hamilton`). -/
theorem isPureHamiltonianEvolution_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (H : X × Y → ℝ → ℝ)
    (q : ℝ → X) (p : ℝ → Y) (dq : X) (dp : Y) (t : ℝ) :
    IsPureHamiltonianEvolution B H q p dq dp t ↔
      HasDerivAt q dq t ∧ HasDerivAt p dp t ∧
        IsSymplecticGradientAt B (fun z ↦ H z t) (q t, p t) (dq, dp) := by
  exact Iff.rfl

/-- Componentwise form of `IsDissipativeEvolution` when partial derivatives `∂_p H` and `∂_q H`
are given (`main.tex:163-170`, Definition 1.1, label: `mainproblem`, Eq. (2),
label: `hamiltongap`): `q̇ = ∂_p H + η_q` and `-ṗ = ∂_q H + η_p`. -/
theorem isDissipativeEvolution_of_partial_hasFDerivAt (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    {H : X × Y → ℝ → ℝ} {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    {q : ℝ → X} {p : ℝ → Y} {dq dpH : X} {dp dqH : Y} {t : ℝ} {η : X × Y}
    {f' : (X × Y) →L[ℝ] ℝ}
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t)
    (hH : HasFDerivAt (fun z ↦ H z t) f' (q t, p t))
    (hdp : ∀ p' : Y, f' (0, p') = B dpH p')
    (hdq : ∀ q' : X, f' (q', 0) = B q' dqH)
    (heq_q : dq = dpH + η.1) (heq_p : -dp = dqH + η.2)
    (hmax : MaximizesLikelihood π (q t, p t) (dq, dp) η) :
    IsDissipativeEvolution B H π q p dq dp t η := by
  refine ⟨hq, hp, ?_, hmax⟩
  have h1 : dq - η.1 = dpH := by rw [heq_q]; abel
  have h2 : dp + η.2 = -dqH := by
    have : dp = -(dqH + η.2) := by rw [← heq_p, neg_neg]
    rw [this]; abel
  rw [h1, h2]
  exact isSymplecticGradientAt_of_hasFDerivAt B hH hdp hdq

/-- Extracting the componentwise gap equations `q̇ = ∂_p H + η_q` and `-ṗ = ∂_q H + η_p` from
`IsDissipativeEvolution` and `HasFDerivAt` when `B` separates points on both sides. -/
theorem partial_eq_of_isDissipativeEvolution {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hsepL : SeparatesPointsLeft B) (hsepR : SeparatesPointsRight B)
    {H : X × Y → ℝ → ℝ} {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    {q : ℝ → X} {p : ℝ → Y} {dq dpH : X} {dp dqH : Y} {t : ℝ} {η : X × Y}
    {f' : (X × Y) →L[ℝ] ℝ}
    (hevol : IsDissipativeEvolution B H π q p dq dp t η)
    (hH : HasFDerivAt (fun z ↦ H z t) f' (q t, p t))
    (hdp : ∀ p' : Y, f' (0, p') = B dpH p')
    (hdq : ∀ q' : X, f' (q', 0) = B q' dqH) :
    dq = dpH + η.1 ∧ -dp = dqH + η.2 := by
  have heq := eq_of_isSymplecticGradientAt_of_hasFDerivAt hsepL hsepR hevol.2.2.1 hH hdp hdq
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  constructor
  · calc dq = (dq - η.1) + η.1 := by abel
      _ = dpH + η.1 := by rw [h1]
  · have h2' : -(dp + η.2) = -(-dqH) := congrArg Neg.neg h2
    rw [neg_neg] at h2'
    calc -dp = -(dp + η.2) + η.2 := by abel
      _ = dqH + η.2 := by rw [h2']

end DissipativeDefinitions

/-! ### Admissible Likelihoods (Definition 1.2) -/

section AdmissibleLikelihood

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Admissibility conditions on a likelihood function `π` and its associated information content
`I = -ln π` (`main.tex:191-199`, Definition 1.2, label: `likelyprop`): each slice `π z` is an
`IsLikelihoodPair` and the slice maxima `max_{z''} π(z, z', z'')` and `max_{z''} π(z, z'', z')`
exist in `{0, 1}`. -/
def IsAdmissibleLikelihood (π : (X × Y) → (X × Y) → (X × Y) → ℝ) : Prop :=
  (∀ z : X × Y, IsLikelihoodPair (π z)) ∧
    (∀ z z' : X × Y, (∃ z'' : X × Y, π z z' z'' = 1) ∨ (∀ z'' : X × Y, π z z' z'' = 0)) ∧
    (∀ z z' : X × Y, (∃ z'' : X × Y, π z z'' z' = 1) ∨ (∀ z'' : X × Y, π z z'' z' = 0))

/-- Defining equivalence for `IsAdmissibleLikelihood` (`main.tex:191-199`, Definition 1.2,
label: `likelyprop`). -/
theorem isAdmissibleLikelihood_def (π : (X × Y) → (X × Y) → (X × Y) → ℝ) :
    IsAdmissibleLikelihood π ↔
      (∀ z : X × Y, IsLikelihoodPair (π z)) ∧
        (∀ z z' : X × Y, (∃ z'' : X × Y, π z z' z'' = 1) ∨ (∀ z'' : X × Y, π z z' z'' = 0)) ∧
        (∀ z z' : X × Y, (∃ z'' : X × Y, π z z'' z' = 1) ∨ (∀ z'' : X × Y, π z z'' z' = 0)) := by
  exact Iff.rfl

/-- Every slice `π z` of an admissible likelihood satisfies `IsLikelihoodPair`. -/
theorem IsAdmissibleLikelihood.isLikelihoodPair {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    (hπ : IsAdmissibleLikelihood π) (z : X × Y) :
    IsLikelihoodPair (π z) :=
  hπ.1 z

/-- Every value `π z z' z''` of an admissible likelihood lies in `[0, 1]`. -/
theorem IsAdmissibleLikelihood.range_mem {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    (hπ : IsAdmissibleLikelihood π) (z z' z'' : X × Y) :
    π z z' z'' ∈ Icc (0 : ℝ) 1 :=
  ((isLikelihoodPair_def (π z)).mp (hπ.1 z)).1 z' z''

end AdmissibleLikelihood

/-! ### Information Content Gap Functional (Eq. (5)) & Pure Hamiltonian Limit -/

section GapFunctional

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- `ℝ≥0∞`-valued integrand of the information content gap functional along a trajectory
`(q(t), p(t))` (`main.tex:202-206`, Eq. (5), label: `icgap`), preserving `+∞` (`⊤`) on forbidden
trajectories. -/
def infoContentGapIntegrand (I : (X × Y) → (X × Y) → (X × Y) → EReal)
    (q : ℝ → X) (p : ℝ → Y) (dq : ℝ → X) (dp : ℝ → Y)
    (dpH : ℝ → X) (dqH : ℝ → Y) (t : ℝ) : ℝ≥0∞ :=
  (I (q t, p t) (dq t, dp t) (dq t - dpH t, -dp t - dqH t)).toENNReal

/-- Defining formula for `infoContentGapIntegrand`. -/
theorem infoContentGapIntegrand_def (I : (X × Y) → (X × Y) → (X × Y) → EReal)
    (q : ℝ → X) (p : ℝ → Y) (dq : ℝ → X) (dp : ℝ → Y)
    (dpH : ℝ → X) (dqH : ℝ → Y) (t : ℝ) :
    infoContentGapIntegrand I q p dq dp dpH dqH t =
      (I (q t, p t) (dq t, dp t) (dq t - dpH t, -dp t - dqH t)).toENNReal := by
  rfl

/-- Information content gap functional `G(c) = ∫⁻_{t ∈ [0, T]} I(c(t), ċ(t), η(t)) dt` in `ℝ≥0∞`
(`main.tex:202-206`, Eq. (5), label: `icgap`). -/
def infoContentGapFunctional (I : (X × Y) → (X × Y) → (X × Y) → EReal)
    (q : ℝ → X) (p : ℝ → Y) (dq : ℝ → X) (dp : ℝ → Y)
    (dpH : ℝ → X) (dqH : ℝ → Y) (T : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) T, infoContentGapIntegrand I q p dq dp dpH dqH t

/-- Defining formula for `infoContentGapFunctional`. -/
theorem infoContentGapFunctional_def (I : (X × Y) → (X × Y) → (X × Y) → EReal)
    (q : ℝ → X) (p : ℝ → Y) (dq : ℝ → X) (dp : ℝ → Y)
    (dpH : ℝ → X) (dqH : ℝ → Y) (T : ℝ) :
    infoContentGapFunctional I q p dq dp dpH dqH T =
      ∫⁻ t in Icc (0 : ℝ) T, infoContentGapIntegrand I q p dq dp dpH dqH t := by
  rfl

/-- When `I ≥ 0`, `infoContentGapIntegrand` vanishes at `t` if and only if `I = 0` at `t`
(in particular, `I = ⊤` yields `⊤`, never `0`). -/
theorem infoContentGapIntegrand_eq_zero_iff {I : (X × Y) → (X × Y) → (X × Y) → EReal}
    (hI : ∀ z z' z'', 0 ≤ I z z' z'')
    (q : ℝ → X) (p : ℝ → Y) (dq : ℝ → X) (dp : ℝ → Y) (dpH : ℝ → X) (dqH : ℝ → Y) (t : ℝ) :
    infoContentGapIntegrand I q p dq dp dpH dqH t = 0 ↔
      I (q t, p t) (dq t, dp t) (dq t - dpH t, -dp t - dqH t) = 0 := by
  unfold infoContentGapIntegrand
  rw [EReal.toENNReal_eq_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (hI _ _ _), fun h ↦ le_of_eq h⟩

/-- A trajectory `c₀` with zero information content gap at every `t ∈ [0, T]` achieves the
global minimum `0` of `G(c)` among all admissible trajectories (`main.tex:201-206`, Eq. (5),
label: `icgap`). -/
theorem infoContentGapFunctional_le_of_eq_zero {I : (X × Y) → (X × Y) → (X × Y) → EReal}
    (T : ℝ) {q₀ q : ℝ → X} {p₀ p : ℝ → Y} {dq₀ dq : ℝ → X} {dp₀ dp : ℝ → Y}
    {dpH₀ dpH : ℝ → X} {dqH₀ dqH : ℝ → Y}
    (hzero : ∀ t ∈ Icc (0 : ℝ) T,
      I (q₀ t, p₀ t) (dq₀ t, dp₀ t) (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t) = 0) :
    infoContentGapFunctional I q₀ p₀ dq₀ dp₀ dpH₀ dqH₀ T = 0 ∧
      infoContentGapFunctional I q₀ p₀ dq₀ dp₀ dpH₀ dqH₀ T ≤
        infoContentGapFunctional I q p dq dp dpH dqH T := by
  have h0_eq : EqOn (infoContentGapIntegrand I q₀ p₀ dq₀ dp₀ dpH₀ dqH₀) (fun _ ↦ 0) (Icc 0 T) := by
    intro t ht
    simp [infoContentGapIntegrand, hzero t ht]
  have hG0 : infoContentGapFunctional I q₀ p₀ dq₀ dp₀ dpH₀ dqH₀ T = 0 := by
    unfold infoContentGapFunctional
    rw [setLIntegral_congr_fun measurableSet_Icc h0_eq, lintegral_zero]
  exact ⟨hG0, by rw [hG0]; exact zero_le⟩

end GapFunctional

section DissipativeEvolutionProperties

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Connection between `IsDissipativeEvolution` and global minimization of `G(c)`
(`main.tex:201-206`, Eq. (5), label: `icgap`): if along `[0, T]` the trajectory `(q₀, p₀)` evolves
dissipatively with gap `η(t) = (q̇₀(t) - ∂_p H, -ṗ₀(t) - ∂_q H)` and the slice
`π(c₀(t), ċ₀(t), ·)` attains `1`, then `I = 0` pointwise on `[0, T]` and `(q₀, p₀)` minimizes `G`
with `G(c₀) = 0`. -/
theorem isDissipativeEvolution_infoContentGapFunctional_min (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    {H : X × Y → ℝ → ℝ} {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    (hπ : ∀ z z' z'', π z z' z'' ∈ Icc (0 : ℝ) 1) (T : ℝ)
    {q₀ q : ℝ → X} {p₀ p : ℝ → Y} {dq₀ dq : ℝ → X} {dp₀ dp : ℝ → Y}
    {dpH₀ dpH : ℝ → X} {dqH₀ dqH : ℝ → Y}
    (hevol : ∀ t ∈ Icc (0 : ℝ) T,
      IsDissipativeEvolution B H π q₀ p₀ (dq₀ t) (dp₀ t) t (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t))
    (hatt : ∀ t ∈ Icc (0 : ℝ) T,
      ∃ z'' : X × Y, π (q₀ t, p₀ t) (dq₀ t, dp₀ t) z'' = 1) :
    (∀ t ∈ Icc (0 : ℝ) T,
      infoContentOfLikelihood π (q₀ t, p₀ t) (dq₀ t, dp₀ t)
        (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t) = 0) ∧
      infoContentGapFunctional (infoContentOfLikelihood π) q₀ p₀ dq₀ dp₀ dpH₀ dqH₀ T = 0 ∧
      infoContentGapFunctional (infoContentOfLikelihood π) q₀ p₀ dq₀ dp₀ dpH₀ dqH₀ T ≤
        infoContentGapFunctional (infoContentOfLikelihood π) q p dq dp dpH dqH T := by
  have hzero : ∀ t ∈ Icc (0 : ℝ) T,
      infoContentOfLikelihood π (q₀ t, p₀ t) (dq₀ t, dp₀ t)
        (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t) = 0 := by
    intro t ht
    obtain ⟨_, _, _, hmax⟩ := hevol t ht
    obtain ⟨w₀, hw₀⟩ := hatt t ht
    have hle1 : π (q₀ t, p₀ t) (dq₀ t, dp₀ t) (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t) ≤ 1 :=
      (hπ _ _ _).2
    have hge1 : 1 ≤ π (q₀ t, p₀ t) (dq₀ t, dp₀ t) (dq₀ t - dpH₀ t, -dp₀ t - dqH₀ t) :=
      hw₀ ▸ hmax w₀
    rw [infoContentOfLikelihood_apply, infoContent_eq_zero_iff]
    exact le_antisymm hle1 hge1
  exact ⟨hzero, infoContentGapFunctional_le_of_eq_zero T hzero⟩

/-! ### Pure Hamiltonian Evolution (`main.tex`, Eq. (1), lines 213–225) -/

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Dirac-type information content `I(z, z', z'') = χ_{0}(z'')` for conservative Hamiltonian
evolution (`main.tex`, line 214). -/
def pureHamiltonianInfoContent (_ _ z'' : X × Y) : EReal :=
  indicatorEReal ({0} : Set (X × Y)) z''

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Defining formula for `pureHamiltonianInfoContent`. -/
theorem pureHamiltonianInfoContent_def (z z' z'' : X × Y) :
    pureHamiltonianInfoContent z z' z'' = indicatorEReal ({0} : Set (X × Y)) z'' := by
  rfl

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Likelihood `π(z, z', z'') = 1` if `z'' = 0` and `0` otherwise (`main.tex`, line 220). -/
def pureHamiltonianLikelihood (_ _ z'' : X × Y) : ℝ := by
  classical exact if z'' = 0 then 1 else 0

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- Defining formula for `pureHamiltonianLikelihood`. -/
theorem pureHamiltonianLikelihood_def (z z' z'' : X × Y) :
    pureHamiltonianLikelihood z z' z'' = by classical exact if z'' = 0 then 1 else 0 := by
  rfl

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- `infoContentOfLikelihood pureHamiltonianLikelihood = pureHamiltonianInfoContent`. -/
theorem infoContentOfLikelihood_pureHamiltonian (z z' z'' : X × Y) :
    infoContentOfLikelihood pureHamiltonianLikelihood z z' z'' =
      pureHamiltonianInfoContent z z' z'' := by
  classical
  rw [infoContentOfLikelihood_apply, infoContent_def]
  unfold pureHamiltonianLikelihood pureHamiltonianInfoContent
  by_cases hz : z'' = 0 <;> simp [hz]

/-- `pureHamiltonianLikelihood` satisfies `IsAdmissibleLikelihood` (`main.tex:213-225`). -/
theorem isAdmissibleLikelihood_pureHamiltonian :
    IsAdmissibleLikelihood (X := X) (Y := Y) pureHamiltonianLikelihood := by
  classical
  have hrange : ∀ z z' z'' : X × Y, pureHamiltonianLikelihood z z' z'' ∈ Icc (0 : ℝ) 1 := by
    intro z z' z''
    unfold pureHamiltonianLikelihood
    split_ifs <;> norm_num
  have hmax3 : ∀ z z' : X × Y,
      (∃ z'' : X × Y, pureHamiltonianLikelihood z z' z'' = 1) ∨
        (∀ z'' : X × Y, pureHamiltonianLikelihood z z' z'' = 0) := fun z z' ↦
    Or.inl ⟨0, by simp [pureHamiltonianLikelihood]⟩
  have hmax2 : ∀ z z' : X × Y,
      (∃ z'' : X × Y, pureHamiltonianLikelihood z z'' z' = 1) ∨
        (∀ z'' : X × Y, pureHamiltonianLikelihood z z'' z' = 0) := by
    intro z z'
    by_cases hz : z' = 0
    · exact Or.inl ⟨0, by simp [pureHamiltonianLikelihood, hz]⟩
    · exact Or.inr fun z'' ↦ by simp [pureHamiltonianLikelihood, hz]
  refine ⟨fun z ↦ (isLikelihoodPair_def (pureHamiltonianLikelihood z)).mpr
    ⟨fun z' z'' ↦ hrange z z' z'', fun z' z'' _ ↦ ?_, fun z' z'' _ ↦ ?_,
      fun z'' ↦ ?_, fun z'' ↦ ?_, fun z' ↦ ?_, fun z' ↦ ?_⟩, hmax3, hmax2⟩
  · unfold pureHamiltonianLikelihood; split_ifs <;> simp
  · unfold pureHamiltonianLikelihood; split_ifs <;> simp
  · simp_rw [← infoContentOfLikelihood_apply, infoContentOfLikelihood_pureHamiltonian,
      pureHamiltonianInfoContent]
    by_cases hz : z'' = 0
    · subst hz
      have heq : {p : (X × Y) × ℝ | indicatorEReal ({0} : Set (X × Y)) 0 ≤ (p.2 : EReal)} =
          {p : (X × Y) × ℝ | indicatorEReal (univ : Set (X × Y)) p.1 ≤ p.2} := by
        ext p; simp
      rw [heq]
      exact convex_epigraph_indicatorEReal convex_univ
    · have hz' : z'' ∉ ({0} : Set (X × Y)) := hz
      simp only [indicatorEReal_of_notMem hz', top_le_iff, EReal.coe_ne_top]
      exact convex_empty
  · simp_rw [← infoContentOfLikelihood_apply, infoContentOfLikelihood_pureHamiltonian,
      pureHamiltonianInfoContent]
    exact lowerSemicontinuous_const
  · simp_rw [← infoContentOfLikelihood_apply, infoContentOfLikelihood_pureHamiltonian,
      pureHamiltonianInfoContent]
    exact convex_epigraph_indicatorEReal (convex_singleton (0 : X × Y))
  · simp_rw [← infoContentOfLikelihood_apply, infoContentOfLikelihood_pureHamiltonian,
      pureHamiltonianInfoContent]
    exact lowerSemicontinuous_indicatorEReal isClosed_singleton

/-- Maximizing `pureHamiltonianLikelihood` forces the gap vector `η = 0`, reducing dissipative
evolution to pure Hamiltonian evolution (`main.tex:144-151`, Eq. (1), label: `hamilton`;
`main.tex:225`). -/
theorem isDissipativeEvolution_pureHamiltonian_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (H : X × Y → ℝ → ℝ) (q : ℝ → X) (p : ℝ → Y) (dq : X) (dp : Y) (t : ℝ) (η : X × Y) :
    IsDissipativeEvolution B H pureHamiltonianLikelihood q p dq dp t η ↔
      η = 0 ∧ IsPureHamiltonianEvolution B H q p dq dp t := by
  classical
  have hmax : MaximizesLikelihood pureHamiltonianLikelihood (q t, p t) (dq, dp) η ↔ η = 0 := by
    constructor
    · intro h
      have h0 := h 0
      simp only [pureHamiltonianLikelihood, ite_true] at h0
      split_ifs at h0 with hη
      · exact hη
      · norm_num at h0
    · rintro rfl z''
      unfold pureHamiltonianLikelihood
      by_cases hz : z'' = 0 <;> simp [hz]
  unfold IsDissipativeEvolution IsPureHamiltonianEvolution
  rw [hmax]
  constructor
  · rintro ⟨hq, hp, hsym, rfl⟩
    exact ⟨rfl, hq, hp, by simpa using hsym⟩
  · rintro ⟨rfl, hq, hp, hsym⟩
    exact ⟨hq, hp, by simpa using hsym, rfl⟩

end DissipativeEvolutionProperties

/-! ### Bipotential Characterization (Proposition 1.3, Eqs. (6)–(7)) -/

section Bipotentials

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Function `b(z, z', z'') = I(z, z', z'') + ⟪z', z''⟫` associated to an information content `I`
(`main.tex:233-238`, Proposition 1.3, label: `biposync`, Eq. (6), label: `bipoic`). -/
def bipotentialOfInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (I : (X × Y) → (X × Y) → (X × Y) → EReal) (z z' z'' : X × Y) : EReal :=
  I z z' z'' + (phasePairing B z' z'' : EReal)

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Defining formula for `bipotentialOfInfoContent` (`main.tex:233-238`, Proposition 1.3,
label: `biposync`, Eq. (6), label: `bipoic`). -/
theorem bipotentialOfInfoContent_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (I : (X × Y) → (X × Y) → (X × Y) → EReal) (z z' z'' : X × Y) :
    bipotentialOfInfoContent B I z z' z'' = I z z' z'' + (phasePairing B z' z'' : EReal) := by
  rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- For `I = infoContentOfLikelihood π`, each state slice `b(z, ·, ·)` coincides with
`likelihoodBipotential (phasePairing B) (π z)`. -/
theorem bipotentialOfInfoContent_infoContent_eq (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (π : (X × Y) → (X × Y) → (X × Y) → ℝ) (z : X × Y) :
    bipotentialOfInfoContent B (infoContentOfLikelihood π) z =
      likelihoodBipotential (phasePairing B) (π z) := by
  ext z' z''
  rw [likelihoodBipotential_def]
  rfl

/-- State-parameterized bipotential predicate (`main.tex:239-248`, Proposition 1.3,
label: `biposync`, Eqs. (6)–(7), label: `bipoic`, label: `bipoequiv`), defined via
`IsBipotential (phasePairing B)`. -/
def IsBipotentialB (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (b : (X × Y) → (X × Y) → (X × Y) → EReal) : Prop :=
  ∀ z : X × Y, IsBipotential (phasePairing B) (b z)

/-- Defining equivalence for `IsBipotentialB`. -/
theorem isBipotentialB_def (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ)
    (b : (X × Y) → (X × Y) → (X × Y) → EReal) :
    IsBipotentialB B b ↔ ∀ z : X × Y, IsBipotential (phasePairing B) (b z) := by
  exact Iff.rfl

/-- Forward direction of Proposition 1.3 (`main.tex:233-250`, label: `biposync`, Eqs. (6)–(7),
label: `bipoic`, label: `bipoequiv`): if `π` is an admissible likelihood (`IsAdmissibleLikelihood`)
and `B` is separately continuous, then `b = -ln π + ⟪·, ·⟫` satisfies `IsBipotentialB B b`,
derived directly from `isLikelihoodPair_iff_isBipotential`. -/
theorem isBipotentialB_of_isAdmissibleLikelihood {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hB : ContinuousPairing B) {π : (X × Y) → (X × Y) → (X × Y) → ℝ}
    (hπ : IsAdmissibleLikelihood π) :
    IsBipotentialB B (bipotentialOfInfoContent B (infoContentOfLikelihood π)) := by
  have hP := continuousPairing_phasePairing hB
  intro z
  rw [bipotentialOfInfoContent_infoContent_eq]
  exact (isLikelihoodPair_iff_isBipotential hP.continuous_left hP.continuous_right
    (hπ.range_mem z)).1 (hπ.1 z)

/-- Sharp repaired converse of Proposition 1.3 (`main.tex:233-250`, label: `biposync`,
Eqs. (6)–(7), label: `bipoic`, label: `bipoequiv`): when `I ≥ 0` satisfies the slice
infimum-attainment condition that whenever `I(z, z', ·)` (resp. `I(z, ·, z'')`) is not
identically `⊤`, it attains a global minimum on `X × Y`, `IsBipotentialB B (I + ⟪·, ·⟫)` forces
that minimum value to be `0` and yields `IsAdmissibleLikelihood` for `π = exp(-I)`. -/
theorem isAdmissibleLikelihood_of_isBipotentialB {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ}
    (hB : ContinuousPairing B) {I : (X × Y) → (X × Y) → (X × Y) → EReal}
    (hbot : ∀ z z' z'', I z z' z'' ≠ ⊥) (hnonneg : ∀ z z' z'', 0 ≤ I z z' z'')
    (hb : IsBipotentialB B (bipotentialOfInfoContent B I))
    (hatt₃ : ∀ z z', (∃ z'', I z z' z'' ≠ ⊤) → ∃ z'', IsMinOn (I z z') univ z'')
    (hatt₂ : ∀ z z', (∃ z'', I z z'' z' ≠ ⊤) → ∃ z'', IsMinOn (fun u ↦ I z u z') univ z'') :
    IsAdmissibleLikelihood (likelihoodOfInfoContent I) := by
  have hP := continuousPairing_phasePairing hB
  have hinfo_eq : ∀ z, infoContentOfLikelihood (likelihoodOfInfoContent I) z = I z := by
    intro z
    ext z' z''
    exact infoContent_probOfInfoContent (hbot z z' z'')
  have hb_eq : ∀ z,
      likelihoodBipotential (phasePairing B) (likelihoodOfInfoContent I z) =
        bipotentialOfInfoContent B I z := by
    intro z
    ext z' z''
    rw [likelihoodBipotential_def, ← infoContentOfLikelihood_apply, hinfo_eq z]
    rfl
  refine ⟨fun z ↦ ?_, fun z z' ↦ ?_, fun z z' ↦ ?_⟩
  · refine (isLikelihoodPair_iff_isBipotential hP.continuous_left hP.continuous_right
      (fun z' z'' ↦ probOfInfoContent_mem_Icc (hnonneg z z' z''))).2 ?_
    change IsBipotential (phasePairing B)
      (likelihoodBipotential (phasePairing B) (likelihoodOfInfoContent I z))
    rw [hb_eq z]
    exact hb z
  · by_cases hex : ∃ z'', I z z' z'' ≠ ⊤
    · obtain ⟨w₀, hw₀⟩ := hex
      obtain ⟨z'', hmin⟩ := hatt₃ z z' ⟨w₀, hw₀⟩
      have hz''_top : I z z' z'' ≠ ⊤ := fun htop ↦
        hw₀ (top_le_iff.mp (htop ▸ hmin (mem_univ w₀)))
      have hsub : z' ∈ TauCeti.subdifferential (phasePairing B).flip
          (fun w ↦ bipotentialOfInfoContent B I z z' w) z'' := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨(ereal_add_coe_ne_bot _ _).2 (hbot z z' z''),
          (ereal_add_coe_ne_top _ _).2 hz''_top, fun w ↦ ?_⟩
        simp only [bipotentialOfInfoContent]
        rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff]
        have hlin : phasePairing B z' z'' + (phasePairing B).flip (w - z'') z' -
            phasePairing B z' w = 0 := by
          rw [LinearMap.flip_apply, map_sub]
          ring
        rw [hlin, EReal.coe_zero, add_zero]
        exact hmin (mem_univ w)
      have hbeq : bipotentialOfInfoContent B I z z' z'' = (phasePairing B z' z'' : EReal) :=
        ((hb z).2.2.2.2.2.2 z' z'').2 hsub
      have hI0 : I z z' z'' = 0 := by
        have h1 := (ereal_add_coe_eq_coe_iff (I z z' z'') (phasePairing B z' z'')
          (phasePairing B z' z'')).1 hbeq
        simpa using h1
      exact Or.inl ⟨z'', by simp [likelihoodOfInfoContent, hI0]⟩
    · push Not at hex
      exact Or.inr fun z'' ↦ by simp [likelihoodOfInfoContent, hex z'']
  · by_cases hex : ∃ z'', I z z'' z' ≠ ⊤
    · obtain ⟨w₀, hw₀⟩ := hex
      obtain ⟨z'', hmin⟩ := hatt₂ z z' ⟨w₀, hw₀⟩
      have hz''_top : I z z'' z' ≠ ⊤ := fun htop ↦
        hw₀ (top_le_iff.mp (htop ▸ hmin (mem_univ w₀)))
      have hsub : z' ∈ TauCeti.subdifferential (phasePairing B)
          (fun u ↦ bipotentialOfInfoContent B I z u z') z'' := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨(ereal_add_coe_ne_bot _ _).2 (hbot z z'' z'),
          (ereal_add_coe_ne_top _ _).2 hz''_top, fun u ↦ ?_⟩
        simp only [bipotentialOfInfoContent]
        rw [add_assoc, ← EReal.coe_add, ereal_add_coe_le_add_coe_iff]
        have hlin : phasePairing B z'' z' + phasePairing B (u - z'') z' -
            phasePairing B u z' = 0 := by
          rw [map_sub, LinearMap.sub_apply]
          ring
        rw [hlin, EReal.coe_zero, add_zero]
        exact hmin (mem_univ u)
      have hbeq : bipotentialOfInfoContent B I z z'' z' = (phasePairing B z'' z' : EReal) :=
        ((hb z).2.2.2.2.2.1 z'' z').2 hsub
      have hI0 : I z z'' z' = 0 := by
        have h1 := (ereal_add_coe_eq_coe_iff (I z z'' z') (phasePairing B z'' z')
          (phasePairing B z'' z')).1 hbeq
        simpa using h1
      exact Or.inl ⟨z'', by simp [likelihoodOfInfoContent, hI0]⟩
    · push Not at hex
      exact Or.inr fun z'' ↦ by simp [likelihoodOfInfoContent, hex z'']

/-- Counterexample to the unattained reverse implication in Proposition 1.3 (`main.tex:233-250`,
label: `biposync`, Eqs. (6)–(7), label: `bipoic`, label: `bipoequiv`): lifting
`nonAttainingLikelihood` (`(1 / 2) * exp(-exp(-q') - exp(-q''))`) to `ℝ × ℝ` produces a
bipotential `IsBipotentialB` whose likelihood slices have unattained suprema and fail
`IsAdmissibleLikelihood` (part (b)). -/
theorem biposync_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let π : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun _ z' z'' ↦ nonAttainingLikelihood z'.1 z''.1
    IsBipotentialB B (bipotentialOfInfoContent B (infoContentOfLikelihood π)) ∧
      ¬ IsAdmissibleLikelihood π := by
  intro B π
  have hP := continuousPairing_phasePairing (B := B)
    ⟨fun _ ↦ continuous_const.mul continuous_id', fun _ ↦ continuous_id'.mul continuous_const⟩
  have hmem : ∀ z z' z'', π z z' z'' ∈ Icc (0 : ℝ) 1 := fun _ z' z'' ↦
    nonAttainingLikelihood_mem_Icc z'.1 z''.1
  have hnomax3 : ∀ z z' w'', ¬IsMaxOn (π z z') univ w'' := fun _ z' w'' hmax ↦
    nonAttainingLikelihood_not_exists_isMaxOn.2 z'.1 w''.1 fun y _ ↦ hmax (mem_univ (y, 0))
  have hnomax2 : ∀ z z'' w', ¬IsMaxOn (fun u ↦ π z u z'') univ w' := fun _ z'' w' hmax ↦
    nonAttainingLikelihood_not_exists_isMaxOn.1 w'.1 z''.1 fun x _ ↦ hmax (mem_univ (x, 0))
  have hinfo_eq : ∀ z z' z'',
      infoContent (π z) z' z'' = infoContent nonAttainingLikelihood z'.1 z''.1 := fun _ _ _ ↦ rfl
  obtain ⟨_, _, _, hcL, hsL, hcR, hsR⟩ :=
    (isLikelihoodPair_def nonAttainingLikelihood).mp nonAttainingLikelihood_isLikelihoodPair
  refine ⟨fun z ↦ ?_, fun hadm ↦ ?_⟩
  · rw [bipotentialOfInfoContent_infoContent_eq]
    refine (isLikelihoodPair_iff_isBipotential hP.continuous_left hP.continuous_right
      (hmem z)).1 ((isLikelihoodPair_def (π z)).mpr
        ⟨hmem z, fun z' z'' hmax ↦ absurd hmax (hnomax2 z z'' z'),
          fun z' z'' hmax ↦ absurd hmax (hnomax3 z z' z''),
          fun z'' ↦ ?_, fun z'' ↦ ?_, fun z' ↦ ?_, fun z' ↦ ?_⟩)
    · simp_rw [hinfo_eq]
      exact (hcL z''.1).linear_preimage ((LinearMap.fst ℝ ℝ ℝ).prodMap LinearMap.id)
    · simp_rw [hinfo_eq]; exact (hsL z''.1).comp continuous_fst
    · simp_rw [hinfo_eq]
      exact (hcR z'.1).linear_preimage ((LinearMap.fst ℝ ℝ ℝ).prodMap LinearMap.id)
    · simp_rw [hinfo_eq]; exact (hsR z'.1).comp continuous_fst
  · rcases hadm.2.1 (0, 0) (0, 0) with ⟨w'', hw''⟩ | hall
    · exact hnomax3 (0, 0) (0, 0) w'' fun u _ ↦ hw'' ▸ (hmem (0, 0) (0, 0) u).2
    · have h0 := hall (0, 0)
      change nonAttainingLikelihood 0 0 = 0 at h0
      rw [nonAttainingLikelihood_def] at h0
      exact (mul_pos (by norm_num) (Real.exp_pos _)).ne' h0

end Bipotentials

/-! ### Separable Bipotentials and Symplectic BEN Principle (Eq. (8), Corollary 1.4) -/

section SeparableBipotentials

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Separable bipotential `b(z, z', z'') = Φ(z') + Φ*(z'')`
(`main.tex:257-260`, Eq. (8), label: `sepabipo`), defined via `fenchelBipotential`. -/
def separableBipotential (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (_ z' z'' : X × Y) : EReal :=
  fenchelBipotential (phasePairing B) Φ z' z''

/-- Information content `I(z, z', z'') = Φ(z') + Φ*(z'') - ⟪z', z''⟫` of a separable bipotential
(`main.tex:263-275`, Corollary 1.4, label: `corsben`, Eq. (9), label: `sepaic`). -/
def separableInfoContent (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (_ z' z'' : X × Y) : EReal :=
  Φ z' + TauCeti.fenchelConjugate (phasePairing B) Φ z'' - (phasePairing B z' z'' : EReal)

/-- Likelihood `π(z, z', z'') = exp(-separableInfoContent B Φ z z' z'')` of a separable
bipotential. -/
def separableLikelihood (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (z z' z'' : X × Y) : ℝ :=
  probOfInfoContent (separableInfoContent B Φ z z' z'')

/-- Evaluation of `separableBipotential`. -/
@[simp, grind =]
theorem separableBipotential_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (z z' z'' : X × Y) :
    separableBipotential B Φ z z' z'' =
      Φ z' + TauCeti.fenchelConjugate (phasePairing B) Φ z'' := by
  exact fenchelBipotential_def (phasePairing B) Φ z' z''

/-- Evaluation of `separableInfoContent`. -/
@[simp, grind =]
theorem separableInfoContent_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (z z' z'' : X × Y) :
    separableInfoContent B Φ z z' z'' =
      Φ z' + TauCeti.fenchelConjugate (phasePairing B) Φ z'' - (phasePairing B z' z'' : EReal) := by
  rfl

/-- Evaluation of `separableLikelihood`. -/
@[simp, grind =]
theorem separableLikelihood_apply (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (Φ : (X × Y) → EReal)
    (z z' z'' : X × Y) :
    separableLikelihood B Φ z z' z'' =
      probOfInfoContent (separableInfoContent B Φ z z' z'') := by
  rfl

/-- `separableInfoContent` is always nonnegative for `Φ ∈ Γ₀(X × Y)`. -/
theorem separableInfoContent_nonneg (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {Φ : (X × Y) → EReal}
    (hbot : ∀ w, Φ w ≠ ⊥) (hdom : (effectiveDomain Φ).Nonempty) (z z' z'' : X × Y) :
    0 ≤ separableInfoContent B Φ z z' z'' := by
  rw [separableInfoContent_apply, ← fenchelGap_def]
  exact fenchelGap_nonneg (phasePairing B) hbot hdom z' z''

/-- `separableInfoContent B Φ z z' z'' = 0 ↔ z'' ∈ ∂Φ(z')`. -/
theorem separableInfoContent_eq_zero_iff (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {Φ : (X × Y) → EReal}
    (hdom : (effectiveDomain Φ).Nonempty) (z z' z'' : X × Y) :
    separableInfoContent B Φ z z' z'' = 0 ↔
      z'' ∈ TauCeti.subdifferential (phasePairing B) Φ z' := by
  rw [separableInfoContent_apply, ← fenchelGap_def]
  exact fenchelGap_eq_zero_iff_mem_subdifferential (phasePairing B) hdom z' z''

/-- Any `Φ ∈ Γ₀(X × Y)` induces a separable bipotential `b(z, z', z'') = Φ(z') + Φ*(z'')`
satisfying Proposition 1.3 (`main.tex:254-262`, label: `biposync`, Eq. (8), label: `sepabipo`),
derived directly from `isBipotential_fenchelBipotential`. -/
theorem isBipotentialB_separableBipotential [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    {B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ} (hB : ContinuousPairing B)
    (hL : RepresentsDualLeft B) (hR : RepresentsDualRight B)
    {Φ : (X × Y) → EReal} (hΦ : IsGammaZero Φ) :
    IsBipotentialB B (separableBipotential B Φ) := by
  have hP := continuousPairing_phasePairing hB
  have hPL := representsDualLeft_phasePairing hL hR
  obtain ⟨w₀, hw₀_mem⟩ := hΦ.nonempty_dom
  obtain ⟨_, hw₀⟩ := mem_effectiveDomain_iff.1 hw₀_mem
  intro _
  exact isBipotential_fenchelBipotential hP.continuous_right
    (fun L ↦ let ⟨p, hp⟩ := hPL L; ⟨p, fun q ↦ (hp q).symm⟩)
    hΦ.convex_epigraph hΦ.lowerSemicontinuous hΦ.ne_bot ⟨w₀, hw₀⟩

/-- **Corollary 1.4 (`main.tex:263-275`, label: `corsben`, Eqs. (9)–(10), label: `sepaic`,
label: `sbennew`): Symplectic Brezis–Ekeland–Nayroles Principle**. For `Φ ∈ Γ₀(X × Y)` and
`ż ∈ effectiveDomain Φ` under dual representation, the gap vector `η` maximizes the separable
likelihood `π(z, ż, ·)` if and only if `η ∈ ∂Φ(ż)` (via Fenchel–Moreau `Φ** = Φ`). -/
theorem maximizesLikelihood_separable_iff [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] [LocallyConvexSpace ℝ Y]
    (B : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) (hL : RepresentsDualLeft B) (hR : RepresentsDualRight B)
    {Φ : (X × Y) → EReal} (hΦ : IsGammaZero Φ)
    {z dz η : X × Y} (hdz : dz ∈ effectiveDomain Φ) :
    MaximizesLikelihood (separableLikelihood B Φ) z dz η ↔
      η ∈ TauCeti.subdifferential (phasePairing B) Φ dz := by
  have hI_nonneg : ∀ w'', 0 ≤ separableInfoContent B Φ z dz w'' := fun w'' ↦
    separableInfoContent_nonneg B hΦ.ne_bot hΦ.nonempty_dom z dz w''
  have hI_ne_bot : ∀ w'', separableInfoContent B Φ z dz w'' ≠ ⊥ := fun w'' ↦
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hI_nonneg w''))
  obtain ⟨w₀, hw₀_mem⟩ := hΦ.nonempty_dom
  obtain ⟨_, hw₀⟩ := mem_effectiveDomain_iff.1 hw₀_mem
  have hconj_ne_bot : ∀ w'', TauCeti.fenchelConjugate (phasePairing B) Φ w'' ≠ ⊥ := fun w'' ↦
    TauCeti.fenchelConjugate_ne_bot (phasePairing B) hw₀ w''
  constructor
  · intro hmax
    have hI_le : ∀ w'',
        separableInfoContent B Φ z dz η ≤ separableInfoContent B Φ z dz w'' := fun w'' ↦ by
      have hle := (infoContent_le_infoContent_iff
        (probOfInfoContent_mem_Icc (hI_nonneg η)).1
        (probOfInfoContent_mem_Icc (hI_nonneg w'')).1).2 (hmax w'')
      change infoContent (fun u v ↦ probOfInfoContent (separableInfoContent B Φ z u v)) dz η ≤
          infoContent (fun u v ↦ probOfInfoContent (separableInfoContent B Φ z u v)) dz w'' at hle
      rwa [infoContent_probOfInfoContent (hI_ne_bot η),
        infoContent_probOfInfoContent (hI_ne_bot w'')] at hle
    let r : ℝ := (Φ dz).toReal
    obtain ⟨hdz_bot, hdz_top⟩ := mem_effectiveDomain_iff.1 hdz
    have hr : Φ dz = (r : EReal) := (EReal.coe_toReal hdz_top hdz_bot).symm
    have hsub_eq : ∀ w'', separableInfoContent B Φ z dz w'' =
        (TauCeti.fenchelConjugate (phasePairing B) Φ w'' - (phasePairing B dz w'' : EReal)) +
          (r : EReal) := fun w'' ↦ by
      induction hcw : TauCeti.fenchelConjugate (phasePairing B) Φ w'' using EReal.rec with
      | bot => exact absurd hcw (hconj_ne_bot w'')
      | top => simp [separableInfoContent, hr, hcw]
      | coe t =>
        simp only [separableInfoContent, hr, hcw, ← EReal.coe_add, ← EReal.coe_sub]
        ring_nf
    have hneg_sub : ∀ (a : EReal) (s : ℝ), a ≠ ⊥ → -(a - (s : EReal)) = (s : EReal) - a := by
      intro a s ha
      induction a using EReal.rec with
      | bot => exact absurd rfl ha
      | top => simp
      | coe t => simp [← EReal.coe_sub, ← EReal.coe_neg]
    have hle_biconj : TauCeti.fenchelConjugate (phasePairing B).flip
          (TauCeti.fenchelConjugate (phasePairing B) Φ) dz ≤
        (phasePairing B dz η : EReal) - TauCeti.fenchelConjugate (phasePairing B) Φ η := by
      refine TauCeti.fenchelConjugate_le (phasePairing B).flip fun w'' ↦ ?_
      have h1 := hI_le w''
      rw [hsub_eq η, hsub_eq w'', ereal_add_coe_le_add_coe_iff, sub_self, EReal.coe_zero,
        add_zero] at h1
      have h2 := EReal.neg_le_neg_iff.mpr h1
      rw [hneg_sub _ _ (hconj_ne_bot w''), hneg_sub _ _ (hconj_ne_bot η)] at h2
      simpa [LinearMap.flip_apply] using h2
    have hPL := representsDualLeft_phasePairing hL hR
    have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := phasePairing B)
      (fun ℓ ↦ let ⟨p, hp⟩ := hPL ℓ; ⟨p, fun q ↦ (hp q).symm⟩)
      hΦ.convex_epigraph hΦ.lowerSemicontinuous hΦ.ne_bot
    rw [hbiconj, hr] at hle_biconj
    have hI0_le : separableInfoContent B Φ z dz η ≤ 0 := by
      induction hηc : TauCeti.fenchelConjugate (phasePairing B) Φ η using EReal.rec with
      | bot => exact absurd hηc (hconj_ne_bot η)
      | top => rw [hηc, EReal.sub_top] at hle_biconj; exact absurd hle_biconj (by simp)
      | coe t =>
        rw [hηc, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_biconj
        rw [separableInfoContent, hr, hηc, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_zero,
          EReal.coe_le_coe_iff]
        linarith
    exact (separableInfoContent_eq_zero_iff B hΦ.nonempty_dom z dz η).mp
      (le_antisymm hI0_le (hI_nonneg η))
  · intro hη w''
    have hI_η := (separableInfoContent_eq_zero_iff B hΦ.nonempty_dom z dz η).mpr hη
    rw [separableLikelihood_apply, separableLikelihood_apply, hI_η, probOfInfoContent_zero]
    exact (probOfInfoContent_mem_Icc (hI_nonneg w'')).2

/-- Sharpness witness for the domain hypothesis in Corollary 1.4 (label: `corsben`): for
`Φ = χ_{0} ∈ Γ₀(ℝ × ℝ)` and `ż = (1, 0) ∉ effectiveDomain Φ`, `separableLikelihood` vanishes
identically, so every `η` maximizes it despite `η ∉ ∂Φ(ż)`. -/
theorem maximizesLikelihood_separable_outside_dom_counterexample :
    let B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let Φ : (ℝ × ℝ) → EReal := indicatorEReal ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ))
    let dz : ℝ × ℝ := (1, 0)
    IsGammaZero Φ ∧ dz ∉ effectiveDomain Φ ∧
      ∀ z η : ℝ × ℝ, MaximizesLikelihood (separableLikelihood B Φ) z dz η ∧
        η ∉ TauCeti.subdifferential (phasePairing B) Φ dz := by
  intro B Φ dz
  have hΦ : IsGammaZero Φ :=
    ⟨indicatorEReal_ne_bot _, ⟨(0, 0), mem_effectiveDomain_iff.2 ⟨indicatorEReal_ne_bot _ _,
      by simp [Φ]⟩⟩, convex_epigraph_indicatorEReal (convex_singleton (0, 0)),
      lowerSemicontinuous_indicatorEReal isClosed_singleton⟩
  have hdz_top : Φ dz = ⊤ := indicatorEReal_of_notMem (by simp [dz])
  have hconj_ne_bot : ∀ w, TauCeti.fenchelConjugate (phasePairing B) Φ w ≠ ⊥ := fun w ↦
    TauCeti.fenchelConjugate_ne_bot (phasePairing B) (x := (0, 0)) (by simp [Φ]) w
  have hI_top : ∀ z w, separableInfoContent B Φ z dz w = ⊤ := fun z w ↦ by
    rw [separableInfoContent_apply, hdz_top, EReal.top_add_of_ne_bot (hconj_ne_bot w),
      EReal.top_sub_coe]
  refine ⟨hΦ, fun hmem ↦ (mem_effectiveDomain_iff.1 hmem).2 hdz_top, fun z η ↦ ⟨fun w'' ↦ ?_,
    fun hsub ↦ ?_⟩⟩
  · rw [separableLikelihood_apply, separableLikelihood_apply, hI_top z w'', hI_top z η]
  · rw [TauCeti.subdifferential_eq_empty_of_eq_top (phasePairing B) hdz_top] at hsub
    exact hsub

end SeparableBipotentials

end Papers.arxiv_1902_04598
