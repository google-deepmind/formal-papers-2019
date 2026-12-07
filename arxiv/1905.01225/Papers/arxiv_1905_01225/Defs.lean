module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Azizi, Mohamed Mahmoud
   Chems-Eddin, Abdelkader Zekhnini, "On the rank of the $2$-class group of some imaginary
   triquadratic number fields", arXiv:1905.01225v4, https://arxiv.org/abs/1905.01225v4, DOI:
   https://doi.org/10.1007/s12215-020-00589-0. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.ComplexExamples
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.GroupTheory.Sylow
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.NumberTheory.Multiquadratic.Galois.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet

/-!
# Definitions and Basic Structure for Imaginary Triquadratic Fields $\mathbb{Q}(\zeta_8, \sqrt{d})$

Base eighth cyclotomic field $K = \mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$, imaginary
triquadratic extensions $L_d = K(\sqrt{d})$ and associated quadratic/biquadratic subfields for
$d \in \mathbb{Z}$, explicit unit generators $\zeta_8$ and $\varepsilon_2 = 1 + \sqrt{2}$ of
$\mathcal{O}_K^\times$, the norm-unit subgroup $E_K \cap N_{L_d/K}(L_d^\times)$ and index $e_d$,
the $2$-Sylow class group $\mathrm{Cl}_2(F)$, $2$-rank $r_2(d)$, $2$-class number $h_2(F)$, and
biquadratic residue symbols $\left(\frac{2}{p}\right)_4$ and $\left(\frac{p}{2}\right)_4$.

## Main declarations

- `Papers.arxiv_1905_01225.cyclotomicEightField`: $K = \mathbb{Q}(i, \sqrt{2}) \subseteq
  \mathbb{C}$ with `NumberField`, `IsGalois ℚ`, `IsCyclotomicExtension {8} ℚ`, `IsTotallyComplex`,
  `isPrincipalIdealRing_cyclotomicEightField`, `classNumber_cyclotomicEightField`,
  `discr_cyclotomicEightField`, `torsionOrder_cyclotomicEightField`, `finrank_cyclotomicEightField`.
- `Papers.arxiv_1905_01225.csqrtInt`, `Papers.arxiv_1905_01225.triquadraticField`,
  `Papers.arxiv_1905_01225.quadraticSubfield`, `Papers.arxiv_1905_01225.imagBiquadraticI`,
  `Papers.arxiv_1905_01225.biquadraticSqrtTwo`: canonical complex square roots, $L_d$, and its
  quadratic and biquadratic subfields inside $\mathbb{C}$.
- `Papers.arxiv_1905_01225.sqrt2Int`, `Papers.arxiv_1905_01225.zeta8`,
  `Papers.arxiv_1905_01225.eps2`: explicit generators satisfying `isPrimitiveRoot_zeta8`,
  `zeta8_pow_four`, `zeta8_add_inv_eq_sqrt2`, `zeta8_add_one_sq`.
- `Papers.arxiv_1905_01225.unitNormSubgroup`, `Papers.arxiv_1905_01225.unitNormIndex`,
  `Papers.arxiv_1905_01225.twoRankTriquadratic`, `Papers.arxiv_1905_01225.twoClassNumber`,
  `Papers.arxiv_1905_01225.twoClassGroup`.
- `Papers.arxiv_1905_01225.biquadResidueTwo`, `Papers.arxiv_1905_01225.biquadResidueAtTwo`:
  biquadratic symbols with `biquadResidueTwo_cast_zmod` and
  `biquadResidueAtTwo_eq_one_iff_mod_sixteen`.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`, Sections 1–2: Introduction,
  Notations, and Preliminaries, lines 97–229):
  - $K = \mathbb{Q}(\zeta_8)$ invariants: `cyclotomicEightField` and re-exported theorems.
  - $L_d = K(\sqrt{d}) = L_{-d} = L_{2d}$: `csqrtInt`, `triquadraticField`,
    `triquadraticField_neg`, `triquadraticField_two_mul`, `finrank_triquadraticField`.
  - Generators $\zeta_8, \varepsilon_2$: `sqrt2Int`, `zeta8`, `eps2`, `zeta8_add_one_sq`.
  - Invariants $\mathrm{Cl}_2(F), e_d, r_2(d), h_2(F)$ and biquadratic symbols: `twoClassGroup`,
    `unitNormSubgroup`, `unitNormIndex`, `twoRankTriquadratic`, `twoClassNumber`,
    `biquadResidueTwo`, `biquadResidueAtTwo`.
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

/-! ### 1. The base eighth cyclotomic field $K = \mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8)$ -/

/-- The eighth cyclotomic field $K = \mathbb{Q}(i, \sqrt{2}) = \mathbb{Q}(\zeta_8) \subseteq
\mathbb{C}$. -/
noncomputable abbrev cyclotomicEightField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ)} : Set ℂ)

/-- `cyclotomicEightField` is a `NumberField`. -/
noncomputable scoped instance instNumberFieldCyclotomicEightField :
    NumberField cyclotomicEightField :=
  TauCeti.Multiquadratic.numberField_adjoin_I_sqrt_two

/-- `cyclotomicEightField` is Galois over $\mathbb{Q}$. -/
scoped instance instIsGaloisCyclotomicEightField : IsGalois ℚ cyclotomicEightField :=
  TauCeti.Multiquadratic.isGalois_adjoin_I_sqrt_two

/-- `cyclotomicEightField` is an $8$-th cyclotomic extension of $\mathbb{Q}$. -/
noncomputable scoped instance instIsCyclotomicExtensionCyclotomicEightField :
    IsCyclotomicExtension {8} ℚ cyclotomicEightField :=
  TauCeti.Multiquadratic.isCyclotomicExtension_adjoin_I_sqrt_two

/-- `cyclotomicEightField` is totally complex. -/
scoped instance instIsTotallyComplexCyclotomicEightField :
    IsTotallyComplex cyclotomicEightField :=
  NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : cyclotomicEightField))
    (r := -1) (Subtype.ext (by simp [Complex.I_sq])) (by norm_num)

/-- $\mathcal{O}_K$ is a principal ideal domain. -/
scoped instance instIsPrincipalIdealRingCyclotomicEightField :
    IsPrincipalIdealRing (𝓞 cyclotomicEightField) :=
  TauCeti.Multiquadratic.isPrincipalIdealRing_adjoin_I_sqrt_two

/-- $\mathcal{O}_K$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_cyclotomicEightField :
    IsPrincipalIdealRing (𝓞 cyclotomicEightField) :=
  inferInstance

/-- $K = \mathbb{Q}(\zeta_8)$ has class number $h(K) = 1$. -/
theorem classNumber_cyclotomicEightField : NumberField.classNumber cyclotomicEightField = 1 :=
  TauCeti.Multiquadratic.classNumber_adjoin_I_sqrt_two

/-- $K = \mathbb{Q}(\zeta_8)$ has discriminant $\delta_K = 256$. -/
theorem discr_cyclotomicEightField : NumberField.discr cyclotomicEightField = 256 :=
  TauCeti.Multiquadratic.discr_adjoin_I_sqrt_two

/-- $K = \mathbb{Q}(\zeta_8)$ contains $\omega_K = 8$ roots of unity. -/
theorem torsionOrder_cyclotomicEightField :
    NumberField.Units.torsionOrder cyclotomicEightField = 8 :=
  TauCeti.Multiquadratic.torsionOrder_adjoin_I_sqrt_two

/-- $[K : \mathbb{Q}] = 4$. -/
theorem finrank_cyclotomicEightField : Module.finrank ℚ cyclotomicEightField = 4 :=
  TauCeti.Multiquadratic.finrank_adjoin_I_sqrt_two

/-- $K = \mathbb{Q}(\zeta_8)$ has Hasse unit index $Q(K) = 1$. -/
theorem unitIndex_cyclotomicEightField :
    TauCeti.Multiquadratic.unitIndex cyclotomicEightField = 1 :=
  TauCeti.Multiquadratic.unitIndex_adjoin_I_sqrt_two

/-- $\mathcal{O}_K$ is monogenic. -/
theorem isMonogenic_cyclotomicEightField : TauCeti.NumberField.IsMonogenic cyclotomicEightField :=
  TauCeti.Multiquadratic.isMonogenic_adjoin_I_sqrt_two

/-! ### 2. Complex square roots, $L_d = K(\sqrt{d})$, and quadratic/biquadratic subfields -/

/-- Canonical complex square root of $d \in \mathbb{Z}$: $\sqrt{d}$ if $d \ge 0$ and
$i\sqrt{\lvert d \rvert}$ if $d < 0$. -/
noncomputable def csqrtInt (d : ℤ) : ℂ :=
  if 0 ≤ d then ((Real.sqrt d.natAbs : ℝ) : ℂ)
  else Complex.I * ((Real.sqrt d.natAbs : ℝ) : ℂ)

/-- Definitional expansion of `csqrtInt`. -/
theorem csqrtInt_def (d : ℤ) :
    csqrtInt d = if 0 ≤ d then ((Real.sqrt d.natAbs : ℝ) : ℂ)
      else Complex.I * ((Real.sqrt d.natAbs : ℝ) : ℂ) := by
  rw [csqrtInt]

/-- Evaluation of `csqrtInt d` for $d \ge 0$. -/
theorem csqrtInt_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    csqrtInt d = ((Real.sqrt d.natAbs : ℝ) : ℂ) := by
  rw [csqrtInt_def]; split_ifs; rfl

/-- Evaluation of `csqrtInt d` for $d < 0$. -/
theorem csqrtInt_of_neg {d : ℤ} (hd : d < 0) :
    csqrtInt d = Complex.I * ((Real.sqrt d.natAbs : ℝ) : ℂ) := by
  rw [csqrtInt_def]; split_ifs <;> first | omega | rfl

/-- `csqrtInt d` squares to $(d : \mathbb{C})$. -/
@[simp] theorem csqrtInt_sq (d : ℤ) : csqrtInt d ^ 2 = (d : ℂ) := by
  rw [csqrtInt_def]
  split_ifs with hd
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg hd, Complex.ofReal_intCast]
  · have hlt : d < 0 := not_le.mp hd
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← Int.cast_natCast (R := ℝ), Int.ofNat_natAbs_of_nonpos hlt.le, Int.cast_neg,
      Complex.ofReal_neg, Complex.ofReal_intCast]
    ring

/-- Relation between `csqrtInt (-d)` and `csqrtInt d`. -/
theorem csqrtInt_neg (d : ℤ) :
    csqrtInt (-d) =
      if 0 ≤ d then Complex.I * csqrtInt d else -(Complex.I * csqrtInt d) := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [csqrtInt_of_nonneg (by omega), csqrtInt_of_neg hd, Int.natAbs_neg]
    split_ifs <;> first | omega | (ring_nf; simp [Complex.I_sq])
  · simp [csqrtInt_def]
  · rw [csqrtInt_of_neg (by omega), csqrtInt_of_nonneg hd.le, Int.natAbs_neg]
    split_ifs <;> first | rfl | omega

/-- For $d \ge 0$, `csqrtInt (-d) = Complex.I * csqrtInt d`. -/
theorem csqrtInt_neg_of_nonneg {d : ℤ} (hd : 0 ≤ d) :
    csqrtInt (-d) = Complex.I * csqrtInt d := by
  rw [csqrtInt_neg]; split_ifs; rfl

/-- For $d < 0$, `csqrtInt (-d) = -(Complex.I * csqrtInt d)`. -/
theorem csqrtInt_neg_of_neg {d : ℤ} (hd : d < 0) :
    csqrtInt (-d) = -(Complex.I * csqrtInt d) := by
  rw [csqrtInt_neg]; split_ifs <;> first | omega | rfl

/-- `csqrtInt d = 0` if and only if $d = 0$. -/
@[simp] theorem csqrtInt_eq_zero_iff (d : ℤ) : csqrtInt d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [csqrtInt_def]⟩
  have hsq := csqrtInt_sq d
  rw [h, zero_pow two_ne_zero] at hsq
  exact_mod_cast hsq.symm

/-- For $d \ne 0$, `csqrtInt d ≠ 0`. -/
theorem csqrtInt_ne_zero {d : ℤ} (hd : d ≠ 0) : csqrtInt d ≠ 0 :=
  (csqrtInt_eq_zero_iff d).not.mpr hd

/-- `csqrtInt (2 * d) = √2 * csqrtInt d`. -/
theorem csqrtInt_two_mul (d : ℤ) :
    csqrtInt (2 * d) = ((Real.sqrt 2 : ℝ) : ℂ) * csqrtInt d := by
  have hnat : (2 * d).natAbs = 2 * d.natAbs := by rw [Int.natAbs_mul]; norm_num
  have hsqrt : Real.sqrt (2 * d.natAbs : ℕ) = Real.sqrt 2 * Real.sqrt d.natAbs := by
    push_cast; exact Real.sqrt_mul (by norm_num) (d.natAbs : ℝ)
  rcases le_or_gt 0 d with hd | hd
  · rw [csqrtInt_of_nonneg (by omega), csqrtInt_of_nonneg hd, hnat, hsqrt]; push_cast; rfl
  · rw [csqrtInt_of_neg (by omega), csqrtInt_of_neg hd, hnat, hsqrt]; push_cast; ring

/-- The quadratic field $\mathbb{Q}(\sqrt{m}) \subseteq \mathbb{C}$ for $m \in \mathbb{Z}$. -/
noncomputable abbrev quadraticSubfield (m : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({csqrtInt m} : Set ℂ)

/-- `quadraticSubfield m` is a `NumberField`. -/
noncomputable scoped instance instNumberFieldQuadraticSubfield (m : ℤ) :
    NumberField (quadraticSubfield m) := by
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
      (Set.range (![csqrtInt m] : Fin 1 → ℂ))) :=
    TauCeti.Multiquadratic.finiteDimensional_adjoin_range (d := ![((m : ℤ) : ℚ)])
      (fun i ↦ by fin_cases i; simp [csqrtInt_sq])
  rw [show Set.range (![csqrtInt m] : Fin 1 → ℂ) = {csqrtInt m} by ext; simp] at hfd
  exact { to_finiteDimensional := hfd }

/-- The biquadratic field $\mathbb{Q}(\sqrt{d}, i) \subseteq \mathbb{C}$. -/
noncomputable abbrev imagBiquadraticI (d : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({csqrtInt d, Complex.I} : Set ℂ)

/-- `imagBiquadraticI d` is a `NumberField`. -/
noncomputable scoped instance instNumberFieldImagBiquadraticI (d : ℤ) :
    NumberField (imagBiquadraticI d) := by
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
      (Set.range (![csqrtInt d, Complex.I] : Fin 2 → ℂ))) :=
    TauCeti.Multiquadratic.finiteDimensional_adjoin_range (d := ![(d : ℚ), -1])
      (fun i ↦ by fin_cases i <;> simp [csqrtInt_sq, Complex.I_sq])
  rw [show Set.range (![csqrtInt d, Complex.I] : Fin 2 → ℂ) = {csqrtInt d, Complex.I} by
    ext z; simp [or_comm]] at hfd
  exact { to_finiteDimensional := hfd }

/-- The biquadratic field $\mathbb{Q}(\sqrt{2}, \sqrt{m}) \subseteq \mathbb{C}$ (gives $L_d^+$ for
$m = d > 0$ and $\mathbb{Q}(\sqrt{2}, \sqrt{-d})$ for $m = -d$). -/
noncomputable abbrev biquadraticSqrtTwo (m : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({((Real.sqrt 2 : ℝ) : ℂ), csqrtInt m} : Set ℂ)

/-- `biquadraticSqrtTwo m` is a `NumberField`. -/
noncomputable scoped instance instNumberFieldBiquadraticSqrtTwo (m : ℤ) :
    NumberField (biquadraticSqrtTwo m) := by
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
      (Set.range (![((Real.sqrt 2 : ℝ) : ℂ), csqrtInt m] : Fin 2 → ℂ))) :=
    TauCeti.Multiquadratic.finiteDimensional_adjoin_range (d := ![2, (m : ℚ)])
      (fun i ↦ by fin_cases i <;> simp [← Complex.ofReal_pow, csqrtInt_sq])
  rw [show Set.range (![((Real.sqrt 2 : ℝ) : ℂ), csqrtInt m] : Fin 2 → ℂ) =
      {((Real.sqrt 2 : ℝ) : ℂ), csqrtInt m} by
    ext z; simp [or_comm]] at hfd
  exact { to_finiteDimensional := hfd }

/-- The imaginary triquadratic field $L_d = \mathbb{Q}(i, \sqrt{2}, \sqrt{d}) \subseteq
\mathbb{C}$. -/
noncomputable abbrev triquadraticField (d : ℤ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d} : Set ℂ)

/-- $K = \mathbb{Q}(i, \sqrt{2})$ is a subfield of $L_d$. -/
theorem cyclotomicEightField_le_triquadraticField (d : ℤ) :
    cyclotomicEightField ≤ triquadraticField d :=
  IntermediateField.adjoin_le_iff.mpr (fun _ hz ↦
    IntermediateField.subset_adjoin ℚ _ (by rcases hz with rfl | rfl <;> simp))

/-- Canonical $K$-algebra structure on $L_d$. -/
noncomputable scoped instance instAlgebraCyclotomicEightFieldTriquadraticField (d : ℤ) :
    Algebra cyclotomicEightField (triquadraticField d) :=
  (IntermediateField.inclusion (cyclotomicEightField_le_triquadraticField d)).toAlgebra

/-- Compatibility of the scalar tower $\mathbb{Q} \subseteq K \subseteq L_d$. -/
scoped instance instIsScalarTowerRatCyclotomicEightFieldTriquadraticField (d : ℤ) :
    IsScalarTower ℚ cyclotomicEightField (triquadraticField d) :=
  IsScalarTower.of_algHom
    (IntermediateField.inclusion (cyclotomicEightField_le_triquadraticField d))

/-- Coercing an element of $K$ embedded into $L_d$ back to $\mathbb{C}$ is the inclusion. -/
theorem coe_algebraMap_cyclotomicEightField_triquadraticField
    (d : ℤ) (x : cyclotomicEightField) :
    ((algebraMap cyclotomicEightField (triquadraticField d) x : triquadraticField d) : ℂ) =
      (x : ℂ) :=
  rfl

private lemma set_range_triquadraticGen (d : ℤ) :
    Set.range (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d] : Fin 3 → ℂ) =
      ({Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d} : Set ℂ) := by
  ext z
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma sq_triquadraticGen (d : ℤ) (i : Fin 3) :
    (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d] : Fin 3 → ℂ) i ^ 2 =
      algebraMap ℚ ℂ (((![-1, 2, d] : Fin 3 → ℤ) i : ℚ)) := by
  fin_cases i
  · simp [Complex.I_sq]
  · simp [← Complex.ofReal_pow]
  · simp [csqrtInt_sq]

/-- `triquadraticField d` is a `NumberField` for every $d \in \mathbb{Z}$. -/
noncomputable scoped instance instNumberFieldTriquadraticField (d : ℤ) :
    NumberField (triquadraticField d) := by
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
      (Set.range (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d] : Fin 3 → ℂ))) :=
    TauCeti.Multiquadratic.finiteDimensional_adjoin_range (sq_triquadraticGen d)
  rw [set_range_triquadraticGen] at hfd
  exact { to_finiteDimensional := hfd }

/-- `triquadraticField d` is Galois over $\mathbb{Q}$ for every $d \in \mathbb{Z}$. -/
scoped instance instIsGaloisTriquadraticField (d : ℤ) : IsGalois ℚ (triquadraticField d) := by
  have hg : IsGalois ℚ (IntermediateField.adjoin ℚ
      (Set.range (![Complex.I, ((Real.sqrt 2 : ℝ) : ℂ), csqrtInt d] : Fin 3 → ℂ))) :=
    TauCeti.Multiquadratic.isGalois (sq_triquadraticGen d)
  rwa [set_range_triquadraticGen] at hg

/-- `triquadraticField d` is Galois over $K$ for every $d \in \mathbb{Z}$. -/
scoped instance instIsGaloisCyclotomicEightFieldTriquadraticField (d : ℤ) :
    IsGalois cyclotomicEightField (triquadraticField d) :=
  IsGalois.tower_top_of_isGalois ℚ cyclotomicEightField (triquadraticField d)

/-- `triquadraticField d` is totally complex for every $d \in \mathbb{Z}$. -/
scoped instance instIsTotallyComplexTriquadraticField (d : ℤ) :
    IsTotallyComplex (triquadraticField d) :=
  NumberField.isTotallyComplex_of_sq_ratCast_of_neg
    (x := (⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : triquadraticField d))
    (r := -1) (Subtype.ext (by simp [Complex.I_sq])) (by norm_num)

/-- $\mathrm{Gal}(L_d / \mathbb{Q})$ has exponent dividing $2$. -/
theorem aut_exponent_dvd_two_triquadraticField (d : ℤ) :
    Monoid.exponent (triquadraticField d ≃ₐ[ℚ] triquadraticField d) ∣ 2 := by
  let e := IntermediateField.equivOfEq (congrArg (IntermediateField.adjoin ℚ)
    (set_range_triquadraticGen d).symm)
  rw [Monoid.exponent_eq_of_mulEquiv (AlgEquiv.autCongr e)]
  exact TauCeti.Multiquadratic.aut_exponent_dvd_two (sq_triquadraticGen d)

/-- $L_{-d} = L_d$ inside $\mathbb{C}$. -/
theorem triquadraticField_neg (d : ℤ) : triquadraticField (-d) = triquadraticField d := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro z (rfl | rfl | rfl)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · have hi : Complex.I ∈ triquadraticField d := IntermediateField.subset_adjoin _ _ (by simp)
    have hr : csqrtInt d ∈ triquadraticField d := IntermediateField.subset_adjoin _ _ (by simp)
    rw [csqrtInt_neg]; split_ifs
    · exact mul_mem hi hr
    · exact neg_mem (mul_mem hi hr)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · have hi : Complex.I ∈ triquadraticField (-d) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hr : csqrtInt (-d) ∈ triquadraticField (-d) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hkey : csqrtInt d =
        if 0 ≤ d then -(Complex.I * csqrtInt (-d)) else Complex.I * csqrtInt (-d) := by
      rw [csqrtInt_neg]; split_ifs <;> ring_nf <;> simp [Complex.I_sq]
    rw [hkey]; split_ifs
    · exact neg_mem (mul_mem hi hr)
    · exact mul_mem hi hr

/-- $L_{2d} = L_d$ inside $\mathbb{C}$. -/
theorem triquadraticField_two_mul (d : ℤ) : triquadraticField (2 * d) = triquadraticField d := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro z (rfl | rfl | rfl)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · rw [csqrtInt_two_mul]
    exact mul_mem (IntermediateField.subset_adjoin _ _ (by simp))
      (IntermediateField.subset_adjoin _ _ (by simp))
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · exact IntermediateField.subset_adjoin _ _ (by simp)
  · have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ∈ triquadraticField (2 * d) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2d : csqrtInt (2 * d) ∈ triquadraticField (2 * d) :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      rw [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show csqrtInt d = csqrtInt (2 * d) / ((Real.sqrt 2 : ℝ) : ℂ) by
      rw [csqrtInt_two_mul, mul_div_cancel_left₀ _ hne]]
    exact div_mem h2d h2

private lemma not_isSquare_prod_triquadratic {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) :
    ∀ S : Finset (Fin 3), S.Nonempty →
      ¬ IsSquare (∏ i ∈ S, (((![-1, 2, d] : Fin 3 → ℤ) i : ℤ) : ℚ)) := by
  have hcop : IsCoprime (2 : ℤ) d := by
    obtain ⟨k, rfl⟩ := hodd; exact ⟨-k, 1, by ring⟩
  have hsf_2d : Squarefree (2 * d) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, Int.prime_two.squarefree, hsf⟩
  have hsf_neg2d : Squarefree (-2 * d) := by simpa [neg_mul] using hsf_2d.neg
  intro S hS
  rw [← Int.cast_prod]
  have hne1 : d ≠ 1 := fun h ↦ by subst h; simp at hgt
  have hneg_ne1 : -d ≠ 1 := by omega
  by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
    by_cases h2 : (2 : Fin 3) ∈ S
  · rw [show S = {0, 1, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Fin.isValue,
      zero_ne_one, Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (-1 : ℤ) * (2 * d) = -2 * d by ring]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf_neg2d (by omega)
  · rw [show S = {0, 1} by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  · rw [show S = {0, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val, neg_mul,
      one_mul]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf.neg hneg_ne1
  · rw [show S = {0} by ext i; fin_cases i <;> simp [h0, h1, h2]]; simp
  · rw [show S = {1, 2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.prod_singleton, Matrix.cons_val_one, Matrix.cons_val]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf_2d (by omega)
  · rw [show S = {1} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_singleton, Fin.isValue, Matrix.cons_val_one]
    simpa using not_isSquare_intCast_of_squarefree_of_ne_one Int.prime_two.squarefree (by decide)
  · rw [show S = {2} by ext i; fin_cases i <;> simp [h0, h1, h2]]
    simp only [Finset.prod_singleton, Fin.isValue, Matrix.cons_val]
    exact not_isSquare_intCast_of_squarefree_of_ne_one hsf hne1
  · exfalso; obtain ⟨i, hi⟩ := hS; fin_cases i <;> contradiction

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, $[L_d : \mathbb{Q}] = 8$. -/
theorem finrank_triquadraticField {d : ℤ} (hodd : Odd d) (hsf : Squarefree d)
    (hgt : 1 < d.natAbs) : Module.finrank ℚ (triquadraticField d) = 8 := by
  have h := TauCeti.Multiquadratic.finrank_adjoin_range (sq_triquadraticGen d)
    (not_isSquare_prod_triquadratic hodd hsf hgt)
  rw [set_range_triquadraticGen, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h

/-- For odd squarefree $d$ with $\lvert d \rvert > 1$, $[L_d : K] = 2$. -/
theorem finrank_triquadraticField_over_cyclotomicEightField {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) :
    Module.finrank cyclotomicEightField (triquadraticField d) = 2 := by
  have hmul := Module.finrank_mul_finrank ℚ cyclotomicEightField (triquadraticField d)
  rw [finrank_cyclotomicEightField, finrank_triquadraticField hodd hsf hgt] at hmul
  omega

/-- $L_d / K$ is Galois for odd squarefree $d$ with $\lvert d \rvert > 1$. -/
theorem isGalois_cyclotomicEightField_triquadraticField {d : ℤ} (_hodd : Odd d)
    (_hsf : Squarefree d) (_hgt : 1 < d.natAbs) :
    IsGalois cyclotomicEightField (triquadraticField d) :=
  inferInstance

/-- $\mathrm{Gal}(L_d / K)$ is cyclic of order $2$ for odd squarefree $d$ with
$\lvert d \rvert > 1$. -/
theorem isCyclic_aut_triquadraticField_over_cyclotomicEightField {d : ℤ} (hodd : Odd d)
    (hsf : Squarefree d) (hgt : 1 < d.natAbs) :
    IsCyclic (triquadraticField d ≃ₐ[cyclotomicEightField] triquadraticField d) := by
  have hcard : Nat.card (triquadraticField d ≃ₐ[cyclotomicEightField] triquadraticField d) = 2 := by
    rw [IsGalois.card_aut_eq_finrank,
      finrank_triquadraticField_over_cyclotomicEightField hodd hsf hgt]
  exact isCyclic_of_prime_card (p := 2) hcard

/-! ### 3. Explicit generators $\zeta_8, \varepsilon_2$ in $\mathcal{O}_K^\times$ -/

private lemma sqrt2_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt2_ne_zero_complex : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  rw [ne_eq, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'

/-- The algebraic integer $\sqrt{2} \in \mathcal{O}_K$. -/
noncomputable def sqrt2Int : 𝓞 cyclotomicEightField :=
  NumberField.integralSqrt (K := cyclotomicEightField)
    (x := (⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩ :
      cyclotomicEightField))
    (d := 2) (Subtype.ext (by
      change (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((2 : ℤ) : ℂ)
      rw [Int.cast_ofNat]; exact sqrt2_sq_complex))

/-- Coercing `sqrt2Int` to $\mathbb{C}$ gives $\sqrt{2}$. -/
@[simp, grind =] theorem coe_sqrt2Int :
    ((sqrt2Int : cyclotomicEightField) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [sqrt2Int, NumberField.RingOfIntegers.coe_eq_algebraMap,
    NumberField.algebraMap_integralSqrt]

/-- `sqrt2Int ^ 2 = 2` in $\mathcal{O}_K$. -/
@[simp] theorem sqrt2Int_sq : sqrt2Int ^ 2 = 2 := by
  apply NumberField.RingOfIntegers.ext; apply Subtype.ext
  change ((sqrt2Int : cyclotomicEightField) : ℂ) ^ 2 = 2
  rw [coe_sqrt2Int, sqrt2_sq_complex]

/-- The primitive eighth root of unity $\zeta_8 = \frac{1 + i}{\sqrt{2}} \in \mathcal{O}_K^\times$.
-/
noncomputable def zeta8 : (𝓞 cyclotomicEightField)ˣ :=
  let zK : cyclotomicEightField :=
    (1 + ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩) /
      ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let zInvK : cyclotomicEightField :=
    (1 - ⟨Complex.I, IntermediateField.subset_adjoin ℚ _ (by simp)⟩) /
      ⟨((Real.sqrt 2 : ℝ) : ℂ), IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have h2 := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  have hmulC : (zK : ℂ) * (zInvK : ℂ) = 1 := by
    change (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) *
      ((1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) = 1
    field_simp; ring_nf; rw [Complex.I_sq, h2]; norm_num
  have hzPow8 : zK ^ 8 = 1 := Subtype.ext <| by
    change ((1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 8 = 1
    have hz2 : ((1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = Complex.I := by
      field_simp; ring_nf; rw [Complex.I_sq, h2]; ring
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hz2]
    rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have hinvPow8 : zInvK ^ 8 = 1 := Subtype.ext <| by
    have hmulK : zK * zInvK = 1 := Subtype.ext hmulC
    have hinv : zInvK = zK⁻¹ := eq_inv_of_mul_eq_one_right hmulK
    rw [hinv, inv_pow, hzPow8, inv_one]
  let zO : 𝓞 cyclotomicEightField := ⟨zK, IsIntegral.of_pow (n := 8) (by norm_num) (by
    change IsIntegral ℤ (zK ^ 8); rw [hzPow8]; exact isIntegral_one)⟩
  let zInvO : 𝓞 cyclotomicEightField := ⟨zInvK, IsIntegral.of_pow (n := 8) (by norm_num) (by
    change IsIntegral ℤ (zInvK ^ 8); rw [hinvPow8]; exact isIntegral_one)⟩
  Units.mkOfMulEqOne zO zInvO (NumberField.RingOfIntegers.ext (Subtype.ext hmulC))

/-- Coercing `zeta8` to $\mathbb{C}$ yields $\frac{1 + i}{\sqrt{2}}$. -/
@[simp, grind =] theorem coe_zeta8 :
    ((zeta8 : cyclotomicEightField) : ℂ) = (1 + Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  change (((zeta8 : 𝓞 cyclotomicEightField) : cyclotomicEightField) : ℂ) = _
  rw [zeta8]; rfl

/-- Coercing `zeta8` to $\mathbb{C}$ equals $\exp(2\pi i / 8)$. -/
theorem coe_zeta8_eq_exp :
    ((zeta8 : cyclotomicEightField) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 8) := by
  rw [coe_zeta8, show (2 : ℂ) * Real.pi * Complex.I / 8 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  push_cast; field_simp; rw [h2]

/-- `zeta8` is a primitive $8$-th root of unity in $\mathcal{O}_K^\times$. -/
theorem isPrimitiveRoot_zeta8 : IsPrimitiveRoot zeta8 8 := by
  rw [← IsPrimitiveRoot.coe_units_iff,
    ← IsPrimitiveRoot.map_iff_of_injective NumberField.RingOfIntegers.coe_injective,
    ← IsPrimitiveRoot.map_iff_of_injective cyclotomicEightField.val.injective]
  change IsPrimitiveRoot ((zeta8 : cyclotomicEightField) : ℂ) 8
  rw [coe_zeta8_eq_exp]
  simpa using Complex.isPrimitiveRoot_exp 8 (by norm_num)

/-- $\zeta_8^4 = -1$ in $\mathcal{O}_K^\times$. -/
@[simp] theorem zeta8_pow_four : zeta8 ^ 4 = -1 := by
  apply Units.ext; apply NumberField.RingOfIntegers.ext; apply Subtype.ext
  change ((zeta8 : cyclotomicEightField) : ℂ) ^ 4 = -1
  rw [coe_zeta8]
  have h2 := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  field_simp
  rw [show (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 by ring,
    show (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 by ring, Complex.I_sq]
  ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 by ring,
    h2, Complex.I_sq]
  norm_num

/-- $\zeta_8 + \zeta_8^{-1} = \sqrt{2}$ in $\mathcal{O}_K$. -/
theorem zeta8_add_inv_eq_sqrt2 :
    (zeta8 : 𝓞 cyclotomicEightField) + ((zeta8⁻¹ : (𝓞 cyclotomicEightField)ˣ) :
      𝓞 cyclotomicEightField) = sqrt2Int := by
  apply NumberField.RingOfIntegers.ext; apply Subtype.ext
  have hmul : ((zeta8 : cyclotomicEightField) : ℂ) *
      (((zeta8⁻¹ : (𝓞 cyclotomicEightField)ˣ) : cyclotomicEightField) : ℂ) = 1 := by
    have h1 : (zeta8 : 𝓞 cyclotomicEightField) * (zeta8⁻¹ : (𝓞 cyclotomicEightField)ˣ) = 1 :=
      Units.mul_inv zeta8
    exact congrArg (fun x : 𝓞 cyclotomicEightField ↦ ((x : cyclotomicEightField) : ℂ)) h1
  have hinv := eq_inv_of_mul_eq_one_right hmul
  change ((zeta8 : cyclotomicEightField) : ℂ) +
    (((zeta8⁻¹ : (𝓞 cyclotomicEightField)ˣ) : cyclotomicEightField) : ℂ) =
    ((sqrt2Int : cyclotomicEightField) : ℂ)
  rw [hinv, coe_zeta8, coe_sqrt2Int]
  have h2 := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  field_simp; rw [h2]; ring_nf; rw [Complex.I_sq]; ring

/-- The fundamental unit $\varepsilon_2 = 1 + \sqrt{2} \in \mathcal{O}_K^\times$. -/
noncomputable def eps2 : (𝓞 cyclotomicEightField)ˣ :=
  Units.mkOfMulEqOne (1 + sqrt2Int) (sqrt2Int - 1) (by linear_combination sqrt2Int_sq)

/-- Coercing `eps2` to $\mathbb{C}$ gives $1 + \sqrt{2}$. -/
@[simp, grind =] theorem coe_eps2 :
    ((eps2 : cyclotomicEightField) : ℂ) = 1 + ((Real.sqrt 2 : ℝ) : ℂ) := by
  change (((eps2 : 𝓞 cyclotomicEightField) : cyclotomicEightField) : ℂ) = _
  rw [eps2]; simp

/-- The fundamental relation $(\zeta_8 + 1)^2 = \zeta_8 \sqrt{2} \varepsilon_2$ in
$\mathcal{O}_K$. -/
theorem zeta8_add_one_sq :
    (zeta8 + 1 : 𝓞 cyclotomicEightField) ^ 2 =
      (zeta8 : 𝓞 cyclotomicEightField) * sqrt2Int * eps2 := by
  apply NumberField.RingOfIntegers.ext; apply Subtype.ext
  change (((zeta8 : cyclotomicEightField) : ℂ) + 1) ^ 2 =
    ((zeta8 : cyclotomicEightField) : ℂ) * ((sqrt2Int : cyclotomicEightField) : ℂ) *
      ((eps2 : cyclotomicEightField) : ℂ)
  rw [coe_zeta8, coe_sqrt2Int, coe_eps2]
  have h2 := sqrt2_sq_complex
  have hne := sqrt2_ne_zero_complex
  field_simp; ring_nf
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 *
    ((Real.sqrt 2 : ℝ) : ℂ) by ring, h2, Complex.I_sq]
  ring

/-! ### 4. Unit-norm subgroup, $2$-class group $\mathrm{Cl}_2(F)$, and biquadratic symbols -/

/-- The subgroup $E_K \cap N_{L_d/K}(L_d^\times) \le \mathcal{O}_K^\times$. -/
noncomputable def unitNormSubgroup (d : ℤ) : Subgroup (𝓞 cyclotomicEightField)ˣ :=
  (Units.map (Algebra.norm cyclotomicEightField :
    triquadraticField d →* cyclotomicEightField)).range.comap
    (Units.map (algebraMap (𝓞 cyclotomicEightField) cyclotomicEightField).toMonoidHom)

/-- Definitional expansion of `unitNormSubgroup`. -/
theorem unitNormSubgroup_def (d : ℤ) :
    unitNormSubgroup d =
      (Units.map (Algebra.norm cyclotomicEightField :
        triquadraticField d →* cyclotomicEightField)).range.comap
        (Units.map (algebraMap (𝓞 cyclotomicEightField) cyclotomicEightField).toMonoidHom) := by
  rw [unitNormSubgroup]

/-- Membership in `unitNormSubgroup d` in terms of `Algebra.norm` on $L_d$. -/
@[simp] theorem mem_unitNormSubgroup_iff (d : ℤ) (u : (𝓞 cyclotomicEightField)ˣ) :
    u ∈ unitNormSubgroup d ↔
      ∃ x : triquadraticField d,
        Algebra.norm cyclotomicEightField x = (u : cyclotomicEightField) := by
  rw [unitNormSubgroup_def, Subgroup.mem_comap, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨(x : triquadraticField d), congrArg Units.val hx⟩
  · rintro ⟨x, hx⟩
    have hne : Algebra.norm cyclotomicEightField x ≠ 0 := by
      rw [hx]; exact (Units.map (algebraMap (𝓞 cyclotomicEightField)
        cyclotomicEightField).toMonoidHom u).ne_zero
    have hx0 : x ≠ 0 := by rintro rfl; simp at hne
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩

/-- Every square of a unit of $\mathcal{O}_K$ is a norm from $L_d$ when $[L_d : K] = 2$. -/
theorem square_le_unitNormSubgroup {d : ℤ}
    (hdeg : Module.finrank cyclotomicEightField (triquadraticField d) = 2) :
    Subgroup.square (𝓞 cyclotomicEightField)ˣ ≤ unitNormSubgroup d := by
  intro u hu; obtain ⟨v, rfl⟩ := Subgroup.mem_square.mp hu
  rw [mem_unitNormSubgroup_iff]
  refine ⟨algebraMap cyclotomicEightField (triquadraticField d) (v : cyclotomicEightField), ?_⟩
  rw [Algebra.norm_algebraMap, hdeg, ← pow_two]; rfl

/-- The logarithmic unit-norm index $e_d = \log_2 [E_K : E_K \cap N_{L_d/K}(L_d^\times)]$. -/
noncomputable def unitNormIndex (d : ℤ) : ℕ :=
  Nat.log 2 (unitNormSubgroup d).index

/-- Definitional expansion of `unitNormIndex`. -/
theorem unitNormIndex_def (d : ℤ) :
    unitNormIndex d = Nat.log 2 (unitNormSubgroup d).index := by
  rw [unitNormIndex]

/-- The $2$-rank $r_2(d)$ of the class group of $L_d = \mathbb{Q}(\zeta_8, \sqrt{d})$. -/
noncomputable def twoRankTriquadratic (d : ℤ) : ℕ :=
  ClassGroup.twoRank (𝓞 (triquadraticField d))

/-- Definitional expansion of `twoRankTriquadratic`. -/
theorem twoRankTriquadratic_def (d : ℤ) :
    twoRankTriquadratic d = ClassGroup.twoRank (𝓞 (triquadraticField d)) := by
  rw [twoRankTriquadratic]

/-- $r_2(-d) = r_2(d)$. -/
@[simp] theorem twoRankTriquadratic_neg (d : ℤ) :
    twoRankTriquadratic (-d) = twoRankTriquadratic d := by
  rw [twoRankTriquadratic_def, twoRankTriquadratic_def, triquadraticField_neg]

/-- $r_2(2d) = r_2(d)$. -/
@[simp] theorem twoRankTriquadratic_two_mul (d : ℤ) :
    twoRankTriquadratic (2 * d) = twoRankTriquadratic d := by
  rw [twoRankTriquadratic_def, twoRankTriquadratic_def, triquadraticField_two_mul]

/-- The $2$-part $h_2(F) = 2^{v_2(h(F))}$ of the class number of a number field $F$. -/
noncomputable def twoClassNumber (F : Type*) [Field F] [NumberField F] : ℕ :=
  2 ^ padicValNat 2 (NumberField.classNumber F)

/-- Definitional expansion of `twoClassNumber`. -/
theorem twoClassNumber_def (F : Type*) [Field F] [NumberField F] :
    twoClassNumber F = 2 ^ padicValNat 2 (NumberField.classNumber F) := by
  rw [twoClassNumber]

/-- The $2$-class number $h_2(F)$ is strictly positive. -/
theorem twoClassNumber_pos (F : Type*) [Field F] [NumberField F] : 0 < twoClassNumber F := by
  rw [twoClassNumber_def]; positivity

/-- $h_2(F)$ divides $h(F)$. -/
theorem twoClassNumber_dvd_classNumber (F : Type*) [Field F] [NumberField F] :
    twoClassNumber F ∣ NumberField.classNumber F := by
  rw [twoClassNumber_def, Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 (NumberField.classNumber F)

/-- From $h(F) \cdot a = b$ ($a \ne 0$), $h_2(F) \cdot 2^{v_2(a)} = 2^{v_2(b)}$. -/
theorem twoClassNumber_mul_of_mul_eq (F : Type*) [Field F] [NumberField F] {a b : ℕ}
    (ha : a ≠ 0) (h : NumberField.classNumber F * a = b) :
    twoClassNumber F * 2 ^ padicValNat 2 a = 2 ^ padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [twoClassNumber_def, ← pow_add, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.padicValNat_def, ← Nat.multiplicity_mul (NumberField.classNumber_pos F).ne' ha, h]

/-- From $h(F_1) \cdot a = h(F_2) \cdot b$ ($a, b \ne 0$),
$h_2(F_1) \cdot 2^{v_2(a)} = h_2(F_2) \cdot 2^{v_2(b)}$. -/
theorem twoClassNumber_mul_eq_mul_of_mul_eq (F₁ F₂ : Type*) [Field F₁] [NumberField F₁]
    [Field F₂] [NumberField F₂] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : NumberField.classNumber F₁ * a = NumberField.classNumber F₂ * b) :
    twoClassNumber F₁ * 2 ^ padicValNat 2 a = twoClassNumber F₂ * 2 ^ padicValNat 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := twoClassNumber_mul_of_mul_eq F₁ ha h
  rw [Nat.padicValNat_def (n := NumberField.classNumber F₂ * b),
    Nat.multiplicity_mul (NumberField.classNumber_pos F₂).ne' hb,
    pow_add, ← Nat.padicValNat_def, ← Nat.padicValNat_def, ← twoClassNumber_def] at h1
  exact h1

/-- $h_2(F) = 1$ if and only if $h(F)$ is odd. -/
theorem twoClassNumber_eq_one_iff_odd_classNumber (F : Type*) [Field F] [NumberField F] :
    twoClassNumber F = 1 ↔ Odd (NumberField.classNumber F) := by
  have hne : NumberField.classNumber F ≠ 0 := (NumberField.classNumber_pos F).ne'
  rw [twoClassNumber_def, Nat.padicValNat_def]
  constructor
  · intro h
    have h0 : multiplicity 2 (NumberField.classNumber F) = 0 := by
      by_contra hne0
      have h2 : 2 ≤ 2 ^ multiplicity 2 (NumberField.classNumber F) :=
        le_self_pow₀ (by norm_num) hne0
      omega
    have hndvd : ¬ 2 ∣ NumberField.classNumber F := fun hdvd ↦ by
      have h1 : 1 ≤ multiplicity 2 (NumberField.classNumber F) :=
        (Nat.pow_dvd_iff_le_multiplicity (p := 2) (by norm_num) hne).mp (by simpa using hdvd)
      omega
    exact Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
  · intro hodd
    have hndvd : ¬ 2 ∣ NumberField.classNumber F := fun hdvd ↦
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
    rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero]

/-- The $2$-class group $\mathrm{Cl}_2(F)$ of a number field $F$, defined as the $2$-Sylow
($2$-primary) subgroup of the wide ideal class group `ClassGroup (𝓞 F)`. -/
def twoClassGroup (F : Type*) [Field F] : Subgroup (ClassGroup (𝓞 F)) where
  carrier := {c : ClassGroup (𝓞 F) | ∃ n : ℕ, c ^ (2 ^ n) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
    rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, pow_mul', hn, one_pow]⟩
  inv_mem' := fun ⟨n, hn⟩ ↦ ⟨n, by rw [inv_pow, hn, inv_one]⟩

/-- Membership in `twoClassGroup F`. -/
@[simp] theorem mem_twoClassGroup_iff (F : Type*) [Field F]
    (c : ClassGroup (𝓞 F)) : c ∈ twoClassGroup F ↔ ∃ n : ℕ, c ^ (2 ^ n) = 1 :=
  Iff.rfl

/-- `twoClassGroup F` is a $2$-group. -/
theorem isPGroup_twoClassGroup (F : Type*) [Field F] :
    IsPGroup 2 (twoClassGroup F) := by
  rw [isPGroup_iff_pow_pow_eq_one]
  rintro ⟨c, n, hn⟩
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- Every $2$-Sylow subgroup of `ClassGroup (𝓞 F)` equals `twoClassGroup F`. -/
theorem sylow_eq_twoClassGroup (F : Type*) [Field F]
    (P : Sylow 2 (ClassGroup (𝓞 F))) :
    (P : Subgroup (ClassGroup (𝓞 F))) = twoClassGroup F := by
  apply le_antisymm
  · intro c hc
    obtain ⟨k, hk⟩ := isPGroup_iff_pow_pow_eq_one.mp P.isPGroup ⟨c, hc⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · exact (isPGroup_twoClassGroup F).le_sylow_of_normal P

/-- The order of $\mathrm{Cl}_2(F)$ equals $h_2(F)$. -/
theorem card_twoClassGroup (F : Type*) [Field F] [NumberField F] :
    Nat.card (twoClassGroup F) = twoClassNumber F := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (ClassGroup (𝓞 F)) := default
  rw [← sylow_eq_twoClassGroup F P, P.card_eq_multiplicity, twoClassNumber_def,
    NumberField.classNumber, Fintype.card_eq_nat_card, Nat.factorization_def _ Nat.prime_two,
    Nat.padicValNat_def]

/-- The $2$-rank of $\mathrm{Cl}_2(F)$ equals `ClassGroup.twoRank (𝓞 F)`. -/
theorem twoRank_twoClassGroup (F : Type*) [Field F] [NumberField F] :
    TauCeti.twoRank (twoClassGroup F) = ClassGroup.twoRank (𝓞 F) := by
  have hcard : Nat.card (TauCeti.ElementaryTwoQuotient (twoClassGroup F)) =
      2 ^ ClassGroup.twoRank (𝓞 F) := by
    rw [TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      ← ClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank,
      ClassGroup.card_elementaryTwoQuotient_eq_card_twoTorsion]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, 1, by simpa using y.2⟩, Subtype.ext y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact TauCeti.twoRank_eq_of_card_elementaryTwoQuotient_eq_two_pow _ hcard

/-- The biquadratic residue symbol $\left(\frac{2}{p}\right)_4 \in \{1, -1\}$. -/
noncomputable def biquadResidueTwo (p : ℕ) : ℤ :=
  @ite ℤ (∃ x : ZMod p, x ^ 4 = 2) (Classical.propDecidable _) 1 (-1)

/-- Definitional expansion of `biquadResidueTwo`. -/
theorem biquadResidueTwo_def (p : ℕ) [Decidable (∃ x : ZMod p, x ^ 4 = 2)] :
    biquadResidueTwo p = if ∃ x : ZMod p, x ^ 4 = 2 then 1 else -1 := by
  rw [biquadResidueTwo]; congr 1

/-- $\left(\frac{2}{p}\right)_4 = 1$ if and only if $2$ is a fourth power modulo $p$. -/
@[simp] theorem biquadResidueTwo_eq_one_iff (p : ℕ) :
    biquadResidueTwo p = 1 ↔ ∃ x : ZMod p, x ^ 4 = 2 := by
  classical rw [biquadResidueTwo_def]; split_ifs with h <;> simp [h]

/-- $\left(\frac{2}{p}\right)_4 = -1$ if and only if $2$ is not a fourth power modulo $p$. -/
@[simp] theorem biquadResidueTwo_eq_neg_one_iff (p : ℕ) :
    biquadResidueTwo p = -1 ↔ ¬ ∃ x : ZMod p, x ^ 4 = 2 := by
  classical rw [biquadResidueTwo_def]; split_ifs with h <;> simp [h]

/-- $\left(\frac{2}{p}\right)_4 \in \{1, -1\}$. -/
theorem biquadResidueTwo_eq_one_or_neg_one (p : ℕ) :
    biquadResidueTwo p = 1 ∨ biquadResidueTwo p = -1 := by
  classical rw [biquadResidueTwo_def]; split_ifs <;> simp

/-- **Euler's criterion for $\left(\frac{2}{p}\right)_4$:** for a prime $p \equiv 1 \pmod 8$,
$\left(\frac{2}{p}\right)_4 \equiv 2^{(p - 1)/4} \pmod p$. -/
theorem biquadResidueTwo_cast_zmod {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) :
    (biquadResidueTwo p : ZMod p) = (2 : ZMod p) ^ ((p - 1) / 4) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have hcases : p = 1 ∨ p = 9 := by have := hp.two_le; omega
    rcases hcases with rfl | rfl
    · exact hp.ne_one rfl
    · exact absurd hp (by decide)
  have hdiv4 : 4 * ((p - 1) / 4) = p - 1 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (.inl hp8)
  have hy0 : y ≠ 0 := fun h0 ↦ h2ne (by rw [hy, h0, mul_zero])
  have hpow2 : ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 = 1 := by
    rw [← pow_mul, hy, ← pow_two, ← pow_mul, show 2 * (((p - 1) / 4) * 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have hiff : (2 : ZMod p) ^ ((p - 1) / 4) = 1 ↔ ∃ x : ZMod p, x ^ 4 = 2 := by
    constructor
    · intro hpow1
      let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
      have hu : u ^ ((p - 1) / 4) = 1 := Units.ext (by simpa [u] using hpow1)
      obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, orderOf g = Nat.card (ZMod p)ˣ :=
        IsCyclic.exists_ofOrder_eq_natCard
      have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [Nat.card_zpowers, hg])
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top u)
      have hgm : g ^ (m * (((p - 1) / 4 : ℕ) : ℤ)) = 1 := by
        rw [zpow_mul, hm, zpow_natCast, hu]
      have hord_dvd := orderOf_dvd_iff_zpow_eq_one.mpr hgm
      have hord : orderOf g = p - 1 := by
        rw [hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have hdiv4' : ((p - 1 : ℕ) : ℤ) = 4 * (((p - 1) / 4 : ℕ) : ℤ) := by exact_mod_cast hdiv4.symm
      rw [hord, hdiv4'] at hord_dvd
      obtain ⟨k, rfl⟩ : (4 : ℤ) ∣ m :=
        Int.dvd_of_mul_dvd_mul_right (by omega : (((p - 1) / 4 : ℕ) : ℤ) ≠ 0) hord_dvd
      refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_⟩
      have hu4 : (g ^ k) ^ 4 = u := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, show ((4 : ℕ) : ℤ) = 4 from rfl, hm]
      exact congrArg Units.val hu4
    · rintro ⟨x, hx⟩
      have hx0 : x ≠ 0 := fun h0 ↦ h2ne (by rw [← hx, h0, zero_pow (by norm_num)])
      rw [← hx, ← pow_mul, hdiv4]
      exact ZMod.pow_card_sub_one_eq_one hx0
  by_cases h4 : ∃ x : ZMod p, x ^ 4 = 2
  · rw [(biquadResidueTwo_eq_one_iff p).mpr h4, Int.cast_one, (hiff.mpr h4).symm]
  · rw [(biquadResidueTwo_eq_neg_one_iff p).mpr h4, Int.cast_neg, Int.cast_one]
    rcases sq_eq_one_iff.mp hpow2 with h1 | hm1
    · exact absurd (hiff.mp h1) h4
    · exact hm1.symm

/-- The complementary biquadratic residue symbol $\left(\frac{p}{2}\right)_4 = (-1)^{(p - 1)/8}
\in \{1, -1\}$. -/
def biquadResidueAtTwo (p : ℕ) : ℤ :=
  (-1) ^ ((p - 1) / 8)

/-- Definitional expansion of `biquadResidueAtTwo`. -/
theorem biquadResidueAtTwo_def (p : ℕ) :
    biquadResidueAtTwo p = (-1) ^ ((p - 1) / 8) := by
  rw [biquadResidueAtTwo]

/-- $\left(\frac{p}{2}\right)_4 \in \{1, -1\}$. -/
theorem biquadResidueAtTwo_eq_one_or_neg_one (p : ℕ) :
    biquadResidueAtTwo p = 1 ∨ biquadResidueAtTwo p = -1 := by
  rw [biquadResidueAtTwo_def]
  rcases Nat.even_or_odd ((p - 1) / 8) with h | h
  · exact .inl (_root_.Even.neg_one_pow h)
  · exact .inr (_root_.Odd.neg_one_pow h)

/-- For $p \equiv 1 \pmod 8$, $\left(\frac{p}{2}\right)_4 = 1$ iff $p \equiv 1 \pmod{16}$. -/
theorem biquadResidueAtTwo_eq_one_iff_mod_sixteen {p : ℕ} (hp8 : p % 8 = 1) :
    biquadResidueAtTwo p = 1 ↔ p % 16 = 1 := by
  rw [biquadResidueAtTwo_def]
  rcases Nat.even_or_odd ((p - 1) / 8) with hev | hodd
  · rw [_root_.Even.neg_one_pow hev]
    obtain ⟨k, hk⟩ := hev
    simp [show p % 16 = 1 by omega]
  · rw [_root_.Odd.neg_one_pow hodd]
    obtain ⟨k, hk⟩ := hodd
    simp [show p % 16 = 9 by omega]

/-- For $p \equiv 1 \pmod 8$, $\left(\frac{p}{2}\right)_4 = -1$ iff $p \equiv 9 \pmod{16}$. -/
theorem biquadResidueAtTwo_eq_neg_one_iff_mod_sixteen {p : ℕ} (hp8 : p % 8 = 1) :
    biquadResidueAtTwo p = -1 ↔ p % 16 = 9 := by
  rcases biquadResidueAtTwo_eq_one_or_neg_one p with h | h <;>
    have h1 := biquadResidueAtTwo_eq_one_iff_mod_sixteen hp8 <;> omega

end Papers.arxiv_1905_01225
