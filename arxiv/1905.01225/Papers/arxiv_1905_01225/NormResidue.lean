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

public import PaperLib.NumberTheory.HilbertSymbol.TameSymbol
public import PaperLib.RingTheory.Ideal.FractionalIdeal.Norm
public import Papers.arxiv_1905_01225.Discriminant
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.Norm.Units

import PaperLib.NumberTheory.RamificationInertia.PrimeSplitting
import Mathlib.Algebra.Field.Shrink
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import TauCeti.NumberTheory.HilbertSymbol.ExtensionNorm
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Norm
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.Transport
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Section 3 Quadratic Norm Residue Symbol and Section 4 Symbol Lemmas

Formalizes Section 3 (definition of the quadratic norm residue symbol and Properties 1–6) and
Section 4 foundational norm-residue lemmas (Lemmas 4.1, 4.2, 4.3, and Remark 4.7) of
Azizi–Chems-Eddin–Zekhnini (`arXiv:1905.01225v4`).

## Main declarations

- `Papers.arxiv_1905_01225.quadNormResidue`, `Papers.arxiv_1905_01225.quadNormResidueReal`,
  `Papers.arxiv_1905_01225.quadResidueSymbol`: Section 3 norm residue and residue symbols.
- `Papers.arxiv_1905_01225.quadNormResidue_mul_left`, `quadNormResidue_mul_right`,
  `quadNormResidue_comm`, `quadNormResidueReal_mul_left`, `quadNormResidueReal_mul_right`,
  `quadNormResidueReal_comm`, `quadNormResidueReal_one_left`, `quadNormResidueReal_one_right`,
  `quadNormResidue_of_valuation_two_eq_one`, `quadNormResidue_eq_one_of_valuation_two_eq_one`,
  `quadNormResidue_of_unramified`, `quadNormResidue_eq_one_of_unramified_of_val_eq_one`,
  `prod_quadNormResidue_eq_one`, `prod_primesOver_quadNormResidue_eq_norm`:
  Section 3 Properties 1–6.
- `Papers.arxiv_1905_01225.exists_norm_eq_iff_forall_ramified_quadNormResidue_eq_one`,
  `mem_unitNormSubgroup_iff_forall_ramifiedSupport`, `mem_unitNormSubgroup_prime_iff`: Lemma 4.1.
- `Papers.arxiv_1905_01225.quadNormResidue_unit_d_eq_prime`,
  `prod_ramifiedSupport_quadNormResidue_unit_eq_one`: Lemma 4.2.
- `Papers.arxiv_1905_01225.quadNormResidue_of_mod_eight_eq_three`,
  `quadNormResidue_of_mod_eight_eq_five`, `quadNormResidue_of_mod_eight_eq_seven`: Lemma 4.3.
- `Papers.arxiv_1905_01225.coe_quadNormResidue_zeta8_prime_of_mod_eight_eq_one`,
  `coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo`,
  `coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one`: Remark 4.7.

## Source correspondence

- `main.tex` (`arXiv:1905.01225v4`): Section 3 (,
  lines 230–264), Lemma 4.1 (lines 269–272), Lemma 4.2 (,
  lines 282–287), Lemma 4.3 (, lines 299–310), Remark 4.7
  (, lines 394–406).
-/

public section

namespace Papers.arxiv_1905_01225

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
  NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors AdicCompletionIntegers AdicCompletionExtension TensorProduct

/-! ### 1. Unit embeddings and Section 3 definitions -/

/-- Canonical embedding of integral units $\mathcal{O}_k^\times \to k^\times$. -/
noncomputable def ringOfIntegersUnit {k : Type*} [Field k] : (𝓞 k)ˣ →* kˣ :=
  Units.map (algebraMap (𝓞 k) k).toMonoidHom

/-- Definitional expansion of `ringOfIntegersUnit`. -/
theorem ringOfIntegersUnit_def {k : Type*} [Field k] :
    ringOfIntegersUnit (k := k) = Units.map (algebraMap (𝓞 k) k).toMonoidHom := by rfl

/-- Coercing `ringOfIntegersUnit u` to $k$ agrees with coercing $u \in \mathcal{O}_k^\times$. -/
@[simp] theorem coe_ringOfIntegersUnit {k : Type*} [Field k] (u : (𝓞 k)ˣ) :
    ((ringOfIntegersUnit u : kˣ) : k) = ((u : 𝓞 k) : k) := by rfl

/-- Nonzero integer $d \in \mathbb{Z}$ viewed as a unit in a characteristic-zero field $k$. -/
noncomputable def intUnit (k : Type*) [Field k] [CharZero k] (d : ℤ) (hd : d ≠ 0) : kˣ :=
  Units.mk0 (d : k) (Int.cast_ne_zero.mpr hd)

/-- Definitional expansion of `intUnit`. -/
theorem intUnit_def (k : Type*) [Field k] [CharZero k] (d : ℤ) (hd : d ≠ 0) :
    intUnit k d hd = Units.mk0 (d : k) (Int.cast_ne_zero.mpr hd) := by rfl

/-- Coercing `intUnit k d hd` to $k$ gives `(d : k)`. -/
@[simp] theorem coe_intUnit (k : Type*) [Field k] [CharZero k] (d : ℤ) (hd : d ≠ 0) :
    ((intUnit k d hd : kˣ) : k) = (d : k) := by rfl

/-- Nonzero natural number $n \in \mathbb{N}$ viewed as a unit in a characteristic-zero field. -/
noncomputable def natUnit (k : Type*) [Field k] [CharZero k] (n : ℕ) (hn : n ≠ 0) : kˣ :=
  Units.mk0 (n : k) (Nat.cast_ne_zero.mpr hn)

/-- Definitional expansion of `natUnit`. -/
theorem natUnit_def (k : Type*) [Field k] [CharZero k] (n : ℕ) (hn : n ≠ 0) :
    natUnit k n hn = Units.mk0 (n : k) (Nat.cast_ne_zero.mpr hn) := by rfl

/-- Coercing `natUnit k n hn` to $k$ gives `(n : k)`. -/
@[simp] theorem coe_natUnit (k : Type*) [Field k] [CharZero k] (n : ℕ) (hn : n ≠ 0) :
    ((natUnit k n hn : kˣ) : k) = (n : k) := by rfl

/-- The **quadratic norm residue symbol** $\left(\frac{\alpha, \beta}{\mathfrak{p}}\right) \in
\{\pm 1\}$ at a finite prime $\mathfrak{p}$ of a number field $k$. -/
noncomputable def quadNormResidue {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) : ℤˣ :=
  TauCeti.hilbertSymbol (v.unitAtFinitePlace α) (v.unitAtFinitePlace β)

/-- Definitional expansion of `quadNormResidue`. -/
theorem quadNormResidue_def {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) :
    quadNormResidue v α β =
      TauCeti.hilbertSymbol (v.unitAtFinitePlace α) (v.unitAtFinitePlace β) := by rfl

/-- Solvability characterization of `quadNormResidue v α β = 1` in the completion $k_v$. -/
theorem quadNormResidue_eq_one_iff {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) :
    quadNormResidue v α β = 1 ↔ ∃ x y : v.adicCompletion k,
      algebraMap k (v.adicCompletion k) (β : k) =
        x ^ 2 - algebraMap k (v.adicCompletion k) (α : k) * y ^ 2 := by
  rw [quadNormResidue_def, TauCeti.hilbertSymbol_eq_one_iff]; simp only [unitAtFinitePlace_apply]

/-- Non-solvability characterization of `quadNormResidue v α β = -1` in $k_v$. -/
theorem quadNormResidue_eq_neg_one_iff {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) :
    quadNormResidue v α β = -1 ↔ ¬ ∃ x y : v.adicCompletion k,
      algebraMap k (v.adicCompletion k) (β : k) =
        x ^ 2 - algebraMap k (v.adicCompletion k) (α : k) * y ^ 2 := by
  rw [quadNormResidue_def, TauCeti.hilbertSymbol_eq_neg_one_iff]
  simp only [unitAtFinitePlace_apply]

/-- The **quadratic norm residue symbol** $\left(\frac{\alpha, \beta}{w}\right) \in \{\pm 1\}$ at
a real infinite place $w$ of a field $k$. -/
noncomputable def quadNormResidueReal {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α β : kˣ) : ℤˣ :=
  TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w α) (TauCeti.unitAtRealPlace w β)

/-- Definitional expansion of `quadNormResidueReal`. -/
theorem quadNormResidueReal_def {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α β : kˣ) :
    quadNormResidueReal w α β =
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w α) (TauCeti.unitAtRealPlace w β) := by rfl

/-- The **quadratic residue character** $\left(\frac{\beta}{\mathfrak{p}}\right) \in \{\pm 1\}$ at
a finite prime $\mathfrak{p}$ ($+1$ if $\beta \in (k_{\mathfrak{p}}^\times)^2$, else $-1$). -/
noncomputable def quadResidueSymbol {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (β : kˣ) : ℤˣ :=
  @ite ℤˣ (IsSquare (v.unitAtFinitePlace β)) (Classical.propDecidable _) 1 (-1)

/-- Definitional expansion of `quadResidueSymbol`. -/
theorem quadResidueSymbol_def {k : Type*} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))
    (β : kˣ) [Decidable (IsSquare (v.unitAtFinitePlace β))] :
    quadResidueSymbol v β = if IsSquare (v.unitAtFinitePlace β) then 1 else -1 := by
  rw [quadResidueSymbol]; congr 1

/-- `quadResidueSymbol v β = 1` if and only if $\beta$ is a square in $k_v^\times$. -/
@[simp] theorem quadResidueSymbol_eq_one_iff {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (β : kˣ) :
    quadResidueSymbol v β = 1 ↔ IsSquare (v.unitAtFinitePlace β) := by
  classical rw [quadResidueSymbol_def]; split_ifs with h <;> simp [h]

/-- `quadResidueSymbol v β = -1` if and only if $\beta$ is not a square in $k_v^\times$. -/
@[simp] theorem quadResidueSymbol_eq_neg_one_iff {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (β : kˣ) :
    quadResidueSymbol v β = -1 ↔ ¬ IsSquare (v.unitAtFinitePlace β) := by
  classical rw [quadResidueSymbol_def]; split_ifs with h <;> simp [h]

/-! ### 2. Properties 1–5 of the quadratic norm residue symbol -/

/-- Left multiplicativity: $(\alpha_1 \alpha_2, \beta)_{\mathfrak{p}} =
(\alpha_1, \beta)_{\mathfrak{p}} (\alpha_2, \beta)_{\mathfrak{p}}$. -/
theorem quadNormResidue_mul_left {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α₁ α₂ β : kˣ) :
    quadNormResidue v (α₁ * α₂) β = quadNormResidue v α₁ β * quadNormResidue v α₂ β := by
  rw [quadNormResidue_def, map_mul]; exact TauCeti.hilbertSymbol_mul_left_adicCompletion v _ _ _

/-- Symmetry: $(\alpha, \beta)_{\mathfrak{p}} = (\beta, \alpha)_{\mathfrak{p}}$. -/
theorem quadNormResidue_comm {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) : quadNormResidue v α β = quadNormResidue v β α := by
  have : CharZero (v.adicCompletion k) :=
    charZero_of_injective_algebraMap (algebraMap k (v.adicCompletion k)).injective
  let _ : Invertible (2 : v.adicCompletion k) := invertibleOfNonzero two_ne_zero
  exact TauCeti.hilbertSymbol_comm _ _

/-- Right multiplicativity: $(\alpha, \beta_1 \beta_2)_{\mathfrak{p}} =
(\alpha, \beta_1)_{\mathfrak{p}} (\alpha, \beta_2)_{\mathfrak{p}}$. -/
theorem quadNormResidue_mul_right {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β₁ β₂ : kˣ) :
    quadNormResidue v α (β₁ * β₂) = quadNormResidue v α β₁ * quadNormResidue v α β₂ := by
  rw [quadNormResidue_comm, quadNormResidue_mul_left, quadNormResidue_comm v β₁,
    quadNormResidue_comm v β₂]

/-- Left triviality at $1$: $\left(\frac{1, \beta}{v}\right) = 1$. -/
@[simp] theorem quadNormResidue_one_left {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (β : kˣ) : quadNormResidue v 1 β = 1 := by
  have : CharZero (v.adicCompletion k) :=
    charZero_of_injective_algebraMap (algebraMap k (v.adicCompletion k)).injective
  let _ : Invertible (2 : v.adicCompletion k) := invertibleOfNonzero two_ne_zero
  rw [quadNormResidue_def, map_one, TauCeti.hilbertSymbol_one_left]

/-- Right triviality at $1$: $\left(\frac{\alpha, 1}{v}\right) = 1$. -/
@[simp] theorem quadNormResidue_one_right {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α : kˣ) : quadNormResidue v α 1 = 1 := by
  rw [quadNormResidue_def, map_one, TauCeti.hilbertSymbol_one_right]

/-- Natural-power law in the left argument of `quadNormResidue`. -/
theorem quadNormResidue_pow_left {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) (n : ℕ) :
    quadNormResidue v (α ^ n) β = quadNormResidue v α β ^ n :=
  (MonoidHom.mk' (fun x ↦ quadNormResidue v x β)
    (fun x y ↦ quadNormResidue_mul_left v x y β)).map_pow α n

/-- Integer-power law in the left argument of `quadNormResidue`. -/
theorem quadNormResidue_zpow_left {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (α β : kˣ) (n : ℤ) :
    quadNormResidue v (α ^ n) β = quadNormResidue v α β ^ n :=
  (MonoidHom.mk' (fun x ↦ quadNormResidue v x β)
    (fun x y ↦ quadNormResidue_mul_left v x y β)).map_zpow α n

/-- Left multiplicativity at a real place: $(\alpha_1 \alpha_2, \beta)_w =
(\alpha_1, \beta)_w (\alpha_2, \beta)_w$. -/
theorem quadNormResidueReal_mul_left {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α₁ α₂ β : kˣ) :
    quadNormResidueReal w (α₁ * α₂) β =
      quadNormResidueReal w α₁ β * quadNormResidueReal w α₂ β := by
  rw [quadNormResidueReal_def, map_mul, TauCeti.hilbertSymbol_real_mul_left]; rfl

/-- Symmetry at a real place: $(\alpha, \beta)_w = (\beta, \alpha)_w$. -/
theorem quadNormResidueReal_comm {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α β : kˣ) :
    quadNormResidueReal w α β = quadNormResidueReal w β α := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  exact TauCeti.hilbertSymbol_comm _ _

/-- Right multiplicativity at a real place: $(\alpha, \beta_1 \beta_2)_w =
(\alpha, \beta_1)_w (\alpha, \beta_2)_w$. -/
theorem quadNormResidueReal_mul_right {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α β₁ β₂ : kˣ) :
    quadNormResidueReal w α (β₁ * β₂) =
      quadNormResidueReal w α β₁ * quadNormResidueReal w α β₂ := by
  rw [quadNormResidueReal_def, map_mul, TauCeti.hilbertSymbol_real_mul_right]; rfl

/-- Left triviality at $1$ at a real place: $\left(\frac{1, \beta}{w}\right) = 1$. -/
@[simp] theorem quadNormResidueReal_one_left {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (β : kˣ) : quadNormResidueReal w 1 β = 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [quadNormResidueReal_def, map_one, TauCeti.hilbertSymbol_one_left]

/-- Right triviality at $1$ at a real place: $\left(\frac{\alpha, 1}{w}\right) = 1$. -/
@[simp] theorem quadNormResidueReal_one_right {k : Type*} [Field k]
    (w : {w : InfinitePlace k // w.IsReal}) (α : kˣ) : quadNormResidueReal w α 1 = 1 := by
  rw [quadNormResidueReal_def, map_one, TauCeti.hilbertSymbol_one_right]

/-- At an odd-residue finite place $v$, a $v$-adic unit $\beta$ is a local square if and only if
its image in the residue field of $\mathcal{O}_{k, v}$ is a square. -/
theorem quadResidueSymbol_eq_one_iff_isSquare_residue {k : Type*} [Field k] [NumberField k]
    {v : HeightOneSpectrum (𝓞 k)} (h2 : v.valuation k 2 = 1) {β : kˣ}
    {u : (v.adicCompletionIntegers k)ˣ}
    (hu : Units.map (algebraMap (v.adicCompletionIntegers k) (v.adicCompletion k) :
      v.adicCompletionIntegers k →* v.adicCompletion k) u = v.unitAtFinitePlace β) :
    quadResidueSymbol v β = 1 ↔
      IsSquare (IsLocalRing.residue (v.adicCompletionIntegers k)
        (u : v.adicCompletionIntegers k)) := by
  let R := v.adicCompletionIntegers k; let Kv := v.adicCompletion k
  let ι : R →* Kv := algebraMap R Kv
  rw [quadResidueSymbol_eq_one_iff, ← hu]; constructor
  · rintro ⟨w, hw⟩
    have hsq : TauCeti.dvrAddVal R (w * w) = 0 := by rw [← hw, TauCeti.dvrAddVal_units_map]
    have hval0 : TauCeti.dvrAddVal R w = 0 := by rw [TauCeti.dvrAddVal_mul] at hsq; omega
    obtain ⟨w₀, rfl⟩ := (TauCeti.dvrAddVal_eq_zero_iff_mem_range_units_map R w).mp hval0
    exact ⟨IsLocalRing.residue R (w₀ : R), by
      rw [show u = w₀ * w₀ from Units.map_injective (IsFractionRing.injective R Kv)
        (by simpa [map_mul] using hw), Units.val_mul, map_mul]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t₂, ht₂, ht₂_val⟩ := v.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one h2
    have h2_unit : IsUnit (2 : R) :=
      (show t₂ = 2 from Subtype.ext (by rw [ht₂_val, map_ofNat]; norm_cast)) ▸ ht₂
    obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective s
    have hx₀ : IsUnit x₀ := (IsLocalRing.residue_ne_zero_iff_isUnit x₀).mp fun h0 ↦
      (u.isUnit.map (IsLocalRing.residue R)).ne_zero (by simp [h0] at hs)
    obtain ⟨x, hx, -⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
      (n := 2) h2_unit hx₀ (by simpa [sq] using hs.symm)
    have hx_unit : IsUnit x := IsUnit.of_mul_eq_one (x * (u⁻¹ : Rˣ))
      (by rw [← mul_assoc, ← sq, hx]; exact Units.mul_inv u)
    exact ⟨Units.map ι hx_unit.unit, Units.ext (by
      change (u : Kv) = (x : Kv) * (x : Kv)
      simpa [sq] using congrArg (Subtype.val : R → Kv) hx.symm)⟩

/-- At an odd-residue finite place $v$, $b \notin \mathfrak{p}_v$ satisfies
$\left(\frac{b}{v}\right) = 1 \iff b \bmod \mathfrak{p}_v \in (\mathcal{O}_k/\mathfrak{p}_v)^2$. -/
theorem quadResidueSymbol_eq_one_iff_isSquare_quotient {k : Type*} [Field k] [NumberField k]
    {v : HeightOneSpectrum (𝓞 k)} (h2 : v.valuation k 2 = 1) {b : 𝓞 k} (hb : b ∉ v.asIdeal)
    (hb0 : algebraMap (𝓞 k) k b ≠ 0) :
    quadResidueSymbol v (Units.mk0 (algebraMap (𝓞 k) k b) hb0) = 1 ↔
      IsSquare (Ideal.Quotient.mk v.asIdeal b) := by
  let R := v.adicCompletionIntegers k; let Kv := v.adicCompletion k
  let ι : R →* Kv := algebraMap R Kv; let β : kˣ := Units.mk0 (algebraMap (𝓞 k) k b) hb0
  let b_int : R := algebraMap (𝓞 k) R b
  have hb_coe : (b_int : Kv) = (v.unitAtFinitePlace β : Kv) := by
    rw [unitAtFinitePlace_apply, Units.val_mk0]
    exact (IsScalarTower.algebraMap_apply (𝓞 k) k Kv b).symm
  have hb_unit : IsUnit b_int := (adicCompletionIntegers.isUnit_iff_valued_eq_one (K := k)
    (v := v)).mpr (by rw [hb_coe, v.valued_unitAtFinitePlace, Units.val_mk0,
      v.valuation_eq_one_iff_notMem.mpr hb])
  rw [quadResidueSymbol_eq_one_iff_isSquare_residue h2
    (Units.ext hb_coe : Units.map ι hb_unit.unit = v.unitAtFinitePlace β)]
  let e : (𝓞 k ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField R :=
    v.residueFieldEquivAdicCompletionIntegers (K := k)
  rw [show IsLocalRing.residue R (hb_unit.unit : R) = e (Ideal.Quotient.mk v.asIdeal b) by
    rw [IsUnit.unit_spec]; exact (v.residueFieldEquivAdicCompletionIntegers_apply_mk b).symm]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, by rw [← map_mul, ← hc, e.symm_apply_apply]⟩,
    fun ⟨c, hc⟩ ↦ ⟨e c, by rw [← map_mul, ← hc]⟩⟩

/-- Odd-residue exponent formula: when $2$ and $\beta$ are $v$-adic units,
$\left(\frac{\alpha, \beta}{v}\right) = \left(\frac{\beta}{v}\right)^{v(\alpha)}$. -/
theorem quadNormResidue_of_valuation_two_eq_one {k : Type*} [Field k] [NumberField k]
    {v : HeightOneSpectrum (𝓞 k)} (h2 : v.valuation k 2 = 1) {β : kˣ}
    (hβ : v.valuation k (β : k) = 1) (α : kˣ) :
    quadNormResidue v α β = quadResidueSymbol v β ^
      TauCeti.dvrAddVal (v.adicCompletionIntegers k) (v.unitAtFinitePlace α) := by
  let R := v.adicCompletionIntegers k; let Kv := v.adicCompletion k
  let ι : R →* Kv := algebraMap R Kv
  have : CharZero Kv := charZero_of_injective_algebraMap (algebraMap k Kv).injective
  let _ : Invertible (2 : Kv) := invertibleOfNonzero two_ne_zero
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R Kv ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R Kv)).mpr hϖ.ne_zero
  let π : Kvˣ := Units.mk0 (algebraMap R Kv ϖ) hπ
  obtain ⟨e, u, hα_smul⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    hϖ (v.unitAtFinitePlace α).ne_zero
  have hα_eq : v.unitAtFinitePlace α = Units.map ι u * π ^ e :=
    Units.ext (by dsimp only [Kv, ι, π]; simpa [Units.smul_def, Algebra.smul_def] using hα_smul)
  have hβ_val : Valued.v (v.unitAtFinitePlace β : Kv) = 1 := by rwa [v.valued_unitAtFinitePlace]
  have hu_val : Valued.v (Units.map ι u : Kv) = 1 :=
    (adicCompletionIntegers.isUnit_iff_valued_eq_one (K := k) (v := v)).mp u.isUnit
  have hhom : TauCeti.hilbertSymbol (π ^ e) (v.unitAtFinitePlace β) =
      TauCeti.hilbertSymbol π (v.unitAtFinitePlace β) ^ e := (MonoidHom.mk'
    (fun y ↦ TauCeti.hilbertSymbol y (v.unitAtFinitePlace β))
    (fun y₁ y₂ ↦ TauCeti.hilbertSymbol_mul_left_adicCompletion v y₁ y₂ _)).map_zpow π e
  rw [quadNormResidue_def, TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ u e hα_eq, hα_eq,
    TauCeti.hilbertSymbol_mul_left_adicCompletion,
    TauCeti.hilbertSymbol_eq_one_of_valued_eq_one h2 hu_val hβ_val, one_mul, hhom]; congr 1
  by_cases hsq : IsSquare (v.unitAtFinitePlace β)
  · rw [(quadResidueSymbol_eq_one_iff v β).mpr hsq,
      TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ hsq]
  · rw [(quadResidueSymbol_eq_neg_one_iff v β).mpr hsq]
    let w : Rˣ := ((adicCompletionIntegers.isUnit_iff_valued_eq_one (K := k) (v := v)).mpr
      hβ_val : IsUnit (⟨v.unitAtFinitePlace β,
        (mem_adicCompletionIntegers _ k v).mpr hβ_val.le⟩ : R)).unit
    have hw_map : Units.map ι w = v.unitAtFinitePlace β := Units.ext rfl
    have hres_nsq : ¬ IsSquare (IsLocalRing.residue R (w : R)) := fun hr ↦ hsq
      ((quadResidueSymbol_eq_one_iff v β).mp
        ((quadResidueSymbol_eq_one_iff_isSquare_residue h2 hw_map).mpr hr))
    rw [TauCeti.hilbertSymbol_comm]
    refine TauCeti.hilbertSymbol_eq_neg_one_of_not_isSquare_tameSymbol (R := R) ?_
    rw [← hw_map, TauCeti.tameSymbol_unit_irreducible R Kv w hϖ hπ]
    exact fun ⟨c, hc⟩ ↦ hres_nsq ⟨(c : IsLocalRing.ResidueField R), congrArg Units.val hc⟩

/-- Triviality at odd unramified units: if $2$, $\beta$, and $\alpha$ are $v$-adic units, then
$\left(\frac{\alpha, \beta}{v}\right) = 1$. -/
theorem quadNormResidue_eq_one_of_valuation_two_eq_one {k : Type*} [Field k] [NumberField k]
    {v : HeightOneSpectrum (𝓞 k)} (h2 : v.valuation k 2 = 1) {α β : kˣ}
    (hα : v.valuation k (α : k) = 1) (hβ : v.valuation k (β : k) = 1) :
    quadNormResidue v α β = 1 :=
  TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one h2 hα hβ

private lemma dvrAddVal_eq_neg_log_valued {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (x : (v.adicCompletion k)ˣ) :
    TauCeti.dvrAddVal (v.adicCompletionIntegers k) x =
      -WithZero.log (Valued.v (x : v.adicCompletion k)) := by
  let R := v.adicCompletionIntegers k; let Kv := v.adicCompletion k
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R Kv ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R Kv)).mpr hϖ.ne_zero
  obtain ⟨e, u, hx_smul⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ x.ne_zero
  have hx_eq : x = Units.map (algebraMap R Kv : R →* Kv) u *
      Units.mk0 (algebraMap R Kv ϖ) hπ ^ e :=
    Units.ext (by dsimp only [Kv]; simpa [Units.smul_def, Algebra.smul_def] using hx_smul)
  have hu_val : Valued.v (Units.map (algebraMap R Kv : R →* Kv) u : Kv) = 1 :=
    (adicCompletionIntegers.isUnit_iff_valued_eq_one (K := k) (v := v)).mp u.isUnit
  have hval_eq : Valued.v (x : Kv) = WithZero.exp (-e) := by
    rw [hx_eq, Units.val_mul, map_mul, hu_val, one_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
      Units.val_mk0, v.valued_algebraMap_eq_exp_neg_one_of_irreducible hϖ, ← WithZero.exp_zsmul,
      smul_eq_mul, mul_neg_one]
  rw [TauCeti.dvrAddVal_eq_of_irreducible R hϖ hπ u e hx_eq, hval_eq, WithZero.log_exp, neg_neg]

private lemma toAdd_normalizedValuation_eq_dvrAddVal {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (x : (v.adicCompletion k)ˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion k) x).toAdd =
      TauCeti.dvrAddVal (v.adicCompletionIntegers k) x := by
  let Kv := v.adicCompletion k
  have hcoe : WithZero.exp (TauCeti.normalizedValuation Kv x).toAdd =
      WithZero.exp (-WithZero.log (Valued.v (x : Kv))) := by
    change ((TauCeti.normalizedValuation Kv x : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) = _
    rw [← TauCeti.normalizedValuationWithZero_coe, v.normalizedValuationWithZero_adicCompletion]
    conv_rhs => rw [WithZero.exp_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr x.ne_zero)]
  exact (WithZero.exp_injective hcoe).trans (dvrAddVal_eq_neg_log_valued v x).symm

private lemma exists_unique_unramified_over_of_not_isSquare
    {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {v : HeightOneSpectrum (𝓞 k)} {β : kˣ} {θ : L}
    (hθ_sq : θ ^ 2 = algebraMap k L (β : k)) (hgen : IntermediateField.adjoin k {θ} = ⊤)
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport k L)
    (hsq : ¬ IsSquare (v.unitAtFinitePlace β)) :
    θ ∉ Set.range (algebraMap k L) ∧ Module.finrank k L = 2 ∧
      ∃ w₀ : HeightOneSpectrum (𝓞 L), ∃ _ : w₀.asIdeal.LiesOver v.asIdeal,
        (∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal → w = w₀) ∧
        Algebra.IsUnramifiedAt (𝓞 k) w₀.asIdeal ∧
        Module.finrank (v.adicCompletion k) (w₀.adicCompletion L) = 2 ∧
        w₀.asIdeal.inertiaDeg (𝓞 k) = 2 := by
  classical
  have hβ_nsq : ¬ IsSquare (β : k) := fun ⟨c, hc⟩ ↦ hsq
    ⟨v.unitAtFinitePlace (Units.mk0 c fun h0 ↦ β.ne_zero (by simp [h0] at hc)),
      Units.ext (by rw [Units.val_mul, unitAtFinitePlace_apply, unitAtFinitePlace_apply,
        Units.val_mk0, ← map_mul, ← hc])⟩
  have hθ_notMem : θ ∉ Set.range (algebraMap k L) := fun ⟨c, hc⟩ ↦
    hβ_nsq ⟨c, (algebraMap k L).injective (by rw [map_mul, ← sq, hc, hθ_sq])⟩
  have hdim2 : Module.finrank k L = 2 := by
    rw [← IntermediateField.finrank_top', ← hgen]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hθ_sq hβ_nsq
  have hsplit : ∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Module.finrank (v.adicCompletion k) (w.1.adicCompletion L) ≠ 1 := fun w hw1 ↦ by
    let _ : w.1.asIdeal.LiesOver v.asIdeal := w.2
    obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hw1).2
      (algebraMap L (w.1.adicCompletion L) θ)
    have hy_sq : y ^ 2 = (v.unitAtFinitePlace β : v.adicCompletion k) :=
      (algebraMap (v.adicCompletion k) (w.1.adicCompletion L)).injective (by
        rw [map_pow, hy, ← map_pow, hθ_sq, unitAtFinitePlace_apply,
          v.algebraMap_adicCompletionExtension_algebraMap w.1])
    have hy0 : y ≠ 0 := fun h0 ↦ (v.unitAtFinitePlace β).ne_zero
      (by rw [← hy_sq, h0, zero_pow two_ne_zero])
    exact hsq ⟨Units.mk0 y hy0, Units.ext (by simpa [sq] using hy_sq.symm)⟩
  let _ := Fintype.ofFinite {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}
  have hsum_deg : ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
      Module.finrank (v.adicCompletion k) (w.1.adicCompletion L) = 2 := by
    rw [← Module.finrank_pi_fintype (v.adicCompletion k),
      ← LinearEquiv.finrank_eq (v.adicCompletionSemilocalEquiv k (𝓞 L) L).toLinearEquiv,
      Module.finrank_baseChange, hdim2]
  have hcard_le : Fintype.card {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal} ≤
      1 := by
    have hle : ∑ _w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}, 2 ≤
        ∑ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal},
          Module.finrank (v.adicCompletion k) (w.1.adicCompletion L) :=
      Finset.sum_le_sum fun w _ ↦ by
        have := Module.finrank_pos (R := v.adicCompletion k) (M := w.1.adicCompletion L)
        have := hsplit w; omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum_deg] at hle; omega
  obtain ⟨w₀, hw₀_under⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 L) v
  have hw₀_over : w₀.asIdeal.LiesOver v.asIdeal := hw₀_under ▸ inferInstance
  have hunr_w₀ : Algebra.IsUnramifiedAt (𝓞 k) w₀.asIdeal :=
    TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hv w₀.asIdeal
  have huniq (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.LiesOver v.asIdeal) : w = w₀ :=
    congrArg Subtype.val ((Fintype.card_le_one_iff_subsingleton.mp hcard_le).elim
      ⟨w, hw⟩ ⟨w₀, hw₀_over⟩)
  have hfin2 : Module.finrank (v.adicCompletion k) (w₀.adicCompletion L) = 2 := by
    rw [← hsum_deg, Finset.sum_eq_single ⟨w₀, hw₀_over⟩
      (fun w _ hw ↦ absurd (Subtype.ext (huniq w.1 w.2)) hw) (by simp)]
  exact ⟨hθ_notMem, hdim2, w₀, hw₀_over, huniq, hunr_w₀, hfin2, by
    rwa [v.finrank_adicCompletion_of_finite (K := k) (L := L) w₀,
      Ideal.ramificationIdx_eq_one_of_isUnramifiedAt, one_mul] at hfin2⟩

/-- Unramified exponent formula: for any finite prime $v$ of $k$ unramified in $L = k(\theta)$
with $\theta^2 = \beta$,
$\left(\frac{\alpha, \beta}{v}\right) = \left(\frac{\beta}{v}\right)^{v(\alpha)}$. -/
theorem quadNormResidue_of_unramified {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] {v : HeightOneSpectrum (𝓞 k)} {β : kˣ}
    {θ : L} (hθ_sq : θ ^ 2 = algebraMap k L (β : k)) (hgen : IntermediateField.adjoin k {θ} = ⊤)
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport k L) (α : kˣ) :
    quadNormResidue v α β = quadResidueSymbol v β ^
      TauCeti.dvrAddVal (v.adicCompletionIntegers k) (v.unitAtFinitePlace α) := by
  classical
  by_cases hsq : IsSquare (v.unitAtFinitePlace β)
  · rw [quadNormResidue_def, TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ hsq,
      (quadResidueSymbol_eq_one_iff v β).mpr hsq, one_zpow]
  · obtain ⟨hθ_notMem, hdim2, w₀, hw₀_over, huniq, hunr_w₀, hfin2, _⟩ :=
      exists_unique_unramified_over_of_not_isSquare hθ_sq hgen hv hsq
    have : Algebra.IsQuadraticExtension k L := ⟨hdim2⟩
    let _ : w₀.asIdeal.LiesOver v.asIdeal := hw₀_over
    let _ : Algebra.IsUnramifiedAt (𝓞 k) w₀.asIdeal := hunr_w₀
    let Kv := v.adicCompletion k; let a := v.unitAtFinitePlace α
    have hnorm_iff : a ∈ (TauCeti.Algebra.normUnits Kv (S := Kv ⊗[k] L)).range ↔
        a ∈ TauCeti.normGroup Kv (w₀.adicCompletion L) := by
      rw [TauCeti.mem_range_normUnits_adicCompletion_iff, TauCeti.mem_normGroup_iff]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨u ⟨w₀, hw₀_over⟩, ?_⟩,
        fun ⟨y, hy⟩ ↦ ⟨Pi.mulSingle ⟨w₀, hw₀_over⟩ y, ?_⟩⟩
      · rw [← hu, finprod_eq_single _ ⟨w₀, hw₀_over⟩
          fun w' hw' ↦ absurd (Subtype.ext (huniq w'.1 w'.2)) hw', TauCeti.Algebra.coe_normUnits]
      · rw [finprod_eq_single _ ⟨w₀, hw₀_over⟩ fun w' hw' ↦ by simp [Pi.mulSingle_eq_of_ne hw'],
          Pi.mulSingle_eq_same]; exact Units.ext (by simpa [TauCeti.Algebra.coe_normUnits] using hy)
    have heven_iff : quadNormResidue v α β = 1 ↔
        Even (TauCeti.dvrAddVal (v.adicCompletionIntegers k) a) := by
      rw [quadNormResidue_comm, quadNormResidue_eq_one_iff]
      simp only [← unitAtFinitePlace_apply v α]
      rw [← TauCeti.Algebra.mem_range_normUnits_baseChange_iff_exists_sq_sub_mul_sq
          Kv hθ_notMem hθ_sq a,
        hnorm_iff, TauCeti.mem_normGroup_iff_dvd_normalizedValuation,
        TauCeti.IsUnramified.inertiaDegree_eq_finrank, hfin2, Nat.cast_ofNat, ← even_iff_two_dvd,
        toAdd_normalizedValuation_eq_dvrAddVal]
    rw [(quadResidueSymbol_eq_neg_one_iff v β).mpr hsq]
    by_cases he : Even (TauCeti.dvrAddVal (v.adicCompletionIntegers k) a)
    · rw [heven_iff.mpr he, he.neg_one_zpow]
    · rw [Int.units_ne_iff_eq_neg.mp (mt heven_iff.mp he),
        (Int.not_even_iff_odd.mp he).neg_one_zpow]

/-- Triviality at unramified units: for any finite prime $v$ of $k$ unramified in $L = k(\theta)$
with $\theta^2 = \beta$ and $v(\alpha) = 1$, $\left(\frac{\alpha, \beta}{v}\right) = 1$. -/
theorem quadNormResidue_eq_one_of_unramified_of_val_eq_one {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L] {v : HeightOneSpectrum (𝓞 k)} {α β : kˣ}
    {θ : L} (hθ_sq : θ ^ 2 = algebraMap k L (β : k)) (hgen : IntermediateField.adjoin k {θ} = ⊤)
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport k L) (hα : v.valuation k (α : k) = 1) :
    quadNormResidue v α β = 1 := by
  obtain ⟨u, hu, hu_val⟩ := v.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one hα
  have hu_map : Units.map (algebraMap (v.adicCompletionIntegers k) (v.adicCompletion k) :
      v.adicCompletionIntegers k →* v.adicCompletion k) hu.unit = v.unitAtFinitePlace α :=
    Units.ext (by simpa [hu.unit_spec] using hu_val)
  rw [quadNormResidue_of_unramified hθ_sq hgen hv α, ← hu_map,
    TauCeti.dvrAddVal_units_map, zpow_zero]

/-- `quadNormResidue · α β` has finite multiplicative support over `HeightOneSpectrum (𝓞 k)`. -/
theorem hasFiniteMulSupport_quadNormResidue {k : Type*} [Field k] [NumberField k] (α β : kˣ) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 k) ↦ quadNormResidue v α β :=
  TauCeti.hasFiniteMulSupport_hilbertSymbol_unitAtFinitePlace α β

/-- Hilbert product formula: the product of the quadratic norm residue symbols over all finite and
real infinite places of $k$ equals $1$. -/
theorem prod_quadNormResidue_eq_one {k : Type*} [Field k] [NumberField k] (α β : kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 k), quadNormResidue v α β) *
      (∏ᶠ w : {w : InfinitePlace k // w.IsReal}, quadNormResidueReal w α β) = 1 := by
  classical
  rw [finprod_eq_prod_of_fintype (f := fun w : {w : InfinitePlace k // w.IsReal} ↦
    quadNormResidueReal w α β)]
  exact TauCeti.hilbertSymbol_productFormula α β

/-- Over a totally complex number field $k$, $\prod_v \left(\frac{\alpha, \beta}{v}\right) = 1$. -/
theorem finprod_quadNormResidue_eq_one_of_isTotallyComplex {k : Type*} [Field k] [NumberField k]
    [IsTotallyComplex k] (α β : kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 k), quadNormResidue v α β) = 1 := by
  classical
  have : IsEmpty {w : InfinitePlace k // w.IsReal} :=
    ⟨fun w ↦ (not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1)) w.2⟩
  simpa [finprod_eq_prod_of_fintype] using prod_quadNormResidue_eq_one α β

/-! ### 3. Property 6 — Norm compatibility across finite extensions -/

private lemma hilbertSymbol_eq_one_iff_artinMap_fixes {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {b x : Fˣ}
    (hb : ¬ IsSquare (b : F)) (ι : QuadraticAlgebra F (b : F) 0 →ₐ[F] SeparableClosure F)
    (σ : Field.absoluteGaloisGroup F)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) =
      TauCeti.ClassFieldTheory.artinMap F x) :
    TauCeti.hilbertSymbol b x = 1 ↔
      TauCeti.absoluteGaloisGroupRestrictEquiv F σ (ι QuadraticAlgebra.omega) =
        ι QuadraticAlgebra.omega := by
  have : Fact (¬ IsSquare (b : F)) := ⟨hb⟩; let L := QuadraticAlgebra F (b : F) 0
  have hdim : Module.finrank F L = 2 := QuadraticAlgebra.finrank_eq_two (b : F) 0
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hdim
  have : Algebra.IsQuadraticExtension F L := ⟨hdim⟩
  let τ_bar : L ≃ₐ[F] L := QuadraticAlgebra.starAlgEquiv (R := F) (a := (b : F)) (b := 0)
  have hτ_ne : τ_bar ≠ 1 := fun h1 ↦ (two_ne_zero : (2 : F) ≠ 0) (by
    have h2 : (-1 : F) = 1 := by
      simpa [L, τ_bar] using congrArg (fun f : L ≃ₐ[F] L ↦ (f QuadraticAlgebra.omega).im) h1
    rw [show (2 : F) = 1 - (-1) by ring, h2, sub_self])
  have : IsGalois F L := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one F L hτ_ne
  have hcyc : IsCyclic (L ≃ₐ[F] L) :=
    isCyclic_of_prime_card (p := 2) (by rw [IsGalois.card_aut_eq_finrank, hdim])
  let _ : CommGroup (L ≃ₐ[F] L) := IsCyclic.commGroup
  have hω_notMem : (QuadraticAlgebra.omega : L) ∉ Set.range (algebraMap F L) := by
    rintro ⟨c, hc⟩; simpa [L] using congrArg QuadraticAlgebra.im hc
  have hω_sq : (QuadraticAlgebra.omega : L) ^ 2 = algebraMap F L (b : F) := by
    simp [L, QuadraticAlgebra.omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]
  rw [TauCeti.hilbertSymbol_eq_one_iff,
    ← TauCeti.mem_normGroup_iff_exists_sq_sub_mul_sq L hω_notMem hω_sq x,
    ← TauCeti.ClassFieldTheory.localArtinMap_eq_zero_iff F L ι x,
    TauCeti.ClassFieldTheory.artinMap_restrict F L ι x σ hσ, ofMul_eq_zero]
  set ρ : L ≃ₐ[F] L := ι.restrictNormalHom (TauCeti.absoluteGaloisGroupRestrictEquiv F σ)
  have hcomm : ι (ρ QuadraticAlgebra.omega) =
      TauCeti.absoluteGaloisGroupRestrictEquiv F σ (ι QuadraticAlgebra.omega) :=
    ι.restrictNormalHom_commutes _ QuadraticAlgebra.omega
  have hab_iff : Group.Abelianization.of ρ = 1 ↔ ρ = 1 :=
    ⟨fun h ↦ Group.Abelianization.of_injective (by rwa [map_one]), fun h ↦ by rw [h, map_one]⟩
  rw [hab_iff, ← hcomm, (show Function.Injective ι from ι.injective).eq_iff]
  refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ AlgEquiv.ext fun z ↦ ?_⟩
  obtain ⟨v, u, rfl⟩ :=
    Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul F L hω_notMem z
  rw [map_add, map_mul, ρ.commutes, ρ.commutes, h, AlgEquiv.one_apply]

private lemma hilbertSymbol_normUnits_local {F E : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [Field E] [Algebra F E] [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [ValuativeExtension F E] (y : Eˣ) (b : Fˣ) :
    TauCeti.hilbertSymbol y (Units.map (algebraMap F E : F →* E) b) =
      TauCeti.hilbertSymbol (TauCeti.Algebra.normUnits F y) b := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  rw [TauCeti.hilbertSymbol_comm y _, TauCeti.hilbertSymbol_comm (TauCeti.Algebra.normUnits F y) b]
  by_cases hbE : IsSquare (algebraMap F E (b : F))
  · obtain ⟨s, hs⟩ := hbE; have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    rw [TauCeti.hilbertSymbol_eq_one_of_isSquare_left
      ⟨Units.mk0 s hs0, Units.ext (by simpa using hs)⟩,
      TauCeti.hilbertSymbol_normUnits_eq_one ⟨s, hs⟩ y]
  · have hbF : ¬ IsSquare (b : F) := fun h ↦ hbE (h.map (algebraMap F E))
    have : Fact (¬ IsSquare (algebraMap F E (b : F))) := ⟨hbE⟩
    let LE := QuadraticAlgebra E (algebraMap F E (b : F)) 0
    have : FiniteDimensional E LE :=
      Module.finite_of_finrank_eq_succ (QuadraticAlgebra.finrank_eq_two _ 0)
    let ιE : LE →ₐ[E] SeparableClosure E := IsSepClosed.lift
    let iota : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
    let φ := TauCeti.separableClosureRingEquiv F E iota; let r : SeparableClosure E := ιE .omega
    have hr_sq : (φ r) ^ 2 = algebraMap F (SeparableClosure F) (b : F) := by
      have hω : (QuadraticAlgebra.omega : LE) ^ 2 = algebraMap E LE (algebraMap F E (b : F)) := by
        simp [LE, QuadraticAlgebra.omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]
      rw [← map_pow, show r ^ 2 = algebraMap E (SeparableClosure E) (algebraMap F E (b : F)) by
        simpa [r] using congrArg ιE hω, TauCeti.separableClosureRingEquiv_algebraMap, iota.commutes]
    let ιF : QuadraticAlgebra F (b : F) 0 →ₐ[F] SeparableClosure F := QuadraticAlgebra.lift
      ⟨φ r, by rw [← sq, hr_sq, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (TauCeti.ClassFieldTheory.artinMap E y)
    have hiff : TauCeti.hilbertSymbol (Units.map (algebraMap F E : F →* E) b) y = 1 ↔
        TauCeti.hilbertSymbol b (TauCeti.Algebra.normUnits F y) = 1 := by
      rw [hilbertSymbol_eq_one_iff_artinMap_fixes hbE ιE τ hτ,
        hilbertSymbol_eq_one_iff_artinMap_fixes hbF ιF
          (TauCeti.absoluteGaloisGroupExtend F E iota τ)
          (TauCeti.ClassFieldTheory.artinMap_norm E iota y τ hτ),
        show ιF QuadraticAlgebra.omega = φ r by simp [ιF],
        TauCeti.absoluteGaloisGroupExtend_apply_separableClosureRingEquiv F E iota τ r]
      exact φ.injective.eq_iff.symm
    rcases Int.units_eq_one_or
        (TauCeti.hilbertSymbol (Units.map (algebraMap F E : F →* E) b) y) with h1 | hm1
    · rw [h1, hiff.mp h1]
    · rw [hm1, Int.units_ne_iff_eq_neg.mp (mt hiff.mpr (by rw [hm1]; decide))]

private lemma prod_primesOver_quadNormResidue_eq_norm_zero {k k₁ : Type}
    [Field k] [NumberField k] [Field k₁] [NumberField k₁] [Algebra k k₁]
    (p : HeightOneSpectrum (𝓞 k)) (α : k₁ˣ) (β : kˣ) :
    (∏ᶠ B : {B : HeightOneSpectrum (𝓞 k₁) // B.asIdeal.LiesOver p.asIdeal},
        quadNormResidue B.1 α (Units.map (algebraMap k k₁).toMonoidHom β)) =
      quadNormResidue p (TauCeti.Algebra.normUnits k α) β := by
  classical
  let _ : Fintype {B : HeightOneSpectrum (𝓞 k₁) // B.asIdeal.LiesOver p.asIdeal} :=
    Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype]
  have hnorm : p.unitAtFinitePlace (TauCeti.Algebra.normUnits k α) =
      ∏ B : {B : HeightOneSpectrum (𝓞 k₁) // B.asIdeal.LiesOver p.asIdeal},
        TauCeti.Algebra.normUnits (p.adicCompletion k) (B.1.unitAtFinitePlace α) := by
    apply Units.ext
    rw [unitAtFinitePlace_apply, TauCeti.Algebra.coe_normUnits,
      p.algebraMap_norm_eq_prod_norm_adicCompletion (K := k) (B := 𝓞 k₁) (α : k₁)]
    change _ = (Units.coeHom (p.adicCompletion k)) (∏ B, _)
    rw [map_prod]; refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [Units.coeHom_apply, TauCeti.Algebra.coe_normUnits, unitAtFinitePlace_apply]
  let hom : (p.adicCompletion k)ˣ →* ℤˣ := MonoidHom.mk'
    (fun x ↦ TauCeti.hilbertSymbol x (p.unitAtFinitePlace β))
    (fun x y ↦ TauCeti.hilbertSymbol_mul_left_adicCompletion p x y _)
  rw [quadNormResidue_def, hnorm, show TauCeti.hilbertSymbol _ (p.unitAtFinitePlace β) =
    hom (∏ B, _) from rfl, map_prod]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  have : CharZero (p.adicCompletion k) :=
    charZero_of_injective_algebraMap (algebraMap k (p.adicCompletion k)).injective
  have hβ_map : B.1.unitAtFinitePlace (Units.map (algebraMap k k₁).toMonoidHom β) =
      Units.map (algebraMap (p.adicCompletion k) (B.1.adicCompletion k₁) :
        p.adicCompletion k →* B.1.adicCompletion k₁) (p.unitAtFinitePlace β) := by
    ext; simp only [unitAtFinitePlace_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [quadNormResidue_def, hβ_map]
  exact hilbertSymbol_normUnits_local (B.1.unitAtFinitePlace α) (p.unitAtFinitePlace β)

private lemma mem_map_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (f : R₁ ≃+* R₂) (I : Ideal R₁) (z : R₁) : f z ∈ Ideal.map f I ↔ z ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective f f.surjective]
  exact ⟨fun ⟨w, hw, hfw⟩ ↦ f.injective hfw ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩

/-- Norm compatibility across finite extensions: for $k_1 / k$, $\alpha \in k_1^\times$,
$\beta \in k^\times$, and a finite prime $\mathfrak{p}$ of $k$,
$\prod_{\mathfrak{B} \mid \mathfrak{p}} (\alpha, \beta)_{\mathfrak{B}} =
(N_{k_1/k}(\alpha), \beta)_{\mathfrak{p}}$. -/
theorem prod_primesOver_quadNormResidue_eq_norm {k k₁ : Type*}
    [Field k] [NumberField k] [Field k₁] [NumberField k₁] [Algebra k k₁]
    (p : HeightOneSpectrum (𝓞 k)) (α : k₁ˣ) (β : kˣ) :
    (∏ᶠ B : {B : HeightOneSpectrum (𝓞 k₁) // B.asIdeal.LiesOver p.asIdeal},
        quadNormResidue B.1 α (Units.map (algebraMap k k₁).toMonoidHom β)) =
      quadNormResidue p (TauCeti.Algebra.normUnits k α) β := by
  have : Small.{0} k := Module.Finite.small.{0} ℚ k
  have : Small.{0} k₁ := Module.Finite.small.{0} ℚ k₁
  let S₀ := Shrink.{0} k; let S₁ := Shrink.{0} k₁
  let ek : S₀ ≃+* k := Shrink.ringEquiv k; let ek₁ : S₁ ≃+* k₁ := Shrink.ringEquiv k₁
  have : NumberField S₀ := .of_ringEquiv k S₀ ek.symm
  have : NumberField S₁ := .of_ringEquiv k₁ S₁ ek₁.symm
  let _ : Algebra S₀ S₁ := (ek₁.symm.toRingHom.comp ((algebraMap k k₁).comp ek.toRingHom)).toAlgebra
  have hcomm (x : S₀) : ek₁ (algebraMap S₀ S₁ x) = algebraMap k k₁ (ek x) :=
    ek₁.apply_symm_apply (algebraMap k k₁ (ek x))
  let e₀ := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv ek)
  let p₀ := e₀.symm p
  have hp₀ : e₀ p₀ = p := e₀.apply_symm_apply p
  let α₀ : S₁ˣ := Units.map (ek₁.symm : k₁ →* S₁) α
  let β₀ : S₀ˣ := Units.map (ek.symm : k →* S₀) β
  have hα₀ : Units.map (ek₁ : S₁ →* k₁) α₀ = α := Units.ext (ek₁.apply_symm_apply α)
  have hβ₀ : Units.map (ek : S₀ →* k) β₀ = β := Units.ext (ek.apply_symm_apply β)
  have hnorm_eq : Units.map (ek : S₀ →* k) (TauCeti.Algebra.normUnits S₀ α₀) =
      TauCeti.Algebra.normUnits k α := by
    apply Units.ext; rw [Units.coe_map, MonoidHom.coe_ofClass, TauCeti.Algebra.coe_normUnits,
      TauCeti.Algebra.coe_normUnits]
    let _ : Algebra S₀ k₁ := ((algebraMap k k₁).comp ek.toRingHom).toAlgebra
    let eAlg : S₁ ≃ₐ[S₀] k₁ := AlgEquiv.ofRingEquiv (f := ek₁) hcomm
    have h1 : Algebra.norm S₀ (α₀ : S₁) = Algebra.norm S₀ (α : k₁) := by
      rw [← show eAlg (α₀ : S₁) = (α : k₁) from ek₁.apply_symm_apply α,
        Algebra.norm_eq_of_algEquiv eAlg]
    rw [h1]; exact Algebra.norm_eq_of_ringEquiv ek (RingHom.ext fun _ ↦ rfl) (α : k₁)
  have hrhs : quadNormResidue p₀ (TauCeti.Algebra.normUnits S₀ α₀) β₀ =
      quadNormResidue p (TauCeti.Algebra.normUnits k α) β := by
    rw [quadNormResidue_def, quadNormResidue_def, ← hp₀, ← hnorm_eq, ← hβ₀]
    exact (TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv ek p₀ _ _).symm
  let eB := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv ek₁)
  have hOver (B₀ : HeightOneSpectrum (𝓞 S₁)) :
      B₀.asIdeal.LiesOver p₀.asIdeal ↔ (eB B₀).asIdeal.LiesOver p.asIdeal := by
    rw [Ideal.liesOver_iff, Ideal.liesOver_iff]
    have hlhs (x : 𝓞 S₀) : RingOfIntegers.mapRingEquiv ek x ∈ p.asIdeal ↔ x ∈ p₀.asIdeal := by
      rw [← hp₀]; simp only [e₀, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
      exact mem_map_ringEquiv _ _ x
    have hmap_comm (x : 𝓞 S₀) : RingOfIntegers.mapRingEquiv ek₁ (algebraMap (𝓞 S₀) (𝓞 S₁) x) =
        algebraMap (𝓞 k) (𝓞 k₁) (RingOfIntegers.mapRingEquiv ek x) :=
      NumberField.RingOfIntegers.ext (hcomm x)
    have hrhs' (x : 𝓞 S₀) : algebraMap (𝓞 k) (𝓞 k₁) (RingOfIntegers.mapRingEquiv ek x) ∈
        (eB B₀).asIdeal ↔ algebraMap (𝓞 S₀) (𝓞 S₁) x ∈ B₀.asIdeal := by
      rw [← hmap_comm x]; simp only [eB, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
      exact mem_map_ringEquiv _ _ _
    refine ⟨fun h ↦ Ideal.ext fun y ↦ ?_, fun h ↦ Ideal.ext fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := (RingOfIntegers.mapRingEquiv ek).surjective y
      rw [Ideal.mem_comap, hlhs, hrhs', ← Ideal.mem_comap, ← Ideal.under_def, ← h]
    · rw [Ideal.mem_comap, ← hrhs', ← Ideal.mem_comap, ← Ideal.under_def, ← h, hlhs]
  let eSub : {B₀ : HeightOneSpectrum (𝓞 S₁) // B₀.asIdeal.LiesOver p₀.asIdeal} ≃
      {B : HeightOneSpectrum (𝓞 k₁) // B.asIdeal.LiesOver p.asIdeal} :=
    Equiv.subtypeEquiv eB hOver
  rw [← hrhs, ← prod_primesOver_quadNormResidue_eq_norm_zero p₀ α₀ β₀, ← finprod_comp_equiv eSub]
  refine finprod_congr fun B₀ ↦ ?_
  have hβ_ek₁ : Units.map (algebraMap k k₁).toMonoidHom β =
      Units.map (ek₁ : S₁ →* k₁) (Units.map (algebraMap S₀ S₁).toMonoidHom β₀) := by
    ext; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, β₀]
    rw [hcomm, ek.apply_symm_apply]
  rw [quadNormResidue_def, quadNormResidue_def, hβ_ek₁, show (eSub B₀).1 = eB B₀.1 from rfl,
    ← hα₀]
  exact TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv ek₁ B₀.1 α₀ _

/-! ### 4. Lemma 4.1 — Azizi's quadratic norm criterion -/

private lemma exists_sq_sub_pos_int_mul_sq_completion {K₀ : Type} [Field K₀] [NumberField K₀]
    {d : ℤ} (hd_pos : 0 < d) (w : InfinitePlace K₀) (a : w.Completion) :
    ∃ x y : w.Completion, a = x ^ 2 - (d : w.Completion) * y ^ 2 := by
  have : CharZero w.Completion :=
    charZero_of_injective_algebraMap (algebraMap K₀ w.Completion).injective
  let du : w.Completionˣ := Units.mk0 (d : w.Completion) (Int.cast_ne_zero.mpr hd_pos.ne')
  obtain ⟨su, hsu⟩ := NumberField.InfinitePlace.Completion.mem_range_powMonoidHom
    (n := 2) two_ne_zero du (fun hw ↦ by
      change 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal
        hw (d : w.Completion)
      rw [map_intCast]; exact_mod_cast hd_pos)
  have hs_sq : (su : w.Completion) ^ 2 = (d : w.Completion) := by
    simpa [powMonoidHom_apply, du] using congrArg Units.val hsu
  refine ⟨(a + 1) / 2, (a - 1) / (2 * (su : w.Completion)), ?_⟩
  rw [← hs_sq]; field_simp [su.ne_zero]; ring

private lemma quadNormResidue_eq_one_of_notMem_ramifiedSupport
    {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {d : ℤ} (hd0 : d ≠ 0) {θ : L} (hθ_sq : θ ^ 2 = algebraMap ℤ L d)
    (hgen : IntermediateField.adjoin k {θ} = ⊤) (α : kˣ)
    (hI : FractionalIdeal.spanSingleton (𝓞 k)⁰ (α : k) ∈
      Set.range (PaperLib.FractionalIdeal.relNorm (𝓞 k) k (S := 𝓞 L) (L := L)))
    {v : HeightOneSpectrum (𝓞 k)} (hv : v ∉ TauCeti.NumberField.ramifiedSupport k L) :
    quadNormResidue v α (intUnit k d hd0) = 1 := by
  have hθ_sq' : θ ^ 2 = algebraMap k L (intUnit k d hd0 : k) := by rw [hθ_sq]; simp
  rw [quadNormResidue_of_unramified hθ_sq' hgen hv α]
  by_cases hsq : IsSquare (v.unitAtFinitePlace (intUnit k d hd0))
  · rw [(quadResidueSymbol_eq_one_iff v _).mpr hsq, one_zpow]
  · obtain ⟨-, -, w₀, hw₀_over, huniq, -, -, hf2⟩ :=
      exists_unique_unramified_over_of_not_isSquare hθ_sq' hgen hv hsq
    have hfinset_eq : (PaperLib.FractionalIdeal.finite_under_eq (S := 𝓞 L) v).toFinset = {w₀} :=
      Finset.ext fun w ↦ by
        simpa only [Set.Finite.mem_toFinset, Finset.mem_singleton] using
          ⟨fun hw ↦ huniq w (hw ▸ inferInstance),
            fun h ↦ h ▸ HeightOneSpectrum.ext hw₀_over.over.symm⟩
    obtain ⟨J, hJ⟩ := hI; let _ := FractionRing.liftAlgebra (𝓞 k) (FractionRing (𝓞 L))
    have hcount := PaperLib.FractionalIdeal.count_relNorm_eq_sum (K := k) J v
    rw [hJ, hfinset_eq, Finset.sum_singleton, hf2, Nat.cast_ofNat] at hcount
    have hp := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation k v α
    rw [coe_toPrincipalIdeal, hcount] at hp
    rw [dvrAddVal_eq_neg_log_valued, v.valued_unitAtFinitePlace, ← hp,
      (quadResidueSymbol_eq_neg_one_iff v _).mpr hsq, zpow_mul,
      show (-1 : ℤˣ) ^ (2 : ℤ) = 1 from Units.ext (by simp), one_zpow]

/-- For a number field $k$, a positive squarefree integer $d$, $L = k(\theta)$ with
$\theta^2 = d$, and $\alpha \in k^\times$ whose principal fractional ideal $\alpha \mathcal{O}_k$
is a relative fractional-ideal norm from $\mathcal{O}_L$, $\alpha$ is a field norm from $L$ if and
only if $(\alpha, d)_{\mathfrak{p}} = 1$ for every prime $\mathfrak{p}$ of $k$ ramified in $L$. -/
theorem exists_norm_eq_iff_forall_ramified_quadNormResidue_eq_one
    {k L : Type*} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    {d : ℤ} (hd_pos : 0 < d) (hsf : Squarefree d)
    {θ : L} (hθ_sq : θ ^ 2 = algebraMap ℤ L d) (hgen : IntermediateField.adjoin k {θ} = ⊤)
    (α : kˣ)
    (hI : FractionalIdeal.spanSingleton (𝓞 k)⁰ (α : k) ∈
      Set.range (PaperLib.FractionalIdeal.relNorm (𝓞 k) k (S := 𝓞 L) (L := L))) :
    (∃ x : L, Algebra.norm k x = (α : k)) ↔
      ∀ v ∈ TauCeti.NumberField.ramifiedSupport k L,
        quadNormResidue v α (intUnit k d hsf.ne_zero) = 1 := by
  have hd0 : d ≠ 0 := hsf.ne_zero
  have hθ_sq' : θ ^ 2 = algebraMap k L (d : k) := by rw [hθ_sq]; simp
  constructor
  · rintro ⟨x, hx⟩ v _
    have hx0 : x ≠ 0 := by rintro rfl; exact α.ne_zero (by simpa using hx.symm)
    rw [← show TauCeti.Algebra.normUnits k (Units.mk0 x hx0) = α from Units.ext (by simpa using hx),
      ← prod_primesOver_quadNormResidue_eq_norm]
    refine finprod_eq_one_of_forall_eq_one fun B ↦ ?_
    have hθ0 : θ ≠ 0 := fun h0 ↦ Int.cast_ne_zero.mpr hd0
      ((algebraMap k L).injective (by simpa [h0] using hθ_sq'.symm))
    refine TauCeti.hilbertSymbol_eq_one_of_isSquare_right _
      ⟨B.1.unitAtFinitePlace (Units.mk0 θ hθ0), ?_⟩
    rw [← map_mul]; congr 1; ext; simpa [sq] using hθ_sq'.symm
  · intro hram
    by_cases hsq : IsSquare (d : k)
    · obtain ⟨c, hc⟩ := hsq
      have hθ_mem : θ ∈ (⊥ : IntermediateField k L) := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
            (by rw [hθ_sq', hc, map_mul, ← sq] : θ ^ 2 = (algebraMap k L c) ^ 2) with h | h
        · exact ⟨c, h.symm⟩
        · exact ⟨-c, by change algebraMap k L (-c) = θ; rw [map_neg, ← h]⟩
      have hbot : (⊤ : IntermediateField k L) = ⊥ :=
        le_antisymm (hgen ▸ adjoin_simple_le_iff.mpr hθ_mem) bot_le
      have hdim1 : Module.finrank k L = 1 := by
        rw [← IntermediateField.finrank_top', hbot, IntermediateField.finrank_bot]
      exact ⟨algebraMap k L (α : k), by rw [Algebra.norm_algebraMap, hdim1, pow_one]⟩
    · have hθ_notMem : θ ∉ Set.range (algebraMap k L) := by
        rintro ⟨c, rfl⟩; exact hsq ⟨c, (algebraMap k L).injective (by rw [map_mul, ← sq, hθ_sq'])⟩
      have hdim2 : Module.finrank k L = 2 := by
        rw [← IntermediateField.finrank_top', ← hgen]
        exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hθ_sq' hsq
      have : Algebra.IsQuadraticExtension k L := ⟨hdim2⟩
      suffices hmem : α ∈ TauCeti.normGroup k L by
        obtain ⟨y, hy⟩ := TauCeti.mem_normGroup_iff.mp hmem; exact ⟨(y : L), hy⟩
      rw [TauCeti.mem_normGroup_iff_exists_sq_sub_mul_sq L hθ_notMem hθ_sq' α]
      have : Small.{0} k := Module.Finite.small.{0} ℚ k
      let ek : Shrink.{0} k ≃+* k := Shrink.ringEquiv k
      have : NumberField (Shrink.{0} k) := .of_ringEquiv k (Shrink.{0} k) ek.symm
      have hd₀_nsq : ¬ IsSquare ((d : Shrink.{0} k)) := fun ⟨s, hs⟩ ↦
        hsq ⟨ek s, by simpa using congrArg ek hs⟩
      let α₀ : (Shrink.{0} k)ˣ := Units.map (ek.symm : k →* Shrink.{0} k) α
      have hα₀ : Units.map (ek : Shrink.{0} k →* k) α₀ = α := Units.ext (ek.apply_symm_apply α)
      have hhasse : ∃ x₀ y₀ : Shrink.{0} k,
          (α₀ : Shrink.{0} k) = x₀ ^ 2 - (d : Shrink.{0} k) * y₀ ^ 2 := by
        rw [TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hd₀_nsq α₀]
        refine ⟨fun v₀ ↦ ?_, fun w₀ ↦ by
          simpa only [map_intCast] using exists_sq_sub_pos_int_mul_sq_completion hd_pos w₀
            (algebraMap (Shrink.{0} k) w₀.Completion (α₀ : Shrink.{0} k))⟩
        let v := HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv ek) v₀
        have hd_map : Units.map (ek : Shrink.{0} k →* k) (intUnit (Shrink.{0} k) d hd0) =
            intUnit k d hd0 := Units.ext (by simp)
        have hsym_eq : quadNormResidue v₀ (intUnit (Shrink.{0} k) d hd0) α₀ =
            quadNormResidue v (intUnit k d hd0) α := by
          rw [quadNormResidue_def, quadNormResidue_def, ← hd_map, ← hα₀]
          exact (TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv ek v₀ _ _).symm
        have hv1 : quadNormResidue v (intUnit k d hd0) α = 1 := by
          rw [quadNormResidue_comm]; by_cases hv_ram : v ∈ TauCeti.NumberField.ramifiedSupport k L
          · exact hram v hv_ram
          · exact quadNormResidue_eq_one_of_notMem_ramifiedSupport hd0 hθ_sq hgen α hI hv_ram
        simpa only [coe_intUnit] using (quadNormResidue_eq_one_iff v₀ _ _).mp (hsym_eq.trans hv1)
      obtain ⟨x₀, y₀, hxy₀⟩ := hhasse
      exact ⟨ek x₀, ek y₀, by simpa [α₀] using congrArg ek hxy₀⟩

private lemma adjoin_csqrtInt_triquadraticField_eq_top (d : ℤ) :
    IntermediateField.adjoin cyclotomicEightField
      {(⟨csqrtInt d, IntermediateField.subset_adjoin ℚ _ (by simp)⟩ : triquadraticField d)} =
      ⊤ := by
  let L := triquadraticField d
  let θ : L := ⟨csqrtInt d, subset_adjoin ℚ _ (by simp)⟩
  let E := IntermediateField.adjoin cyclotomicEightField {θ}
  have hL_eq : IntermediateField.adjoin ℚ
      ({⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩,
        ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩, θ} : Set L) = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, show (⊤ : IntermediateField ℚ L).map L.val = L from
      by ext z; simp [IntermediateField.mem_map]]
    congr 1; ext z; simp [θ]
  have hle : (⊤ : IntermediateField ℚ L) ≤ E.restrictScalars ℚ := by
    rw [← hL_eq, IntermediateField.adjoin_le_iff]; rintro y (rfl | rfl | rfl)
    · exact E.algebraMap_mem ⟨Complex.I, subset_adjoin ℚ _ (by simp)⟩
    · exact E.algebraMap_mem ⟨((Real.sqrt 2 : ℝ) : ℂ), subset_adjoin ℚ _ (by simp)⟩
    · exact mem_adjoin_simple_self _ θ
  exact eq_top_iff.mpr fun x _ ↦ hle mem_top

private lemma unit_spanSingleton_mem_range_relNorm (d : ℤ) (u : (𝓞 cyclotomicEightField)ˣ) :
    FractionalIdeal.spanSingleton (𝓞 cyclotomicEightField)⁰
      ((ringOfIntegersUnit u : cyclotomicEightFieldˣ) : cyclotomicEightField) ∈
      Set.range (PaperLib.FractionalIdeal.relNorm (𝓞 cyclotomicEightField) cyclotomicEightField
        (S := 𝓞 (triquadraticField d)) (L := triquadraticField d)) :=
  ⟨1, by rw [map_one, coe_ringOfIntegersUnit, RingOfIntegers.coe_eq_algebraMap,
    ← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
    FractionalIdeal.coeIdeal_top]⟩

/-- For positive squarefree $d$, a unit $u \in \mathcal{O}_K^\times$ belongs to
$E_K \cap N_{L_d/K}(L_d^\times)$ if and only if $(u, d)_{\mathfrak{p}} = 1$ for all $\mathfrak{p}$
of $\mathcal{O}_K$ ramified in $L_d$. -/
theorem mem_unitNormSubgroup_iff_forall_ramifiedSupport {d : ℤ} (hd_pos : 0 < d)
    (hsf : Squarefree d) (u : (𝓞 cyclotomicEightField)ˣ) :
    u ∈ unitNormSubgroup d ↔
      ∀ v ∈ TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d),
        quadNormResidue v (ringOfIntegersUnit u)
          (intUnit cyclotomicEightField d hsf.ne_zero) = 1 := by
  let θ : triquadraticField d := ⟨csqrtInt d, subset_adjoin ℚ _ (by simp)⟩
  rw [mem_unitNormSubgroup_iff]
  exact exists_norm_eq_iff_forall_ramified_quadNormResidue_eq_one hd_pos hsf
    (Subtype.ext (by simp [θ, csqrtInt_sq]) : θ ^ 2 = algebraMap ℤ (triquadraticField d) d)
    (adjoin_csqrtInt_triquadraticField_eq_top d) (ringOfIntegersUnit u)
    (unit_spanSingleton_mem_range_relNorm d u)

/-! ### 5. Lemma 4.2 — Reduction to rational primes and ramified product identity -/

private lemma odd_prime_cyclotomicEightField_facts {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧ v.asIdeal.ramificationIdx ℤ = 1 ∧
      v.valuation cyclotomicEightField 2 = 1 := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hover : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hp_int).mpr (by simpa using hpv)
  have hcop : (NumberField.discr cyclotomicEightField).natAbs.Coprime p := by
    rw [discr_cyclotomicEightField, show (256 : ℤ).natAbs = 2 ^ 8 by decide]
    exact ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left 8
  have he1 : v.asIdeal.ramificationIdx ℤ = 1 :=
    (Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mp
      ((NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mp hcop)) v.asIdeal hover
  have h2_notMem : (2 : 𝓞 cyclotomicEightField) ∉ v.asIdeal := fun hmem ↦ hp2 ((Nat.dvd_prime
    Nat.prime_two).mp (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp
      (by rw [hover.over, Ideal.mem_under]; simpa using hmem))) |>.resolve_left hp.ne_one)
  exact ⟨hover, he1, by
    simpa only [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := cyclotomicEightField)).mpr
      h2_notMem⟩

private lemma valuation_ringOfIntegersUnit_eq_one {k : Type*} [Field k] [NumberField k]
    (v : HeightOneSpectrum (𝓞 k)) (u : (𝓞 k)ˣ) : v.valuation k (ringOfIntegersUnit u : k) = 1 := by
  have hu_notMem : (u : 𝓞 k) ∉ v.asIdeal := fun hmem ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)
  simpa only [coe_ringOfIntegersUnit, ← RingOfIntegers.coe_eq_algebraMap] using
    (v.valuation_eq_one_iff_notMem (K := k)).mpr hu_notMem

/-- For odd positive squarefree $d$, $\alpha \in \mathcal{O}_K^\times$, and $\mathfrak{p} \mid d$
above a rational prime $p$, $(\alpha, d)_{\mathfrak{p}} = (\alpha, p)_{\mathfrak{p}}$. -/
theorem quadNormResidue_unit_d_eq_prime {d : ℤ} (hd_pos : 0 < d) (hodd : Odd d)
    (hsf : Squarefree d) (α : (𝓞 cyclotomicEightField)ˣ)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hv : (d : 𝓞 cyclotomicEightField) ∈ v.asIdeal) {p : ℕ} (hp : p.Prime)
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit α) (intUnit cyclotomicEightField d hsf.ne_zero) =
      quadNormResidue v (ringOfIntegersUnit α) (natUnit cyclotomicEightField p hp.ne_zero) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pre_over : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top hp_int).mpr (by simpa using hpv)
  obtain ⟨m, hm_eq⟩ : (p : ℤ) ∣ d := by
    rw [← Ideal.mem_span_singleton, hp_pre_over.over, Ideal.mem_under]; simpa using hv
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_eq; omega
  have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨hover, -, hval2⟩ := odd_prime_cyclotomicEightField_facts hp hp2 hpv
  have hm_notMem : (m : 𝓞 cyclotomicEightField) ∉ v.asIdeal := fun hmem ↦ by
    have hpm : (p : ℤ) ∣ m := by
      rw [← Ideal.mem_span_singleton, hover.over, Ideal.mem_under]; simpa using hmem
    exact hp_int.not_isUnit (hsf (p : ℤ) (hm_eq ▸ mul_dvd_mul_left (p : ℤ) hpm))
  have hvalm : v.valuation cyclotomicEightField
      (intUnit cyclotomicEightField m hm0 : cyclotomicEightField) = 1 := by
    simpa only [coe_intUnit, map_intCast] using
      (v.valuation_eq_one_iff_notMem (K := cyclotomicEightField)).mpr hm_notMem
  have hd_mul : intUnit cyclotomicEightField d hsf.ne_zero =
      natUnit cyclotomicEightField p hp.ne_zero * intUnit cyclotomicEightField m hm0 :=
    Units.ext (by simp [hm_eq])
  rw [hd_mul, quadNormResidue_mul_right, quadNormResidue_eq_one_of_valuation_two_eq_one
    hval2 (valuation_ringOfIntegersUnit_eq_one v α) hvalm, mul_one]

/-- For squarefree $d$ and $\alpha \in \mathcal{O}_K^\times$,
$\prod_{\mathfrak{p}} (\alpha, d)_{\mathfrak{p}} = 1$ over all primes $\mathfrak{p}$ of
$\mathcal{O}_K$ ramified in $L_d$. -/
theorem prod_ramifiedSupport_quadNormResidue_unit_eq_one {d : ℤ} (hsf : Squarefree d)
    (α : (𝓞 cyclotomicEightField)ˣ) :
    (∏ v ∈ TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d),
      quadNormResidue v (ringOfIntegersUnit α)
        (intUnit cyclotomicEightField d hsf.ne_zero)) = 1 := by
  let θ : triquadraticField d := ⟨csqrtInt d, subset_adjoin ℚ _ (by simp)⟩
  have hprod := finprod_quadNormResidue_eq_one_of_isTotallyComplex (ringOfIntegersUnit α)
    (intUnit cyclotomicEightField d hsf.ne_zero)
  rwa [finprod_eq_prod_of_mulSupport_subset _ (s :=
    TauCeti.NumberField.ramifiedSupport cyclotomicEightField (triquadraticField d))
    (fun v hv ↦ by
      by_contra hnot; exact hv (quadNormResidue_eq_one_of_notMem_ramifiedSupport hsf.ne_zero
        (Subtype.ext (by simp [csqrtInt_sq])) (adjoin_csqrtInt_triquadraticField_eq_top d)
        (ringOfIntegersUnit α) (unit_spanSingleton_mem_range_relNorm d α) hnot))] at hprod

/-- For an odd prime $p$, $u \in E_K \cap N_{L_p/K}(L_p^\times) \iff (u, p)_{\mathfrak{p}_K} = 1$
for every prime $\mathfrak{p}_K \mid p$ of $\mathcal{O}_K$. -/
theorem mem_unitNormSubgroup_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (u : (𝓞 cyclotomicEightField)ˣ) :
    u ∈ unitNormSubgroup p ↔
      ∀ v : HeightOneSpectrum (𝓞 cyclotomicEightField), (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal →
        quadNormResidue v (ringOfIntegersUnit u)
          (natUnit cyclotomicEightField p hp.ne_zero) = 1 := by
  have hp_sf : Squarefree (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).squarefree
  have hp_odd : Odd (p : ℤ) := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; exact ⟨k, by omega⟩
  rw [mem_unitNormSubgroup_iff_forall_ramifiedSupport (by exact_mod_cast hp.pos) hp_sf]
  refine forall_congr' fun v ↦ ?_
  rw [mem_ramifiedSupport_triquadraticField_iff hp_odd hp_sf (by simpa using hp.one_lt) v,
    Int.cast_natCast, show intUnit cyclotomicEightField (p : ℤ) hp_sf.ne_zero =
      natUnit cyclotomicEightField p hp.ne_zero from Units.ext (by simp)]

/-! ### 6. Lemma 4.3 and Remark 4.7 — Explicit symbols $(\varepsilon_2, p)$ and $(\zeta_8, p)$ -/

private lemma dvrAddVal_natUnit_prime_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    TauCeti.dvrAddVal (v.adicCompletionIntegers cyclotomicEightField)
      (v.unitAtFinitePlace (natUnit cyclotomicEightField p hp.ne_zero)) = 1 := by
  obtain ⟨_, he1, -⟩ := odd_prime_cyclotomicEightField_facts hp hp2 hpv
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let J : Ideal (𝓞 cyclotomicEightField) := Ideal.span {(p : 𝓞 cyclotomicEightField)}
  have hpO_ne : (p : 𝓞 cyclotomicEightField) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hJ_ne : J ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hpO_ne
  have hmap_span : Ideal.map (algebraMap ℤ (𝓞 cyclotomicEightField)) P = J := by
    rw [Ideal.map_span]; simp [J]
  have hcount : (Associates.mk v.asIdeal).count (Associates.mk J).factors = 1 := by
    have h1 : 1 ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
      rwa [v.le_count_associates_iff_le_pow hJ_ne 1, pow_one, Ideal.span_singleton_le_iff_mem]
    have h2 : ¬ 2 ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
      rw [v.le_count_associates_iff_le_pow hJ_ne 2, ← hmap_span,
        ← Ideal.ramificationIdx'_ne_one_iff
          (by rw [hmap_span, Ideal.span_singleton_le_iff_mem]; exact hpv),
        Ideal.ramificationIdx'_eq_ramificationIdx _ v.asIdeal
          (by simpa [P, Ideal.span_singleton_eq_bot] using hp.ne_zero), he1]; decide
    omega
  rw [dvrAddVal_eq_neg_log_valued, v.valued_unitAtFinitePlace, coe_natUnit,
    ← map_natCast (algebraMap (𝓞 cyclotomicEightField) cyclotomicEightField) p,
    v.valuation_of_algebraMap, v.intValuation_if_neg hpO_ne, hcount, Nat.cast_one,
    WithZero.log_exp, neg_neg]

/-- At any prime $\mathfrak{p}_K$ of $\mathcal{O}_K$ lying over an odd rational prime $p$, a global
unit $u \in \mathcal{O}_K^\times$ satisfies
$\left(\frac{u, p}{\mathfrak{p}_K}\right) = 1$ if and only if $u \bmod \mathfrak{p}_K$ is a square
in the residue field $\mathcal{O}_K / \mathfrak{p}_K$. -/
theorem quadNormResidue_unit_prime_eq_one_iff_isSquare {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) (u : (𝓞 cyclotomicEightField)ˣ) :
    quadNormResidue v (ringOfIntegersUnit u) (natUnit cyclotomicEightField p hp.ne_zero) = 1 ↔
      IsSquare (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField)) := by
  obtain ⟨-, -, hval2⟩ := odd_prime_cyclotomicEightField_facts hp hp2 hpv
  rw [quadNormResidue_comm, quadNormResidue_of_valuation_two_eq_one hval2
    (valuation_ringOfIntegersUnit_eq_one v u), dvrAddVal_natUnit_prime_eq_one hp hp2 hpv, zpow_one]
  have hu0 : algebraMap (𝓞 cyclotomicEightField) cyclotomicEightField
      (u : 𝓞 cyclotomicEightField) ≠ 0 := by
    rw [← RingOfIntegers.coe_eq_algebraMap]; exact (ringOfIntegersUnit u).ne_zero
  rw [show ringOfIntegersUnit u = Units.mk0 _ hu0 from Units.ext rfl]
  exact quadResidueSymbol_eq_one_iff_isSquare_quotient hval2
    (fun hmem ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hmem u.isUnit)) hu0

private lemma natCard_quotient_cyclotomicEightField_of_odd_prime {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    Nat.card (𝓞 cyclotomicEightField ⧸ v.asIdeal) = p ^ (if p % 8 = 1 then 1 else 2) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨_, he1, -⟩ := odd_prime_cyclotomicEightField_facts hp hp2 hpv
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : P.IsPrime := Ideal.span_singleton_prime hp_int.ne_zero |>.mpr hp_int
  have hprod := Ideal.ramificationIdxIn_mul_inertiaDegIn_mul_ncard_primesOver
    ℤ ℚ cyclotomicEightField (𝓞 cyclotomicEightField) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx_of_isGalois
      ℤ ℚ cyclotomicEightField (𝓞 cyclotomicEightField) P v.asIdeal,
    Ideal.inertiaDegIn_eq_inertiaDeg_of_isGalois
      ℤ ℚ cyclotomicEightField (𝓞 cyclotomicEightField) P v.asIdeal,
    he1, one_mul, ncard_primesOver_cyclotomicEightField hp hp2,
    finrank_cyclotomicEightField] at hprod
  have hf : v.asIdeal.inertiaDeg ℤ = if p % 8 = 1 then 1 else 2 := by split_ifs at hprod ⊢ <;> omega
  have habs := (Ideal.absNorm_pow_inertiaDeg P v.asIdeal).symm
  rwa [show P.absNorm = p by simp [P], hf, Ideal.absNorm_eq_natCard] at habs

private lemma charP_quotient_of_natCast_mem {p : ℕ} (hp : p.Prime)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    CharP (𝓞 cyclotomicEightField ⧸ v.asIdeal) p := by
  let _ := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  exact (CharP.charP_iff_prime_eq_zero hp).mpr
    (by rwa [← map_natCast (Ideal.Quotient.mk v.asIdeal) p, Ideal.Quotient.eq_zero_iff_mem])

private lemma neg_one_ne_one_in_quotient {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    (-1 : 𝓞 cyclotomicEightField ⧸ v.asIdeal) ≠ 1 := fun h ↦ by
  have := charP_quotient_of_natCast_mem hp hpv
  have h20 : ((2 : ℕ) : 𝓞 cyclotomicEightField ⧸ v.asIdeal) = 0 := by
    rw [Nat.cast_ofNat, ← one_add_one_eq_two]; nth_rw 1 [← h]; ring
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff _ p 2).mp h20) |>.resolve_left hp.ne_one)

private lemma isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp1 : p % 8 ≠ 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) (u : (𝓞 cyclotomicEightField)ˣ) :
    IsSquare (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField)) ↔
      (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField)) ^ (p ^ 2 / 2) = 1 := by
  let _ := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  have := charP_quotient_of_natCast_mem hp hpv
  have hcard_nat := natCard_quotient_cyclotomicEightField_of_odd_prime hp hp2 hpv
  simp only [hp1, ↓reduceIte] at hcard_nat
  have : Finite (𝓞 cyclotomicEightField ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_nat]; exact pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 cyclotomicEightField ⧸ v.asIdeal)
  rw [FiniteField.isSquare_iff (by rwa [ringChar.eq (𝓞 cyclotomicEightField ⧸ v.asIdeal) p])
      (u.isUnit.map (Ideal.Quotient.mk v.asIdeal)).ne_zero,
    Fintype.card_eq_nat_card, hcard_nat]

private lemma zeta8_pow_mod_eight_ne_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)} :
    (Ideal.Quotient.mk v.asIdeal (zeta8 : 𝓞 cyclotomicEightField)) ^ (p ^ 2 / 2) =
      (-1) ^ (p ^ 2 / 8) := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨c, hc⟩ : ∃ c, k * (k + 1) * 2 = 4 * c := (Nat.even_or_odd k).elim
    (fun ⟨m, hm⟩ ↦ ⟨m * (2 * m + 1), by subst hm; ring⟩)
    (fun ⟨m, hm⟩ ↦ ⟨(2 * m + 1) * (m + 1), by subst hm; ring⟩)
  have hdiv : p ^ 2 / 2 = 4 * (p ^ 2 / 8) := by
    rw [show p ^ 2 = 8 * c + 1 by
      rw [hk, show (2 * k + 1) ^ 2 = 2 * (k * (k + 1) * 2) + 1 by ring, hc]; ring]; omega
  rw [hdiv, pow_mul, show (Ideal.Quotient.mk v.asIdeal (zeta8 : 𝓞 cyclotomicEightField)) ^ 4 = -1
    by rw [← map_pow, ← Units.val_pow_eq_pow_val, zeta8_pow_four]; simp]

private lemma coe_eps2_eq_one_add_sqrt2Int : (eps2 : 𝓞 cyclotomicEightField) = 1 + sqrt2Int := by
  apply NumberField.RingOfIntegers.ext; apply Subtype.ext; simp [coe_eps2, coe_sqrt2Int]

private lemma sqrt2Int_quotient_pow_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) {c : ℤ}
    (hc : (2 : ZMod p) ^ (p / 2) = (c : ZMod p)) :
    (Ideal.Quotient.mk v.asIdeal sqrt2Int) ^ p =
      (c : 𝓞 cyclotomicEightField ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal sqrt2Int := by
  have : Fact p.Prime := ⟨hp⟩
  let _ := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  have := charP_quotient_of_natCast_mem hp hpv
  have h2_quot : (2 : 𝓞 cyclotomicEightField ⧸ v.asIdeal) ^ (p / 2) = c := by
    simpa only [map_pow, map_ofNat, map_intCast] using
      congrArg (ZMod.castHom (n := p) dvd_rfl (𝓞 cyclotomicEightField ⧸ v.asIdeal)) hc
  have hr2 : (Ideal.Quotient.mk v.asIdeal sqrt2Int) ^ 2 = 2 := by
    rw [← map_pow, sqrt2Int_sq, map_ofNat]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  conv_lhs => rw [show p = 1 + 2 * (p / 2) by omega]
  rw [pow_add, pow_one, pow_mul, hr2, h2_quot, mul_comm]

private lemma zmod_two_ne_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h0 ↦ hp2 ((Nat.dvd_prime Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0) |>.resolve_left hp.ne_one)

private lemma eps2_pow_of_mod_eight_eq_three_or_five {p : ℕ} (hp : p.Prime)
    (hp35 : p % 8 = 3 ∨ p % 8 = 5) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    (Ideal.Quotient.mk v.asIdeal (eps2 : 𝓞 cyclotomicEightField)) ^ (p ^ 2 / 2) =
      (-1) ^ (p / 2) := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have := charP_quotient_of_natCast_mem hp hpv
  have h2ne := zmod_two_ne_zero hp hp2
  have hrchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n p]
  have h2_zmod : (2 : ZMod p) ^ (p / 2) = -1 := by
    simpa only [ZMod.card p] using (FiniteField.pow_dichotomy hrchar h2ne).resolve_left fun h1 ↦
      (by rw [ZMod.exists_sq_eq_two_iff hp2]; omega : ¬ IsSquare (2 : ZMod p))
        ((FiniteField.isSquare_iff hrchar h2ne).mpr h1)
  set r : 𝓞 cyclotomicEightField ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal sqrt2Int
  have hr2 : r ^ 2 = 2 := by dsimp only [r]; rw [← map_pow, sqrt2Int_sq, map_ofNat]
  have hr_p : r ^ p = -r := by
    simpa [r] using sqrt2Int_quotient_pow_prime hp hp2 hpv (c := -1) (by simpa using h2_zmod)
  have he_p1 : (1 + r) ^ (p + 1) = -1 := by
    rw [pow_succ, add_pow_char, one_pow, hr_p, show (1 + -r) * (1 + r) = 1 - r ^ 2 by ring,
      hr2]; ring
  have hdiv : p ^ 2 / 2 = (p + 1) * (p / 2) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
    have hkp : p / 2 = k := by omega
    rw [hkp, hk, show (2 * k + 1) ^ 2 = 2 * ((2 * k + 1 + 1) * k) + 1 by ring,
      Nat.mul_add_div (by decide)]; omega
  rw [coe_eps2_eq_one_add_sqrt2Int, map_add, map_one, hdiv, pow_mul, he_p1]

/-- For $p \equiv 3 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\varepsilon_2, p)_{\mathfrak{p}_K} = -1$. -/
theorem quadNormResidue_eps2_prime_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2)
      (natUnit cyclotomicEightField p hp.ne_zero) = -1 := by
  have hp2 : p ≠ 2 := by omega
  apply Int.units_ne_iff_eq_neg.mp
  rw [ne_eq, quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv eps2,
    isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one hp hp2 (by omega) hpv eps2,
    eps2_pow_of_mod_eight_eq_three_or_five hp (.inl hp8) hpv,
    Odd.neg_one_pow ⟨2 * (p / 8), by omega⟩]
  exact neg_one_ne_one_in_quotient hp hp2 hpv

private lemma quadNormResidue_zeta8_prime_eq_neg_one_of_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp1 : p % 8 ≠ 1) (hodd : Odd (p ^ 2 / 8)) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
      (natUnit cyclotomicEightField p hp.ne_zero) = -1 := by
  apply Int.units_ne_iff_eq_neg.mp
  rw [ne_eq, quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv zeta8,
    isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one hp hp2 hp1 hpv zeta8,
    zeta8_pow_mod_eight_ne_one hp hp2, hodd.neg_one_pow]
  exact neg_one_ne_one_in_quotient hp hp2 hpv

/-- For $p \equiv 3 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = -1$. -/
theorem quadNormResidue_zeta8_prime_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
      (natUnit cyclotomicEightField p hp.ne_zero) = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 3 := ⟨p / 8, by omega⟩
  refine quadNormResidue_zeta8_prime_eq_neg_one_of_odd hp (by omega) (by omega)
    ⟨4 * k ^ 2 + 3 * k, by
      rw [hk, show (8 * k + 3) ^ 2 = 8 * (2 * (4 * k ^ 2 + 3 * k) + 1) + 1 by ring,
        Nat.mul_add_div (by decide)]; omega⟩ hpv

/-- For $p \equiv 3 \pmod 8$ prime and $\mathfrak{p}_K \mid p$, both
$(\varepsilon_2, p)_{\mathfrak{p}_K}$ and $(\zeta_8, p)_{\mathfrak{p}_K}$ equal $-1$. -/
theorem quadNormResidue_of_mod_eight_eq_three {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2) (natUnit cyclotomicEightField p hp.ne_zero) = -1 ∧
      quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) = -1 :=
  ⟨quadNormResidue_eps2_prime_of_mod_eight_eq_three hp hp8 hpv,
    quadNormResidue_zeta8_prime_of_mod_eight_eq_three hp hp8 hpv⟩

/-- For $p \equiv 5 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = -1$. -/
theorem quadNormResidue_zeta8_prime_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
      (natUnit cyclotomicEightField p hp.ne_zero) = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 5 := ⟨p / 8, by omega⟩
  refine quadNormResidue_zeta8_prime_eq_neg_one_of_odd hp (by omega) (by omega)
    ⟨4 * k ^ 2 + 5 * k + 1, by
      rw [hk, show (8 * k + 5) ^ 2 = 8 * (2 * (4 * k ^ 2 + 5 * k + 1) + 1) + 1 by ring,
        Nat.mul_add_div (by decide)]; omega⟩ hpv

/-- For $p \equiv 5 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\varepsilon_2, p)_{\mathfrak{p}_K} = 1$. -/
theorem quadNormResidue_eps2_prime_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2)
      (natUnit cyclotomicEightField p hp.ne_zero) = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv eps2,
    isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one hp hp2 (by omega) hpv eps2,
    eps2_pow_of_mod_eight_eq_three_or_five hp (.inr hp8) hpv]
  exact Even.neg_one_pow ⟨2 * (p / 8) + 1, by omega⟩

/-- For $p \equiv 5 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = -1$ and $(\varepsilon_2, p)_{\mathfrak{p}_K} = 1$. -/
theorem quadNormResidue_of_mod_eight_eq_five {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) = -1 ∧
      quadNormResidue v (ringOfIntegersUnit eps2)
        (natUnit cyclotomicEightField p hp.ne_zero) = 1 :=
  ⟨quadNormResidue_zeta8_prime_of_mod_eight_eq_five hp hp8 hpv,
    quadNormResidue_eps2_prime_of_mod_eight_eq_five hp hp8 hpv⟩

/-- For $p \equiv 7 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\varepsilon_2, p)_{\mathfrak{p}_K} = 1$. -/
theorem quadNormResidue_eps2_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2)
      (natUnit cyclotomicEightField p hp.ne_zero) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  let _ := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  have := charP_quotient_of_natCast_mem hp hpv
  rw [quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv eps2,
    isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one hp hp2 (by omega) hpv eps2]
  have h2_zmod : (2 : ZMod p) ^ (p / 2) = 1 := by
    simpa [ZMod.card p] using (FiniteField.isSquare_iff (by rwa [ZMod.ringChar_zmod_n p])
      (zmod_two_ne_zero hp hp2)).mp ((ZMod.exists_sq_eq_two_iff hp2).mpr (.inr hp8))
  set r : 𝓞 cyclotomicEightField ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal sqrt2Int
  have hr_p : r ^ p = r := by
    simpa [r] using sqrt2Int_quotient_pow_prime hp hp2 hpv (c := 1) (by simpa using h2_zmod)
  have he_def : Ideal.Quotient.mk v.asIdeal (eps2 : 𝓞 cyclotomicEightField) = 1 + r := by
    rw [coe_eps2_eq_one_add_sqrt2Int, map_add, map_one]
  have he_pm1 : (1 + r) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ (he_def ▸ (eps2.isUnit.map (Ideal.Quotient.mk v.asIdeal)).ne_zero)
    rw [← pow_succ, show p - 1 + 1 = p by omega, add_pow_char, one_pow, hr_p, one_mul]
  have hdiv : p ^ 2 / 2 = (p - 1) * ((p + 1) / 2) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 7 := ⟨p / 8, by omega⟩
    rw [hk, show 8 * k + 7 - 1 = 8 * k + 6 by omega, show (8 * k + 7 + 1) / 2 = 4 * k + 4 by omega,
      show (8 * k + 7) ^ 2 = 2 * ((8 * k + 6) * (4 * k + 4)) + 1 by ring,
      Nat.mul_add_div (by decide)]; omega
  rw [he_def, hdiv, pow_mul, he_pm1, one_pow]

/-- For $p \equiv 7 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = 1$. -/
theorem quadNormResidue_zeta8_prime_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
      (natUnit cyclotomicEightField p hp.ne_zero) = 1 := by
  have hp2 : p ≠ 2 := by omega
  rw [quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv zeta8,
    isSquare_quotient_iff_pow_eq_one_of_mod_eight_ne_one hp hp2 (by omega) hpv zeta8,
    zeta8_pow_mod_eight_ne_one hp hp2]
  obtain ⟨k, hk⟩ : ∃ k, p = 8 * k + 7 := ⟨p / 8, by omega⟩
  exact Even.neg_one_pow ⟨4 * k ^ 2 + 7 * k + 3, by
    rw [hk, show (8 * k + 7) ^ 2 = 8 * (2 * (4 * k ^ 2 + 7 * k + 3)) + 1 by ring,
      Nat.mul_add_div (by decide)]; omega⟩

/-- For $p \equiv 7 \pmod 8$ prime and $\mathfrak{p}_K \mid p$, both
$(\varepsilon_2, p)_{\mathfrak{p}_K}$ and $(\zeta_8, p)_{\mathfrak{p}_K}$ equal $1$. -/
theorem quadNormResidue_of_mod_eight_eq_seven {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2) (natUnit cyclotomicEightField p hp.ne_zero) = 1 ∧
      quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) = 1 :=
  ⟨quadNormResidue_eps2_prime_of_mod_eight_eq_seven hp hp8 hpv,
    quadNormResidue_zeta8_prime_of_mod_eight_eq_seven hp hp8 hpv⟩

private noncomputable def quotientEquivZModOfModEightEqOne {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    (𝓞 cyclotomicEightField ⧸ v.asIdeal) ≃+* ZMod p := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  let _ := @Ideal.Quotient.field _ _ v.asIdeal v.isMaximal
  have := charP_quotient_of_natCast_mem hp hpv
  have hcard := natCard_quotient_cyclotomicEightField_of_odd_prime hp hp2 hpv
  simp only [hp8, ↓reduceIte, pow_one] at hcard
  have : Finite (𝓞 cyclotomicEightField ⧸ v.asIdeal) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 cyclotomicEightField ⧸ v.asIdeal)
  let ι : ZMod p →+* (𝓞 cyclotomicEightField ⧸ v.asIdeal) := ZMod.castHom dvd_rfl _
  exact (RingEquiv.ofBijective ι ((Fintype.bijective_iff_injective_and_card ι).mpr
    ⟨ι.injective, by rw [ZMod.card p, Fintype.card_eq_nat_card, hcard]⟩)).symm

private lemma cast_zmod_quadNormResidue_unit_prime_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) (u : (𝓞 cyclotomicEightField)ˣ) :
    (((quadNormResidue v (ringOfIntegersUnit u)
        (natUnit cyclotomicEightField p hp.ne_zero) : ℤˣ) : ℤ) : ZMod p) =
      (quotientEquivZModOfModEightEqOne hp hp8 hpv
        (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField))) ^ (p / 2) := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  let φ := quotientEquivZModOfModEightEqOne hp hp8 hpv
  set z : ZMod p := φ (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField))
  have hz0 : z ≠ 0 := (u.isUnit.map (φ.toRingHom.comp (Ideal.Quotient.mk v.asIdeal))).ne_zero
  have hrchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; exact hp2
  have hsq_iff : IsSquare (Ideal.Quotient.mk v.asIdeal (u : 𝓞 cyclotomicEightField)) ↔
      IsSquare z :=
    ⟨fun ⟨c, hc⟩ ↦ ⟨φ c, by dsimp only [z]; rw [← map_mul, ← hc]⟩,
      fun ⟨c, hc⟩ ↦ ⟨φ.symm c, by rw [← map_mul, ← hc, φ.symm_apply_apply]⟩⟩
  rcases Int.units_eq_one_or (quadNormResidue v (ringOfIntegersUnit u)
      (natUnit cyclotomicEightField p hp.ne_zero)) with h1 | hm1
  · rw [h1, Units.val_one, Int.cast_one]
    have hp1 := (FiniteField.isSquare_iff hrchar hz0).mp
      (hsq_iff.mp ((quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv u).mp h1))
    rwa [ZMod.card p, eq_comm] at hp1
  · rw [hm1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    have hnsq : ¬ IsSquare z := fun hsq ↦ absurd (hm1.symm.trans
      ((quadNormResidue_unit_prime_eq_one_iff_isSquare hp hp2 hpv u).mpr (hsq_iff.mpr hsq)))
      (by decide)
    simpa only [ZMod.card p, eq_comm] using (FiniteField.pow_dichotomy hrchar hz0).resolve_left
      fun hp1 ↦ hnsq ((FiniteField.isSquare_iff hrchar hz0).mpr hp1)

private lemma eq_of_pm_one_of_cast_zmod_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (heq : (a : ZMod p) = (b : ZMod p)) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | rfl | exact absurd (by
      rw [show (2 : ZMod p) = 1 - (-1) by ring, sub_eq_zero]
      first | simpa using heq | simpa using heq.symm) (zmod_two_ne_zero hp hp2)

/-- For $p \equiv 1 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = (-1)^{(p - 1)/8}$. -/
theorem coe_quadNormResidue_zeta8_prime_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    ((quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) : ℤˣ) : ℤ) = (-1) ^ ((p - 1) / 8) := by
  apply eq_of_pm_one_of_cast_zmod_eq hp (by omega)
  · rcases Int.units_eq_one_or (quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero)) with h | h <;> simp [h]
  · rw [← biquadResidueAtTwo_def]; exact biquadResidueAtTwo_eq_one_or_neg_one p
  · rw [cast_zmod_quadNormResidue_unit_prime_of_mod_eight_eq_one hp hp8 hpv zeta8,
      show p / 2 = 4 * ((p - 1) / 8) by omega, pow_mul,
      show (quotientEquivZModOfModEightEqOne hp hp8 hpv
        (Ideal.Quotient.mk v.asIdeal (zeta8 : 𝓞 cyclotomicEightField))) ^ 4 = -1 by
          rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, zeta8_pow_four]; simp]; simp

/-- For $p \equiv 1 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\zeta_8, p)_{\mathfrak{p}_K} = \left(\frac{p}{2}\right)_4$. -/
theorem coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    ((quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) : ℤˣ) : ℤ) = biquadResidueAtTwo p := by
  rw [coe_quadNormResidue_zeta8_prime_of_mod_eight_eq_one hp hp8 hpv, biquadResidueAtTwo_def]

/-- For $p \equiv 1 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$(\varepsilon_2, p)_{\mathfrak{p}_K} =
\left(\frac{2}{p}\right)_4 \left(\frac{p}{2}\right)_4$. -/
theorem coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    ((quadNormResidue v (ringOfIntegersUnit eps2)
        (natUnit cyclotomicEightField p hp.ne_zero) : ℤˣ) : ℤ) =
      biquadResidueTwo p * biquadResidueAtTwo p := by
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  apply eq_of_pm_one_of_cast_zmod_eq hp hp2
  · rcases Int.units_eq_one_or (quadNormResidue v (ringOfIntegersUnit eps2)
        (natUnit cyclotomicEightField p hp.ne_zero)) with h | h <;> simp [h]
  · rcases biquadResidueTwo_eq_one_or_neg_one p with h1 | h1 <;>
      rcases biquadResidueAtTwo_eq_one_or_neg_one p with h2 | h2 <;> simp [h1, h2]
  · let φ := quotientEquivZModOfModEightEqOne hp hp8 hpv
    let ψ : 𝓞 cyclotomicEightField →+* ZMod p := φ.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)
    have hrel : (ψ (zeta8 + 1)) ^ 2 = ψ zeta8 * ψ sqrt2Int * ψ eps2 := by
      simpa [ψ, map_pow, map_mul] using congrArg ψ zeta8_add_one_sq
    have hr2 : (ψ sqrt2Int) ^ 2 = 2 := by rw [← map_pow, sqrt2Int_sq, map_ofNat]
    have hr0 : ψ sqrt2Int ≠ 0 := fun h0 ↦ zmod_two_ne_zero hp hp2 (by rw [← hr2, h0]; simp)
    have hw0 : ψ (zeta8 + 1) ≠ 0 := fun h0 ↦
      mul_ne_zero (mul_ne_zero (zeta8.isUnit.map ψ).ne_zero hr0) (eps2.isUnit.map ψ).ne_zero
        (by rw [← hrel, h0, zero_pow two_ne_zero])
    have hpow := congrArg (fun x : ZMod p ↦ x ^ (p / 2)) hrel
    have hlhs : (ψ (zeta8 + 1) ^ 2) ^ (p / 2) = 1 := by
      rw [← pow_mul, show 2 * (p / 2) = p - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hw0
    have hr_pow : (ψ sqrt2Int) ^ (p / 2) = (biquadResidueTwo p : ZMod p) := by
      rw [show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hr2,
        ← biquadResidueTwo_cast_zmod hp hp8]
    have hz_pow : (ψ zeta8) ^ (p / 2) = (biquadResidueAtTwo p : ZMod p) := by
      change (φ (Ideal.Quotient.mk v.asIdeal (zeta8 : 𝓞 cyclotomicEightField))) ^ (p / 2) = _
      rw [← cast_zmod_quadNormResidue_unit_prime_of_mod_eight_eq_one hp hp8 hpv zeta8,
        coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp hp8 hpv]
    set q : ZMod p := (((quadNormResidue v (ringOfIntegersUnit eps2)
      (natUnit cyclotomicEightField p hp.ne_zero) : ℤˣ) : ℤ) : ZMod p)
    rw [hlhs, mul_pow, mul_pow, hz_pow, hr_pow, show (ψ eps2) ^ (p / 2) = q from
      (cast_zmod_quadNormResidue_unit_prime_of_mod_eight_eq_one hp hp8 hpv eps2).symm] at hpow
    have h12 : ((biquadResidueTwo p : ZMod p) * (biquadResidueAtTwo p : ZMod p)) ^ 2 = 1 := by
      rcases biquadResidueTwo_eq_one_or_neg_one p with h1 | h1 <;>
        rcases biquadResidueAtTwo_eq_one_or_neg_one p with h2 | h2 <;> simp [h1, h2]
    rw [← one_mul q, ← h12, sq, mul_assoc, mul_comm (biquadResidueTwo p : ZMod p), mul_assoc,
      ← mul_assoc (biquadResidueAtTwo p : ZMod p), ← hpow, mul_one, mul_comm, ← Int.cast_mul]

/-- For $p \equiv 1 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$\left(\frac{\zeta_8, p}{\mathfrak{p}_K}\right) = 1 \iff p \equiv 1 \pmod{16}$. -/
theorem quadNormResidue_zeta8_prime_eq_one_iff_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit zeta8)
        (natUnit cyclotomicEightField p hp.ne_zero) = 1 ↔ p % 16 = 1 := by
  rw [Units.ext_iff, Units.val_one,
    coe_quadNormResidue_zeta8_prime_eq_biquadResidueAtTwo hp hp8 hpv,
    biquadResidueAtTwo_eq_one_iff_mod_sixteen hp8]

/-- For $p \equiv 1 \pmod 8$ prime and $\mathfrak{p}_K \mid p$,
$\left(\frac{\varepsilon_2, p}{\mathfrak{p}_K}\right) = 1 \iff
\left(\frac{2}{p}\right)_4 = \left(\frac{p}{2}\right)_4$. -/
theorem quadNormResidue_eps2_prime_eq_one_iff_of_mod_eight_eq_one {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1) {v : HeightOneSpectrum (𝓞 cyclotomicEightField)}
    (hpv : (p : 𝓞 cyclotomicEightField) ∈ v.asIdeal) :
    quadNormResidue v (ringOfIntegersUnit eps2)
        (natUnit cyclotomicEightField p hp.ne_zero) = 1 ↔
      biquadResidueTwo p = biquadResidueAtTwo p := by
  rw [Units.ext_iff, Units.val_one, coe_quadNormResidue_eps2_prime_of_mod_eight_eq_one hp hp8 hpv]
  rcases biquadResidueTwo_eq_one_or_neg_one p with h1 | h1 <;>
    rcases biquadResidueAtTwo_eq_one_or_neg_one p with h2 | h2 <;> simp [h1, h2]

end Papers.arxiv_1905_01225
