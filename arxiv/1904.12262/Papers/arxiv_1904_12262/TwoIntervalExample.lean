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

public import Papers.arxiv_1904_12262.DiffractionExamples

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-!
# Example 3.3: Periodic Non-Lattice Tile with Pure-Point Non-Proper Weak Tiling

Formalization of Example 3.3 (Section 3.3, lines 1059–1079) of Nir Lev and
Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*
(`arXiv:1904.12262v4`), under standard Lean axioms:

For $\Omega = [0, \tfrac{1}{2}] \cup [1, \tfrac{3}{2}] \subset \mathbb{R}^1$ and
$\Lambda = 2\mathbb{Z} \cup (2\mathbb{Z} + \tfrac{1}{2})$:
1. $\Omega$ tiles $\mathbb{R}$ properly with respect to $\Lambda$, and $\Lambda$ is also a
   Lebesgue spectrum for $\Omega$.
2. $\Lambda$ is $2$-periodic, yet is neither an additive subgroup nor a $\mathbb{Z}$-lattice.
3. For every $n \ge 1$ and $\Lambda_n = \Lambda \cap [-2n, 2n)$, the finite-average measure
   $\nu_n = |\Lambda_n|^{-1} (\delta_\Lambda \ast \delta_{-\Lambda_n})$ coincides with
   $\gamma = \sum_{k \in \mathbb{Z}} \cos^2(\pi k / 4)\,\delta_{k/2}$ (independent of $n$), so
   $\nu_n \to \gamma$ vaguely.
4. By the Poisson summation formula, $\widehat{\gamma} = \gamma$.
5. The resulting weak tiling measure
   $\mu = m(\Omega)^{-1} \widehat{\gamma}|_{\Delta(\Omega)^\complement}$
   $= \gamma|_{\{0\}^\complement}$ of $\Omega^\complement$ is a pure-point measure (supported on
   $\tfrac{1}{2}\mathbb{Z} \setminus \{0\}$, mutually singular with Lebesgue measure, with zero
   diffuse/atomless restriction), yet is **not** a proper tiling measure.

## Main declarations

- `Papers.arxiv_1904_12262.twoIntervalSet`
- `Papers.arxiv_1904_12262.twoIntervalTransSet`
- `Papers.arxiv_1904_12262.twoIntervalTruncation`
- `Papers.arxiv_1904_12262.twoIntervalAutocorrelation`
- `Papers.arxiv_1904_12262.isProperTilingMeasure_univ_twoInterval`
- `Papers.arxiv_1904_12262.hasLebesgueSpectrum_twoIntervalSet`
- `Papers.arxiv_1904_12262.twoInterval_truncation_conv_eq_autocorrelation`
- `Papers.arxiv_1904_12262.twoInterval_fourier_self_dual`
- `Papers.arxiv_1904_12262.twoInterval_autocorrelation_diffraction_weakTiling`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`): Section 3.3 (lines
1059–1079, Example 3.3).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Definitions and basic geometric/arithmetic properties -/

section DefinitionsAndBasic

/-- The two-interval domain $\Omega = [0, \tfrac{1}{2}] \cup [1, \tfrac{3}{2}] \subset \mathbb{R}^1$
embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def twoIntervalSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)}

/-- Definitional expansion of `twoIntervalSet`. -/
theorem twoIntervalSet_def :
    twoIntervalSet = {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)} := by
  unfold twoIntervalSet; rfl

/-- Membership characterization for `twoIntervalSet`. -/
@[simp, grind =]
theorem mem_twoIntervalSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoIntervalSet ↔ x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2) := Iff.rfl

/-- The periodic non-lattice translation and spectrum set
$\Lambda = 2\mathbb{Z} \cup (2\mathbb{Z} + \tfrac{1}{2}) \subset \mathbb{R}^1$. -/
def twoIntervalTransSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ m : ℤ, x 0 = 2 * (m : ℝ) ∨ x 0 = 2 * (m : ℝ) + 1 / 2}

/-- Definitional expansion of `twoIntervalTransSet`. -/
theorem twoIntervalTransSet_def :
    twoIntervalTransSet = {x | ∃ m : ℤ, x 0 = 2 * (m : ℝ) ∨ x 0 = 2 * (m : ℝ) + 1 / 2} := by
  unfold twoIntervalTransSet; rfl

/-- Membership characterization for `twoIntervalTransSet`. -/
@[simp, grind =]
theorem mem_twoIntervalTransSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoIntervalTransSet ↔ ∃ m : ℤ, x 0 = 2 * (m : ℝ) ∨ x 0 = 2 * (m : ℝ) + 1 / 2 := Iff.rfl

/-- The half-open interval truncation $\Lambda_n = \Lambda \cap [-2n, 2n)$ of
`twoIntervalTransSet`. -/
def twoIntervalTruncation (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  twoIntervalTransSet ∩ {x | x 0 ∈ Set.Ico (-(2 * (n : ℝ))) (2 * (n : ℝ))}

/-- Definitional expansion of `twoIntervalTruncation`. -/
theorem twoIntervalTruncation_def (n : ℕ) :
    twoIntervalTruncation n =
      twoIntervalTransSet ∩ {x | x 0 ∈ Set.Ico (-(2 * (n : ℝ))) (2 * (n : ℝ))} := by
  unfold twoIntervalTruncation; rfl

/-- Membership characterization for `twoIntervalTruncation`. -/
@[simp, grind =]
theorem mem_twoIntervalTruncation_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoIntervalTruncation n ↔
      x ∈ twoIntervalTransSet ∧ x 0 ∈ Set.Ico (-(2 * (n : ℝ))) (2 * (n : ℝ)) := Iff.rfl

/-- The explicit autocorrelation measure
$\gamma = \sum_{k \in \mathbb{Z}} \cos^2(\tfrac{\pi k}{4})\,\delta_{k/2}$ on $\mathbb{R}^1$. -/
def twoIntervalAutocorrelation : Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.sum fun k : ℤ ↦
    ENNReal.ofReal (Real.cos (Real.pi * (k : ℝ) / 4) ^ 2) • Measure.dirac (e₁ ((k : ℝ) / 2))

/-- Definitional expansion of `twoIntervalAutocorrelation`. -/
theorem twoIntervalAutocorrelation_def :
    twoIntervalAutocorrelation =
      Measure.sum fun k : ℤ ↦
        ENNReal.ofReal (Real.cos (Real.pi * (k : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((k : ℝ) / 2)) := by
  unfold twoIntervalAutocorrelation; rfl

/-- `twoIntervalSet` is compact. -/
theorem isCompact_twoIntervalSet : IsCompact twoIntervalSet := by
  have heq : twoIntervalSet =
      e1CLE.symm '' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) := by
    ext x; simp only [mem_twoIntervalSet_iff, Set.mem_image, e1CLE_symm_apply]
    exact ⟨fun hx ↦ ⟨x 0, hx, e₁_ext (e₁_apply (x 0) 0)⟩,
      fun ⟨t, ht, htx⟩ ↦ by rw [← htx, e₁_apply]; exact ht⟩
  rw [heq]
  exact (isCompact_Icc.union isCompact_Icc).image e1CLE.symm.continuous

/-- `twoIntervalSet` is bounded. -/
theorem isBounded_twoIntervalSet : Bornology.IsBounded twoIntervalSet :=
  isCompact_twoIntervalSet.isBounded

/-- `twoIntervalSet` is Borel measurable. -/
theorem measurableSet_twoIntervalSet : MeasurableSet twoIntervalSet :=
  isCompact_twoIntervalSet.isClosed.measurableSet

/-- The Lebesgue volume of `twoIntervalSet` is `1`. -/
@[simp]
theorem volume_twoIntervalSet : volume twoIntervalSet = 1 := by
  have hpre : equivR1 ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
      twoIntervalSet := by ext x; simp
  rw [← hpre, measurePreserving_equivR1.measure_preimage
    (measurableSet_Icc.union measurableSet_Icc).nullMeasurableSet]
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
  rw [measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Real-valued Lebesgue volume of `twoIntervalSet` equals `1`. -/
@[simp]
theorem volumeReal_twoIntervalSet : volume.real twoIntervalSet = 1 := by
  simp [Measure.real_def]

/-- Half-integer residue characterization of `twoIntervalTransSet`:
$x \in \Lambda \iff \exists k \in \mathbb{Z},\; x_0 = k/2 \land (k \bmod 4 \in \{0, 1\})$. -/
theorem mem_twoIntervalTransSet_iff_half_int {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ twoIntervalTransSet ↔
      ∃ k : ℤ, x 0 = (k : ℝ) / 2 ∧ (k % 4 = 0 ∨ k % 4 = 1) := by
  rw [mem_twoIntervalTransSet_iff]
  constructor
  · rintro ⟨m, h | h⟩
    · exact ⟨4 * m, by rw [h]; push_cast; ring, Or.inl (by omega)⟩
    · exact ⟨4 * m + 1, by rw [h]; push_cast; ring, Or.inr (by omega)⟩
  · rintro ⟨k, hk, hmod⟩
    refine ⟨k / 4, ?_⟩
    generalize hm : k / 4 = m
    rcases hmod with h0 | h1
    · have hk4 : k = 4 * m := by omega
      left; rw [hk, hk4]; push_cast; ring
    · have hk4 : k = 4 * m + 1 := by omega
      right; rw [hk, hk4]; push_cast; ring

/-- `twoIntervalTransSet` is periodic under translation by `e₁ 2` (and any `e₁ (2 * r)`,
`r ∈ ℤ`). -/
theorem vadd_two_mul_int_twoIntervalTransSet (r : ℤ) :
    e₁ (2 * (r : ℝ)) +ᵥ twoIntervalTransSet = twoIntervalTransSet := by
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_twoIntervalTransSet_iff,
    PiLp.add_apply, PiLp.neg_apply, e₁_apply]
  constructor
  · rintro ⟨m, h | h⟩
    · exact ⟨m + r, Or.inl (by push_cast; linarith)⟩
    · exact ⟨m + r, Or.inr (by push_cast; linarith)⟩
  · rintro ⟨m, h | h⟩
    · exact ⟨m - r, Or.inl (by push_cast; linarith)⟩
    · exact ⟨m - r, Or.inr (by push_cast; linarith)⟩

/-- `twoIntervalTransSet` is `2`-periodic: `e₁ 2 +ᵥ Λ = Λ`. -/
theorem vadd_two_twoIntervalTransSet :
    e₁ 2 +ᵥ twoIntervalTransSet = twoIntervalTransSet := by
  simpa using vadd_two_mul_int_twoIntervalTransSet 1

/-- `e₁ 1 ∉ twoIntervalTransSet`, witnessing failure of additive closure (`1/2 + 1/2 = 1`). -/
theorem e1_one_notMem_twoIntervalTransSet : e₁ 1 ∉ twoIntervalTransSet := by
  rw [mem_twoIntervalTransSet_iff_half_int]
  rintro ⟨k, hk, hmod⟩
  rw [e₁_apply] at hk
  have hk2 : (k : ℝ) = 2 := by linarith
  have hk_int : k = 2 := by exact_mod_cast hk2
  omega

/-- `twoIntervalTransSet` is not the carrier of any additive subgroup of `ℝ^1`. -/
theorem not_exists_addSubgroup_twoIntervalTransSet :
    ¬ ∃ H : AddSubgroup (EuclideanSpace ℝ (Fin 1)), (H : Set _) = twoIntervalTransSet := by
  rintro ⟨H, hH⟩
  have hhalf : e₁ (1 / 2) ∈ H := by
    rw [← SetLike.mem_coe, hH, mem_twoIntervalTransSet_iff]
    exact ⟨0, Or.inr (by simp)⟩
  have hone : e₁ 1 ∈ twoIntervalTransSet := by
    rw [← hH, SetLike.mem_coe, show e₁ 1 = e₁ (1 / 2) + e₁ (1 / 2) by
      rw [← e₁_add]; norm_num]
    exact H.add_mem hhalf hhalf
  exact e1_one_notMem_twoIntervalTransSet hone

/-- `twoIntervalTransSet` is not a `ℤ`-submodule (in particular, not a lattice) in `ℝ^1`. -/
theorem not_exists_submodule_twoIntervalTransSet :
    ¬ ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)), (L : Set _) = twoIntervalTransSet := by
  rintro ⟨L, hL⟩
  exact not_exists_addSubgroup_twoIntervalTransSet ⟨L.toAddSubgroup, hL⟩

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- `twoIntervalTransSet` is uniformly discrete with separation at least `1 / 2`. -/
theorem isUniformlyDiscrete_twoIntervalTransSet :
    IsUniformlyDiscrete twoIntervalTransSet := by
  refine isUniformlyDiscrete_iff.mpr ⟨1 / 2, by norm_num, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨k₁, hk₁, _⟩ := mem_twoIntervalTransSet_iff_half_int.mp hx
  obtain ⟨k₂, hk₂, _⟩ := mem_twoIntervalTransSet_iff_half_int.mp hy
  have hkne : k₁ ≠ k₂ := fun heq ↦ hne (e₁_ext (by rw [hk₁, hk₂, heq]))
  have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    have : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hkne)
    exact_mod_cast this
  rw [dist_eq_norm, norm_fin_one, PiLp.sub_apply, hk₁, hk₂,
    show (k₁ : ℝ) / 2 - (k₂ : ℝ) / 2 = ((k₁ : ℝ) - (k₂ : ℝ)) / 2 by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end DefinitionsAndBasic

/-! ### 2. Proper tiling and Lebesgue spectrum properties -/

section TilingAndSpectrum

/-- `twoIntervalSet` tiles `ℝ^1` by translations along `twoIntervalTransSet` (`∃! λ ∈ Λ` a.e.). -/
theorem ae_existsUnique_vadd_twoIntervalSet :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∃! t, t ∈ twoIntervalTransSet ∧ x ∈ t +ᵥ twoIntervalSet := by
  let S_half : Set (EuclideanSpace ℝ (Fin 1)) := Set.range fun k : ℤ ↦ e₁ ((k : ℝ) / 2)
  have hnull : volume S_half = 0 := (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hnot_int : ∀ d : ℤ, 2 * x 0 ≠ (d : ℝ) := fun d hd ↦ hx ⟨d, e₁_ext (by simp [← hd])⟩
  let q : ℤ := ⌊2 * x 0⌋
  have hq_lt : (q : ℝ) < 2 * x 0 := lt_of_le_of_ne (Int.floor_le (2 * x 0)) (hnot_int q).symm
  have hlt_q1 : 2 * x 0 < (q : ℝ) + 1 := Int.lt_floor_add_one (2 * x 0)
  have hcov_iff (d : ℤ) :
      x ∈ e₁ ((d : ℝ) / 2) +ᵥ twoIntervalSet ↔ d = q ∨ d = q - 2 := by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_twoIntervalSet_iff, PiLp.add_apply,
      PiLp.neg_apply, e₁_apply, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left
        have hd_lo : (d : ℝ) < (q : ℝ) + 1 := by linarith
        have hd_hi : (q : ℝ) - 1 < (d : ℝ) := by linarith
        have h1' : d < q + 1 := by exact_mod_cast hd_lo
        have h2' : q - 1 < d := by exact_mod_cast hd_hi
        omega
      · right
        have hd_lo : (d : ℝ) < (q : ℝ) - 1 := by linarith
        have hd_hi : (q : ℝ) - 3 < (d : ℝ) := by linarith
        have h1' : d < q - 1 := by exact_mod_cast hd_lo
        have h2' : q - 3 < d := by exact_mod_cast hd_hi
        omega
    · rintro (rfl | rfl)
      · left; exact ⟨by linarith, by linarith⟩
      · right; push_cast; exact ⟨by linarith, by linarith⟩
  let d₀ : ℤ := if q % 4 = 0 ∨ q % 4 = 1 then q else q - 2
  have hd₀_mod : d₀ % 4 = 0 ∨ d₀ % 4 = 1 := by
    dsimp only [d₀]; split_ifs with h
    · exact h
    · omega
  have hd₀_or : d₀ = q ∨ d₀ = q - 2 := by dsimp only [d₀]; split_ifs <;> simp
  refine ⟨e₁ ((d₀ : ℝ) / 2),
    ⟨mem_twoIntervalTransSet_iff_half_int.mpr ⟨d₀, e₁_apply _ 0, hd₀_mod⟩,
      (hcov_iff d₀).mpr hd₀_or⟩,
    fun t ⟨htΛ, hxt⟩ ↦ ?_⟩
  obtain ⟨d, htd, hd_mod⟩ := mem_twoIntervalTransSet_iff_half_int.mp htΛ
  have hteq : t = e₁ ((d : ℝ) / 2) := e₁_ext (by rw [htd, e₁_apply])
  rw [hteq] at hxt ⊢
  have hd_or : d = q ∨ d = q - 2 := (hcov_iff d).mp hxt
  have hdd₀ : d = d₀ := by omega
  rw [hdd₀]

/-- `twoIntervalSet` is a translational tile in `ℝ^1`. -/
theorem isTranslationalTile_twoIntervalSet : IsTranslationalTile twoIntervalSet :=
  isTranslationalTile_iff_exists_ae_unique.mpr
    ⟨measurableSet_twoIntervalSet, by simp, by simp, twoIntervalTransSet,
      ae_existsUnique_vadd_twoIntervalSet⟩

/-- `twoIntervalSet` tiles `ℝ^1` properly with respect to `countingOn twoIntervalTransSet`. -/
theorem isProperTilingMeasure_univ_twoInterval :
    IsProperTilingMeasure twoIntervalSet Set.univ (countingOn twoIntervalTransSet) := by
  have hUD := isUniformlyDiscrete_twoIntervalTransSet
  have hcnt := countable_of_isUniformlyDiscrete hUD
  have hlf := (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD).isLocallyFiniteMeasure
  refine isProperTilingMeasure_iff.mpr ⟨isWeakTilingMeasure_iff.mpr ⟨hlf, ?_⟩,
    twoIntervalTransSet, rfl⟩
  filter_upwards [ae_existsUnique_vadd_twoIntervalSet] with x ⟨t₀, ⟨ht₀Λ, hxt₀⟩, huniq⟩
  rw [indicatorConv_apply, Set.indicator_univ,
    integral_countingOn hcnt (integrable_indicator_sub measurableSet_twoIntervalSet
      isBounded_twoIntervalSet _ x)]
  have hmem_iff (z : EuclideanSpace ℝ (Fin 1)) :
      x - z ∈ twoIntervalSet ↔ x ∈ z +ᵥ twoIntervalSet := by
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [tsum_eq_single ⟨t₀, ht₀Λ⟩]
  · exact Set.indicator_of_mem ((hmem_iff t₀).mpr hxt₀) _
  · rintro ⟨y, hyΛ⟩ hne
    exact Set.indicator_of_notMem (fun hxy ↦ hne <| Subtype.ext <|
      huniq y ⟨hyΛ, (hmem_iff y).mp hxy⟩) _

private lemma fourierMeasure_twoIntervalSet_apply (u : ℝ) :
    fourierMeasure (volume.restrict twoIntervalSet) (e₁ u) =
      (1 + Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I)) *
        ∫ t in Set.Ico (0 : ℝ) (1 / 2),
          Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hpre : equivR1 ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
      twoIntervalSet := by ext x; simp
  have hexp_eq : ∀ x, expChar (e₁ u) x = (expChar (e₁ u) ∘ equivR1.symm) (equivR1 x) :=
    fun x ↦ by simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  simp_rw [fourierMeasure_def, ← hpre, hexp_eq]
  rw [measurePreserving_equivR1.setIntegral_preimage_emb equivR1.measurableEmbedding
    (expChar (e₁ u) ∘ equivR1.symm) _]
  have hcongr : ∀ t : ℝ, (expChar (e₁ u) ∘ equivR1.symm) t = g t := fun t ↦ by
    dsimp only [Function.comp_apply, g]
    rw [equivR1_symm_apply, expChar_def, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [e₁_apply, RCLike.inner_apply, conj_trivial]
    congr 1; push_cast; ring
  simp_rw [hcongr]
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
  rw [setIntegral_union hdisj measurableSet_Icc
    hg_cont.integrableOn_Icc hg_cont.integrableOn_Icc,
    ← setIntegral_congr_set Ico_ae_eq_Icc, ← setIntegral_congr_set Ico_ae_eq_Icc]
  have hshift : ∫ t in Set.Ico (1 : ℝ) (3 / 2), g t =
      Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) *
        ∫ t in Set.Ico (0 : ℝ) (1 / 2), g t := by
    calc ∫ t in Set.Ico (1 : ℝ) (3 / 2), g t
        = ((1 / 2 : ℝ) : ℂ) * ∫ s in Set.Ico (0 : ℝ) 1, g (1 + 1 / 2 * s) := by
            rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
              setIntegral_Ico_affine (by norm_num : (0 : ℝ) < 1 / 2) g, Complex.real_smul]
      _ = ((1 / 2 : ℝ) : ℂ) * ∫ s in Set.Ico (0 : ℝ) 1,
            Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) * g (1 / 2 * s) := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Ico fun s _ ↦ ?_
            dsimp only [g]
            rw [← Complex.exp_add]; congr 1; push_cast; ring
      _ = Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) *
            ∫ t in Set.Ico (0 : ℝ) (1 / 2), g t := by
            have h0_aff : ∫ t in Set.Ico (0 : ℝ) (1 / 2), g t =
                ((1 / 2 : ℝ) : ℂ) * ∫ s in Set.Ico (0 : ℝ) 1, g (1 / 2 * s) := by
              simpa only [zero_add, Complex.real_smul] using
                setIntegral_Ico_affine (a := 0) (by norm_num : (0 : ℝ) < 1 / 2) g
            rw [integral_const_mul, h0_aff]; ring
  rw [hshift]; ring

private lemma integral_Ico_half_two_mul_int_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ t in Set.Ico (0 : ℝ) (1 / 2),
      Complex.exp (-(2 * Real.pi * (2 * (m : ℝ)) * t : ℝ) * Complex.I) = 0 := by
  let α : ℂ := -(4 * (Real.pi : ℂ) * (m : ℂ) * Complex.I)
  have hα_ne : α ≠ 0 := by
    dsimp [α]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero)
  have hfun : (fun t : ℝ ↦
      Complex.exp (-(2 * Real.pi * (2 * (m : ℝ)) * t : ℝ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) := by
    ext t; dsimp [α]; congr 1; push_cast; ring
  rw [hfun, setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let F : ℝ → ℂ := fun t ↦ Complex.exp (α * (t : ℂ)) / α
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F (Complex.exp (α * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) α t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
    simpa [F, mul_div_cancel_right₀ _ hα_ne] using h1.cexp.div_const α
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (α * (x : ℂ))).intervalIntegrable _ _)]
  dsimp only [F]
  have h1 : Complex.exp (α * ((1 / 2 : ℝ) : ℂ)) = 1 := by
    rw [show α * ((1 / 2 : ℝ) : ℂ) = (-(m : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
      dsimp [α]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-m)
  rw [h1]; simp

/-- **Spectrum property in Example 3.3**: `twoIntervalTransSet` is a Lebesgue
spectrum for `twoIntervalSet`. -/
theorem hasLebesgueSpectrum_twoIntervalSet :
    HasLebesgueSpectrum twoIntervalSet twoIntervalTransSet := by
  have hmeas := measurableSet_twoIntervalSet
  have hvol := volume_twoIntervalSet
  have hpos : 0 < volume twoIntervalSet := by simp [hvol]
  have hfin : volume twoIntervalSet < ⊤ := by simp [hvol]
  rw [hasLebesgueSpectrum_iff_orthogonal]
  refine ⟨hmeas, hpos, hfin, ?_, ?_⟩
  · intro l₁ l₂ hne
    rw [inner_posExpCharLp hfin]
    have hl₁ := l₁.2; have hl₂ := l₂.2
    rw [mem_twoIntervalTransSet_iff] at hl₁ hl₂
    have heq_e1 : l₁.1 - l₂.1 = e₁ (l₁.1 0 - l₂.1 0) := e₁_ext (by simp)
    rw [heq_e1, fourierMeasure_twoIntervalSet_apply]
    obtain ⟨m₁, h₁ | h₁⟩ := hl₁ <;> obtain ⟨m₂, h₂ | h₂⟩ := hl₂
    · have hm_ne : m₁ - m₂ ≠ 0 := fun h0 ↦ hne <| Subtype.ext <| e₁_ext <| by
        rw [h₁, h₂, sub_eq_zero.mp h0]
      rw [show l₁.1 0 - l₂.1 0 = 2 * ((m₁ - m₂ : ℤ) : ℝ) by rw [h₁, h₂]; push_cast; ring,
        integral_Ico_half_two_mul_int_eq_zero hm_ne, mul_zero]
    · have hexp : 1 + Complex.exp (-(2 * Real.pi * (l₁.1 0 - l₂.1 0) : ℝ) * Complex.I) = 0 := by
        rw [show (-(2 * Real.pi * (l₁.1 0 - l₂.1 0) : ℝ) * Complex.I) =
            ((-(2 * (m₁ - m₂)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
              Real.pi * Complex.I by rw [h₁, h₂]; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
        ring
      rw [hexp, zero_mul]
    · have hexp : 1 + Complex.exp (-(2 * Real.pi * (l₁.1 0 - l₂.1 0) : ℝ) * Complex.I) = 0 := by
        rw [show (-(2 * Real.pi * (l₁.1 0 - l₂.1 0) : ℝ) * Complex.I) =
            ((-(2 * (m₁ - m₂) + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
              Real.pi * Complex.I by rw [h₁, h₂]; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
        ring
      rw [hexp, zero_mul]
    · have hm_ne : m₁ - m₂ ≠ 0 := fun h0 ↦ hne <| Subtype.ext <| e₁_ext <| by
        rw [h₁, h₂, sub_eq_zero.mp h0]
      rw [show l₁.1 0 - l₂.1 0 = 2 * ((m₁ - m₂ : ℤ) : ℝ) by rw [h₁, h₂]; push_cast; ring,
        integral_Ico_half_two_mul_int_eq_zero hm_ne, mul_zero]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have : IsFiniteMeasure (volume.restrict twoIntervalSet) := ⟨by simp [hvol]⟩
    have hg_int : IntegrableOn (g : EuclideanSpace ℝ (Fin 1) → ℂ) twoIntervalSet volume :=
      (Lp.memLp g).integrable one_le_two
    let f : ℝ → ℂ := fun t ↦ (g : EuclideanSpace ℝ (Fin 1) → ℂ) (e₁ t)
    have hf_union : IntegrableOn f
        (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) volume := by
      have hpre : equivR1 ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
          twoIntervalSet := by ext x; simp
      have hmp := (measurePreserving_equivR1.symm.integrableOn_comp_preimage
        equivR1.symm.measurableEmbedding (s := twoIntervalSet)).mpr hg_int
      have hpre' : equivR1.symm ⁻¹' twoIntervalSet =
          Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2) := by ext t; simp
      have hcomp : ((g : EuclideanSpace ℝ (Fin 1) → ℂ) ∘ equivR1.symm) = f := by
        ext t; simp [f]
      rwa [hpre', hcomp] at hmp
    have hf0 : IntegrableOn f (Set.Ico (0 : ℝ) (1 / 2)) volume :=
      hf_union.mono_set (Set.Ico_subset_Icc_self.trans Set.subset_union_left)
    have hf1_raw : IntegrableOn f (Set.Ico (1 : ℝ) (3 / 2)) volume :=
      hf_union.mono_set (Set.Ico_subset_Icc_self.trans Set.subset_union_right)
    have hf1 : IntegrableOn (fun t ↦ f (t + 1)) (Set.Ico (0 : ℝ) (1 / 2)) volume := by
      have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ico (1 : ℝ) (3 / 2) =
          Set.Ico (0 : ℝ) (1 / 2) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp := ((measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
        (measurableEmbedding_addRight (1 : ℝ)) (s := Set.Ico (1 : ℝ) (3 / 2))).mpr hf1_raw
      rwa [hpre] at hmp
    have horth_u (u : ℝ) (hu : e₁ u ∈ twoIntervalTransSet) :
        ∫ t in Set.Ico (0 : ℝ) (1 / 2),
          Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I) *
            (f t + Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) * f (t + 1)) = 0 := by
      have hinner0 : ⟪posExpCharLp twoIntervalSet (e₁ u), g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨⟨e₁ u, hu⟩, rfl⟩)
      rw [L2.inner_def] at hinner0
      have hcongr : ∫ x in twoIntervalSet,
          ⟪(posExpCharLp twoIntervalSet (e₁ u) : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ =
          ∫ x in twoIntervalSet,
            Complex.exp (-(2 * Real.pi * u * equivR1 x : ℝ) * Complex.I) * f (equivR1 x) := by
        refine integral_congr_ae ?_
        filter_upwards [posExpCharLp_ae_eq hfin (e₁ u)] with x hx
        rw [hx, RCLike.inner_apply, posExpChar_eq_exp, PiLp.inner_apply, Fin.sum_univ_one]
        simp only [e₁_apply, RCLike.inner_apply, conj_trivial, equivR1_apply, f]
        have hconj :
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((x 0 * u : ℝ) : ℂ))) =
              Complex.exp (-(2 * Real.pi * u * x 0 : ℝ) * Complex.I) := by
          rw [← Complex.exp_conj]; congr 1; push_cast; simp [map_ofNat]; ring
        rw [show e₁ (x 0) = x from e₁_ext (e₁_apply (x 0) 0), hconj, mul_comm]
      rw [hcongr] at hinner0
      have hpre : equivR1 ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
          twoIntervalSet := by ext x; simp
      let hfn : ℝ → ℂ := fun t ↦ Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I) * f t
      change ∫ x in twoIntervalSet, hfn (equivR1 x) = 0 at hinner0
      rw [← hpre, measurePreserving_equivR1.setIntegral_preimage_emb
        equivR1.measurableEmbedding hfn _] at hinner0
      have hh_int : IntegrableOn hfn
          (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) volume := by
        refine hf_union.norm.mono'
          (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul hf_union.1) ?_
        filter_upwards with t
        dsimp [hfn]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 2)) (Set.Icc (1 : ℝ) (3 / 2)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [ht1.2, ht2.1]
      rw [setIntegral_union hdisj measurableSet_Icc
        (hh_int.mono_set Set.subset_union_left) (hh_int.mono_set Set.subset_union_right),
        ← setIntegral_congr_set Ico_ae_eq_Icc,
        ← setIntegral_congr_set Ico_ae_eq_Icc] at hinner0
      have hshift : ∫ s in Set.Ico (1 : ℝ) (3 / 2), hfn s =
          ∫ t in Set.Ico (0 : ℝ) (1 / 2),
            Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I) *
              (Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) * f (t + 1)) := by
        have hpre1 : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ico (1 : ℝ) (3 / 2) =
            Set.Ico (0 : ℝ) (1 / 2) := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ico]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [← (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb
          (measurableEmbedding_addRight (1 : ℝ)) hfn (Set.Ico (1 : ℝ) (3 / 2)), hpre1]
        refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
        dsimp [hfn]
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hshift, ← integral_add] at hinner0
      · convert hinner0 using 1
        refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ by dsimp [hfn]; ring
      · refine hf0.norm.mono'
          (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul hf0.1) ?_
        filter_upwards with t; dsimp [hfn]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      · refine hf1.norm.mono'
          (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul
            (hf1.const_mul _).1) ?_
        filter_upwards with t
        rw [norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
          ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
    have hae_sum : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) (1 / 2)), f t + f (t + 1) = 0 := by
      have hint_s : IntegrableOn (fun t ↦ f t + f (t + 1))
          (Set.Ico 0 (0 + 1 / 2)) volume := by
        rw [zero_add]; exact hf0.add hf1
      have h0_ae : ∀ᵐ t ∂volume.restrict (Set.Ico 0 (0 + 1 / 2)), f t + f (t + 1) = 0 := by
        refine ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero (a := 0)
          (c := 1 / 2) (by norm_num) hint_s fun m ↦ ?_
        have hu : e₁ (2 * (m : ℝ)) ∈ twoIntervalTransSet := ⟨m, Or.inl (by simp)⟩
        have h := horth_u (2 * (m : ℝ)) hu
        have hexp1 : Complex.exp (-(2 * Real.pi * (2 * (m : ℝ)) : ℝ) * Complex.I) = 1 := by
          rw [show (-(2 * Real.pi * (2 * (m : ℝ)) : ℝ) * Complex.I) =
            ((-(2 * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I (-(2 * m))
        simp_rw [hexp1, one_mul] at h
        rw [zero_add]
        convert h using 1
        refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
        congr 2
        push_cast; ring
      simpa only [zero_add] using h0_ae
    have hae_diff : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) (1 / 2)),
        Complex.exp (-(Real.pi * t : ℝ) * Complex.I) * (f t - f (t + 1)) = 0 := by
      have hint_d : IntegrableOn
          (fun t ↦ Complex.exp (-(Real.pi * t : ℝ) * Complex.I) * (f t - f (t + 1)))
          (Set.Ico 0 (0 + 1 / 2)) volume := by
        rw [zero_add]
        refine (hf0.sub hf1).norm.mono'
          (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul (hf0.sub hf1).1) ?_
        filter_upwards with t
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Pi.sub_apply]
      have h0_ae : ∀ᵐ t ∂volume.restrict (Set.Ico 0 (0 + 1 / 2)),
          Complex.exp (-(Real.pi * t : ℝ) * Complex.I) * (f t - f (t + 1)) = 0 := by
        refine ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero (a := 0)
          (c := 1 / 2) (by norm_num) hint_d fun m ↦ ?_
        have hu : e₁ (2 * (m : ℝ) + 1 / 2) ∈ twoIntervalTransSet := ⟨m, Or.inr (by simp)⟩
        have h := horth_u (2 * (m : ℝ) + 1 / 2) hu
        have hexp1 :
            Complex.exp (-(2 * Real.pi * (2 * (m : ℝ) + 1 / 2) : ℝ) * Complex.I) = -1 := by
          rw [show (-(2 * Real.pi * (2 * (m : ℝ) + 1 / 2) : ℝ) * Complex.I) =
              ((-(2 * m + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
            push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
        simp_rw [hexp1, neg_one_mul, ← sub_eq_add_neg] at h
        rw [zero_add]
        convert h using 1
        refine setIntegral_congr_fun measurableSet_Ico fun t _ ↦ ?_
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      simpa only [zero_add] using h0_ae
    have hae0_f : ∀ᵐ t ∂volume.restrict (Set.Ico (0 : ℝ) (1 / 2)), f t = 0 ∧ f (t + 1) = 0 := by
      filter_upwards [hae_sum, hae_diff] with t hsum hdiff
      have hsub0 : f t - f (t + 1) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left (Complex.exp_ne_zero _)
      exact ⟨by linear_combination (hsum + hsub0) / 2,
        by linear_combination (hsum - hsub0) / 2⟩
    have hae1_f : ∀ᵐ s ∂volume.restrict (Set.Ico (1 : ℝ) (3 / 2)), f s = 0 := by
      have hpre1 : (fun t : ℝ ↦ t + 1) ⁻¹' Set.Ico (1 : ℝ) (3 / 2) =
          Set.Ico (0 : ℝ) (1 / 2) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ico]
        exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hmp := (measurePreserving_add_right volume (1 : ℝ)).restrict_preimage_emb
        (measurableEmbedding_addRight (1 : ℝ)) (Set.Ico (1 : ℝ) (3 / 2))
      rw [hpre1] at hmp
      rw [← hmp.map_eq, (measurableEmbedding_addRight (1 : ℝ)).ae_map_iff]
      exact hae0_f.mono fun _ h ↦ h.2
    have hae_union : ∀ᵐ t ∂volume.restrict
        (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)), f t = 0 := by
      rw [Measure.restrict_union₀
        (Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]).aedisjoint
        measurableSet_Icc.nullMeasurableSet, ae_add_measure_iff,
        ← Measure.restrict_congr_set Ico_ae_eq_Icc,
        ← Measure.restrict_congr_set Ico_ae_eq_Icc]
      exact ⟨hae0_f.mono fun _ h ↦ h.1, hae1_f⟩
    have hg0 : (g : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict twoIntervalSet] 0 := by
      have hpre : equivR1 ⁻¹' (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2)) =
          twoIntervalSet := by ext x; simp
      have hmp := measurePreserving_equivR1.restrict_preimage_emb equivR1.measurableEmbedding
        (Set.Icc (0 : ℝ) (1 / 2) ∪ Set.Icc (1 : ℝ) (3 / 2))
      rw [hpre] at hmp
      have hae_pull := hmp.quasiMeasurePreserving.ae hae_union
      filter_upwards [hae_pull] with x hx
      dsimp only [Function.comp_apply, f] at hx
      rwa [equivR1_apply, e₁_ext (e₁_apply (x 0) 0)] at hx
    exact Lp.ext (hg0.trans (Lp.coeFn_zero ℂ 2 _).symm)

end TilingAndSpectrum

/-! ### 3. Truncation autocorrelation, Poisson self-duality, and non-proper weak tiling -/

section AutocorrelationAndDiffraction

private def equivDivMod4 : ℤ × Fin 4 ≃ ℤ where
  toFun p := 4 * p.1 + (p.2.1 : ℤ)
  invFun k := (k / 4, ⟨(k % 4).toNat, by
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by omega)
    have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by omega)
    omega⟩)
  left_inv := fun ⟨m, r, hr⟩ ↦ by
    ext
    · dsimp; omega
    · dsimp; omega
  right_inv k := by
    dsimp
    have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by omega)
    omega

private lemma equivDivMod4_zero (m : ℤ) : equivDivMod4 (m, 0) = 4 * m := by simp [equivDivMod4]
private lemma equivDivMod4_one (m : ℤ) : equivDivMod4 (m, 1) = 4 * m + 1 := rfl
private lemma equivDivMod4_two (m : ℤ) : equivDivMod4 (m, 2) = 4 * m + 2 := rfl
private lemma equivDivMod4_three (m : ℤ) : equivDivMod4 (m, 3) = 4 * m + 3 := rfl

private lemma cos_sq_pi_div_four_mod (m : ℤ) :
    Real.cos (Real.pi * ((4 * m : ℤ) : ℝ) / 4) ^ 2 = 1 ∧
      Real.cos (Real.pi * ((4 * m + 1 : ℤ) : ℝ) / 4) ^ 2 = 1 / 2 ∧
      Real.cos (Real.pi * ((4 * m + 2 : ℤ) : ℝ) / 4) ^ 2 = 0 ∧
      Real.cos (Real.pi * ((4 * m + 3 : ℤ) : ℝ) / 4) ^ 2 = 1 / 2 := by
  have h0 : Real.pi * ((4 * m : ℤ) : ℝ) / 4 = (m : ℝ) * Real.pi := by push_cast; ring
  have h1 : Real.pi * ((4 * m + 1 : ℤ) : ℝ) / 4 = Real.pi / 4 + (m : ℝ) * Real.pi := by
    push_cast; ring
  have h2 : Real.pi * ((4 * m + 2 : ℤ) : ℝ) / 4 = Real.pi / 2 + (m : ℝ) * Real.pi := by
    push_cast; ring
  have h3 : Real.pi * ((4 * m + 3 : ℤ) : ℝ) / 4 = 3 * (Real.pi / 4) + (m : ℝ) * Real.pi := by
    push_cast; ring
  have hneg1_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; simp
  have hsq_cos_int : Real.cos ((m : ℝ) * Real.pi) ^ 2 = 1 := by
    rw [Real.cos_int_mul_pi, hneg1_sq]
  have hcos3 : Real.cos (3 * (Real.pi / 4)) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  refine ⟨by rw [h0, hsq_cos_int], ?_, ?_, ?_⟩
  · rw [h1, Real.cos_add_int_mul_pi, mul_pow, hneg1_sq, Real.cos_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [h2, Real.cos_add_int_mul_pi, Real.cos_pi_div_two]
    norm_num
  · rw [h3, Real.cos_add_int_mul_pi, mul_pow, hneg1_sq, hcos3, neg_sq,
      Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Decomposition of `twoIntervalAutocorrelation` into the average of `countingOn Λ` and its shift
by `-1/2`, together with decomposition into residue classes modulo `4`. -/
theorem twoIntervalAutocorrelation_eq_avg_countingOn :
    twoIntervalAutocorrelation =
      (2 : ℝ≥0∞)⁻¹ • (countingOn twoIntervalTransSet +
        countingOn ((· - e₁ (1 / 2)) '' twoIntervalTransSet)) := by
  let S (r : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
    Set.range fun m : ℤ ↦ e₁ (2 * (m : ℝ) + (r : ℝ) / 2)
  have hS_meas (r : ℕ) : MeasurableSet (S r) := (Set.countable_range _).measurableSet
  have hS_disj {r₁ r₂ : ℕ} (hr1 : r₁ < 4) (hr2 : r₂ < 4) (hne : r₁ ≠ r₂) :
      Disjoint (S r₁) (S r₂) :=
    Set.disjoint_left.mpr fun x ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hm₁.trans hm₂.symm)
      simp only [e₁_apply] at h0
      have hint : (4 * m₁ + (r₁ : ℤ) : ℝ) = (4 * m₂ + (r₂ : ℤ) : ℝ) := by push_cast; linarith
      have h : 4 * m₁ + (r₁ : ℤ) = 4 * m₂ + (r₂ : ℤ) := by exact_mod_cast hint
      omega
  have hΛ_eq : twoIntervalTransSet = S 0 ∪ S 1 := by
    ext x; simp only [mem_twoIntervalTransSet_iff, S, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨m, h | h⟩
      · left; exact ⟨m, e₁_ext (by simp [h])⟩
      · right; exact ⟨m, e₁_ext (by simp [h])⟩
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · exact ⟨m, Or.inl (by simp)⟩
      · exact ⟨m, Or.inr (by simp)⟩
  have hΛ'_eq : (· - e₁ (1 / 2)) '' twoIntervalTransSet = S 0 ∪ S 3 := by
    ext x; simp only [Set.mem_image, mem_twoIntervalTransSet_iff, S, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨y, ⟨m, h | h⟩, rfl⟩
      · right; refine ⟨m - 1, e₁_ext ?_⟩; simp [h]; ring
      · left; refine ⟨m, e₁_ext ?_⟩; simp [h]
    · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
      · refine ⟨e₁ (2 * (m : ℝ) + 1 / 2), ⟨m, Or.inr (by simp)⟩, e₁_ext ?_⟩; simp
      · refine ⟨e₁ (2 * ((m + 1 : ℤ) : ℝ)), ⟨m + 1, Or.inl (by simp)⟩, e₁_ext ?_⟩
        simp; ring
  have hcount_S (r : ℕ) : countingOn (S r) =
      Measure.sum fun m : ℤ ↦ Measure.dirac (e₁ (2 * (m : ℝ) + (r : ℝ) / 2)) := by
    have hinj : Function.Injective (fun m : ℤ ↦ e₁ (2 * (m : ℝ) + (r : ℝ) / 2)) := fun m₁ m₂ h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      dsimp only at h0
      simp only [e₁_apply] at h0
      exact Int.cast_injective (α := ℝ) (by linarith)
    ext A hA
    rw [countingOn_eq_sum (Set.countable_range _), Measure.sum_apply _ hA, Measure.sum_apply _ hA,
      ← (Equiv.ofInjective _ hinj).tsum_eq]
    rfl
  ext A hA
  rw [twoIntervalAutocorrelation_def, Measure.sum_apply _ hA, smul_apply, add_apply,
    hΛ'_eq, hΛ_eq,
    countingOn_union_disjoint (hS_disj (by omega) (by omega) (by omega)) (hS_meas 1),
    countingOn_union_disjoint (hS_disj (by omega) (by omega) (by omega)) (hS_meas 3),
    add_apply, add_apply, hcount_S 0, hcount_S 1, hcount_S 3,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    ← equivDivMod4.tsum_eq, tsum_prod']
  simp_rw [tsum_fintype, Fin.sum_univ_four]
  have hterm (m : ℤ) :
      (ENNReal.ofReal (Real.cos (Real.pi * ((equivDivMod4 (m, 0) : ℤ) : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((equivDivMod4 (m, 0) : ℝ) / 2))) A +
        (ENNReal.ofReal (Real.cos (Real.pi * ((equivDivMod4 (m, 1) : ℤ) : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((equivDivMod4 (m, 1) : ℝ) / 2))) A +
        (ENNReal.ofReal (Real.cos (Real.pi * ((equivDivMod4 (m, 2) : ℤ) : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((equivDivMod4 (m, 2) : ℝ) / 2))) A +
        (ENNReal.ofReal (Real.cos (Real.pi * ((equivDivMod4 (m, 3) : ℤ) : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((equivDivMod4 (m, 3) : ℝ) / 2))) A =
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * Measure.dirac (e₁ (2 * (m : ℝ) + (0 : ℕ) / 2)) A +
        Measure.dirac (e₁ (2 * (m : ℝ) + (1 : ℕ) / 2)) A +
        Measure.dirac (e₁ (2 * (m : ℝ) + (3 : ℕ) / 2)) A) := by
    obtain ⟨hc0, hc1, hc2, hc3⟩ := cos_sq_pi_div_four_mod m
    rw [equivDivMod4_zero, equivDivMod4_one, equivDivMod4_two, equivDivMod4_three]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hc0, hc1, hc2, hc3, ENNReal.ofReal_one, ENNReal.ofReal_zero,
      show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]
    have hp0 : ((4 * m : ℤ) : ℝ) / 2 = 2 * (m : ℝ) + 0 / 2 := by push_cast; ring
    have hp1 : ((4 * m + 1 : ℤ) : ℝ) / 2 = 2 * (m : ℝ) + 1 / 2 := by push_cast; ring
    have hp3 : ((4 * m + 3 : ℤ) : ℝ) / 2 = 2 * (m : ℝ) + 3 / 2 := by push_cast; ring
    rw [hp0, hp1, hp3]
    simp only [smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero, mul_add]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left]
  simp only [smul_eq_mul, two_mul]
  congr 1; ac_rfl

/-- `twoIntervalAutocorrelation` is translation-bounded. -/
theorem isTranslationBounded_twoIntervalAutocorrelation :
    IsTranslationBounded twoIntervalAutocorrelation := by
  have hUD := isUniformlyDiscrete_twoIntervalTransSet
  have htb1 := isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD
  have htb2 : IsTranslationBounded
      (countingOn ((· - e₁ (1 / 2)) '' twoIntervalTransSet)) := by
    have heq : (· - e₁ (1 / 2)) '' twoIntervalTransSet =
        (· + (-e₁ (1 / 2))) '' twoIntervalTransSet := by
      ext x; simp [sub_eq_add_neg]
    rw [heq, ← map_add_const_countingOn]
    exact htb1.map_add_const _
  rw [twoIntervalAutocorrelation_eq_avg_countingOn,
    show (2 : ℝ≥0∞)⁻¹ = (((2⁻¹ : ℝ≥0) : ℝ≥0∞)) by simp]
  exact (htb1.add htb2).smul (2⁻¹ : ℝ≥0)

/-- **Exact truncation identity in Example 3.3**: for every $n \ge 1$,
$\Lambda_n = \Lambda \cap [-2n, 2n)$ has cardinality $4n$ and satisfies
$|\Lambda_n|^{-1} (\delta_\Lambda \ast \delta_{-\Lambda_n}) = \gamma$. -/
theorem twoInterval_truncation_conv_eq_autocorrelation {n : ℕ} (hn : 1 ≤ n) :
    (twoIntervalTruncation n).ncard = 4 * n ∧
      ((twoIntervalTruncation n).ncard : ℝ≥0∞)⁻¹ •
        (countingOn twoIntervalTransSet ∗ countingOn (-(twoIntervalTruncation n))) =
        twoIntervalAutocorrelation := by
  classical
  let I : Finset ℤ := Finset.Ico (-(n : ℤ)) (n : ℤ)
  have hI_card : I.card = 2 * n := by
    dsimp [I]; rw [Int.card_Ico]; omega
  let F₀ : Finset (EuclideanSpace ℝ (Fin 1)) := I.image fun m : ℤ ↦ e₁ (2 * (m : ℝ))
  let F₁ : Finset (EuclideanSpace ℝ (Fin 1)) := I.image fun m : ℤ ↦ e₁ (2 * (m : ℝ) + 1 / 2)
  have hinj₀ : Function.Injective (fun m : ℤ ↦ e₁ (2 * (m : ℝ))) := fun a b h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only at h0
    simp only [e₁_apply] at h0
    exact Int.cast_injective (α := ℝ) (by linarith)
  have hinj₁ : Function.Injective (fun m : ℤ ↦ e₁ (2 * (m : ℝ) + 1 / 2)) := fun a b h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only at h0
    simp only [e₁_apply] at h0
    exact Int.cast_injective (α := ℝ) (by linarith)
  have hdisjF : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun x hx₀ hx₁ ↦ by
    obtain ⟨m₀, _, rfl⟩ := Finset.mem_image.mp hx₀
    obtain ⟨m₁, _, heq⟩ := Finset.mem_image.mp hx₁
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp only [e₁_apply] at h0
    have hint : (4 * m₁ + 1 : ℝ) = (4 * m₀ : ℝ) := by linarith
    have h : 4 * m₁ + 1 = 4 * m₀ := by exact_mod_cast hint
    omega
  let F : Finset (EuclideanSpace ℝ (Fin 1)) := F₀ ∪ F₁
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin 1))) = twoIntervalTruncation n := by
    ext x
    simp only [F, F₀, F₁, I, Finset.coe_union, Finset.coe_image, Finset.coe_Ico,
      Set.mem_union, Set.mem_image, Set.mem_Ico, mem_twoIntervalTruncation_iff,
      mem_twoIntervalTransSet_iff]
    constructor
    · rintro (⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
      · refine ⟨⟨m, Or.inl (by simp)⟩, ?_, ?_⟩
        · have : -(n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          simp; linarith
        · have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm2
          simp; linarith
      · refine ⟨⟨m, Or.inr (by simp)⟩, ?_, ?_⟩
        · have : -(n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          simp; linarith
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm2
          simp; linarith
    · rintro ⟨⟨m, hx0 | hx0⟩, hlo, hhi⟩
      · left; refine ⟨m, ⟨?_, ?_⟩, e₁_ext (by simp [hx0])⟩
        · rw [hx0] at hlo
          have : -(n : ℝ) ≤ (m : ℝ) := by linarith
          exact_mod_cast this
        · rw [hx0] at hhi
          have : (m : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
      · right; refine ⟨m, ⟨?_, ?_⟩, e₁_ext (by simp [hx0])⟩
        · rw [hx0] at hlo
          have : -(n : ℝ) - 1 < (m : ℝ) := by linarith
          have hlt : -(n : ℤ) - 1 < m := by exact_mod_cast this
          omega
        · rw [hx0] at hhi
          have : (m : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
  have hF_card : F.card = 4 * n := by
    dsimp [F]
    rw [Finset.card_union_of_disjoint hdisjF, Finset.card_image_of_injective _ hinj₀,
      Finset.card_image_of_injective _ hinj₁, hI_card]
    omega
  have hncard : (twoIntervalTruncation n).ncard = 4 * n := by
    rw [← hF_coe, Set.ncard_coe_finset, hF_card]
  refine ⟨hncard, ?_⟩
  have hcnt : twoIntervalTransSet.Countable :=
    countable_of_isUniformlyDiscrete isUniformlyDiscrete_twoIntervalTransSet
  let _ : SFinite (countingOn twoIntervalTransSet) := sfinite_countingOn_of_countable hcnt
  rw [hncard, ← hF_coe, conv_countingOn_neg_finset (countingOn twoIntervalTransSet) F]
  dsimp only [F]
  rw [Finset.sum_union hdisjF]
  have hterm₀ (b : EuclideanSpace ℝ (Fin 1)) (hb : b ∈ F₀) :
      (countingOn twoIntervalTransSet).map (· - b) = countingOn twoIntervalTransSet := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
    simp_rw [sub_eq_add_neg, ← e₁_neg, show -(2 * (m : ℝ)) = 2 * ((-m : ℤ) : ℝ) by push_cast; ring]
    rw [map_add_const_countingOn, show (· + e₁ (2 * ((-m : ℤ) : ℝ))) '' twoIntervalTransSet =
        e₁ (2 * ((-m : ℤ) : ℝ)) +ᵥ twoIntervalTransSet by
      ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm],
      vadd_two_mul_int_twoIntervalTransSet]
  have hterm₁ (b : EuclideanSpace ℝ (Fin 1)) (hb : b ∈ F₁) :
      (countingOn twoIntervalTransSet).map (· - b) =
        countingOn ((· - e₁ (1 / 2)) '' twoIntervalTransSet) := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hb
    have hset : (· + -e₁ (2 * (m : ℝ) + 1 / 2)) '' twoIntervalTransSet =
        (· - e₁ (1 / 2)) '' twoIntervalTransSet := by
      have hper := vadd_two_mul_int_twoIntervalTransSet (-m)
      ext x; simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y + e₁ (2 * ((-m : ℤ) : ℝ)), ?_, e₁_ext (by simp; ring)⟩
        rw [← hper]; exact ⟨y, hy, by simp [vadd_eq_add, add_comm]⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨z + e₁ (2 * (m : ℝ)), ?_, e₁_ext (by simp; ring)⟩
        have hper' := vadd_two_mul_int_twoIntervalTransSet m
        rw [← hper']; exact ⟨z, hz, by simp [vadd_eq_add, add_comm]⟩
    rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ x - e₁ (2 * (m : ℝ) + 1 / 2)) =
        (· + -e₁ (2 * (m : ℝ) + 1 / 2)) from funext fun x ↦ sub_eq_add_neg x _,
      map_add_const_countingOn, hset]
  rw [Finset.sum_congr rfl hterm₀, Finset.sum_congr rfl hterm₁,
    Finset.sum_const, Finset.sum_const,
    Finset.card_image_of_injective _ hinj₀, Finset.card_image_of_injective _ hinj₁, hI_card,
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← smul_add, smul_smul,
    twoIntervalAutocorrelation_eq_avg_countingOn]
  congr 1
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : ((2 * n : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((4 * n : ℕ) : ℝ≥0∞) = 2 * ((2 * n : ℕ) : ℝ≥0∞) by push_cast; ring,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_assoc, ENNReal.inv_mul_cancel h2n0 (ENNReal.natCast_ne_top _), mul_one]

/-- Continuous linear equivalence `ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)` sending `u ↦ e₁ (2 * u)`. -/
private def scaleTwoE1CLE : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := e₁ (2 * u)
  map_add' a b := by rw [mul_add, e₁_add]
  map_smul' r a := e₁_ext (by simp; ring)
  invFun x := x 0 / 2
  left_inv u := by simp
  right_inv x := e₁_ext (by rw [e₁_apply]; ring)
  continuous_toFun := by
    have h : (fun u : ℝ ↦ e₁ (2 * u)) = fun u : ℝ ↦ e1CLE.symm (2 * u) := by ext u; simp
    rw [h]
    exact e1CLE.symm.continuous.comp (continuous_const.mul continuous_id)
  continuous_invFun := by
    have h : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 / 2) = fun x ↦ e1CLE x / 2 := by ext x; simp
    rw [h]
    exact e1CLE.continuous.div_const 2

/-- **Poisson self-duality in Example 3.3**: $\widehat{\gamma} = \gamma$ as
tempered distributions (`∫ 𝓕 φ ∂γ = ∫ φ ∂γ` for every `φ ∈ 𝓢(ℝ^1, ℂ)`). -/
theorem twoInterval_fourier_self_dual (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ∫ t, 𝓕 φ t ∂twoIntervalAutocorrelation = ∫ y, φ y ∂twoIntervalAutocorrelation := by
  let _ := isTranslationBounded_twoIntervalAutocorrelation.hasTemperateGrowth
  let Fφ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := 𝓕 φ
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleTwoE1CLE φ
  have hψ_apply (u : ℝ) : ψ u = φ (e₁ (2 * u)) := rfl
  have hFψ (m : ℤ) : 𝓕 (ψ : ℝ → ℂ) m = (1 / 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) := by
    have hmul := Measure.integral_comp_mul_left
      (fun y : ℝ ↦ Real.fourierChar (-(y * ((m : ℝ) / 2))) • φ (e₁ y)) (2 : ℝ)
    rw [abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmul
    have hcongr1 : ∫ u : ℝ, Real.fourierChar (-⟪u, (m : ℝ)⟫_ℝ) • φ (e₁ (2 * u)) =
        ∫ u : ℝ, Real.fourierChar (-((2 * u) * ((m : ℝ) / 2))) • φ (e₁ (2 * u)) := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      exact congr_arg (fun θ : ℝ ↦ Real.fourierChar θ • φ (e₁ (2 * u))) (by simp; ring)
    have hcongr2 : ∫ x : EuclideanSpace ℝ (Fin 1),
          Real.fourierChar (-⟪x, e₁ ((m : ℝ) / 2)⟫_ℝ) • φ x =
        ∫ y : ℝ, Real.fourierChar (-(y * ((m : ℝ) / 2))) • φ (e₁ y) := by
      rw [← measurePreserving_equivR1.symm.integral_comp']
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [equivR1_symm_apply]
      refine congr_arg (fun θ : ℝ ↦ Real.fourierChar θ • φ (e₁ y)) ?_
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp [mul_comm]
    dsimp only [Fφ]
    rw [Real.fourier_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
    simp_rw [hψ_apply]
    rw [hcongr1, hmul, hcongr2, Complex.real_smul]
    push_cast; ring
  have hp0 := real_schwartz_poisson ψ 0
  have hp1 := real_schwartz_poisson ψ (1 / 4)
  have hp3 := real_schwartz_poisson ψ (3 / 4)
  simp_rw [hψ_apply, hFψ] at hp0 hp1 hp3
  have hint_sum (g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
      ∫ x, g x ∂twoIntervalAutocorrelation =
        ∑' k : ℤ, (Real.cos (Real.pi * (k : ℝ) / 4) ^ 2 : ℂ) * g (e₁ ((k : ℝ) / 2)) := by
    have hg_int : Integrable (g : _ → ℂ) twoIntervalAutocorrelation := g.integrable
    rw [twoIntervalAutocorrelation_def] at hg_int ⊢
    rw [integral_sum_measure hg_int]
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _),
      Complex.real_smul, Complex.ofReal_pow]
  have hsum_Fφ : Summable fun m : ℤ ↦ ‖Fφ (e₁ ((m : ℝ) / 2))‖ := by
    have hUD : IsUniformlyDiscrete (Set.range fun m : ℤ ↦ e₁ ((m : ℝ) / 2)) := by
      refine isUniformlyDiscrete_iff.mpr ⟨1 / 2, by norm_num, ?_⟩
      rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hkne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      have hge1 : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkne)
      rw [dist_eq_norm, norm_fin_one, PiLp.sub_apply, e₁_apply, e₁_apply,
        show (k₁ : ℝ) / 2 - (k₂ : ℝ) / 2 = ((k₁ : ℝ) - (k₂ : ℝ)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    let _ := (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD).hasTemperateGrowth
    have hint_c : Integrable (Fφ : _ → ℂ)
        (countingOn (Set.range fun m : ℤ ↦ e₁ ((m : ℝ) / 2))) := Fφ.integrable
    have hinj : Function.Injective (fun m : ℤ ↦ e₁ ((m : ℝ) / 2)) := fun a b h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      dsimp only at h0
      simp only [e₁_apply] at h0
      exact Int.cast_injective (α := ℝ) (by linarith)
    exact ((Equiv.ofInjective _ hinj).summable_iff.mpr
      ((integrable_countingOn_iff (Set.countable_range _)).mp hint_c))
  have hs_shift (r : ℝ) : Summable fun m : ℤ ↦
      (1 / 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) *
        Complex.exp (2 * Real.pi * Complex.I * (r * m)) :=
    Summable.of_norm_bounded hsum_Fφ fun m ↦ by
      have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * (r * m))‖ = 1 := by
        rw [show 2 * Real.pi * Complex.I * (r * m) =
            ((2 * Real.pi * (r * m) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hnorm_exp, mul_one,
        show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
      linarith [norm_nonneg (Fφ (e₁ ((m : ℝ) / 2)))]
  have hs0 := hs_shift 0
  have hs1 := hs_shift (1 / 4)
  have hs3 := hs_shift (3 / 4)
  have hlhs : ∫ t, Fφ t ∂twoIntervalAutocorrelation =
      (∑' k : ℤ, φ (e₁ (2 * (0 + (k : ℝ))))) +
        (1 / 2 : ℂ) * (∑' k : ℤ, φ (e₁ (2 * (1 / 4 + (k : ℝ))))) +
        (1 / 2 : ℂ) * (∑' k : ℤ, φ (e₁ (2 * (3 / 4 + (k : ℝ))))) := by
    rw [hp0, hp1, hp3, ← hs1.tsum_mul_left, ← hs3.tsum_mul_left,
      ← hs0.tsum_add (hs1.mul_left _),
      ← (hs0.add (hs1.mul_left _)).tsum_add (hs3.mul_left _), hint_sum Fφ]
    refine tsum_congr fun m ↦ ?_
    have hexp_cos :
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) * m)) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) * m))) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((3 / 4 : ℝ) * m))) =
        (Real.cos (Real.pi * (m : ℝ) / 4) ^ 2 : ℂ) := by
      let θ : ℝ := Real.pi * (m : ℝ) / 4
      have he0 : Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) * m)) = 1 := by simp
      have he1 : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) * m)) =
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; dsimp [θ]; push_cast; ring
      have he3 : Complex.exp (2 * Real.pi * Complex.I * ((3 / 4 : ℝ) * m)) =
          Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) := by
        rw [show 2 * Real.pi * Complex.I * ((3 / 4 : ℝ) * m) =
            ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
              (-(((2 * θ : ℝ) : ℂ) * Complex.I)) by dsimp [θ]; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      have hsum_exp : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) = 2 * (Real.cos (2 * θ) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos, neg_mul]
        ring
      have hdouble : (Real.cos (2 * θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by
        exact_mod_cast Real.cos_two_mul θ
      rw [he0, he1, he3]
      calc (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Complex.exp (↑(2 * θ) * Complex.I)) +
            (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Complex.exp (-(↑(2 * θ) * Complex.I)))
          = (1 / 2 : ℂ) + (1 / 4 : ℂ) *
              (Complex.exp (↑(2 * θ) * Complex.I) + Complex.exp (-(↑(2 * θ) * Complex.I))) := by
              ring
        _ = (1 / 2 : ℂ) + (1 / 4 : ℂ) * (2 * (Real.cos (2 * θ) : ℂ)) := by rw [hsum_exp]
        _ = (Real.cos θ ^ 2 : ℂ) := by rw [hdouble]; ring
    have hlin :
        (Real.cos (Real.pi * (m : ℝ) / 4) ^ 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) =
        (1 / 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) *
            Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) * m)) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) *
              Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) * m))) +
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * Fφ (e₁ ((m : ℝ) / 2)) *
              Complex.exp (2 * Real.pi * Complex.I * ((3 / 4 : ℝ) * m))) := by
      rw [← hexp_cos]; ring
    exact hlin
  have hrhs : ∫ y, φ y ∂twoIntervalAutocorrelation =
      (∑' k : ℤ, φ (e₁ (2 * (0 + (k : ℝ))))) +
        (1 / 2 : ℂ) * (∑' k : ℤ, φ (e₁ (2 * (1 / 4 + (k : ℝ))))) +
        (1 / 2 : ℂ) * (∑' k : ℤ, φ (e₁ (2 * (3 / 4 + (k : ℝ))))) := by
    have hsum_φ : Summable fun k : ℤ ↦
        (Real.cos (Real.pi * (k : ℝ) / 4) ^ 2 : ℂ) * φ (e₁ ((k : ℝ) / 2)) := by
      have hint_φ : Integrable (φ : _ → ℂ) twoIntervalAutocorrelation := φ.integrable
      rw [twoIntervalAutocorrelation_def, integrable_sum_measure_iff] at hint_φ
      refine Summable.of_norm ?_
      refine hint_φ.2.congr fun k ↦ ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum_pair : Summable fun c : ℤ × Fin 4 ↦
        (Real.cos (Real.pi * (equivDivMod4 c : ℝ) / 4) ^ 2 : ℂ) *
          φ (e₁ ((equivDivMod4 c : ℝ) / 2)) :=
      equivDivMod4.summable_iff.mpr hsum_φ
    rw [hint_sum φ, ← equivDivMod4.tsum_eq, Summable.tsum_prod' hsum_pair
      (fun m ↦ (hasSum_fintype _).summable)]
    simp_rw [tsum_fintype, Fin.sum_univ_four]
    have hterm (m : ℤ) :
        (Real.cos (Real.pi * ((equivDivMod4 (m, 0) : ℤ) : ℝ) / 4) ^ 2 : ℂ) *
            φ (e₁ ((equivDivMod4 (m, 0) : ℝ) / 2)) +
          (Real.cos (Real.pi * ((equivDivMod4 (m, 1) : ℤ) : ℝ) / 4) ^ 2 : ℂ) *
            φ (e₁ ((equivDivMod4 (m, 1) : ℝ) / 2)) +
          (Real.cos (Real.pi * ((equivDivMod4 (m, 2) : ℤ) : ℝ) / 4) ^ 2 : ℂ) *
            φ (e₁ ((equivDivMod4 (m, 2) : ℝ) / 2)) +
          (Real.cos (Real.pi * ((equivDivMod4 (m, 3) : ℤ) : ℝ) / 4) ^ 2 : ℂ) *
            φ (e₁ ((equivDivMod4 (m, 3) : ℝ) / 2)) =
        φ (e₁ (2 * (0 + (m : ℝ)))) +
          ((1 / 2 : ℂ) * φ (e₁ (2 * (1 / 4 + (m : ℝ)))) +
            (1 / 2 : ℂ) * φ (e₁ (2 * (3 / 4 + (m : ℝ))))) := by
      obtain ⟨hc0, hc1, hc2, hc3⟩ := cos_sq_pi_div_four_mod m
      rw [equivDivMod4_zero, equivDivMod4_one, equivDivMod4_two, equivDivMod4_three]
      simp_rw [← Complex.ofReal_pow]
      rw [hc0, hc1, hc2, hc3]
      have hp0' : ((4 * m : ℤ) : ℝ) / 2 = 2 * (0 + (m : ℝ)) := by push_cast; ring
      have hp1' : ((4 * m + 1 : ℤ) : ℝ) / 2 = 2 * (1 / 4 + (m : ℝ)) := by push_cast; ring
      have hp3' : ((4 * m + 3 : ℤ) : ℝ) / 2 = 2 * (3 / 4 + (m : ℝ)) := by push_cast; ring
      rw [hp0', hp1', hp3']
      push_cast; ring
    simp_rw [hterm]
    have hψ0_sum : Summable fun m : ℤ ↦ φ (e₁ (2 * (0 + (m : ℝ)))) := by
      refine (hsum_pair.comp_injective (i := (·, 0)) (fun _ _ h ↦ (Prod.mk.inj h).1)).congr
        fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [equivDivMod4_zero, ← Complex.ofReal_pow, (cos_sq_pi_div_four_mod m).1,
        show ((4 * m : ℤ) : ℝ) / 2 = 2 * (0 + (m : ℝ)) by push_cast; ring,
        Complex.ofReal_one, one_mul]
    have hψ1_sum : Summable fun m : ℤ ↦ (1 / 2 : ℂ) * φ (e₁ (2 * (1 / 4 + (m : ℝ)))) := by
      refine (hsum_pair.comp_injective (i := (·, 1)) (fun _ _ h ↦ (Prod.mk.inj h).1)).congr
        fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [equivDivMod4_one, ← Complex.ofReal_pow, (cos_sq_pi_div_four_mod m).2.1,
        show ((4 * m + 1 : ℤ) : ℝ) / 2 = 2 * (1 / 4 + (m : ℝ)) by push_cast; ring]
      push_cast; rfl
    have hψ3_sum : Summable fun m : ℤ ↦ (1 / 2 : ℂ) * φ (e₁ (2 * (3 / 4 + (m : ℝ)))) := by
      refine (hsum_pair.comp_injective (i := (·, 3)) (fun _ _ h ↦ (Prod.mk.inj h).1)).congr
        fun m ↦ ?_
      dsimp only [Function.comp_apply]
      rw [equivDivMod4_three, ← Complex.ofReal_pow, (cos_sq_pi_div_four_mod m).2.2.2,
        show ((4 * m + 3 : ℤ) : ℝ) / 2 = 2 * (3 / 4 + (m : ℝ)) by push_cast; ring]
      push_cast; rfl
    have hψ1_raw : Summable fun m : ℤ ↦ φ (e₁ (2 * (1 / 4 + (m : ℝ)))) :=
      (hψ1_sum.mul_left (2 : ℂ)).congr fun m ↦ by ring
    have hψ3_raw : Summable fun m : ℤ ↦ φ (e₁ (2 * (3 / 4 + (m : ℝ)))) :=
      (hψ3_sum.mul_left (2 : ℂ)).congr fun m ↦ by ring
    rw [hψ0_sum.tsum_add (hψ1_sum.add hψ3_sum), hψ1_sum.tsum_add hψ3_sum,
      hψ1_raw.tsum_mul_left, hψ3_raw.tsum_mul_left, add_assoc]
  rw [hlhs, hrhs]

private lemma twoIntervalAutocorrelation_restrict_posDiffSet :
    twoIntervalAutocorrelation.restrict (posDiffSet twoIntervalSet) = Measure.dirac 0 ∧
      twoIntervalAutocorrelation.restrict (posDiffSet twoIntervalSet)ᶜ =
        twoIntervalAutocorrelation.restrict ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
  have hopen := isOpen_posDiffSet measurableSet_twoIntervalSet
    isBounded_twoIntervalSet.measure_lt_top
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ posDiffSet twoIntervalSet :=
    zero_mem_posDiffSet (by simp)
  have hk_notMem {k : ℤ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) (hkn2 : k ≠ -2) :
      e₁ ((k : ℝ) / 2) ∉ posDiffSet twoIntervalSet := by
    rw [mem_posDiffSet_iff, not_lt, nonpos_iff_eq_zero]
    let S_fin : Set (EuclideanSpace ℝ (Fin 1)) := {e₁ 0, e₁ (1 / 2), e₁ 1, e₁ (3 / 2)}
    have hfin_null : volume S_fin = 0 :=
      (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
        (Set.finite_singleton _)))).countable.measure_zero volume
    refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hfin_null
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_twoIntervalSet_iff,
      PiLp.add_apply, PiLp.neg_apply, e₁_apply] at hx2
    rw [mem_twoIntervalSet_iff] at hx1
    have hx_eq : x 0 = 0 ∨ x 0 = 1 / 2 ∨ x 0 = 1 ∨ x 0 = 3 / 2 := by
      rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
      · rcases eq_or_lt_of_le (show k ≤ -1 by omega) with rfl | hlt1
        · rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · left; push_cast at h3 h4; linarith
          · right; left; push_cast at h3 h4; linarith
          · push_cast at h3 h4; linarith
          · right; right; left; push_cast at h3 h4; linarith
        · have hkle : k ≤ -3 := by omega
          have hk_real : (k : ℝ) ≤ -3 := by exact_mod_cast hkle
          rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · linarith
          · left; linarith
          · linarith
          · linarith
      · by_cases hk1 : k = 1
        · subst hk1
          rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · right; left; push_cast at h3 h4; linarith
          · push_cast at h3 h4; linarith
          · right; right; left; push_cast at h3 h4; linarith
          · right; right; right; push_cast at h3 h4; linarith
        · have hkge : 3 ≤ k := by omega
          have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkge
          rcases hx1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · linarith
          · linarith
          · right; right; right; linarith
          · linarith
    dsimp only [S_fin]
    rcases hx_eq with h | h | h | h
    · exact Or.inl (e₁_ext (by simp [h]))
    · exact Or.inr (Or.inl (e₁_ext (by simp [h])))
    · exact Or.inr (Or.inr (Or.inl (e₁_ext (by simp [h]))))
    · exact Or.inr (Or.inr (Or.inr (e₁_ext (by simp [h]))))
  have hcos2 : Real.cos (Real.pi * ((2 : ℤ) : ℝ) / 4) ^ 2 = 0 := by
    rw [show Real.pi * ((2 : ℤ) : ℝ) / 4 = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, sq, mul_zero]
  have hcos_n2 : Real.cos (Real.pi * ((-2 : ℤ) : ℝ) / 4) ^ 2 = 0 := by
    rw [show Real.pi * ((-2 : ℤ) : ℝ) / 4 = -(Real.pi / 2) by push_cast; ring,
      Real.cos_neg, Real.cos_pi_div_two, sq, mul_zero]
  constructor
  · ext A hA
    rw [Measure.restrict_apply hA, twoIntervalAutocorrelation_def,
      Measure.sum_apply _ (hA.inter hopen.measurableSet), tsum_eq_single 0]
    · simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, one_pow, ENNReal.ofReal_one,
        e₁_zero, one_smul]
      rw [Measure.dirac_apply' 0 (hA.inter hopen.measurableSet), Measure.dirac_apply' 0 hA]
      by_cases h0A : (0 : EuclideanSpace ℝ (Fin 1)) ∈ A <;> simp [h0A, h0_mem]
    · intro k hk0
      by_cases hk2 : k = 2
      · subst hk2; rw [hcos2, ENNReal.ofReal_zero, zero_smul]; simp
      · by_cases hkn2 : k = -2
        · subst hkn2; rw [hcos_n2, ENNReal.ofReal_zero, zero_smul]; simp
        · have hnot := hk_notMem hk0 hk2 hkn2
          simp [Measure.dirac_apply' _ (hA.inter hopen.measurableSet), hnot]
  · ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, twoIntervalAutocorrelation_def,
      Measure.sum_apply _ (hA.inter hopen.isClosed_compl.measurableSet),
      Measure.sum_apply _ (hA.inter (measurableSet_singleton 0).compl)]
    refine tsum_congr fun k ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [h0_mem]
    · by_cases hk2 : k = 2
      · subst hk2; rw [hcos2, ENNReal.ofReal_zero, zero_smul]; simp
      · by_cases hkn2 : k = -2
        · subst hkn2; rw [hcos_n2, ENNReal.ofReal_zero, zero_smul]; simp
        · have hnot := hk_notMem hk0 hk2 hkn2
          have hne0 : e₁ ((k : ℝ) / 2) ≠ 0 := fun h ↦ hk0 <| by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
            simp only [e₁_apply, PiLp.zero_apply] at h0
            exact_mod_cast (by linarith : (k : ℝ) = 0)
          simp only [smul_apply, Measure.dirac_apply' _
              (hA.inter hopen.isClosed_compl.measurableSet),
            Measure.dirac_apply' _ (hA.inter (measurableSet_singleton 0).compl)]
          by_cases hxA : e₁ ((k : ℝ) / 2) ∈ A <;> simp [hxA, hnot, hne0]

/-- **Example 3.3**: complete autocorrelation, diffraction, and pure-point
non-proper weak tiling properties of $\Omega = [0, \tfrac{1}{2}] \cup [1, \tfrac{3}{2}]$ and
$\Lambda = 2\mathbb{Z} \cup (2\mathbb{Z} + \tfrac{1}{2})$. -/
theorem twoInterval_autocorrelation_diffraction_weakTiling :
    let Ω := twoIntervalSet
    let Λ := twoIntervalTransSet
    let γ := twoIntervalAutocorrelation
    let μ := (volume Ω)⁻¹ • γ.restrict (posDiffSet Ω)ᶜ
    IsProperTilingMeasure Ω Set.univ (countingOn Λ) ∧
      HasLebesgueSpectrum Ω Λ ∧
      e₁ 2 +ᵥ Λ = Λ ∧
      (¬ ∃ L : Submodule ℤ (EuclideanSpace ℝ (Fin 1)), (L : Set _) = Λ) ∧
      (∀ n : ℕ, 1 ≤ n →
        (twoIntervalTruncation n).ncard = 4 * n ∧
          ((twoIntervalTruncation n).ncard : ℝ≥0∞)⁻¹ •
            (countingOn Λ ∗ countingOn (-(twoIntervalTruncation n))) = γ) ∧
      (∀ f : C_c(EuclideanSpace ℝ (Fin 1), ℝ),
        Tendsto (fun n : ℕ ↦
          ∫ x, f x ∂(((twoIntervalTruncation (n + 1)).ncard : ℝ≥0∞)⁻¹ •
            (countingOn Λ ∗ countingOn (-(twoIntervalTruncation (n + 1))))))
          atTop (𝓝 (∫ x, f x ∂γ))) ∧
      IsTranslationBounded γ ∧
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂γ) ∧
      γ.restrict (posDiffSet Ω) = Measure.dirac 0 ∧
      μ = γ.restrict ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ ∧
      μ (Set.range fun k : ℤ ↦ e₁ ((k : ℝ) / 2))ᶜ = 0 ∧
      μ ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 1))) ∧
      IsWeakTilingMeasure Ω Ωᶜ μ ∧
      ¬ IsProperTilingMeasure Ω Ωᶜ μ := by
  intro Ω Λ γ μ
  have htrunc : ∀ n : ℕ, 1 ≤ n →
      (twoIntervalTruncation n).ncard = 4 * n ∧
        ((twoIntervalTruncation n).ncard : ℝ≥0∞)⁻¹ •
          (countingOn Λ ∗ countingOn (-(twoIntervalTruncation n))) = γ :=
    fun _ hn ↦ twoInterval_truncation_conv_eq_autocorrelation hn
  have hvague : ∀ f : C_c(EuclideanSpace ℝ (Fin 1), ℝ),
      Tendsto (fun n : ℕ ↦
        ∫ x, f x ∂(((twoIntervalTruncation (n + 1)).ncard : ℝ≥0∞)⁻¹ •
          (countingOn Λ ∗ countingOn (-(twoIntervalTruncation (n + 1))))))
        atTop (𝓝 (∫ x, f x ∂γ)) := fun f ↦ by
    have heq : (fun n : ℕ ↦
        ∫ x, f x ∂(((twoIntervalTruncation (n + 1)).ncard : ℝ≥0∞)⁻¹ •
          (countingOn Λ ∗ countingOn (-(twoIntervalTruncation (n + 1)))))) =
        fun _ : ℕ ↦ ∫ x, f x ∂γ := funext fun n ↦ by
      rw [(htrunc (n + 1) (Nat.succ_pos n)).2]
    rw [heq]; exact tendsto_const_nhds
  obtain ⟨hγ_posDiff, hγ_compl⟩ := twoIntervalAutocorrelation_restrict_posDiffSet
  have hμ_eq : μ = γ.restrict ({0} : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
    dsimp only [μ, Ω, γ]
    rw [volume_twoIntervalSet, inv_one, one_smul, hγ_compl]
  let A_atoms : Set (EuclideanSpace ℝ (Fin 1)) := Set.range fun k : ℤ ↦ e₁ ((k : ℝ) / 2)
  have hA_meas : MeasurableSet A_atoms := (Set.countable_range _).measurableSet
  have hμ_atoms_compl : μ A_atomsᶜ = 0 := by
    rw [hμ_eq, Measure.restrict_apply hA_meas.compl]
    dsimp only [γ]
    rw [twoIntervalAutocorrelation_def,
      Measure.sum_apply _ (hA_meas.compl.inter (measurableSet_singleton 0).compl)]
    have h0_term : ∀ k : ℤ,
        (ENNReal.ofReal (Real.cos (Real.pi * (k : ℝ) / 4) ^ 2) •
          Measure.dirac (e₁ ((k : ℝ) / 2))) (A_atomsᶜ ∩ ({0} : Set _)ᶜ) = 0 := fun k ↦ by
      have hmem : e₁ ((k : ℝ) / 2) ∈ A_atoms := ⟨k, rfl⟩
      simp [Measure.dirac_apply' _ (hA_meas.compl.inter (measurableSet_singleton 0).compl), hmem]
    simp [h0_term]
  have hμ_sing : μ ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    ⟨A_atomsᶜ, hA_meas.compl, hμ_atoms_compl, by
      rw [compl_compl]; exact (Set.countable_range _).measure_zero volume⟩
  have hμ_weak : IsWeakTilingMeasure Ω Ωᶜ μ := by
    have hlf : IsLocallyFiniteMeasure μ := by
      rw [hμ_eq]
      exact (isTranslationBounded_twoIntervalAutocorrelation.mono
        (Measure.restrict_le_self)).isLocallyFiniteMeasure
    refine isWeakTilingMeasure_iff.mpr ⟨hlf, ?_⟩
    have hproper_univ := isProperTilingMeasure_univ_twoInterval
    let Λ' : Set (EuclideanSpace ℝ (Fin 1)) := (· - e₁ (1 / 2)) '' Λ
    have hproper_shift : IsProperTilingMeasure Ω Set.univ (countingOn Λ') := by
      have hUD := isUniformlyDiscrete_twoIntervalTransSet
      have htb1 := isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD
      have heq_map : countingOn Λ' = (countingOn Λ).map (· + (-e₁ (1 / 2))) := by
        dsimp [Λ']; simp_rw [sub_eq_add_neg]; exact (map_add_const_countingOn _ _).symm
      have hlf' : IsLocallyFiniteMeasure (countingOn Λ') := by
        rw [heq_map]; exact (htb1.map_add_const _).isLocallyFiniteMeasure
      refine isProperTilingMeasure_iff.mpr ⟨isWeakTilingMeasure_iff.mpr ⟨hlf', ?_⟩, Λ', rfl⟩
      have hae_tr := (measurePreserving_add_right volume (e₁ (1 / 2))).quasiMeasurePreserving.ae
        (isProperTilingMeasure_iff.mp hproper_univ).1.ae_eq
      filter_upwards [hae_tr] with x hx
      rw [Set.indicator_univ] at hx ⊢
      rw [heq_map, indicatorConv_apply,
        integral_map (measurable_add_const _).aemeasurable
          (show Measurable fun y ↦ Ω.indicator (fun _ ↦ (1 : ℝ)) (x - y) from
            (measurable_const.indicator measurableSet_twoIntervalSet).comp
              (measurable_const.sub measurable_id)).aestronglyMeasurable]
      refine Eq.trans ?_ hx
      rw [indicatorConv_apply]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [Ω]
      rw [show x - (y + -e₁ (1 / 2)) = (x + e₁ (1 / 2)) - y by abel]
    have hγ_ae : indicatorConv Ω γ =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      have hUD := isUniformlyDiscrete_twoIntervalTransSet
      let _ := (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD).isLocallyFiniteMeasure
      have heq_map : countingOn Λ' = (countingOn Λ).map (· + (-e₁ (1 / 2))) := by
        dsimp [Λ']; simp_rw [sub_eq_add_neg]; exact (map_add_const_countingOn _ _).symm
      let _ : IsLocallyFiniteMeasure (countingOn Λ') := by
        rw [heq_map]
        exact ((isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD).map_add_const
          _).isLocallyFiniteMeasure
      filter_upwards [(isProperTilingMeasure_iff.mp hproper_univ).1.ae_eq,
        (isProperTilingMeasure_iff.mp hproper_shift).1.ae_eq] with x hx1 hx2
      dsimp only [γ]
      rw [twoIntervalAutocorrelation_eq_avg_countingOn, indicatorConv_apply,
        integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
        ← indicatorConv_apply, indicatorConv_add_measure measurableSet_twoIntervalSet
          isBounded_twoIntervalSet _ _ x, hx1, hx2, Set.indicator_univ]
      norm_num
    have hγ_decomp : γ = Measure.dirac 0 + μ := by
      have h0_atom : γ.restrict ({0} : Set _) = Measure.dirac 0 := by
        ext A hA
        rw [Measure.restrict_apply hA]
        dsimp only [γ]
        rw [twoIntervalAutocorrelation_def,
          Measure.sum_apply _ (hA.inter (measurableSet_singleton 0)), tsum_eq_single 0]
        · simp only [Int.cast_zero, mul_zero, zero_div, Real.cos_zero, one_pow, ENNReal.ofReal_one,
            e₁_zero, one_smul, Measure.dirac_apply' 0 (hA.inter (measurableSet_singleton 0)),
            Measure.dirac_apply' 0 hA]
          by_cases h0A : (0 : EuclideanSpace ℝ (Fin 1)) ∈ A <;> simp [h0A]
        · intro k hk0
          have hne0 : e₁ ((k : ℝ) / 2) ≠ 0 := fun h ↦ hk0 <| by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
            simp only [e₁_apply, PiLp.zero_apply] at h0
            exact_mod_cast (by linarith : (k : ℝ) = 0)
          simp [Measure.dirac_apply' _ (hA.inter (measurableSet_singleton 0)), hne0]
      rw [hμ_eq, ← h0_atom]
      exact (Measure.restrict_add_restrict_compl (measurableSet_singleton 0)).symm
    let _ := isTranslationBounded_twoIntervalAutocorrelation.isLocallyFiniteMeasure
    filter_upwards [hγ_ae] with x hx
    rw [hγ_decomp, indicatorConv_add_measure measurableSet_twoIntervalSet isBounded_twoIntervalSet
      (Measure.dirac 0) μ x, indicatorConv_apply Ω (Measure.dirac 0) x, integral_dirac,
      sub_zero] at hx
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ] at hx ⊢ <;> linarith
  have hμ_not_proper : ¬ IsProperTilingMeasure Ω Ωᶜ μ := by
    intro hprop
    have hmem := hprop.apply_mem_range_natCast (measurableSet_singleton (e₁ (1 / 2)))
      isCompact_singleton.isBounded
    have hval : μ {e₁ (1 / 2)} = (2 : ℝ≥0∞)⁻¹ := by
      rw [hμ_eq, Measure.restrict_apply (measurableSet_singleton _)]
      have hne0 : e₁ (1 / 2) ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp at h0
      rw [show ({e₁ (1 / 2)} : Set _) ∩ ({0} : Set _)ᶜ = {e₁ (1 / 2)} by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hne0⟩⟩]
      dsimp only [γ]
      rw [twoIntervalAutocorrelation_def,
        Measure.sum_apply _ (measurableSet_singleton (e₁ (1 / 2))), tsum_eq_single 1]
      · have hcos1 : Real.cos (Real.pi * ((1 : ℤ) : ℝ) / 4) ^ 2 = 1 / 2 := by
          simpa using (cos_sq_pi_div_four_mod 0).2.1
        rw [hcos1, show e₁ (((1 : ℤ) : ℝ) / 2) = e₁ (1 / 2) by simp,
          smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one,
          one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      · intro k hk1
        have hne : e₁ ((k : ℝ) / 2) ≠ e₁ (1 / 2) := fun h ↦ hk1 <| by
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
          simp only [e₁_apply] at h0
          exact_mod_cast (by linarith : (k : ℝ) = 1)
        rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), smul_zero]
    rw [hval] at hmem
    obtain ⟨m, hm⟩ := hmem
    rcases m with _ | m
    · rw [Nat.cast_zero] at hm
      exact absurd hm.symm (ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    · have hge1 : (1 : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos m
      rw [hm] at hge1
      have hlt1 : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
      exact not_le_of_gt hlt1 hge1
  exact ⟨isProperTilingMeasure_univ_twoInterval, hasLebesgueSpectrum_twoIntervalSet,
    vadd_two_twoIntervalTransSet, not_exists_submodule_twoIntervalTransSet, htrunc, hvague,
    isTranslationBounded_twoIntervalAutocorrelation, twoInterval_fourier_self_dual,
    hγ_posDiff, hμ_eq, hμ_atoms_compl, hμ_sing, hμ_weak, hμ_not_proper⟩

end AutocorrelationAndDiffraction

end Papers.arxiv_1904_12262
