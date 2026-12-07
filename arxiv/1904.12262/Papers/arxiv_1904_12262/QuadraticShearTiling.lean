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

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Example 3.4, Part I: Quadratic Shear Tiling, Spectrum, and Line Truncations

First part of the formalization of Example 3.4 (Section 3.3, lines 1081–1130) of
Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*
(`arXiv:1904.12262v4`), under standard Lean axioms:

For $\Omega = [-\tfrac{1}{2}, \tfrac{1}{2}]^2 \subset \mathbb{R}^2$ and
$\Lambda_\alpha = \{(n, n^2\alpha + m) : n, m \in \mathbb{Z}\}$:
1. Geometric and measure properties of $\Omega$, including $\Delta(\Omega) = (-1, 1)^2$
   (`posDiffSet_centeredUnitSquare`), uniform discreteness of $\Lambda_\alpha$, and proper tiling
   of $\mathbb{R}^2$ along $\Lambda_\alpha$ (`isProperTilingMeasure_univ_quadraticShear`).
2. Direct Fubini and 1D Fourier uniqueness proof that $\Lambda_\alpha$ is a Lebesgue spectrum for
   $\Omega$ (`hasLebesgueSpectrum_quadraticShear`), proved under standard Lean axioms without any
   external axiom for `[JP99]`.
3. Product-measure definitions and sum-of-lines representations of the autocorrelation measure
   $\gamma = \delta_0 \times \delta_{\mathbb{Z}} + \delta_{\mathbb{Z} \setminus \{0\}} \times m_1$
   and diffraction measure
   $\widehat{\gamma} = \delta_{\mathbb{Z}} \times \delta_0
     + m_1 \times \delta_{\mathbb{Z} \setminus \{0\}}$,
   together with translation-boundedness.
4. Exact cube truncation cardinality $|\Lambda_N| = 4N^2$ and exact vertical-line restriction
   formula on $\{h\} \times \mathbb{R}$ (`quadraticShear_truncation_line_restriction`,
   `main.tex:1114–1115`), plus uniform translation-boundedness of $\nu_{N+1}$.

Vague convergence via Weyl equidistribution, distributional Fourier duality
$\widehat{\gamma} = \sigma$, and the mixed pure-point / singular-continuous weak tiling of
$\Omega^\complement$ are proved in `Papers/arxiv_1904_12262/QuadraticShearExample.lean`.

## Main declarations

- `Papers.arxiv_1904_12262.centeredUnitSquare`
- `Papers.arxiv_1904_12262.quadraticShearSet`
- `Papers.arxiv_1904_12262.quadraticShearTruncation`
- `Papers.arxiv_1904_12262.quadraticShearAutocorrelation`
- `Papers.arxiv_1904_12262.quadraticShearDiffraction`
- `Papers.arxiv_1904_12262.isProperTilingMeasure_univ_quadraticShear`
- `Papers.arxiv_1904_12262.hasLebesgueSpectrum_quadraticShear`
- `Papers.arxiv_1904_12262.quadraticShear_truncation_line_restriction`
- `Papers.arxiv_1904_12262.norm_coord_fin_two_le`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`): Section 3.3 (lines
1081–1125, Example 3.4).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Centered unit square, quadratic shear set, and product-measure definitions -/

section DefinitionsAndBasic

/-- The centered unit square $\Omega = [-\tfrac{1}{2}, \tfrac{1}{2}]^2 \subset \mathbb{R}^2$. -/
def centeredUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}

/-- Definitional expansion of `centeredUnitSquare`. -/
theorem centeredUnitSquare_def :
    centeredUnitSquare =
      {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} := by
  unfold centeredUnitSquare; rfl

/-- Membership characterization for `centeredUnitSquare`. -/
@[simp, grind =]
theorem mem_centeredUnitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ centeredUnitSquare ↔
      x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := Iff.rfl

/-- The quadratic shear translation and spectrum set
$\Lambda_\alpha = \{(n, n^2\alpha + m) : n, m \in \mathbb{Z}\} \subset \mathbb{R}^2$. -/
def quadraticShearSet (α : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ n m : ℤ, x 0 = (n : ℝ) ∧ x 1 = (n : ℝ) ^ 2 * α + (m : ℝ)}

/-- Definitional expansion of `quadraticShearSet`. -/
theorem quadraticShearSet_def (α : ℝ) :
    quadraticShearSet α =
      {x | ∃ n m : ℤ, x 0 = (n : ℝ) ∧ x 1 = (n : ℝ) ^ 2 * α + (m : ℝ)} := by
  unfold quadraticShearSet; rfl

/-- Membership characterization for `quadraticShearSet`. -/
@[simp, grind =]
theorem mem_quadraticShearSet_iff {α : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadraticShearSet α ↔
      ∃ n m : ℤ, x 0 = (n : ℝ) ∧ x 1 = (n : ℝ) ^ 2 * α + (m : ℝ) := Iff.rfl

/-- Half-open cube truncation $\Lambda_N = \Lambda_\alpha \cap [-N, N)^2$ (`main.tex:1096–1097`). -/
def quadraticShearTruncation (α : ℝ) (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  quadraticShearSet α ∩
    {x | x 0 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ∧ x 1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)}

/-- Definitional expansion of `quadraticShearTruncation`. -/
theorem quadraticShearTruncation_def (α : ℝ) (N : ℕ) :
    quadraticShearTruncation α N =
      quadraticShearSet α ∩
        {x | x 0 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ∧ x 1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ)} := by
  unfold quadraticShearTruncation; rfl

/-- Membership characterization for `quadraticShearTruncation`. -/
@[simp, grind =]
theorem mem_quadraticShearTruncation_iff {α : ℝ} {N : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ quadraticShearTruncation α N ↔
      x ∈ quadraticShearSet α ∧
        x 0 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) ∧ x 1 ∈ Set.Ico (-(N : ℝ)) (N : ℝ) := Iff.rfl

/-- Counting measure $\delta_{\mathbb{Z}}$ on $\mathbb{Z} \subset \mathbb{R}$. -/
def intCountingMeasure : Measure ℝ :=
  countingOn (Set.range (Int.cast : ℤ → ℝ))

/-- Definitional expansion of `intCountingMeasure`. -/
theorem intCountingMeasure_def :
    intCountingMeasure = countingOn (Set.range (Int.cast : ℤ → ℝ)) := by
  unfold intCountingMeasure; rfl

/-- Counting measure $\delta_{\mathbb{Z} \setminus \{0\}}$ on
$\mathbb{Z} \setminus \{0\} \subset \mathbb{R}$. -/
def nonzeroIntCountingMeasure : Measure ℝ :=
  countingOn (Set.range (Int.cast : ℤ → ℝ) \ {0})

/-- Definitional expansion of `nonzeroIntCountingMeasure`. -/
theorem nonzeroIntCountingMeasure_def :
    nonzeroIntCountingMeasure = countingOn (Set.range (Int.cast : ℤ → ℝ) \ {0}) := by
  unfold nonzeroIntCountingMeasure; rfl

/-- The autocorrelation measure
$\gamma = \delta_0 \times \delta_{\mathbb{Z}} + \delta_{\mathbb{Z} \setminus \{0\}} \times m_1$
on $\mathbb{R}^2$ (`main.tex:1122`). -/
def quadraticShearAutocorrelation : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((Measure.dirac (0 : ℝ)).prod intCountingMeasure +
    nonzeroIntCountingMeasure.prod (volume : Measure ℝ)).map equivR2.symm

/-- Definitional expansion of `quadraticShearAutocorrelation`. -/
theorem quadraticShearAutocorrelation_def :
    quadraticShearAutocorrelation =
      ((Measure.dirac (0 : ℝ)).prod intCountingMeasure +
        nonzeroIntCountingMeasure.prod (volume : Measure ℝ)).map equivR2.symm := by
  unfold quadraticShearAutocorrelation; rfl

/-- The diffraction measure
$\widehat{\gamma} = \delta_{\mathbb{Z}} \times \delta_0
  + m_1 \times \delta_{\mathbb{Z} \setminus \{0\}}$
on $\mathbb{R}^2$ (`main.tex:1125`). -/
def quadraticShearDiffraction : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (intCountingMeasure.prod (Measure.dirac (0 : ℝ)) +
    (volume : Measure ℝ).prod nonzeroIntCountingMeasure).map equivR2.symm

/-- Definitional expansion of `quadraticShearDiffraction`. -/
theorem quadraticShearDiffraction_def :
    quadraticShearDiffraction =
      (intCountingMeasure.prod (Measure.dirac (0 : ℝ)) +
        (volume : Measure ℝ).prod nonzeroIntCountingMeasure).map equivR2.symm := by
  unfold quadraticShearDiffraction; rfl

/-- Pure-point component $\mu_{\mathrm{pp}} = \delta_{\mathbb{Z} \setminus \{0\}} \times \delta_0$
of the weak tiling measure in Example 3.4. -/
def quadraticShearPurePointPart : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (nonzeroIntCountingMeasure.prod (Measure.dirac (0 : ℝ))).map equivR2.symm

/-- Definitional expansion of `quadraticShearPurePointPart`. -/
theorem quadraticShearPurePointPart_def :
    quadraticShearPurePointPart =
      (nonzeroIntCountingMeasure.prod (Measure.dirac (0 : ℝ))).map equivR2.symm := by
  unfold quadraticShearPurePointPart; rfl

/-- Singular-continuous component
$\mu_{\mathrm{sc}} = m_1 \times \delta_{\mathbb{Z} \setminus \{0\}}$ of the weak tiling measure in
Example 3.4. -/
def quadraticShearSingularContPart : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ((volume : Measure ℝ).prod nonzeroIntCountingMeasure).map equivR2.symm

/-- Definitional expansion of `quadraticShearSingularContPart`. -/
theorem quadraticShearSingularContPart_def :
    quadraticShearSingularContPart =
      ((volume : Measure ℝ).prod nonzeroIntCountingMeasure).map equivR2.symm := by
  unfold quadraticShearSingularContPart; rfl

/-- Coordinate reconstruction `e₂ (x 0) (x 1) = x` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem e₂_coord_self (x : EuclideanSpace ℝ (Fin 2)) : e₂ (x 0) (x 1) = x :=
  e₂_ext (e₂_apply_zero _ _) (e₂_apply_one _ _)

/-- Coordinate bound `|x i| ≤ ‖x‖` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_coord_fin_two_le (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

/-- `centeredUnitSquare` is bounded. -/
theorem isBounded_centeredUnitSquare : Bornology.IsBounded centeredUnitSquare := by
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun x ⟨hx0, hx1⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Set.mem_Icc] at hx0 hx1
  have h0 : ‖x 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
  have h1 : ‖x 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- `centeredUnitSquare` is compact. -/
theorem isCompact_centeredUnitSquare : IsCompact centeredUnitSquare := by
  have hclosed : IsClosed centeredUnitSquare :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  exact Metric.isCompact_of_isClosed_isBounded hclosed isBounded_centeredUnitSquare

/-- `centeredUnitSquare` is Borel measurable. -/
theorem measurableSet_centeredUnitSquare : MeasurableSet centeredUnitSquare :=
  isCompact_centeredUnitSquare.isClosed.measurableSet

private lemma preimage_equivR2_Icc_sq :
    equivR2 ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) =
      centeredUnitSquare := by
  ext x
  simp only [Set.mem_preimage, equivR2_apply, Set.mem_prod, mem_centeredUnitSquare_iff]

private lemma preimage_equivR2_symm_centeredUnitSquare :
    equivR2.symm ⁻¹' centeredUnitSquare =
      Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, equivR2_symm_apply, mem_centeredUnitSquare_iff, Set.mem_prod,
    e₂_apply_zero, e₂_apply_one]

/-- The 2D Lebesgue volume of `centeredUnitSquare` is `1`. -/
@[simp]
theorem volume_centeredUnitSquare : volume centeredUnitSquare = 1 := by
  rw [← preimage_equivR2_Icc_sq, measurePreserving_equivR2.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- Exact characterization of the open positive-overlap difference set of `centeredUnitSquare`:
$\Delta([-\tfrac{1}{2}, \tfrac{1}{2}]^2) = (-1, 1)^2$. -/
theorem posDiffSet_centeredUnitSquare :
    posDiffSet centeredUnitSquare =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  ext x
  rw [mem_posDiffSet_iff]
  let a₀ : ℝ := max (-1 / 2) (x 0 - 1 / 2)
  let b₀ : ℝ := min (1 / 2) (x 0 + 1 / 2)
  let a₁ : ℝ := max (-1 / 2) (x 1 - 1 / 2)
  let b₁ : ℝ := min (1 / 2) (x 1 + 1 / 2)
  have hpre : equivR2 ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) =
      centeredUnitSquare ∩ (x +ᵥ centeredUnitSquare) := by
    ext z
    simp only [Set.mem_preimage, equivR2_apply, Set.mem_prod, Set.mem_Icc, Set.mem_inter_iff,
      mem_centeredUnitSquare_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, PiLp.add_apply,
      PiLp.neg_apply, a₀, b₀, a₁, b₁, max_le_iff, le_min_iff]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ ↦
        ⟨⟨⟨h1, h3⟩, ⟨h5, h7⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩,
      fun ⟨⟨⟨h1, h3⟩, ⟨h5, h7⟩⟩, ⟨⟨h2, h4⟩, ⟨h6, h8⟩⟩⟩ ↦
        ⟨⟨⟨h1, by linarith⟩, ⟨h3, by linarith⟩⟩, ⟨⟨h5, by linarith⟩, ⟨h7, by linarith⟩⟩⟩⟩
  rw [← hpre, measurePreserving_equivR2.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.mul_pos_iff, ENNReal.ofReal_pos, ENNReal.ofReal_pos, sub_pos, sub_pos]
  simp only [a₀, b₀, a₁, b₁, max_lt_iff, lt_min_iff, Set.mem_ofPred, Set.mem_Ioo]
  exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
       ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩⟩

/-- `quadraticShearSet α` is uniformly discrete with separation at least `1`. -/
theorem isUniformlyDiscrete_quadraticShearSet (α : ℝ) :
    IsUniformlyDiscrete (quadraticShearSet α) := by
  refine isUniformlyDiscrete_iff.mpr ⟨1, zero_lt_one, fun x hx y hy hne ↦ ?_⟩
  obtain ⟨n₁, m₁, hxn, hxm⟩ := mem_quadraticShearSet_iff.mp hx
  obtain ⟨n₂, m₂, hyn, hym⟩ := mem_quadraticShearSet_iff.mp hy
  by_cases hn : n₁ = n₂
  · subst hn
    have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne (e₂_ext (by rw [hxn, hyn]) (by rw [hxm, hym, hm]))
    have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hm_ne)
    calc (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := h1
      _ = |(x - y) 1| := by
          rw [PiLp.sub_apply, hxm, hym, show (n₁ : ℝ) ^ 2 * α + (m₁ : ℝ) -
            ((n₁ : ℝ) ^ 2 * α + (m₂ : ℝ)) = (m₁ : ℝ) - (m₂ : ℝ) by ring]
      _ ≤ ‖x - y‖ := norm_coord_fin_two_le (x - y) 1
      _ = dist x y := (dist_eq_norm x y).symm
  · have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
    calc (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := h1
      _ = |(x - y) 0| := by rw [PiLp.sub_apply, hxn, hyn]
      _ ≤ ‖x - y‖ := norm_coord_fin_two_le (x - y) 0
      _ = dist x y := (dist_eq_norm x y).symm

/-- Every difference of elements of `quadraticShearSet α` lies in `ℤ × ℝ` (`main.tex:1107`). -/
theorem quadraticShearSet_sub_subset (α : ℝ) :
    quadraticShearSet α - quadraticShearSet α ⊆
      {z : EuclideanSpace ℝ (Fin 2) | ∃ h : ℤ, z 0 = (h : ℝ)} := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨n₁, _, hx0, _⟩ := mem_quadraticShearSet_iff.mp hx
  obtain ⟨n₂, _, hy0, _⟩ := mem_quadraticShearSet_iff.mp hy
  exact ⟨n₁ - n₂, by rw [PiLp.sub_apply, hx0, hy0]; push_cast; rfl⟩

end DefinitionsAndBasic

/-! ### 2. Proper tiling and Lebesgue spectrum along `quadraticShearSet α` -/

section TilingAndSpectrum

/-- Almost every point of `ℝ^2` is covered by a unique `quadraticShearSet α`-translate of
`centeredUnitSquare`. -/
theorem ae_existsUnique_vadd_centeredUnitSquare_quadraticShear (α : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∃! t, t ∈ quadraticShearSet α ∧ x ∈ t +ᵥ centeredUnitSquare := by
  let N₀ : Set (ℝ × ℝ) := {p | ∃ k : ℤ, p.1 + 1 / 2 = (k : ℝ)}
  let N₁ : Set (ℝ × ℝ) :=
    ⋃ n : ℤ, {p | ∃ k : ℤ, p.2 - (n : ℝ) ^ 2 * α + 1 / 2 = (k : ℝ)}
  have hN₀_null : (volume : Measure (ℝ × ℝ)) N₀ = 0 := by
    have heq : N₀ = ⋃ k : ℤ, {((k : ℝ) - 1 / 2)} ×ˢ Set.univ := by
      ext ⟨u, v⟩; simp only [N₀, Set.mem_ofPred, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
    rw [heq, measure_iUnion_null_iff]
    intro k
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hN₁_null : (volume : Measure (ℝ × ℝ)) N₁ = 0 := by
    rw [measure_iUnion_null_iff]
    intro n
    have heq : {p : ℝ × ℝ | ∃ k : ℤ, p.2 - (n : ℝ) ^ 2 * α + 1 / 2 = (k : ℝ)} =
        ⋃ k : ℤ, Set.univ ×ˢ {((k : ℝ) + (n : ℝ) ^ 2 * α - 1 / 2)} := by
      ext ⟨u, v⟩; simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
    rw [heq, measure_iUnion_null_iff]
    intro k
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hnull2 : volume (equivR2 ⁻¹' (N₀ ∪ N₁)) = 0 := by
    have hsub : volume (N₀ ∪ N₁) = 0 := measure_union_null hN₀_null hN₁_null
    exact measurePreserving_equivR2.quasiMeasurePreserving.preimage_null hsub
  filter_upwards [compl_mem_ae_iff.mpr hnull2] with x hx
  simp only [Set.mem_compl_iff, Set.mem_preimage, equivR2_apply, Set.mem_union, not_or,
    N₀, N₁, Set.mem_ofPred, Set.mem_iUnion, not_exists] at hx
  obtain ⟨hx0_not, hx1_not⟩ := hx
  let n₀ : ℤ := ⌊x 0 + 1 / 2⌋
  have hn₀_lt : (n₀ : ℝ) < x 0 + 1 / 2 :=
    lt_of_le_of_ne (Int.floor_le _) (fun h ↦ hx0_not n₀ h.symm)
  have hn₀_gt : x 0 + 1 / 2 < (n₀ : ℝ) + 1 := Int.lt_floor_add_one _
  let m₀ : ℤ := ⌊x 1 - (n₀ : ℝ) ^ 2 * α + 1 / 2⌋
  have hm₀_lt : (m₀ : ℝ) < x 1 - (n₀ : ℝ) ^ 2 * α + 1 / 2 :=
    lt_of_le_of_ne (Int.floor_le _) (fun h ↦ hx1_not n₀ m₀ h.symm)
  have hm₀_gt : x 1 - (n₀ : ℝ) ^ 2 * α + 1 / 2 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
  let t₀ : EuclideanSpace ℝ (Fin 2) := e₂ (n₀ : ℝ) ((n₀ : ℝ) ^ 2 * α + (m₀ : ℝ))
  refine ⟨t₀, ⟨⟨n₀, m₀, e₂_apply_zero _ _, e₂_apply_one _ _⟩, ?_⟩, fun t ⟨htΛ, hxt⟩ ↦ ?_⟩
  · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_centeredUnitSquare_iff,
      PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.neg_apply]
    simp only [t₀, e₂_apply_zero, e₂_apply_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨n, m, htn, htm⟩ := mem_quadraticShearSet_iff.mp htΛ
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_centeredUnitSquare_iff,
      PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.neg_apply, htn, htm,
      Set.mem_Icc, Set.mem_Icc] at hxt
    obtain ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ := hxt
    have hn_eq : n = n₀ := by
      have ha : (n₀ : ℝ) - 1 < (n : ℝ) := by linarith
      have hb : (n : ℝ) < (n₀ : ℝ) + 1 := by linarith
      have ha' : n₀ - 1 < n := by exact_mod_cast ha
      have hb' : n < n₀ + 1 := by exact_mod_cast hb
      omega
    subst hn_eq
    have hm_eq : m = m₀ := by
      have ha : (m₀ : ℝ) - 1 < (m : ℝ) := by linarith
      have hb : (m : ℝ) < (m₀ : ℝ) + 1 := by linarith
      have ha' : m₀ - 1 < m := by exact_mod_cast ha
      have hb' : m < m₀ + 1 := by exact_mod_cast hb
      omega
    subst hm_eq
    exact e₂_ext (by rw [htn, e₂_apply_zero]) (by rw [htm, e₂_apply_one])

/-- `centeredUnitSquare` tiles `ℝ^2` properly with respect to `countingOn (quadraticShearSet α)`. -/
theorem isProperTilingMeasure_univ_quadraticShear (α : ℝ) :
    IsProperTilingMeasure centeredUnitSquare Set.univ (countingOn (quadraticShearSet α)) := by
  have hUD := isUniformlyDiscrete_quadraticShearSet α
  have hcnt := countable_of_isUniformlyDiscrete hUD
  have hlf := (isTranslationBounded_countingOn_of_isUniformlyDiscrete hUD).isLocallyFiniteMeasure
  refine isProperTilingMeasure_iff.mpr ⟨isWeakTilingMeasure_iff.mpr ⟨hlf, ?_⟩,
    quadraticShearSet α, rfl⟩
  filter_upwards [ae_existsUnique_vadd_centeredUnitSquare_quadraticShear α] with
    x ⟨t₀, ⟨ht₀Λ, hxt₀⟩, huniq⟩
  rw [indicatorConv_apply, Set.indicator_univ,
    integral_countingOn hcnt (integrable_indicator_sub measurableSet_centeredUnitSquare
      isBounded_centeredUnitSquare _ x)]
  have hmem_iff (z : EuclideanSpace ℝ (Fin 2)) :
      x - z ∈ centeredUnitSquare ↔ x ∈ z +ᵥ centeredUnitSquare := by
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  rw [tsum_eq_single ⟨t₀, ht₀Λ⟩]
  · exact Set.indicator_of_mem ((hmem_iff t₀).mpr hxt₀) _
  · rintro ⟨y, hyΛ⟩ hne
    exact Set.indicator_of_notMem (fun hxy ↦ hne <| Subtype.ext <|
      huniq y ⟨hyΛ, (hmem_iff y).mp hxy⟩) _

private lemma fourierMeasure_centeredUnitSquare_apply (u v : ℝ) :
    fourierMeasure (volume.restrict centeredUnitSquare) (e₂ u v) =
      (∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (-(2 * Real.pi * u * s : ℝ) * Complex.I)) *
        (∫ t in Set.Icc (-1 / 2 : ℝ) (1 / 2),
          Complex.exp (-(2 * Real.pi * v * t : ℝ) * Complex.I)) := by
  have hexp_eq : ∀ x, expChar (e₂ u v) x = (expChar (e₂ u v) ∘ equivR2.symm) (equivR2 x) :=
    fun x ↦ by simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  simp_rw [fourierMeasure_def, ← preimage_equivR2_Icc_sq, hexp_eq]
  rw [measurePreserving_equivR2.setIntegral_preimage_emb equivR2.measurableEmbedding
      (expChar (e₂ u v) ∘ equivR2.symm) _, Measure.volume_eq_prod]
  have hfac : ∀ p : ℝ × ℝ, (expChar (e₂ u v) ∘ equivR2.symm) p =
      Complex.exp (-(2 * Real.pi * u * p.1 : ℝ) * Complex.I) *
        Complex.exp (-(2 * Real.pi * v * p.2 : ℝ) * Complex.I) := fun p ↦ by
    dsimp only [Function.comp_apply]
    simp only [equivR2_symm_apply, expChar_def, PiLp.inner_apply, Fin.sum_univ_two,
      e₂_apply_zero, e₂_apply_one, RCLike.inner_apply, conj_trivial]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac]
  exact setIntegral_prod_mul (L := ℂ)
    (fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * u * s : ℝ) * Complex.I))
    (fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * v * t : ℝ) * Complex.I))
    (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (Set.Icc (-1 / 2 : ℝ) (1 / 2))

private lemma integral_Icc_unit_int_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2),
      Complex.exp (-(2 * Real.pi * (k : ℝ) * s : ℝ) * Complex.I) = 0 := by
  let αc : ℂ := -(2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I)
  have hα_ne : αc ≠ 0 := neg_ne_zero.mpr <| mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hk)) Complex.I_ne_zero
  have hfun : (fun s : ℝ ↦ Complex.exp (-(2 * Real.pi * (k : ℝ) * s : ℝ) * Complex.I)) =
      fun s : ℝ ↦ Complex.exp (αc * (s : ℂ)) := by
    ext s; dsimp [αc]; congr 1; push_cast; ring
  rw [hfun, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
  let F : ℝ → ℂ := fun s ↦ Complex.exp (αc * (s : ℂ)) / αc
  have hderiv : ∀ s ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt F (Complex.exp (αc * (s : ℂ))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ αc * (t : ℂ)) αc s := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul αc
    simpa [F, mul_div_cancel_right₀ _ hα_ne] using h1.cexp.div_const αc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (αc * (x : ℂ))).intervalIntegrable _ _)]
  dsimp only [F]
  have heq : Complex.exp (αc * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (αc * ((-1 / 2 : ℝ) : ℂ)) := by
    rw [show αc * ((1 / 2 : ℝ) : ℂ) = αc * ((-1 / 2 : ℝ) : ℂ) +
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [αc]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [heq, sub_self]

/-- **Spectrum property in Example 3.4**: for every real `α`,
`quadraticShearSet α` is a Lebesgue spectrum for `centeredUnitSquare` (proved directly via Fubini
and 1D Fourier uniqueness under standard Lean axioms). -/
theorem hasLebesgueSpectrum_quadraticShear (α : ℝ) :
    HasLebesgueSpectrum centeredUnitSquare (quadraticShearSet α) := by
  have hmeas := measurableSet_centeredUnitSquare
  have hvol := volume_centeredUnitSquare
  have hpos : 0 < volume centeredUnitSquare := by simp [hvol]
  have hfin : volume centeredUnitSquare < ⊤ := by simp [hvol]
  rw [hasLebesgueSpectrum_iff_orthogonal]
  refine ⟨hmeas, hpos, hfin, ?_, ?_⟩
  · intro l₁ l₂ hne
    rw [inner_posExpCharLp hfin]
    obtain ⟨n₁, m₁, h1x, h1y⟩ := mem_quadraticShearSet_iff.mp l₁.2
    obtain ⟨n₂, m₂, h2x, h2y⟩ := mem_quadraticShearSet_iff.mp l₂.2
    have hdiff : l₁.1 - l₂.1 = e₂ (l₁.1 0 - l₂.1 0) (l₁.1 1 - l₂.1 1) :=
      e₂_ext (by simp) (by simp)
    rw [hdiff, fourierMeasure_centeredUnitSquare_apply]
    by_cases hn : n₁ = n₂
    · subst hn
      have hm_ne : m₁ - m₂ ≠ 0 := fun h0 ↦ hne <| Subtype.ext <| e₂_ext
        (by rw [h1x, h2x]) (by rw [h1y, h2y, sub_eq_zero.mp h0])
      rw [show l₁.1 1 - l₂.1 1 = ((m₁ - m₂ : ℤ) : ℝ) by rw [h1y, h2y]; push_cast; ring,
        integral_Icc_unit_int_eq_zero hm_ne, mul_zero]
    · have hn_ne : n₁ - n₂ ≠ 0 := sub_ne_zero.mpr hn
      rw [show l₁.1 0 - l₂.1 0 = ((n₁ - n₂ : ℤ) : ℝ) by rw [h1x, h2x]; push_cast; ring,
        integral_Icc_unit_int_eq_zero hn_ne, zero_mul]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have : IsFiniteMeasure (volume.restrict centeredUnitSquare) := ⟨by simp [hvol]⟩
    have hg_int : IntegrableOn (g : EuclideanSpace ℝ (Fin 2) → ℂ) centeredUnitSquare volume :=
      (Lp.memLp g).integrable one_le_two
    let I_half : Set ℝ := Set.Ico (-1 / 2 : ℝ) (1 / 2)
    have hI_eq : I_half = Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by dsimp [I_half]; norm_num
    let f : ℝ × ℝ → ℂ := fun p ↦ (g : EuclideanSpace ℝ (Fin 2) → ℂ) (e₂ p.1 p.2)
    have hf_prod_Icc : IntegrableOn f
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
        ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]
      have hmp := (measurePreserving_equivR2.symm.integrableOn_comp_preimage
        equivR2.symm.measurableEmbedding (s := centeredUnitSquare)).mpr hg_int
      have hcomp : ((g : EuclideanSpace ℝ (Fin 2) → ℂ) ∘ equivR2.symm) = f := by
        ext ⟨u, v⟩; simp [f]
      rwa [preimage_equivR2_symm_centeredUnitSquare, hcomp] at hmp
    have hsub_Ico_Icc : I_half ×ˢ I_half ⊆
        Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
      Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
    have hf_prod : IntegrableOn f (I_half ×ˢ I_half) ((volume : Measure ℝ).prod volume) :=
      hf_prod_Icc.mono_set hsub_Ico_Icc
    have hrect_ae : I_half ×ˢ I_half =ᵐ[(volume : Measure ℝ).prod volume]
        Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [ae_eq_set]
      have hemp1 : (I_half ×ˢ I_half) \
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hx ↦ hx.2 (hsub_Ico_Icc hx.1)
      refine ⟨by rw [hemp1, measure_empty], ?_⟩
      have hdiff_sub :
          (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) \ (I_half ×ˢ I_half) ⊆
            ({(1 / 2 : ℝ)} ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∪
              (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ {(1 / 2 : ℝ)}) := by
        rintro ⟨u, v⟩ ⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hnot⟩
        simp only [I_half, Set.mem_prod, Set.mem_Ico, not_and_or, not_lt] at hnot
        simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Icc]
        rcases hnot with hu | hv
        · rcases hu with hu' | hu'
          · exact False.elim (hu' hu1)
          · exact Or.inl ⟨le_antisymm hu2 hu', hv1, hv2⟩
        · rcases hv with hv' | hv'
          · exact False.elim (hv' hv1)
          · exact Or.inr ⟨⟨hu1, hu2⟩, le_antisymm hv2 hv'⟩
      refine measure_mono_null hdiff_sub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    have horth (n m : ℤ) : ∫ p in I_half ×ˢ I_half,
        Complex.exp (-(2 * Real.pi * ((n : ℝ) * p.1 +
          ((n : ℝ) ^ 2 * α + (m : ℝ)) * p.2) : ℝ) * Complex.I) * f p
        ∂((volume : Measure ℝ).prod volume) = 0 := by
      let l : EuclideanSpace ℝ (Fin 2) := e₂ (n : ℝ) ((n : ℝ) ^ 2 * α + (m : ℝ))
      have hl : l ∈ quadraticShearSet α := ⟨n, m, e₂_apply_zero _ _, e₂_apply_one _ _⟩
      have hinner0 : ⟪posExpCharLp centeredUnitSquare l, g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩)
      rw [L2.inner_def] at hinner0
      let Gnm : ℝ × ℝ → ℂ := fun p ↦
        Complex.exp (-(2 * Real.pi * ((n : ℝ) * p.1 +
          ((n : ℝ) ^ 2 * α + (m : ℝ)) * p.2) : ℝ) * Complex.I) * f p
      have hcongr : ∫ x in centeredUnitSquare,
            ⟪(posExpCharLp centeredUnitSquare l : _ → ℂ) x, (g : _ → ℂ) x⟫_ℂ =
          ∫ x in centeredUnitSquare, Gnm (equivR2 x) := by
        refine integral_congr_ae ?_
        filter_upwards [posExpCharLp_ae_eq hfin l] with x hx
        rw [hx, RCLike.inner_apply, posExpChar_eq_exp, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [l, e₂_apply_zero, e₂_apply_one, RCLike.inner_apply, conj_trivial,
          equivR2_apply, f, Gnm]
        have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
            (((x 0 * (n : ℝ) + x 1 * ((n : ℝ) ^ 2 * α + (m : ℝ)) : ℝ) : ℂ)))) =
            Complex.exp (-(2 * Real.pi * ((n : ℝ) * x 0 +
              ((n : ℝ) ^ 2 * α + (m : ℝ)) * x 1) : ℝ) * Complex.I) := by
          rw [← Complex.exp_conj]; congr 1; push_cast; simp [map_ofNat]; ring
        rw [e₂_coord_self x, hconj, mul_comm]
      rw [hcongr, ← preimage_equivR2_Icc_sq,
        measurePreserving_equivR2.setIntegral_preimage_emb equivR2.measurableEmbedding Gnm _,
        Measure.volume_eq_prod, ← setIntegral_congr_set hrect_ae] at hinner0
      exact hinner0
    have hslice_zero_all : ∀ n : ℤ, ∀ᵐ y ∂volume.restrict I_half,
        ∫ x in I_half, Complex.exp (-(2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I) *
          f (x, y) = 0 := fun n ↦ by
      let Fn : ℝ × ℝ → ℂ := fun p ↦
        Complex.exp (-(2 * Real.pi * ((n : ℝ) * p.1 + (n : ℝ) ^ 2 * α * p.2) : ℝ) * Complex.I) *
          f p
      have hFn_int : IntegrableOn Fn (I_half ×ˢ I_half) ((volume : Measure ℝ).prod volume) := by
        refine hf_prod.norm.mono'
          (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul hf_prod.1) ?_
        filter_upwards with p; dsimp [Fn]
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      let Hn : ℝ → ℂ := fun y ↦
        Complex.exp (-(2 * Real.pi * (n : ℝ) ^ 2 * α * y : ℝ) * Complex.I) *
          ∫ x in I_half, Complex.exp (-(2 * Real.pi * (n : ℝ) * x : ℝ) * Complex.I) * f (x, y)
      have hHn_eq : ∀ y : ℝ, Hn y = ∫ x in I_half, Fn (x, y) := fun y ↦ by
        dsimp only [Hn, Fn]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hHn_int : IntegrableOn Hn I_half volume := by
        have hFn_rest : Integrable Fn ((volume.restrict I_half).prod (volume.restrict I_half)) := by
          rw [Measure.prod_restrict]; exact hFn_int
        have h1 : IntegrableOn (fun y ↦ ∫ x in I_half, (Fn ∘ Prod.swap) (y, x)) I_half volume :=
          hFn_rest.swap.integral_prod_left
        exact h1.congr_fun (fun y _ ↦ (hHn_eq y).symm) measurableSet_Ico
      have hHn_int' : IntegrableOn Hn (Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1)) volume := by
        rwa [← hI_eq]
      have hHn_ae0 : ∀ᵐ y ∂volume.restrict (Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1)), Hn y = 0 := by
        refine ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero (a := -1 / 2) (c := 1)
          zero_lt_one hHn_int' fun m ↦ ?_
        rw [← hI_eq]
        let Gm : ℝ × ℝ → ℂ := fun p ↦
          Complex.exp (-(2 * Real.pi * ((n : ℝ) * p.1 +
            ((n : ℝ) ^ 2 * α + (m : ℝ)) * p.2) : ℝ) * Complex.I) * f p
        have hGm_swap : IntegrableOn (fun p : ℝ × ℝ ↦ Gm p.swap) (I_half ×ˢ I_half)
            ((volume : Measure ℝ).prod volume) := by
          have hGm_int : IntegrableOn Gm (I_half ×ˢ I_half)
              ((volume : Measure ℝ).prod volume) := by
            refine hf_prod.norm.mono'
              (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).mul hf_prod.1) ?_
            filter_upwards with p; dsimp [Gm]
            rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
          have hGm_rest : Integrable Gm
              ((volume.restrict I_half).prod (volume.restrict I_half)) := by
            rw [Measure.prod_restrict]; exact hGm_int
          change Integrable (Gm ∘ Prod.swap) _
          rw [← Measure.prod_restrict]
          exact hGm_rest.swap
        have hswap_eq : ∫ y in I_half,
              Complex.exp (-(2 * Real.pi * ((m : ℝ) / 1) * y : ℝ) * Complex.I) * Hn y =
            ∫ p in I_half ×ˢ I_half, Gm p.swap ∂((volume : Measure ℝ).prod volume) := by
          rw [setIntegral_prod _ hGm_swap]
          refine setIntegral_congr_fun measurableSet_Ico fun y _ ↦ ?_
          rw [hHn_eq y, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
          dsimp only [Prod.swap, Fn, Gm]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hswap_eq, setIntegral_prod_swap I_half I_half Gm, horth n m]
      rw [← hI_eq] at hHn_ae0
      filter_upwards [hHn_ae0] with y hy
      exact (mul_eq_zero.mp hy).resolve_left (Complex.exp_ne_zero _)
    have hf_slice_int :
        ∀ᵐ y ∂volume.restrict I_half, IntegrableOn (fun x ↦ f (x, y)) I_half volume := by
      have hf_rest : Integrable f ((volume.restrict I_half).prod (volume.restrict I_half)) := by
        rw [Measure.prod_restrict]; exact hf_prod
      exact (integrable_prod_iff' hf_rest.1).mp hf_rest |>.1
    have hae_ae : ∀ᵐ y ∂volume.restrict I_half, ∀ᵐ x ∂volume.restrict I_half, f (x, y) = 0 := by
      filter_upwards [ae_all_iff.mpr hslice_zero_all, hf_slice_int] with y hy_all hy_int
      have hy_int' :
          IntegrableOn (fun x ↦ f (x, y)) (Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1)) volume := by
        rwa [← hI_eq]
      have h0_ae : ∀ᵐ x ∂volume.restrict (Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1)), f (x, y) = 0 := by
        refine ae_eq_zero_Ico_of_forall_integral_fourier_eq_zero (a := -1 / 2) (c := 1)
          zero_lt_one hy_int' fun n ↦ ?_
        rw [← hI_eq]
        simpa only [div_one] using hy_all n
      rwa [← hI_eq] at h0_ae
    have hnorm_zero : ∫ p in I_half ×ˢ I_half, ‖f p‖ ∂((volume : Measure ℝ).prod volume) = 0 := by
      have hf_swap_norm : IntegrableOn (fun q : ℝ × ℝ ↦ ‖f q.swap‖) (I_half ×ˢ I_half)
          ((volume : Measure ℝ).prod volume) := by
        have hf_norm_rest : Integrable (fun p : ℝ × ℝ ↦ ‖f p‖)
            ((volume.restrict I_half).prod (volume.restrict I_half)) := by
          rw [Measure.prod_restrict]; exact hf_prod.norm
        change Integrable ((fun p : ℝ × ℝ ↦ ‖f p‖) ∘ Prod.swap) _
        rw [← Measure.prod_restrict]
        exact hf_norm_rest.swap
      rw [← setIntegral_prod_swap I_half I_half (fun p ↦ ‖f p‖),
        setIntegral_prod _ hf_swap_norm]
      refine integral_eq_zero_of_ae (hae_ae.mono fun y hy ↦ ?_)
      exact integral_eq_zero_of_ae (hy.mono fun x hx ↦ by simp [Prod.swap, hx])
    have hf_ae0_Ico : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (I_half ×ˢ I_half),
        f p = 0 := by
      have h0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hf_prod.norm).mp hnorm_zero
      exact h0.mono fun _ hp ↦ norm_eq_zero.mp hp
    have hf_ae0_Icc : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)), f p = 0 := by
      rwa [← Measure.restrict_congr_set hrect_ae]
    have hg0 : (g : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume.restrict centeredUnitSquare] 0 := by
      rw [← Measure.volume_eq_prod] at hf_ae0_Icc
      have hmp := measurePreserving_equivR2.restrict_preimage_emb equivR2.measurableEmbedding
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))
      rw [preimage_equivR2_Icc_sq] at hmp
      filter_upwards [hmp.quasiMeasurePreserving.ae hf_ae0_Icc] with x hx
      dsimp only [Function.comp_apply, f] at hx
      rwa [equivR2_apply, e₂_coord_self x] at hx
    exact Lp.ext (hg0.trans (Lp.coeFn_zero ℂ 2 _).symm)

end TilingAndSpectrum

/-! ### 3. Sum-of-lines representations, translation-boundedness, and exact line restrictions -/

section TruncationLineFormula

/-- Sum-of-lines representation of `quadraticShearAutocorrelation`:
$$\gamma = \sum_{m \in \mathbb{Z}} \delta_{(0, m)}
  + \sum_{h \in \mathbb{Z} \setminus \{0\}} (m_1).\mathrm{map}(y \mapsto (h, y)).$$ -/
theorem quadraticShearAutocorrelation_eq_sum :
    quadraticShearAutocorrelation =
      (Measure.sum fun m : ℤ ↦ Measure.dirac (e₂ 0 (m : ℝ))) +
        Measure.sum fun h : {h : ℤ // h ≠ 0} ↦
          (volume : Measure ℝ).map (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
  have hcntℤ : (Set.range (Int.cast : ℤ → ℝ)).Countable := Set.countable_range _
  have hcntℤ0 : (Set.range (Int.cast : ℤ → ℝ) \ {0}).Countable := hcntℤ.mono Set.sdiff_subset
  let _ : SFinite intCountingMeasure := by
    rw [intCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ
  let _ : SFinite nonzeroIntCountingMeasure := by
    rw [nonzeroIntCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ0
  let heℤ : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) :=
    { toFun := fun m ↦ ⟨(m : ℝ), m, rfl⟩
      invFun := fun x ↦ x.2.choose
      left_inv := fun m ↦ Int.cast_injective (α := ℝ) <|
        (Exists.choose_spec (⟨m, rfl⟩ : ∃ k : ℤ, (k : ℝ) = (m : ℝ)))
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec }
  let eℤ0 : {h : ℤ // h ≠ 0} ≃ (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ) :=
    { toFun := fun h ↦ ⟨(h.1 : ℝ), ⟨h.1, rfl⟩, by simp [h.2]⟩
      invFun := fun x ↦ ⟨x.2.1.choose, fun h0 ↦ x.2.2 <| by
        rw [Set.mem_singleton_iff, ← x.2.1.choose_spec, h0, Int.cast_zero]⟩
      left_inv := fun h ↦ Subtype.ext <| Int.cast_injective (α := ℝ) <| by
        exact (Exists.choose_spec (⟨h.1, rfl⟩ : ∃ k : ℤ, (k : ℝ) = (h.1 : ℝ)))
      right_inv := fun x ↦ Subtype.ext <| x.2.1.choose_spec }
  ext A hA
  have hB : MeasurableSet (equivR2.symm ⁻¹' A) := hA.preimage equivR2.symm.measurable
  rw [quadraticShearAutocorrelation_def, Measure.map_apply equivR2.symm.measurable hA,
    add_apply, Measure.prod_apply hB, Measure.prod_apply hB, lintegral_dirac,
    intCountingMeasure_def, countingOn_eq_sum hcntℤ,
    Measure.sum_apply _ (hB.preimage measurable_prodMk_left),
    nonzeroIntCountingMeasure_def, lintegral_countingOn hcntℤ0,
    ← heℤ.tsum_eq, ← eℤ0.tsum_eq,
    add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  congr 1
  · refine tsum_congr fun m ↦ ?_
    have h1 : ((heℤ m : Set.range (Int.cast : ℤ → ℝ)) : ℝ) = (m : ℝ) := rfl
    rw [h1, Measure.dirac_apply' _ (hB.preimage measurable_prodMk_left),
      Measure.dirac_apply' _ hA]
    by_cases hm : e₂ 0 (m : ℝ) ∈ A <;> simp [hm]
  · refine tsum_congr fun h ↦ ?_
    have h1 : ((eℤ0 h : (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ)) : ℝ) = (h.1 : ℝ) := rfl
    have hm_line : Measurable (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
      have heq : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) = fun y ↦ equivR2.symm ((h.1 : ℝ), y) := by
        ext y; simp
      rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_left
    rw [h1, Measure.map_apply hm_line hA]
    congr 1; ext y; simp

/-- Sum-of-lines representation of `quadraticShearDiffraction`:
$$\widehat{\gamma} = \sum_{k \in \mathbb{Z}} \delta_{(k, 0)}
  + \sum_{m \in \mathbb{Z} \setminus \{0\}} (m_1).\mathrm{map}(x \mapsto (x, m)).$$ -/
theorem quadraticShearDiffraction_eq_sum :
    quadraticShearDiffraction =
      (Measure.sum fun k : ℤ ↦ Measure.dirac (e₂ (k : ℝ) 0)) +
        Measure.sum fun m : {m : ℤ // m ≠ 0} ↦
          (volume : Measure ℝ).map (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
  have hcntℤ : (Set.range (Int.cast : ℤ → ℝ)).Countable := Set.countable_range _
  have hcntℤ0 : (Set.range (Int.cast : ℤ → ℝ) \ {0}).Countable := hcntℤ.mono Set.sdiff_subset
  let _ : SFinite intCountingMeasure := by
    rw [intCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ
  let _ : SFinite nonzeroIntCountingMeasure := by
    rw [nonzeroIntCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ0
  let heℤ : ℤ ≃ Set.range (Int.cast : ℤ → ℝ) :=
    { toFun := fun k ↦ ⟨(k : ℝ), k, rfl⟩
      invFun := fun x ↦ x.2.choose
      left_inv := fun k ↦ Int.cast_injective (α := ℝ) <|
        (Exists.choose_spec (⟨k, rfl⟩ : ∃ m : ℤ, (m : ℝ) = (k : ℝ)))
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec }
  let eℤ0 : {m : ℤ // m ≠ 0} ≃ (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ) :=
    { toFun := fun m ↦ ⟨(m.1 : ℝ), ⟨m.1, rfl⟩, by simp [m.2]⟩
      invFun := fun x ↦ ⟨x.2.1.choose, fun h0 ↦ x.2.2 <| by
        rw [Set.mem_singleton_iff, ← x.2.1.choose_spec, h0, Int.cast_zero]⟩
      left_inv := fun m ↦ Subtype.ext <| Int.cast_injective (α := ℝ) <| by
        exact (Exists.choose_spec (⟨m.1, rfl⟩ : ∃ k : ℤ, (k : ℝ) = (m.1 : ℝ)))
      right_inv := fun x ↦ Subtype.ext <| x.2.1.choose_spec }
  ext A hA
  have hB : MeasurableSet (equivR2.symm ⁻¹' A) := hA.preimage equivR2.symm.measurable
  rw [quadraticShearDiffraction_def, Measure.map_apply equivR2.symm.measurable hA,
    add_apply, Measure.prod_apply_symm hB, Measure.prod_apply_symm hB, lintegral_dirac,
    intCountingMeasure_def, countingOn_eq_sum hcntℤ,
    Measure.sum_apply _ (hB.preimage measurable_prodMk_right),
    nonzeroIntCountingMeasure_def, lintegral_countingOn hcntℤ0,
    ← heℤ.tsum_eq, ← eℤ0.tsum_eq,
    add_apply, Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    have h1 : ((heℤ k : Set.range (Int.cast : ℤ → ℝ)) : ℝ) = (k : ℝ) := rfl
    rw [h1, Measure.dirac_apply' _ (hB.preimage measurable_prodMk_right),
      Measure.dirac_apply' _ hA]
    by_cases hk : e₂ (k : ℝ) 0 ∈ A <;> simp [hk]
  · refine tsum_congr fun m ↦ ?_
    have h1 : ((eℤ0 m : (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ)) : ℝ) = (m.1 : ℝ) := rfl
    have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
      have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
        ext x; simp
      rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
    rw [h1, Measure.map_apply hm_line hA]
    congr 1; ext x; simp

private lemma int_finset_mem_ball_le (c : ℝ) :
    ∃ F : Finset ℤ, F.card ≤ 4 ∧ ∀ k : ℤ, |(k : ℝ) - c| < 1 → k ∈ F := by
  let q : ℤ := ⌊c⌋
  refine ⟨Finset.Icc (q - 1) (q + 2), ?_, fun k hk ↦ ?_⟩
  · rw [Int.card_Icc]; omega
  · rw [Finset.mem_Icc]
    have hq1 : (q : ℝ) ≤ c := Int.floor_le c
    have hq2 : c < (q : ℝ) + 1 := Int.lt_floor_add_one c
    rw [abs_lt] at hk
    have hlo : (q - 1 : ℝ) < (k : ℝ) := by linarith
    have hhi : (k : ℝ) < (q + 2 : ℝ) := by linarith
    have hlo' : q - 1 < k := by exact_mod_cast hlo
    have hhi' : k < q + 2 := by exact_mod_cast hhi
    omega

/-- `quadraticShearAutocorrelation` is translation-bounded. -/
theorem isTranslationBounded_quadraticShearAutocorrelation :
    IsTranslationBounded quadraticShearAutocorrelation := by
  refine ⟨12, fun x₀ ↦ ?_⟩
  rw [quadraticShearAutocorrelation_eq_sum, add_apply,
    Measure.sum_apply _ measurableSet_ball, Measure.sum_apply _ measurableSet_ball]
  obtain ⟨Fm, hFm_card, hFm⟩ := int_finset_mem_ball_le (x₀ 1)
  obtain ⟨Fh, hFh_card, hFh⟩ := int_finset_mem_ball_le (x₀ 0)
  have h1 : (∑' m : ℤ, Measure.dirac (e₂ 0 (m : ℝ)) (Metric.ball x₀ 1)) ≤ 4 := by
    have hsupp : ∀ m : ℤ, m ∉ Fm → Measure.dirac (e₂ 0 (m : ℝ)) (Metric.ball x₀ 1) = 0 :=
      fun m hm ↦ by
        rw [Measure.dirac_apply' _ measurableSet_ball]
        refine Set.indicator_of_notMem (fun hmem ↦ hm (hFm m ?_)) _
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have hc : |(m : ℝ) - x₀ 1| ≤ ‖e₂ 0 (m : ℝ) - x₀‖ := by
          simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ 0 (m : ℝ) - x₀) 1
        exact hc.trans_lt hmem
    rw [tsum_eq_sum hsupp]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun m _ ↦ ?_).trans ?_
    · rw [Measure.dirac_apply' _ measurableSet_ball]
      by_cases h : e₂ 0 (m : ℝ) ∈ Metric.ball x₀ 1 <;> simp [h]
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hFm_card
  have h2 : (∑' h : {h : ℤ // h ≠ 0},
      ((volume : Measure ℝ).map (fun y ↦ e₂ (h.1 : ℝ) y)) (Metric.ball x₀ 1)) ≤ 8 := by
    classical
    let Fh' : Finset {h : ℤ // h ≠ 0} := Fh.subtype (· ≠ 0)
    have hsupp : ∀ h : {h : ℤ // h ≠ 0}, h ∉ Fh' →
        ((volume : Measure ℝ).map (fun y ↦ e₂ (h.1 : ℝ) y)) (Metric.ball x₀ 1) = 0 :=
      fun h hh ↦ by
        have hm_line : Measurable (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
          have heq : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) = fun y ↦ equivR2.symm ((h.1 : ℝ), y) := by
            ext y; simp
          rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_left
        rw [Measure.map_apply hm_line measurableSet_ball]
        have hemp : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) ⁻¹' Metric.ball x₀ 1 = ∅ := by
          ext y
          simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_empty_iff_false,
            iff_false, not_lt]
          by_contra hlt; push Not at hlt
          have hc : |(h.1 : ℝ) - x₀ 0| ≤ ‖e₂ (h.1 : ℝ) y - x₀‖ := by
            simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ (h.1 : ℝ) y - x₀) 0
          have hmem : h.1 ∈ Fh := hFh h.1 (hc.trans_lt hlt)
          exact hh (Finset.mem_subtype.mpr hmem)
        rw [hemp, measure_empty]
    rw [tsum_eq_sum hsupp]
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ≥0∞)) fun h _ ↦ ?_).trans ?_
    · have hm_line : Measurable (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
        have heq : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) = fun y ↦ equivR2.symm ((h.1 : ℝ), y) := by
          ext y; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_left
      rw [Measure.map_apply hm_line measurableSet_ball]
      have hsub : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) ⁻¹' Metric.ball x₀ 1 ⊆
          Metric.ball (x₀ 1) 1 := fun y hy ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
        rw [Metric.mem_ball, Real.dist_eq]
        have hc : |y - x₀ 1| ≤ ‖e₂ (h.1 : ℝ) y - x₀‖ := by
          simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ (h.1 : ℝ) y - x₀) 1
        exact hc.trans_lt hy
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_ball]; norm_num)
    · simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : Fh'.card ≤ 4 := by
        have hle : (Fh'.map (Function.Embedding.subtype _)).card ≤ Fh.card :=
          Finset.card_le_card fun x hx ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
            exact Finset.mem_subtype.mp ha
        rw [Finset.card_map] at hle
        exact hle.trans hFh_card
      calc (Fh'.card : ℝ≥0∞) * 2 ≤ 4 * 2 := by gcongr; exact_mod_cast hcard
        _ = 8 := by norm_num
  calc (∑' m : ℤ, Measure.dirac (e₂ 0 (m : ℝ)) (Metric.ball x₀ 1)) +
        ∑' h : {h : ℤ // h ≠ 0},
          ((volume : Measure ℝ).map (fun y ↦ e₂ (h.1 : ℝ) y)) (Metric.ball x₀ 1)
      ≤ 4 + 8 := add_le_add h1 h2
    _ = (12 : ℝ≥0) := by norm_num

/-- `quadraticShearDiffraction` is translation-bounded. -/
theorem isTranslationBounded_quadraticShearDiffraction :
    IsTranslationBounded quadraticShearDiffraction := by
  refine ⟨12, fun x₀ ↦ ?_⟩
  rw [quadraticShearDiffraction_eq_sum, add_apply,
    Measure.sum_apply _ measurableSet_ball, Measure.sum_apply _ measurableSet_ball]
  obtain ⟨Fk, hFk_card, hFk⟩ := int_finset_mem_ball_le (x₀ 0)
  obtain ⟨Fm, hFm_card, hFm⟩ := int_finset_mem_ball_le (x₀ 1)
  have h1 : (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) (Metric.ball x₀ 1)) ≤ 4 := by
    have hsupp : ∀ k : ℤ, k ∉ Fk → Measure.dirac (e₂ (k : ℝ) 0) (Metric.ball x₀ 1) = 0 :=
      fun k hk ↦ by
        rw [Measure.dirac_apply' _ measurableSet_ball]
        refine Set.indicator_of_notMem (fun hmem ↦ hk (hFk k ?_)) _
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have hc : |(k : ℝ) - x₀ 0| ≤ ‖e₂ (k : ℝ) 0 - x₀‖ := by
          simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ (k : ℝ) 0 - x₀) 0
        exact hc.trans_lt hmem
    rw [tsum_eq_sum hsupp]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun k _ ↦ ?_).trans ?_
    · rw [Measure.dirac_apply' _ measurableSet_ball]
      by_cases h : e₂ (k : ℝ) 0 ∈ Metric.ball x₀ 1 <;> simp [h]
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hFk_card
  have h2 : (∑' m : {m : ℤ // m ≠ 0},
      ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) (Metric.ball x₀ 1)) ≤ 8 := by
    classical
    let Fm' : Finset {m : ℤ // m ≠ 0} := Fm.subtype (· ≠ 0)
    have hsupp : ∀ m : {m : ℤ // m ≠ 0}, m ∉ Fm' →
        ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) (Metric.ball x₀ 1) = 0 :=
      fun m hm ↦ by
        have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
          have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
            ext x; simp
          rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
        rw [Measure.map_apply hm_line measurableSet_ball]
        have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' Metric.ball x₀ 1 = ∅ := by
          ext x
          simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, Set.mem_empty_iff_false,
            iff_false, not_lt]
          by_contra hlt; push Not at hlt
          have hc : |(m.1 : ℝ) - x₀ 1| ≤ ‖e₂ x (m.1 : ℝ) - x₀‖ := by
            simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ x (m.1 : ℝ) - x₀) 1
          have hmem : m.1 ∈ Fm := hFm m.1 (hc.trans_lt hlt)
          exact hm (Finset.mem_subtype.mpr hmem)
        rw [hemp, measure_empty]
    rw [tsum_eq_sum hsupp]
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ≥0∞)) fun m _ ↦ ?_).trans ?_
    · have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      rw [Measure.map_apply hm_line measurableSet_ball]
      have hsub : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' Metric.ball x₀ 1 ⊆
          Metric.ball (x₀ 0) 1 := fun x hx ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx
        rw [Metric.mem_ball, Real.dist_eq]
        have hc : |x - x₀ 0| ≤ ‖e₂ x (m.1 : ℝ) - x₀‖ := by
          simpa [PiLp.sub_apply] using norm_coord_fin_two_le (e₂ x (m.1 : ℝ) - x₀) 0
        exact hc.trans_lt hx
      exact (measure_mono hsub).trans_eq (by rw [Real.volume_ball]; norm_num)
    · simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard : Fm'.card ≤ 4 := by
        have hle : (Fm'.map (Function.Embedding.subtype _)).card ≤ Fm.card :=
          Finset.card_le_card fun x hx ↦ by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
            exact Finset.mem_subtype.mp ha
        rw [Finset.card_map] at hle
        exact hle.trans hFm_card
      calc (Fm'.card : ℝ≥0∞) * 2 ≤ 4 * 2 := by gcongr; exact_mod_cast hcard
        _ = 8 := by norm_num
  calc (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) (Metric.ball x₀ 1)) +
        ∑' m : {m : ℤ // m ≠ 0},
          ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) (Metric.ball x₀ 1)
      ≤ 4 + 8 := add_le_add h1 h2
    _ = (12 : ℝ≥0) := by norm_num

private lemma finset_sum_measure_apply_two {ι : Type*} (F : Finset ι)
    (μ : ι → Measure (EuclideanSpace ℝ (Fin 2))) (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (∑ i ∈ F, μ i) s = ∑ i ∈ F, μ i s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

/-- **Exact truncation cardinality and vertical-line decomposition in Example 3.4
(`main.tex:1110–1115`)**: for every `α : ℝ` and `N ≥ 1`,
`quadraticShearTruncation α N` has cardinality `4 * N ^ 2`, and the finite-average measure
`ν_N = |Λ_N|⁻¹ • (δ_Λ ∗ δ_{-Λ_N})` decomposes across vertical lines `{h} × ℝ` (`h ∈ ℤ`) as
$$\nu_N = \sum_{h \in \mathbb{Z}} (2N)^{-1} \sum_{n \in [-N, N)} \sum_{k \in \mathbb{Z}}
  \delta_{(h,\, 2 h n \alpha + h^2 \alpha + k)},$$
so its restriction to `{x | x 0 = h}` equals the displayed formula in `main.tex:1114–1115`. -/
theorem quadraticShear_truncation_line_restriction (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    let Λ := quadraticShearSet α
    let ΛN := quadraticShearTruncation α N
    let νN := (ΛN.ncard : ℝ≥0∞)⁻¹ • (countingOn Λ ∗ countingOn (-ΛN))
    ΛN.ncard = 4 * N ^ 2 ∧
      νN {x | ¬ ∃ h : ℤ, x 0 = (h : ℝ)} = 0 ∧
      νN = Measure.sum (fun h : ℤ ↦
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            Measure.sum fun k : ℤ ↦
              Measure.dirac (e₂ (h : ℝ)
                (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) ∧
      (∀ h : ℤ, νN.restrict {x | x 0 = (h : ℝ)} =
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            Measure.sum fun k : ℤ ↦
              Measure.dirac (e₂ (h : ℝ)
                (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) := by
  classical
  intro Λ ΛN νN
  let In : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
  have hIn_card : In.card = 2 * N := by dsimp [In]; rw [Int.card_Ico]; omega
  let Im (n : ℤ) : Finset ℤ :=
    Finset.Ico ⌈-(N : ℝ) - (n : ℝ) ^ 2 * α⌉ (⌈-(N : ℝ) - (n : ℝ) ^ 2 * α⌉ + (2 * N : ℕ))
  have hIm_card (n : ℤ) : (Im n).card = 2 * N := by dsimp [Im]; rw [Int.card_Ico]; omega
  have hmem_Im_iff (n m : ℤ) :
      m ∈ Im n ↔ (n : ℝ) ^ 2 * α + (m : ℝ) ∈ Set.Ico (-(N : ℝ)) (N : ℝ) := by
    let c : ℤ := ⌈-(N : ℝ) - (n : ℝ) ^ 2 * α⌉
    have hc_le : -(N : ℝ) - (n : ℝ) ^ 2 * α ≤ (c : ℝ) := Int.le_ceil _
    have hc_lt : (c : ℝ) - 1 < -(N : ℝ) - (n : ℝ) ^ 2 * α := by
      linarith [Int.ceil_lt_add_one (-(N : ℝ) - (n : ℝ) ^ 2 * α)]
    dsimp only [Im]
    rw [Finset.mem_Ico, Set.mem_Ico]
    change c ≤ m ∧ m < c + (2 * N : ℕ) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      have h1r : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
      have h2' : m ≤ c + (2 * N : ℕ) - 1 := by omega
      have h2r : (m : ℝ) ≤ (c : ℝ) + 2 * (N : ℝ) - 1 := by exact_mod_cast h2'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have hlo : (c : ℝ) - 1 < (m : ℝ) := by linarith
      have hhi : (m : ℝ) < (c : ℝ) + 2 * (N : ℝ) := by linarith
      have hlo' : c - 1 < m := by exact_mod_cast hlo
      have hhi' : m < c + (2 * N : ℕ) := by exact_mod_cast hhi
      omega
  let emb : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ e₂ (p.1 : ℝ) ((p.1 : ℝ) ^ 2 * α + (p.2 : ℝ))
  have hemb_inj : Function.Injective emb := fun ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ h ↦ by
    obtain ⟨h0, h1⟩ := e₂_inj h
    have hn : n₁ = n₂ := Int.cast_injective (α := ℝ) h0
    subst hn
    exact Prod.ext rfl (Int.cast_injective (α := ℝ) (by linarith))
  let F : Finset (EuclideanSpace ℝ (Fin 2)) :=
    In.biUnion fun n ↦ (Im n).image fun m ↦ emb (n, m)
  have hdisj_F : (In : Set ℤ).PairwiseDisjoint
      (fun n ↦ (Im n).image fun m ↦ emb (n, m)) :=
    fun n₁ _ n₂ _ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨m₂, _, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (Prod.mk.inj (hemb_inj heq.symm)).1
  have hF_card : F.card = 4 * N ^ 2 := by
    dsimp only [F]
    rw [Finset.card_biUnion hdisj_F]
    have hinner_card : ∀ n : ℤ, ((Im n).image fun m ↦ emb (n, m)).card = 2 * N := fun n ↦ by
      rw [Finset.card_image_of_injective _ (fun m₁ m₂ h ↦ (Prod.mk.inj (hemb_inj h)).2),
        hIm_card n]
    rw [Finset.sum_congr rfl fun n _ ↦ hinner_card n, Finset.sum_const, hIn_card, smul_eq_mul]
    ring
  have hF_coe : (F : Set (EuclideanSpace ℝ (Fin 2))) = ΛN := by
    ext x
    simp only [F, emb, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
      Finset.mem_coe, In, Finset.mem_Ico, hmem_Im_iff, ΛN, mem_quadraticShearTruncation_iff,
      mem_quadraticShearSet_iff, Set.mem_Ico]
    constructor
    · rintro ⟨n, ⟨hn1, hn2⟩, m, hm, rfl⟩
      refine ⟨⟨n, m, e₂_apply_zero _ _, e₂_apply_one _ _⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [e₂_apply_zero]; exact_mod_cast hn1
      · rw [e₂_apply_zero]; exact_mod_cast hn2
      · rw [e₂_apply_one]; exact hm
    · rintro ⟨⟨n, m, hx0, hx1⟩, ⟨h0a, h0b⟩, h1⟩
      rw [hx0] at h0a h0b
      rw [hx1] at h1
      exact ⟨n, ⟨by exact_mod_cast h0a, by exact_mod_cast h0b⟩, m, h1,
        e₂_ext (by rw [e₂_apply_zero, hx0]) (by rw [e₂_apply_one, hx1])⟩
  have hncard : ΛN.ncard = 4 * N ^ 2 := by rw [← hF_coe, Set.ncard_coe_finset, hF_card]
  have hcntΛ : Λ.Countable :=
    countable_of_isUniformlyDiscrete (isUniformlyDiscrete_quadraticShearSet α)
  let _ : SFinite (countingOn Λ) := sfinite_countingOn_of_countable hcntΛ
  have hcountΛ : countingOn Λ = Measure.sum fun p : ℤ × ℤ ↦ Measure.dirac (emb p) := by
    have hrange : Λ = Set.range emb := by
      ext x; simp only [Λ, mem_quadraticShearSet_iff, Set.mem_range, Prod.exists, emb]
      exact ⟨fun ⟨n, m, h0, h1⟩ ↦ ⟨n, m, e₂_ext (by simp [h0]) (by simp [h1])⟩,
        fun ⟨n, m, h⟩ ↦ ⟨n, m, by rw [← h]; simp, by rw [← h]; simp⟩⟩
    ext A hA
    rw [hrange, countingOn_eq_sum (Set.countable_range _), Measure.sum_apply _ hA,
      Measure.sum_apply _ hA, ← (Equiv.ofInjective _ hemb_inj).tsum_eq]
    rfl
  have hshift_eq (n m : ℤ) :
      (countingOn Λ).map (· - emb (n, m)) =
        Measure.sum fun h : ℤ ↦ Measure.sum fun k : ℤ ↦
          Measure.dirac (e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))) := by
    ext A hA
    rw [Measure.map_apply (measurable_sub_const _) hA, hcountΛ,
      Measure.sum_apply _ (hA.preimage (measurable_sub_const _)), Measure.sum_apply _ hA]
    let bij : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1 + n, q.2 + m)
        invFun := fun p ↦ (p.1 - n, p.2 - m)
        left_inv := fun ⟨h, k⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun ⟨n₁, m₁⟩ ↦ by ext <;> dsimp <;> omega }
    rw [← bij.tsum_eq, tsum_prod']
    refine tsum_congr fun h ↦ ?_
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun k ↦ ?_
    dsimp only [bij, Equiv.coe_fn_mk]
    have hpt : emb (h + n, k + m) - emb (n, m) =
        e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) := by
      dsimp only [emb]
      exact e₂_ext (by simp) (by simp; ring)
    rw [Measure.dirac_apply' _ (hA.preimage (measurable_sub_const _)),
      Measure.dirac_apply' _ hA]
    by_cases hmem :
        e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) ∈ A
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr (by rw [hpt]; exact hmem)),
        Set.indicator_of_mem hmem]
      rfl
    · rw [Set.indicator_of_notMem (fun hx ↦ hmem (by rw [← hpt]; exact hx)),
        Set.indicator_of_notMem hmem]
  have hν_decomp : νN = Measure.sum (fun h : ℤ ↦
      ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ n ∈ In, Measure.sum fun k : ℤ ↦
          Measure.dirac (e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) := by
    dsimp only [νN]
    rw [hncard, ← hF_coe, conv_countingOn_neg_finset (countingOn Λ) F]
    dsimp only [F]
    rw [Finset.sum_biUnion hdisj_F]
    let μ_hk (n h : ℤ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.sum fun k : ℤ ↦
        Measure.dirac (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))
    have dinner (n : ℤ) :
        (∑ x ∈ (Im n).image (fun m ↦ emb (n, m)), (countingOn Λ).map (· - x)) =
          ((2 * N : ℕ) : ℝ≥0∞) • Measure.sum fun h : ℤ ↦ μ_hk n h := by
      rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ (Prod.mk.inj (hemb_inj h)).2),
        Finset.sum_congr rfl fun m _ ↦ hshift_eq n m, Finset.sum_const, hIm_card n,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    ext A hA
    rw [smul_apply, finset_sum_measure_apply_two, Measure.sum_apply _ hA]
    simp_rw [dinner, smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Measure.sum_apply _ hA, finset_sum_measure_apply_two]
    have hswap_sum : ∀ s : Finset ℤ,
        (∑ n ∈ s, ∑' h : ℤ, μ_hk n h A) = ∑' h : ℤ, ∑ n ∈ s, μ_hk n h A := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih,
          ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
        exact tsum_congr fun h ↦ by rw [Finset.sum_insert ha]
    rw [hswap_sum In]
    have h2N0 : ((2 * N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcoeff : ((4 * N ^ 2 : ℕ) : ℝ≥0∞)⁻¹ * ((2 * N : ℕ) : ℝ≥0∞) =
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [show ((4 * N ^ 2 : ℕ) : ℝ≥0∞) = ((2 * N : ℕ) : ℝ≥0∞) * ((2 * N : ℕ) : ℝ≥0∞) by
          push_cast; ring,
        ENNReal.mul_inv (Or.inl h2N0) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_assoc, ENNReal.inv_mul_cancel h2N0 (ENNReal.natCast_ne_top _), mul_one]
    rw [← mul_assoc, hcoeff, ENNReal.tsum_mul_left]
  have hout : νN {x | ¬ ∃ h : ℤ, x 0 = (h : ℝ)} = 0 := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | ¬ ∃ h : ℤ, x 0 = (h : ℝ)}
    have hU : MeasurableSet U := by
      have heq : U = (⋃ h : ℤ, {x : EuclideanSpace ℝ (Fin 2) | x 0 = (h : ℝ)})ᶜ := by
        ext x; simp [U]
      rw [heq]
      exact (MeasurableSet.iUnion fun h ↦
        isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const |>.measurableSet).compl
    change νN U = 0
    rw [hν_decomp, Measure.sum_apply _ hU]
    refine tsum_eq_zero_iff.mpr fun h ↦ ?_
    rw [smul_apply, finset_sum_measure_apply_two]
    have hterm (n : ℤ) : (Measure.sum fun k : ℤ ↦
        Measure.dirac (e₂ (h : ℝ)
          (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) U = 0 := by
      rw [Measure.sum_apply _ hU]
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      rw [Measure.dirac_apply' _ hU]
      refine Set.indicator_of_notMem (fun hx ↦ ?_) _
      rw [Set.mem_ofPred] at hx
      exact hx ⟨h, e₂_apply_zero _ _⟩
    simp [hterm]
  have hline (h : ℤ) : νN.restrict {x | x 0 = (h : ℝ)} =
      ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ n ∈ In, Measure.sum fun k : ℤ ↦
          Measure.dirac (e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))) := by
    let Lh : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = (h : ℝ)}
    have hLh : MeasurableSet Lh :=
      (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet
    ext A hA
    rw [Measure.restrict_apply hA, hν_decomp, Measure.sum_apply _ (hA.inter hLh),
      tsum_eq_single h]
    · rw [smul_apply, smul_apply, finset_sum_measure_apply_two,
        finset_sum_measure_apply_two]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Measure.sum_apply _ (hA.inter hLh), Measure.sum_apply _ hA]
      refine tsum_congr fun k ↦ ?_
      rw [Measure.dirac_apply' _ (hA.inter hLh), Measure.dirac_apply' _ hA]
      have hmemL :
          e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) ∈ Lh :=
        e₂_apply_zero _ _
      by_cases hxA :
          e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) ∈ A <;>
        simp [hxA, hmemL]
    · intro h' hh'
      rw [smul_apply, finset_sum_measure_apply_two]
      have hterm (n : ℤ) : (Measure.sum fun k : ℤ ↦
          Measure.dirac (e₂ (h' : ℝ)
            (2 * (h' : ℝ) * (n : ℝ) * α + (h' : ℝ) ^ 2 * α + (k : ℝ)))) (A ∩ Lh) = 0 := by
        rw [Measure.sum_apply _ (hA.inter hLh)]
        refine tsum_eq_zero_iff.mpr fun k ↦ ?_
        rw [Measure.dirac_apply' _ (hA.inter hLh)]
        refine Set.indicator_of_notMem (fun hx ↦ hh' ?_) _
        exact Int.cast_injective (α := ℝ) (by simpa [Lh] using hx.2)
      simp [hterm]
  exact ⟨hncard, hout, hν_decomp, hline⟩

/-- The finite-average measures `ν_{N+1}` in Example 3.4 are uniformly translation-bounded. -/
theorem isUniformlyTranslationBounded_quadraticShearAvg (α : ℝ) :
    IsUniformlyTranslationBounded (fun N : ℕ ↦
      ((quadraticShearTruncation α (N + 1)).ncard : ℝ≥0∞)⁻¹ •
        (countingOn (quadraticShearSet α) ∗
          countingOn (-(quadraticShearTruncation α (N + 1))))) := by
  refine isUniformlyTranslationBounded_iff.mpr ⟨16, fun N x₀ ↦ ?_⟩
  obtain ⟨_, _, hdecomp, _⟩ := quadraticShear_truncation_line_restriction α (Nat.succ_pos N)
  rw [hdecomp, Measure.sum_apply _ measurableSet_ball]
  obtain ⟨Fh, hFh_card, hFh⟩ := int_finset_mem_ball_le (x₀ 0)
  have hsupp : ∀ h : ℤ, h ∉ Fh →
      (((2 * (N + 1) : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          Measure.sum fun k : ℤ ↦
            Measure.dirac (e₂ (h : ℝ)
              (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))))
          (Metric.ball x₀ 1) = 0 :=
    fun h hh ↦ by
      rw [smul_apply, finset_sum_measure_apply_two]
      have hn0 (n : ℤ) : (Measure.sum fun k : ℤ ↦
          Measure.dirac (e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))))
            (Metric.ball x₀ 1) = 0 := by
        rw [Measure.sum_apply _ measurableSet_ball]
        refine tsum_eq_zero_iff.mpr fun k ↦ ?_
        rw [Measure.dirac_apply' _ measurableSet_ball]
        refine Set.indicator_of_notMem (fun hmem ↦ hh (hFh h ?_)) _
        rw [Metric.mem_ball, dist_eq_norm] at hmem
        have hc : |(h : ℝ) - x₀ 0| ≤
            ‖e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) - x₀‖ := by
          simpa [PiLp.sub_apply] using
            norm_coord_fin_two_le
              (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) - x₀) 0
        exact hc.trans_lt hmem
      simp [hn0]
  rw [tsum_eq_sum hsupp]
  refine (Finset.sum_le_sum (g := fun _ ↦ (4 : ℝ≥0∞)) fun h _ ↦ ?_).trans ?_
  · rw [smul_apply, finset_sum_measure_apply_two, smul_eq_mul]
    have hn_le (n : ℤ) : (Measure.sum fun k : ℤ ↦
        Measure.dirac (e₂ (h : ℝ)
          (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))))
          (Metric.ball x₀ 1) ≤ 4 := by
      rw [Measure.sum_apply _ measurableSet_ball]
      let c : ℝ := x₀ 1 - (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α)
      obtain ⟨Fk, hFk_card, hFk⟩ := int_finset_mem_ball_le c
      have hk_supp : ∀ k : ℤ, k ∉ Fk → Measure.dirac (e₂ (h : ℝ)
          (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))
            (Metric.ball x₀ 1) = 0 :=
        fun k hk ↦ by
          rw [Measure.dirac_apply' _ measurableSet_ball]
          refine Set.indicator_of_notMem (fun hmem ↦ hk (hFk k ?_)) _
          rw [Metric.mem_ball, dist_eq_norm] at hmem
          have hlt1 := (norm_coord_fin_two_le (e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) - x₀) 1).trans_lt hmem
          simp only [PiLp.sub_apply, e₂_apply_one] at hlt1
          rw [show (k : ℝ) - c =
              (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) - x₀ 1 by
            dsimp [c]; ring]
          exact hlt1
      rw [tsum_eq_sum hk_supp]
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ≥0∞)) fun k _ ↦ ?_).trans ?_
      · rw [Measure.dirac_apply' _ measurableSet_ball]
        by_cases hm : e₂ (h : ℝ)
            (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)) ∈ Metric.ball x₀ 1 <;>
          simp [hm]
      · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hFk_card
    have hsum_le : (∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
        (Measure.sum fun k : ℤ ↦ Measure.dirac (e₂ (h : ℝ)
          (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) (Metric.ball x₀ 1)) ≤
        ((2 * (N + 1) : ℕ) : ℝ≥0∞) * 4 := by
      refine (Finset.sum_le_sum fun n _ ↦ hn_le n).trans ?_
      simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
      rw [hcard_eq]
    have h2N0 : ((2 * (N + 1) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((2 * (N + 1) : ℕ) : ℝ≥0∞)⁻¹ * _
        ≤ ((2 * (N + 1) : ℕ) : ℝ≥0∞)⁻¹ * (((2 * (N + 1) : ℕ) : ℝ≥0∞) * 4) := by gcongr
      _ = 4 := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h2N0 (ENNReal.natCast_ne_top _), one_mul]
  · simp only [Finset.sum_const, nsmul_eq_mul]
    calc (Fh.card : ℝ≥0∞) * 4 ≤ 4 * 4 := by gcongr; exact_mod_cast hFh_card
      _ = (16 : ℝ≥0) := by norm_num

end TruncationLineFormula

end Papers.arxiv_1904_12262
