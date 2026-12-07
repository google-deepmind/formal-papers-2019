module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Carley, "Closed-form evaluation of
   potential integrals in the Boundary Element Method", arXiv:1902.05501,
   https://arxiv.org/abs/1902.05501. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.Geometry.Euclidean.Volume.Triangle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Papers.arxiv_1902_05501.TriangleDecomposition

/-!
# Signed Origin-Anchored Triangle Decomposition and Extremal Radial Distances in `ℝ²`

Formalizes the signed origin-anchored subtriangle decomposition and extremal radial distance
bounds from Michael Carley's *Closed-form evaluation of potential integrals in the Boundary
Element Method* (`arXiv:1902.05501`):

* **Origin-anchored subtriangles and orientation signs**: defines `originSubtriangle T i`,
  `originSubtrianglePolygon T i`, and `triangleOrientSign T`, proving signed-area additivity
  `signedArea_eq_sum_originSubtriangle`.
* **Almost-everywhere signed indicator and Bochner integral decomposition**: proves the exact `a.e.`
  signed indicator decomposition `signedIndicator_ae_eq_sum_originSubtriangle` and the Bochner
  integral decomposition `signed_setIntegral_convexHull_eq_sum_originSubtriangle` (and its
  `ContinuousOn` specialization) for any nondegenerate planar triangle `T` in `ℝ²`.
* **Extremal radial distances**: defines `triangleMinDist` (`r_min`) and `triangleMaxDist`
  (`r_max`), proving `triangleMinDist_eq_zero_iff` (`r_min = 0 ↔ 0 ∈ convexHull ℝ (range T)`)
  and vertex attainment `triangleMaxDist_eq_sup'`.

## Main declarations

* `originSubtriangle`, `originSubtrianglePolygon`, `triangleOrientSign`,
  `triangleOrientSign_originSubtriangle`, `signedArea_eq_sum_originSubtriangle`,
  `signedIndicator_ae_eq_sum_originSubtriangle`,
  `signed_setIntegral_convexHull_eq_sum_originSubtriangle`,
  `signed_setIntegral_convexHull_eq_sum_originSubtriangle_of_continuousOn`,
  `triangleMinDist`, `triangleMaxDist`, `triangleMinDist_nonneg`, `triangleMinDist_le_norm`,
  `norm_le_triangleMaxDist`, `triangleMinDist_le_triangleMaxDist`,
  `triangleMinDist_eq_zero_iff`, `triangleMaxDist_eq_sup'`.

## Source correspondence

* `Manuscript.tex` (`arXiv:1902.05501v1`):
  - Section 2 (`sec:analysis:switch`, lines 411–417) & Section 3.4 (`sec:analysis:summary`,
    lines 862–864): `triangleMinDist`, `triangleMaxDist`, `triangleMinDist_eq_zero_iff`,
    `triangleMaxDist_eq_sup'`.
  - Section 3 (`sec:analysis`, `fig:analysis:basic`, lines 445–467) & Section 3.4
    (`sec:analysis:summary`, lines 856–880): `originSubtriangle`,
    `signedIndicator_ae_eq_sum_originSubtriangle`,
    `signed_setIntegral_convexHull_eq_sum_originSubtriangle`.
-/

public section

open EuclideanGeometry MeasureTheory Module Set
open scoped Matrix Real RealInnerProductSpace

namespace Papers.arxiv_1902_05501

section OriginDecomposition

/-- The `i`-th origin-anchored subtriangle `(0, T i, T (finRotate 3 i))` in `ℝ²`. -/
def originSubtriangle (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, T i, T (finRotate 3 i)]

/-- Definitional unfolding of `originSubtriangle`. -/
theorem originSubtriangle_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    originSubtriangle T i = ![0, T i, T (finRotate 3 i)] := by rfl

/-- Vertex `0` of `originSubtriangle T i` is `0`. -/
@[simp, grind =] theorem originSubtriangle_zero (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) : originSubtriangle T i 0 = 0 := by rfl

/-- Vertex `1` of `originSubtriangle T i` is `T i`. -/
@[simp, grind =] theorem originSubtriangle_one (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) : originSubtriangle T i 1 = T i := by rfl

/-- Vertex `2` of `originSubtriangle T i` is `T (finRotate 3 i)`. -/
@[simp, grind =] theorem originSubtriangle_two (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (i : Fin 3) : originSubtriangle T i 2 = T (finRotate 3 i) := by rfl

/-- The 3-gon associated with the `i`-th origin-anchored subtriangle. -/
def originSubtrianglePolygon (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨originSubtriangle T i⟩

/-- Definitional unfolding of `originSubtrianglePolygon`. -/
theorem originSubtrianglePolygon_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    originSubtrianglePolygon T i = ⟨originSubtriangle T i⟩ := by rfl

/-- Orientation sign `Real.sign (areaForm (T 1 - T 0) (T 2 - T 0))` in `{-1, 0, 1}`. -/
noncomputable def triangleOrientSign (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sign (stdPlaneOrientation.areaForm (T 1 - T 0) (T 2 - T 0))

/-- Definitional unfolding of `triangleOrientSign`. -/
theorem triangleOrientSign_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleOrientSign T = Real.sign (stdPlaneOrientation.areaForm (T 1 - T 0) (T 2 - T 0)) := by
      rfl

/-- Orientation sign of `originSubtriangle T i` equals
`Real.sign (areaForm (T i) (T (finRotate 3 i)))`. -/
@[simp, grind =]
theorem triangleOrientSign_originSubtriangle (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleOrientSign (originSubtriangle T i) =
      Real.sign (stdPlaneOrientation.areaForm (T i) (T (finRotate 3 i))) := by
  simp [triangleOrientSign_def]

/-- Signed area of `⟨T⟩` equals the sum of signed areas of its origin-anchored subtriangles. -/
theorem signedArea_eq_sum_originSubtriangle (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (Polygon.mk T).signedArea stdPlaneOrientation =
      ∑ i : Fin 3, (originSubtrianglePolygon T i).signedArea stdPlaneOrientation := by
  rw [Polygon.signedArea_eq_shoelaceAt stdPlaneOrientation (0 : EuclideanSpace ℝ (Fin 2)),
    Polygon.shoelaceAt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [originSubtrianglePolygon_def, Polygon.signedArea_three]
  simp [originSubtriangle]

private lemma range_fin_three {α : Type*} (a b c : α) :
    Set.range ![a, b, c] = ({a, b, c} : Set α) := by
  ext z; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma areaForm_three_plucker (u₀ u₁ u₂ x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm u₁ u₂ * stdPlaneOrientation.areaForm u₀ x +
      stdPlaneOrientation.areaForm u₂ u₀ * stdPlaneOrientation.areaForm u₁ x +
      stdPlaneOrientation.areaForm u₀ u₁ * stdPlaneOrientation.areaForm u₂ x = 0 := by
  simp only [stdPlaneOrientation_areaForm_apply]; ring

private lemma mem_convexHull_fin_three_iff_off_lines {a b c x : EuclideanSpace ℝ (Fin 2)}
    (ha : stdPlaneOrientation.areaForm (b - a) (x - a) ≠ 0)
    (hb : stdPlaneOrientation.areaForm (c - b) (x - b) ≠ 0)
    (hc : stdPlaneOrientation.areaForm (a - c) (x - c) ≠ 0)
    (hd : stdPlaneOrientation.areaForm (b - a) (c - a) ≠ 0) :
    x ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      (0 < stdPlaneOrientation.areaForm (b - a) (x - a) /
          stdPlaneOrientation.areaForm (b - a) (c - a) ∧
        0 < stdPlaneOrientation.areaForm (c - b) (x - b) /
          stdPlaneOrientation.areaForm (b - a) (c - a) ∧
        0 < stdPlaneOrientation.areaForm (a - c) (x - c) /
          stdPlaneOrientation.areaForm (b - a) (c - a)) := by
  set d := stdPlaneOrientation.areaForm (b - a) (c - a)
  set l₂ := stdPlaneOrientation.areaForm (b - a) (x - a) / d
  set l₀ := stdPlaneOrientation.areaForm (c - b) (x - b) / d
  set l₁ := stdPlaneOrientation.areaForm (a - c) (x - c) / d
  have hsum : l₀ + l₁ + l₂ = 1 := by
    dsimp [l₀, l₁, l₂]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hd]
    dsimp [d]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hcomb : l₀ • a + l₁ • b + l₂ • c = x := by
    ext j
    dsimp [l₀, l₁, l₂]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
      div_eq_iff hd]
    dsimp [d]; simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
  rw [← range_fin_three a b c, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hw0, hw1, hwx⟩
    have hind : AffineIndependent ℝ ![a, b, c] :=
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hd
    let w' : Fin 3 → ℝ := ![l₀, l₁, l₂]
    have hw'_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w' i = 1 := by
      simp [Fin.sum_univ_three, w', hsum]
    have hwx' : Finset.univ.affineCombination ℝ ![a, b, c] w' = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum, Fin.sum_univ_three]
      simpa [w'] using hcomb
    have hind_eq := hind.indicator_eq_of_affineCombination_eq Finset.univ s w' w hw'_sum hw1
      (hwx'.trans hwx.symm)
    have hw_eq : ∀ i : Fin 3, w' i = if i ∈ s then w i else 0 := fun i ↦ by
      have h := congrFun hind_eq i
      simpa [Set.indicator_apply] using h
    have hnn0 : 0 ≤ l₀ := by
      have h0 : l₀ = if 0 ∈ s then w 0 else 0 := by simpa [w'] using hw_eq 0
      rw [h0]; split_ifs with h <;> [exact hw0 0 h; exact le_rfl]
    have hnn1 : 0 ≤ l₁ := by
      have h1 : l₁ = if 1 ∈ s then w 1 else 0 := by simpa [w'] using hw_eq 1
      rw [h1]; split_ifs with h <;> [exact hw0 1 h; exact le_rfl]
    have hnn2 : 0 ≤ l₂ := by
      have h2 : l₂ = if 2 ∈ s then w 2 else 0 := by simpa [w'] using hw_eq 2
      rw [h2]; split_ifs with h <;> [exact hw0 2 h; exact le_rfl]
    refine ⟨lt_of_le_of_ne hnn2 (div_ne_zero ha hd).symm,
      lt_of_le_of_ne hnn0 (div_ne_zero hb hd).symm,
      lt_of_le_of_ne hnn1 (div_ne_zero hc hd).symm⟩
  · rintro ⟨hl₂, hl₀, hl₁⟩
    let w : Fin 3 → ℝ := ![l₀, l₁, l₂]
    refine ⟨Finset.univ, w, fun i _ ↦ ?_, by simp [Fin.sum_univ_three, w, hsum], ?_⟩
    · fin_cases i <;> simp [w, hl₀.le, hl₁.le, hl₂.le]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _
        (by simp [Fin.sum_univ_three, w, hsum]), Fin.sum_univ_three]
      simpa [w] using hcomb

private lemma div_pos_iff_of_neg' {u v : ℝ} (hv : v < 0) : 0 < u / v ↔ u < 0 := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨_, hv'⟩ | ⟨hu, _⟩)
    · linarith
    · exact hu
  · intro hu; exact Or.inr ⟨hu, hv⟩

private lemma div_pos_iff_of_pos' {u v : ℝ} (hv : 0 < v) : 0 < u / v ↔ 0 < u := by
  rw [div_pos_iff]
  constructor
  · rintro (⟨hu, _⟩ | ⟨_, hv'⟩)
    · exact hu
    · linarith
  · intro hu; exact Or.inl ⟨hu, hv⟩

private lemma sign_indicator_origin_term {p q x : EuclideanSpace ℝ (Fin 2)}
    (hp : stdPlaneOrientation.areaForm p x ≠ 0)
    (hq : stdPlaneOrientation.areaForm q x ≠ 0)
    (hpq : stdPlaneOrientation.areaForm (p - x) (q - x) ≠ 0) :
    Real.sign (stdPlaneOrientation.areaForm p q) •
        (convexHull ℝ (Set.range ![0, p, q])).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
      if 0 < stdPlaneOrientation.areaForm p x ∧ stdPlaneOrientation.areaForm q x < 0 ∧
          0 < stdPlaneOrientation.areaForm (p - x) (q - x) then (1 : ℝ)
      else if stdPlaneOrientation.areaForm p x < 0 ∧ 0 < stdPlaneOrientation.areaForm q x ∧
          stdPlaneOrientation.areaForm (p - x) (q - x) < 0 then -1
      else 0 := by
  rw [range_fin_three]
  set β₁ := stdPlaneOrientation.areaForm p x
  set β₂ := stdPlaneOrientation.areaForm q x
  set a := stdPlaneOrientation.areaForm (p - x) (q - x)
  have ha_eq : stdPlaneOrientation.areaForm (q - p) (x - p) = a := by
    simp only [a, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hsum_d : stdPlaneOrientation.areaForm p q = a + β₁ - β₂ := by
    simp only [a, β₁, β₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hc0 : stdPlaneOrientation.areaForm (0 - q) (x - q) = -β₂ := by
    simp only [β₂, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.zero_apply]; ring
  have ha0 : stdPlaneOrientation.areaForm (p - 0) (x - 0) = β₁ := by simp [β₁]
  have hd_eq : stdPlaneOrientation.areaForm (p - 0) (q - 0) = stdPlaneOrientation.areaForm p q := by
    simp
  by_cases hd0 : stdPlaneOrientation.areaForm p q = 0
  · rw [hd0, Real.sign_zero, zero_smul]
    split_ifs with h1 h2
    · exfalso; linarith [h1.1, h1.2.1, h1.2.2]
    · exfalso; linarith [h2.1, h2.2.1, h2.2.2]
    · rfl
  · have hmem := mem_convexHull_fin_three_iff_off_lines (a := 0) (b := p) (c := q) (x := x)
      (by rwa [ha0]) (by rwa [ha_eq]) (by rw [hc0]; exact neg_ne_zero.mpr hq) (by rwa [hd_eq])
    rw [ha0, ha_eq, hc0, hd_eq] at hmem
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · rw [Real.sign_of_neg hneg]
      by_cases hx : x ∈ convexHull ℝ ({0, p, q} : Set (EuclideanSpace ℝ (Fin 2)))
      · rw [Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
        have hm := hmem.mp hx
        have hb1 : β₁ < 0 := (div_pos_iff_of_neg' hneg).mp hm.1
        have ha' : a < 0 := (div_pos_iff_of_neg' hneg).mp hm.2.1
        have hb2 : 0 < β₂ := by linarith [(div_pos_iff_of_neg' hneg).mp hm.2.2]
        split_ifs with h1 h2
        · exfalso; linarith [h1.1, h1.2.1, h1.2.2, hsum_d, hneg]
        · rfl
        · exfalso; exact h2 ⟨hb1, hb2, ha'⟩
      · rw [Set.indicator_of_notMem hx, smul_zero]
        split_ifs with h1 h2
        · exfalso; linarith [h1.1, h1.2.1, h1.2.2, hsum_d, hneg]
        · exfalso
          exact hx (hmem.mpr ⟨div_pos_of_neg_of_neg h2.1 hneg,
            div_pos_of_neg_of_neg h2.2.2 hneg, div_pos_of_neg_of_neg (by linarith [h2.2.1]) hneg⟩)
        · rfl
    · rw [Real.sign_of_pos hpos]
      by_cases hx : x ∈ convexHull ℝ ({0, p, q} : Set (EuclideanSpace ℝ (Fin 2)))
      · rw [Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
        have hm := hmem.mp hx
        have hb1 : 0 < β₁ := (div_pos_iff_of_pos' hpos).mp hm.1
        have ha' : 0 < a := (div_pos_iff_of_pos' hpos).mp hm.2.1
        have hb2 : β₂ < 0 := by linarith [(div_pos_iff_of_pos' hpos).mp hm.2.2]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h1 ⟨hb1, hb2, ha'⟩
        · exfalso; exact h1 ⟨hb1, hb2, ha'⟩
      · rw [Set.indicator_of_notMem hx, smul_zero]
        split_ifs with h1 h2
        · exfalso
          exact hx (hmem.mpr ⟨div_pos h1.1 hpos, div_pos h1.2.2 hpos,
            div_pos (by linarith [h1.2.1]) hpos⟩)
        · exfalso; linarith [h2.1, h2.2.1, h2.2.2, hsum_d, hpos]
        · rfl

private lemma volume_ker_areaForm_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm v x = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := stdPlaneOrientation.areaForm v
  change volume (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) = 0
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ ?_
  have hmem : !₂[-v 1, v 0] ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, stdPlaneOrientation_areaForm_apply] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
  have hsq : v 0 ^ 2 + v 1 ^ 2 = 0 := by linarith
  exact hv (by
    ext i
    have hi : v i ^ 2 = 0 := by
      fin_cases i
      · change v.ofLp 0 ^ 2 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      · change v.ofLp 1 ^ 2 = 0; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact sq_eq_zero_iff.mp hi)

private lemma volume_edgeLine_eq_zero {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    volume {x : EuclideanSpace ℝ (Fin 2) |
      stdPlaneOrientation.areaForm (a - x) (b - x) = 0} = 0 := by
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | stdPlaneOrientation.areaForm (a - x) (b - x) = 0} =
      (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    ext x
    rw [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro h
      have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      have hxa : stdPlaneOrientation.areaForm (b - a) (x - a) = 0 := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at h ⊢
        linarith
      have hba' : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra hc; push Not at hc
        exact hba (by ext i; fin_cases i <;> simp [hc])
      have hex : ∃ t : ℝ, t • (b -ᵥ a) +ᵥ a = x := by
        rcases hba' with h0 | h1
        · refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
          ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          have hdet : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hxa; exact hxa
          fin_cases i <;> simp <;> field_simp [h0] <;> linarith
        · refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
          ext i; simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          have hdet : (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) = 0 := by
            simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hxa; exact hxa
          fin_cases i <;> simp <;> field_simp [h1] <;> linarith
      obtain ⟨t, rfl⟩ := hex
      have ha_mem : a ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_affineSpan ℝ _ (Set.mem_insert a _)
      have hb_mem : b ∈ affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
        subset_affineSpan ℝ _ (Set.mem_insert_of_mem a (Set.mem_singleton b))
      exact AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ ({a, b} : Set _)).direction.smul_mem t
          (AffineSubspace.vsub_mem_direction hb_mem ha_mem)) ha_mem
    · intro hx
      let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
        { carrier := {y | stdPlaneOrientation.areaForm (a - y) (b - y) = 0}
          smul_vsub_vadd_mem' := fun c {_ _ _} hp₁ hp₂ hp₃ ↦ by
            simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add,
              stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
            linear_combination hp₃ - c * hp₂ + c * hp₁ }
      have haP : a ∈ P := by
        change stdPlaneOrientation.areaForm (a - a) (b - a) = 0
        simp
      have hbP : b ∈ P := by
        change stdPlaneOrientation.areaForm (a - b) (b - b) = 0
        simp
      have hle : affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2))) ≤ P :=
        affineSpan_le.mpr (Set.pair_subset haP hbP)
      exact hle hx
  rw [hsub]
  refine Measure.addHaar_affineSubspace volume _ fun htop ↦ ?_
  have hdir : finrank ℝ (affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact (finrank_span_le_card _).trans (by simp)
  rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdir
  omega

private noncomputable def sectorTerm (β₁ β₂ a : ℝ) : ℝ :=
  if 0 < β₁ ∧ β₂ < 0 ∧ 0 < a then 1
  else if β₁ < 0 ∧ 0 < β₂ ∧ a < 0 then -1
  else 0

private lemma sectorTerm_neg (β₁ β₂ a : ℝ) :
    sectorTerm (-β₁) (-β₂) (-a) = -sectorTerm β₁ β₂ a := by
  unfold sectorTerm
  by_cases h1 : 0 < β₁ ∧ β₂ < 0 ∧ 0 < a
  · rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1, h1.1]),
      ite_eq_left_iff.mpr (by
        intro h
        exact False.elim (h ⟨neg_lt_zero.mpr h1.1, neg_pos.mpr h1.2.1, neg_lt_zero.mpr h1.2.2⟩)),
      ite_eq_left_iff.mpr (by intro h; exact False.elim (h h1))]
  · by_cases h2 : β₁ < 0 ∧ 0 < β₂ ∧ a < 0
    · rw [ite_eq_left_iff.mpr (by
          intro h
          exact False.elim (h ⟨neg_pos.mpr h2.1, neg_lt_zero.mpr h2.2.1, neg_pos.mpr h2.2.2⟩)),
        ite_eq_right_iff.mpr (by intro h; exact False.elim (h1 h)),
        ite_eq_left_iff.mpr (by intro h; exact False.elim (h h2))]
      ring
    · rw [ite_eq_right_iff.mpr (by
          intro h
          exact False.elim (h2 ⟨neg_pos.mp h.1, neg_lt_zero.mp h.2.1, neg_pos.mp h.2.2⟩)),
        ite_eq_right_iff.mpr (by
          intro h
          exact False.elim (h1 ⟨neg_lt_zero.mp h.1, neg_pos.mp h.2.1, neg_lt_zero.mp h.2.2⟩)),
        ite_eq_right_iff.mpr (by intro h; exact False.elim (h1 h)),
        ite_eq_right_iff.mpr (by intro h; exact False.elim (h2 h))]
      ring

private lemma signed_indicator_pos_all {a₀ a₁ a₂ β₀ β₁ β₂ : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hplucker : a₁ * β₀ + a₂ * β₁ + a₀ * β₂ = 0) :
    (if (0 < a₀ + a₁ + a₂ ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂) ∨
        (a₀ + a₁ + a₂ < 0 ∧ a₀ < 0 ∧ a₁ < 0 ∧ a₂ < 0)
     then Real.sign (a₀ + a₁ + a₂) else 0) =
      sectorTerm β₀ β₁ a₀ + sectorTerm β₁ β₂ a₁ + sectorTerm β₂ β₀ a₂ := by
  have hsec : sectorTerm β₀ β₁ a₀ + sectorTerm β₁ β₂ a₁ + sectorTerm β₂ β₀ a₂ = 0 := by
    unfold sectorTerm
    rw [ite_eq_right_iff.mpr (by intro h; linarith [h.2.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.2.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.2.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.1])]
    ring
  rw [hsec, ite_eq_right_iff.mpr]
  rintro (⟨_, ha0, ha1, ha2⟩ | ⟨_, ha0, ha1, ha2⟩)
  · nlinarith [mul_pos ha1 hβ₀, mul_pos ha2 hβ₁, mul_pos ha0 hβ₂]
  · nlinarith [mul_neg_of_neg_of_pos ha1 hβ₀, mul_neg_of_neg_of_pos ha2 hβ₁,
      mul_neg_of_neg_of_pos ha0 hβ₂]

private lemma signed_indicator_pos_neg_neg {a₀ a₁ a₂ β₀ β₁ β₂ : ℝ}
    (ha₀ : a₀ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hβ₀ : 0 < β₀) (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0)
    (hplucker : a₁ * β₀ + a₂ * β₁ + a₀ * β₂ = 0) :
    (if (0 < a₀ + a₁ + a₂ ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂) ∨
        (a₀ + a₁ + a₂ < 0 ∧ a₀ < 0 ∧ a₁ < 0 ∧ a₂ < 0)
     then Real.sign (a₀ + a₁ + a₂) else 0) =
      sectorTerm β₀ β₁ a₀ + sectorTerm β₁ β₂ a₁ + sectorTerm β₂ β₀ a₂ := by
  have hs1 : sectorTerm β₁ β₂ a₁ = 0 := by
    unfold sectorTerm
    rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
      ite_eq_right_iff.mpr (by intro h; linarith [h.2.1])]
  rw [hs1]
  rcases lt_or_gt_of_ne ha₀ with ha0 | ha0 <;> rcases lt_or_gt_of_ne ha₂ with ha2 | ha2
  · have ha1 : a₁ < 0 := by
      nlinarith [mul_pos_of_neg_of_neg ha2 hβ₁, mul_pos_of_neg_of_neg ha0 hβ₂]
    have hD : a₀ + a₁ + a₂ < 0 := by linarith
    have hs0 : sectorTerm β₀ β₁ a₀ = 0 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.2.2]),
        ite_eq_right_iff.mpr (by intro h; linarith [h.1])]
    have hs2 : sectorTerm β₂ β₀ a₂ = -1 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
        ite_eq_left_iff.mpr (by intro h; exact False.elim (h ⟨hβ₂, hβ₀, ha2⟩))]
    rw [hs0, hs2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr ⟨hD, ha0, ha1, ha2⟩))),
      Real.sign_of_neg hD]
    ring
  · have hs0 : sectorTerm β₀ β₁ a₀ = 0 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.2.2]),
        ite_eq_right_iff.mpr (by intro h; linarith [h.1])]
    have hs2 : sectorTerm β₂ β₀ a₂ = 0 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
        ite_eq_right_iff.mpr (by intro h; linarith [h.2.2])]
    rw [hs0, hs2, ite_eq_right_iff.mpr]
    · ring
    · rintro (⟨_, h, _, _⟩ | ⟨_, _, _, h⟩) <;> linarith
  · have hs0 : sectorTerm β₀ β₁ a₀ = 1 := by
      unfold sectorTerm
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hβ₀, hβ₁, ha0⟩))]
    have hs2 : sectorTerm β₂ β₀ a₂ = -1 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hβ₂, hβ₀, ha2⟩))]
    rw [hs0, hs2, ite_eq_right_iff.mpr]
    · ring
    · rintro (⟨_, _, _, h⟩ | ⟨_, h, _, _⟩) <;> linarith
  · have ha1 : 0 < a₁ := by
      nlinarith [mul_neg_of_pos_of_neg ha2 hβ₁, mul_neg_of_pos_of_neg ha0 hβ₂]
    have hD : 0 < a₀ + a₁ + a₂ := by linarith
    have hs0 : sectorTerm β₀ β₁ a₀ = 1 := by
      unfold sectorTerm
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hβ₀, hβ₁, ha0⟩))]
    have hs2 : sectorTerm β₂ β₀ a₂ = 0 := by
      unfold sectorTerm
      rw [ite_eq_right_iff.mpr (by intro h; linarith [h.1]),
        ite_eq_right_iff.mpr (by intro h; linarith [h.2.2])]
    rw [hs0, hs2, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl ⟨hD, ha0, ha1, ha2⟩))),
      Real.sign_of_pos hD]
    ring

private lemma signed_indicator_real_algebra {a₀ a₁ a₂ β₀ β₁ β₂ : ℝ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hβ₀ : β₀ ≠ 0) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hplucker : a₁ * β₀ + a₂ * β₁ + a₀ * β₂ = 0) :
    (if (0 < a₀ + a₁ + a₂ ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂) ∨
        (a₀ + a₁ + a₂ < 0 ∧ a₀ < 0 ∧ a₁ < 0 ∧ a₂ < 0)
     then Real.sign (a₀ + a₁ + a₂) else 0) =
      sectorTerm β₀ β₁ a₀ + sectorTerm β₁ β₂ a₁ + sectorTerm β₂ β₀ a₂ := by
  have hneg_equiv : ∀ (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ),
      x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 → y₀ ≠ 0 → y₁ ≠ 0 → y₂ ≠ 0 →
      x₁ * y₀ + x₂ * y₁ + x₀ * y₂ = 0 →
      ((if (0 < (-x₀) + (-x₁) + (-x₂) ∧ 0 < -x₀ ∧ 0 < -x₁ ∧ 0 < -x₂) ∨
          ((-x₀) + (-x₁) + (-x₂) < 0 ∧ -x₀ < 0 ∧ -x₁ < 0 ∧ -x₂ < 0)
       then Real.sign ((-x₀) + (-x₁) + (-x₂)) else 0) =
        sectorTerm (-y₀) (-y₁) (-x₀) + sectorTerm (-y₁) (-y₂) (-x₁) +
          sectorTerm (-y₂) (-y₀) (-x₂)) →
      ((if (0 < x₀ + x₁ + x₂ ∧ 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂) ∨
          (x₀ + x₁ + x₂ < 0 ∧ x₀ < 0 ∧ x₁ < 0 ∧ x₂ < 0)
       then Real.sign (x₀ + x₁ + x₂) else 0) =
        sectorTerm y₀ y₁ x₀ + sectorTerm y₁ y₂ x₁ + sectorTerm y₂ y₀ x₂) := by
    intro x₀ x₁ x₂ y₀ y₁ y₂ _ _ _ _ _ _ _ h
    have hsum : (-x₀) + (-x₁) + (-x₂) = -(x₀ + x₁ + x₂) := by ring
    rw [hsum, Real.sign_neg, sectorTerm_neg, sectorTerm_neg, sectorTerm_neg] at h
    by_cases h1 : (0 < x₀ + x₁ + x₂ ∧ 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂) ∨
        (x₀ + x₁ + x₂ < 0 ∧ x₀ < 0 ∧ x₁ < 0 ∧ x₂ < 0)
    · have h1' : (0 < -(x₀ + x₁ + x₂) ∧ 0 < -x₀ ∧ 0 < -x₁ ∧ 0 < -x₂) ∨
          (-(x₀ + x₁ + x₂) < 0 ∧ -x₀ < 0 ∧ -x₁ < 0 ∧ -x₂ < 0) := by
        rcases h1 with ⟨hd, c0, c1, c2⟩ | ⟨hd, c0, c1, c2⟩
        · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1'))] at h
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1))]
      linarith
    · have hn1' : ¬((0 < -(x₀ + x₁ + x₂) ∧ 0 < -x₀ ∧ 0 < -x₁ ∧ 0 < -x₂) ∨
          (-(x₀ + x₁ + x₂) < 0 ∧ -x₀ < 0 ∧ -x₁ < 0 ∧ -x₂ < 0)) := by
        rintro (⟨hd, c0, c1, c2⟩ | ⟨hd, c0, c1, c2⟩)
        · exact h1 (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
        · exact h1 (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hn1' hc))] at h
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (h1 hc))]
      linarith
  have hcyc : ∀ (x₀ x₁ x₂ y₀ y₁ y₂ : ℝ),
      ((if (0 < x₁ + x₂ + x₀ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₀) ∨
          (x₁ + x₂ + x₀ < 0 ∧ x₁ < 0 ∧ x₂ < 0 ∧ x₀ < 0)
       then Real.sign (x₁ + x₂ + x₀) else 0) =
        sectorTerm y₁ y₂ x₁ + sectorTerm y₂ y₀ x₂ + sectorTerm y₀ y₁ x₀) →
      ((if (0 < x₀ + x₁ + x₂ ∧ 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂) ∨
          (x₀ + x₁ + x₂ < 0 ∧ x₀ < 0 ∧ x₁ < 0 ∧ x₂ < 0)
       then Real.sign (x₀ + x₁ + x₂) else 0) =
        sectorTerm y₀ y₁ x₀ + sectorTerm y₁ y₂ x₁ + sectorTerm y₂ y₀ x₂) := by
    intro x₀ x₁ x₂ y₀ y₁ y₂ h
    have hsum : x₁ + x₂ + x₀ = x₀ + x₁ + x₂ := by ring
    rw [hsum] at h
    by_cases h1 : (0 < x₀ + x₁ + x₂ ∧ 0 < x₀ ∧ 0 < x₁ ∧ 0 < x₂) ∨
        (x₀ + x₁ + x₂ < 0 ∧ x₀ < 0 ∧ x₁ < 0 ∧ x₂ < 0)
    · have h1' : (0 < x₀ + x₁ + x₂ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₀) ∨
          (x₀ + x₁ + x₂ < 0 ∧ x₁ < 0 ∧ x₂ < 0 ∧ x₀ < 0) := by
        rcases h1 with ⟨hd, c0, c1, c2⟩ | ⟨hd, c0, c1, c2⟩
        · exact Or.inl ⟨hd, c1, c2, c0⟩
        · exact Or.inr ⟨hd, c1, c2, c0⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1'))] at h
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h1))]
      linarith
    · have hn1' : ¬((0 < x₀ + x₁ + x₂ ∧ 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₀) ∨
          (x₀ + x₁ + x₂ < 0 ∧ x₁ < 0 ∧ x₂ < 0 ∧ x₀ < 0)) := by
        rintro (⟨hd, c1, c2, c0⟩ | ⟨hd, c1, c2, c0⟩)
        · exact h1 (Or.inl ⟨hd, c0, c1, c2⟩)
        · exact h1 (Or.inr ⟨hd, c0, c1, c2⟩)
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hn1' hc))] at h
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (h1 hc))]
      linarith
  rcases lt_or_gt_of_ne hβ₀ with hb0 | hb0 <;>
    rcases lt_or_gt_of_ne hβ₁ with hb1 | hb1 <;>
    rcases lt_or_gt_of_ne hβ₂ with hb2 | hb2
  · exact hneg_equiv a₀ a₁ a₂ β₀ β₁ β₂ ha₀ ha₁ ha₂ hβ₀ hβ₁ hβ₂ hplucker
      (signed_indicator_pos_all (neg_pos.mpr hb0) (neg_pos.mpr hb1) (neg_pos.mpr hb2) (by linarith))
  · exact hcyc a₀ a₁ a₂ β₀ β₁ β₂ (hcyc a₁ a₂ a₀ β₁ β₂ β₀
      (signed_indicator_pos_neg_neg ha₂ ha₁ hb2 hb0 hb1 (by linarith)))
  · exact hcyc a₀ a₁ a₂ β₀ β₁ β₂
      (signed_indicator_pos_neg_neg ha₁ ha₀ hb1 hb2 hb0 (by linarith))
  · exact hneg_equiv a₀ a₁ a₂ β₀ β₁ β₂ ha₀ ha₁ ha₂ hβ₀ hβ₁ hβ₂ hplucker
      (signed_indicator_pos_neg_neg (neg_ne_zero.mpr ha₀) (neg_ne_zero.mpr ha₂)
        (neg_pos.mpr hb0) (neg_lt_zero.mpr hb1) (neg_lt_zero.mpr hb2) (by linarith))
  · exact signed_indicator_pos_neg_neg ha₀ ha₂ hb0 hb1 hb2 hplucker
  · exact hneg_equiv a₀ a₁ a₂ β₀ β₁ β₂ ha₀ ha₁ ha₂ hβ₀ hβ₁ hβ₂ hplucker
      (hcyc (-a₀) (-a₁) (-a₂) (-β₀) (-β₁) (-β₂)
        (signed_indicator_pos_neg_neg (neg_ne_zero.mpr ha₁) (neg_ne_zero.mpr ha₀)
          (neg_pos.mpr hb1) (neg_lt_zero.mpr hb2) (neg_lt_zero.mpr hb0) (by linarith)))
  · exact hneg_equiv a₀ a₁ a₂ β₀ β₁ β₂ ha₀ ha₁ ha₂ hβ₀ hβ₁ hβ₂ hplucker
      (hcyc (-a₀) (-a₁) (-a₂) (-β₀) (-β₁) (-β₂) (hcyc (-a₁) (-a₂) (-a₀) (-β₁) (-β₂) (-β₀)
        (signed_indicator_pos_neg_neg (neg_ne_zero.mpr ha₂) (neg_ne_zero.mpr ha₁)
          (neg_pos.mpr hb2) (neg_lt_zero.mpr hb0) (neg_lt_zero.mpr hb1) (by linarith))))
  · exact signed_indicator_pos_all hb0 hb1 hb2 hplucker

/-- Pointwise a.e. signed indicator decomposition of any nondegenerate triangle `T` in `ℝ²` into
its three origin-anchored subtriangles. -/
theorem signedIndicator_ae_eq_sum_originSubtriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (fun x ↦ triangleOrientSign T.points •
        (convexHull ℝ (Set.range T.points)).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x)
      =ᵐ[volume]
    (fun x ↦ ∑ i : Fin 3,
      triangleOrientSign (originSubtriangle T.points i) •
        (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
  have hpts : ![T.points 0, T.points 1, T.points 2] = T.points := by
    ext i; fin_cases i <;> rfl
  have hT_range : Set.range T.points =
      ({T.points 0, T.points 1, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← range_fin_three, hpts]
  have hfin0 : finRotate 3 0 = 1 := by decide
  have hfin1 : finRotate 3 1 = 2 := by decide
  have hfin2 : finRotate 3 2 = 0 := by decide
  by_cases hzero : ∃ k : Fin 3, T.points k = 0
  · obtain ⟨k, hk⟩ := hzero
    refine Filter.Eventually.of_forall fun x ↦ ?_
    dsimp only
    rw [Fin.sum_univ_three]
    fin_cases k
    · have hk0 : T.points 0 = 0 := hk
      have h0 : triangleOrientSign (originSubtriangle T.points 0) = 0 := by simp [hk0]
      have h2 : triangleOrientSign (originSubtriangle T.points 2) = 0 := by simp [hk0]
      have h1 :
          triangleOrientSign (originSubtriangle T.points 1) = triangleOrientSign T.points := by
        simp [triangleOrientSign_def, hk0]
      have hr1 : Set.range (originSubtriangle T.points 1) = Set.range T.points := by
        rw [originSubtriangle_def, range_fin_three, hT_range, hfin1, hk0]
      rw [h0, h2, h1, hr1, zero_smul, zero_smul, zero_add, add_zero]
    · have hk1 : T.points 1 = 0 := hk
      have h0 : triangleOrientSign (originSubtriangle T.points 0) = 0 := by simp [hk1]
      have h1 : triangleOrientSign (originSubtriangle T.points 1) = 0 := by simp [hk1]
      have h2 :
          triangleOrientSign (originSubtriangle T.points 2) = triangleOrientSign T.points := by
        rw [triangleOrientSign_originSubtriangle, triangleOrientSign_def]
        simp only [stdPlaneOrientation_areaForm_apply, hfin2, hk1, PiLp.sub_apply, PiLp.zero_apply]
        congr 1; ring
      have hr2 : Set.range (originSubtriangle T.points 2) = Set.range T.points := by
        rw [originSubtriangle_def, range_fin_three, hT_range, hfin2, hk1]
        ext y; simp; tauto
      rw [h0, h1, h2, hr2, zero_smul, zero_smul, zero_add, zero_add]
    · have hk2 : T.points 2 = 0 := hk
      have h1 : triangleOrientSign (originSubtriangle T.points 1) = 0 := by simp [hk2]
      have h2 : triangleOrientSign (originSubtriangle T.points 2) = 0 := by simp [hk2]
      have h0 :
          triangleOrientSign (originSubtriangle T.points 0) = triangleOrientSign T.points := by
        rw [triangleOrientSign_originSubtriangle, triangleOrientSign_def]
        simp only [stdPlaneOrientation_areaForm_apply, hfin0, hk2, PiLp.sub_apply, PiLp.zero_apply]
        congr 1; ring
      have hr0 : Set.range (originSubtriangle T.points 0) = Set.range T.points := by
        rw [originSubtriangle_def, range_fin_three, hT_range, hfin0, hk2]
        ext y; simp; tauto
      rw [h0, h1, h2, hr0, zero_smul, zero_smul, add_zero, add_zero]
  · push Not at hzero
    have hnull_ray : ∀ i : Fin 3,
        ∀ᵐ x ∂volume, stdPlaneOrientation.areaForm (T.points i) x ≠ 0 := fun i ↦ by
      rw [ae_iff]; simp only [not_not]; exact volume_ker_areaForm_eq_zero (hzero i)
    have hnull_edge : ∀ i : Fin 3,
        ∀ᵐ x ∂volume, stdPlaneOrientation.areaForm
          (T.points i - x) (T.points (finRotate 3 i) - x) ≠ 0 := fun i ↦ by
      rw [ae_iff]; simp only [not_not]
      exact volume_edgeLine_eq_zero (T.independent.injective.ne (by fin_cases i <;> decide))
    filter_upwards [ae_all_iff.mpr hnull_ray, ae_all_iff.mpr hnull_edge] with x hx_ray hx_edge
    have hT_ne : stdPlaneOrientation.areaForm (T.points 1 - T.points 0)
        (T.points 2 - T.points 0) ≠ 0 := by
      simp only [← vsub_eq_sub, stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent, hpts]
      exact T.independent
    have hsub_eq : ∀ i : Fin 3,
        triangleOrientSign (originSubtriangle T.points i) •
            (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator
              (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
          sectorTerm (stdPlaneOrientation.areaForm (T.points i) x)
            (stdPlaneOrientation.areaForm (T.points (finRotate 3 i)) x)
            (stdPlaneOrientation.areaForm (T.points i - x) (T.points (finRotate 3 i) - x)) :=
      fun i ↦ by
        rw [triangleOrientSign_originSubtriangle]
        exact sign_indicator_origin_term (hx_ray i) (hx_ray (finRotate 3 i)) (hx_edge i)
    have ha0 := hx_edge 0; have ha1 := hx_edge 1; have ha2 := hx_edge 2
    have hb0 := hx_ray 0; have hb1 := hx_ray 1; have hb2 := hx_ray 2
    have hplucker :
        stdPlaneOrientation.areaForm (T.points 1 - x) (T.points 2 - x) *
            stdPlaneOrientation.areaForm (T.points 0) x +
          stdPlaneOrientation.areaForm (T.points 2 - x) (T.points 0 - x) *
            stdPlaneOrientation.areaForm (T.points 1) x +
          stdPlaneOrientation.areaForm (T.points 0 - x) (T.points 1 - x) *
            stdPlaneOrientation.areaForm (T.points 2) x = 0 := by
      have h0 : stdPlaneOrientation.areaForm (T.points 0 - x) x =
          stdPlaneOrientation.areaForm (T.points 0) x := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      have h1 : stdPlaneOrientation.areaForm (T.points 1 - x) x =
          stdPlaneOrientation.areaForm (T.points 1) x := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      have h2 : stdPlaneOrientation.areaForm (T.points 2 - x) x =
          stdPlaneOrientation.areaForm (T.points 2) x := by
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
      rw [← h0, ← h1, ← h2]
      exact areaForm_three_plucker (T.points 0 - x) (T.points 1 - x) (T.points 2 - x) x
    have hsum_a :
        stdPlaneOrientation.areaForm (T.points 0 - x) (T.points 1 - x) +
          stdPlaneOrientation.areaForm (T.points 1 - x) (T.points 2 - x) +
          stdPlaneOrientation.areaForm (T.points 2 - x) (T.points 0 - x) =
        stdPlaneOrientation.areaForm (T.points 1 - T.points 0) (T.points 2 - T.points 0) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have ha0' : stdPlaneOrientation.areaForm (T.points 1 - T.points 0) (x - T.points 0) =
        stdPlaneOrientation.areaForm (T.points 0 - x) (T.points 1 - x) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have ha1' : stdPlaneOrientation.areaForm (T.points 2 - T.points 1) (x - T.points 1) =
        stdPlaneOrientation.areaForm (T.points 1 - x) (T.points 2 - x) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have ha2' : stdPlaneOrientation.areaForm (T.points 0 - T.points 2) (x - T.points 2) =
        stdPlaneOrientation.areaForm (T.points 2 - x) (T.points 0 - x) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have hxT := mem_convexHull_fin_three_iff_off_lines (x := x)
      (by rwa [ha0']) (by rwa [ha1']) (by rwa [ha2']) hT_ne
    rw [ha0', ha1', ha2'] at hxT
    rw [Fin.sum_univ_three, hsub_eq 0, hsub_eq 1, hsub_eq 2, hT_range, hfin0, hfin1, hfin2]
    rw [← hsum_a] at hxT hT_ne
    set a₀ := stdPlaneOrientation.areaForm (T.points 0 - x) (T.points 1 - x)
    set a₁ := stdPlaneOrientation.areaForm (T.points 1 - x) (T.points 2 - x)
    set a₂ := stdPlaneOrientation.areaForm (T.points 2 - x) (T.points 0 - x)
    set β₀ := stdPlaneOrientation.areaForm (T.points 0) x
    set β₁ := stdPlaneOrientation.areaForm (T.points 1) x
    set β₂ := stdPlaneOrientation.areaForm (T.points 2) x
    set D := a₀ + a₁ + a₂
    have hL_eq : triangleOrientSign T.points •
        (convexHull ℝ ({T.points 0, T.points 1, T.points 2} : Set _)).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x =
        if (0 < D ∧ 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂) ∨ (D < 0 ∧ a₀ < 0 ∧ a₁ < 0 ∧ a₂ < 0)
        then Real.sign D else 0 := by
      rw [triangleOrientSign_def, ← hsum_a]
      by_cases hx : x ∈ convexHull ℝ ({T.points 0, T.points 1, T.points 2} : Set _)
      · rw [Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
        have hm := hxT.mp hx
        rcases lt_or_gt_of_ne hT_ne with hD | hD
        · rw [ite_eq_left_iff.mpr]
          intro hnot
          exact False.elim (hnot (Or.inr ⟨hD, (div_pos_iff_of_neg' hD).mp hm.1,
            (div_pos_iff_of_neg' hD).mp hm.2.1, (div_pos_iff_of_neg' hD).mp hm.2.2⟩))
        · rw [ite_eq_left_iff.mpr]
          intro hnot
          exact False.elim (hnot (Or.inl ⟨hD, (div_pos_iff_of_pos' hD).mp hm.1,
            (div_pos_iff_of_pos' hD).mp hm.2.1, (div_pos_iff_of_pos' hD).mp hm.2.2⟩))
      · rw [Set.indicator_of_notMem hx, smul_zero, ite_eq_right_iff.mpr]
        rintro (⟨hD, h1, h2, h3⟩ | ⟨hD, h1, h2, h3⟩)
        · exact absurd (hxT.mpr ⟨div_pos h1 hD, div_pos h2 hD, div_pos h3 hD⟩) hx
        · exact absurd (hxT.mpr ⟨div_pos_of_neg_of_neg h1 hD, div_pos_of_neg_of_neg h2 hD,
            div_pos_of_neg_of_neg h3 hD⟩) hx
    rw [hL_eq]
    exact signed_indicator_real_algebra ha0 ha1 ha2 hb0 hb1 hb2 hplucker

/-- **Signed integral decomposition** of a nondegenerate triangle `T` into its three
origin-anchored subtriangles for any Bochner integrable function `f`. -/
theorem signed_setIntegral_convexHull_eq_sum_originSubtriangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hsub : ∀ i : Fin 3, IntegrableOn f (convexHull ℝ (Set.range (originSubtriangle T.points i)))) :
    triangleOrientSign T.points • ∫ x in convexHull ℝ (Set.range T.points), f x =
      ∑ i : Fin 3, triangleOrientSign (originSubtriangle T.points i) •
        ∫ x in convexHull ℝ (Set.range (originSubtriangle T.points i)), f x := by
  have hind_sub : ∀ i : Fin 3, Integrable (fun x ↦
      triangleOrientSign (originSubtriangle T.points i) •
        (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator f x) := fun i ↦
    ((hsub i).integrable_indicator
      ((Set.finite_range _).isCompact_convexHull ℝ).measurableSet).smul _
  have hae : (fun x ↦ triangleOrientSign T.points •
        (convexHull ℝ (Set.range T.points)).indicator f x)
      =ᵐ[volume]
      (fun x ↦ ∑ i : Fin 3, triangleOrientSign (originSubtriangle T.points i) •
        (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator f x) := by
    filter_upwards [signedIndicator_ae_eq_sum_originSubtriangle T] with x hx
    have hmul := congrArg (fun c : ℝ ↦ c • f x) hx
    have hind_one : ∀ (s : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ),
        (c • s.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) • f x = c • s.indicator f x := by
      intro s c
      by_cases hxs : x ∈ s <;> simp [hxs]
    simpa only [Finset.sum_smul, hind_one] using hmul
  have hint :
      ∫ x, triangleOrientSign T.points • (convexHull ℝ (Set.range T.points)).indicator f x =
        ∑ i : Fin 3, ∫ x, triangleOrientSign (originSubtriangle T.points i) •
          (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator f x := by
    have h01 : Integrable (fun x ↦
        triangleOrientSign (originSubtriangle T.points 0) •
            (convexHull ℝ (Set.range (originSubtriangle T.points 0))).indicator f x +
          triangleOrientSign (originSubtriangle T.points 1) •
            (convexHull ℝ (Set.range (originSubtriangle T.points 1))).indicator f x) :=
      (hind_sub 0).add (hind_sub 1)
    rw [integral_congr_ae hae]
    simp only [Fin.sum_univ_three]
    rw [integral_add h01 (hind_sub 2), integral_add (hind_sub 0) (hind_sub 1)]
  have hL : ∫ x, triangleOrientSign T.points •
      (convexHull ℝ (Set.range T.points)).indicator f x =
      triangleOrientSign T.points • ∫ x in convexHull ℝ (Set.range T.points), f x := by
    rw [integral_smul, integral_indicator
      ((Set.finite_range T.points).isCompact_convexHull ℝ).measurableSet]
  have hR : ∀ i : Fin 3,
      ∫ x, triangleOrientSign (originSubtriangle T.points i) •
        (convexHull ℝ (Set.range (originSubtriangle T.points i))).indicator f x =
        triangleOrientSign (originSubtriangle T.points i) •
          ∫ x in convexHull ℝ (Set.range (originSubtriangle T.points i)), f x := fun i ↦ by
    rw [integral_smul, integral_indicator
      ((Set.finite_range _).isCompact_convexHull ℝ).measurableSet]
  simpa only [hL, hR] using hint

/-- Signed integral decomposition specialized to functions continuous on the joint convex hull of
`{0}` and the vertices of `T`. -/
theorem signed_setIntegral_convexHull_eq_sum_originSubtriangle_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {f : EuclideanSpace ℝ (Fin 2) → E}
    (hf : ContinuousOn f (convexHull ℝ (insert 0 (Set.range T.points)))) :
    triangleOrientSign T.points • ∫ x in convexHull ℝ (Set.range T.points), f x =
      ∑ i : Fin 3, triangleOrientSign (originSubtriangle T.points i) •
        ∫ x in convexHull ℝ (Set.range (originSubtriangle T.points i)), f x := by
  have hsub_sub : ∀ i : Fin 3,
      convexHull ℝ (Set.range (originSubtriangle T.points i)) ⊆
        convexHull ℝ (insert 0 (Set.range T.points)) := fun i ↦ by
    refine convexHull_mono ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 (Set.mem_range_self i)
    · exact Set.mem_insert_of_mem 0 (Set.mem_range_self (finRotate 3 i))
  exact signed_setIntegral_convexHull_eq_sum_originSubtriangle T
    (fun i ↦ ((hf.mono (hsub_sub i)).integrableOn_compact
      ((Set.finite_range _).isCompact_convexHull ℝ)))

/-- Minimum Euclidean distance `r_min` from the origin to a planar triangle `T`. -/
noncomputable def triangleMinDist (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T))

/-- Definitional unfolding of `triangleMinDist`. -/
theorem triangleMinDist_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleMinDist T = sInf ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T)) := by rfl

/-- Maximum Euclidean distance `r_max` from the origin to a planar triangle `T`. -/
noncomputable def triangleMaxDist (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T))

/-- Definitional unfolding of `triangleMaxDist`. -/
theorem triangleMaxDist_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleMaxDist T = sSup ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T)) := by rfl

private lemma isCompact_norm_image_convexHull (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsCompact ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T)) ∧
      ((fun y ↦ ‖y‖) '' convexHull ℝ (Set.range T)).Nonempty := by
  have hK : IsCompact (convexHull ℝ (Set.range T)) :=
    (Set.finite_range T).isCompact_convexHull ℝ
  have hne : (convexHull ℝ (Set.range T)).Nonempty :=
    ⟨T 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩
  exact ⟨hK.image continuous_norm, hne.image _⟩

/-- `triangleMinDist T` is nonnegative. -/
theorem triangleMinDist_nonneg (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ triangleMinDist T := by
  obtain ⟨hK, hne⟩ := isCompact_norm_image_convexHull T
  obtain ⟨y, _, hy⟩ := hK.sInf_mem hne
  rw [triangleMinDist_def, ← hy]
  exact norm_nonneg y

/-- Every point of `convexHull ℝ (Set.range T)` has norm at least `triangleMinDist T`. -/
theorem triangleMinDist_le_norm (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ convexHull ℝ (Set.range T)) :
    triangleMinDist T ≤ ‖y‖ := by
  obtain ⟨hK, _⟩ := isCompact_norm_image_convexHull T
  exact csInf_le hK.bddBelow (Set.mem_image_of_mem _ hy)

/-- Every point of `convexHull ℝ (Set.range T)` has norm at most `triangleMaxDist T`. -/
theorem norm_le_triangleMaxDist (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ convexHull ℝ (Set.range T)) :
    ‖y‖ ≤ triangleMaxDist T := by
  obtain ⟨hK, _⟩ := isCompact_norm_image_convexHull T
  exact le_csSup hK.bddAbove (Set.mem_image_of_mem _ hy)

/-- `triangleMinDist T ≤ triangleMaxDist T`. -/
theorem triangleMinDist_le_triangleMaxDist (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleMinDist T ≤ triangleMaxDist T :=
  (triangleMinDist_le_norm T (subset_convexHull ℝ _ (Set.mem_range_self 0))).trans
    (norm_le_triangleMaxDist T (subset_convexHull ℝ _ (Set.mem_range_self 0)))

/-- `triangleMinDist T = 0` iff the origin lies in `convexHull ℝ (Set.range T)`. -/
theorem triangleMinDist_eq_zero_iff (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleMinDist T = 0 ↔ 0 ∈ convexHull ℝ (Set.range T) := by
  obtain ⟨hK, hne⟩ := isCompact_norm_image_convexHull T
  constructor
  · intro h0
    obtain ⟨y, hy, hy0⟩ := hK.sInf_mem hne
    rw [← triangleMinDist_def, h0] at hy0
    rw [← norm_eq_zero.mp hy0]
    exact hy
  · intro h0
    exact le_antisymm
      ((triangleMinDist_le_norm T h0).trans (by simp))
      (triangleMinDist_nonneg T)

/-- `triangleMaxDist T` is attained at a vertex:
`Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖T i‖)`. -/
theorem triangleMaxDist_eq_sup' (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleMaxDist T = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖T i‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖T i‖)
  obtain ⟨hK, hne⟩ := isCompact_norm_image_convexHull T
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw0, hw1, rfl⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    calc ‖∑ i ∈ s, w i • T i‖
        ≤ ∑ i ∈ s, ‖w i • T i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖T i‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i hi)]
      _ ≤ ∑ i ∈ s, w i * M := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun j : Fin 3 ↦ ‖T j‖) (Finset.mem_univ i)) (hw0 i hi)
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact norm_le_triangleMaxDist T (subset_convexHull ℝ _ (Set.mem_range_self i))

end OriginDecomposition

end Papers.arxiv_1902_05501
