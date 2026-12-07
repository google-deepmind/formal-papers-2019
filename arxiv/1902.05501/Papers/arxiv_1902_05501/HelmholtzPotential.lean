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

public import Papers.arxiv_1902_05501.ExponentialApproximation
public import Papers.arxiv_1902_05501.LegendreErrorAnalysis
public import Papers.arxiv_1902_05501.OriginSubtriangleDecomposition
public import Papers.arxiv_1902_05501.RadialKernelIntegrals
public import Papers.arxiv_1902_05501.TriangleDecomposition

/-!
# Helmholtz Element Layer Potentials, Exponential Approximation, and Quadrature Criterion

This module completes the formalization of Michael Carley, *"Closed-form evaluation of potential
integrals in the Boundary Element Method"* (`arXiv:1902.05501v1`), assembling the results of
`LegendreErrorAnalysis`, `TriangleDecomposition`, `OriginSubtriangleDecomposition`,
`ReferenceTrianglePolar`, and `RadialKernelIntegrals` into the end-to-end 3D boundary element
method (BEM) potential evaluation pipeline:

* **Section 1 (`sec:intro`, Eqs. (1)–(3): `equ:potential`, `equ:greens`, `equ:element`)**:
  The 3D Helmholtz Green's function $G(\mathbf{x}; \mathbf{x}_1) = \frac{e^{i k R}}{4\pi R}$
  (`helmholtzGreens`), its factorization into $e^{i k |z|}/(4\pi)$ and the desingularized kernel
  $e^{i k (R - |z|)}/R$, the element single-layer potential `elementSingleLayerIntegral`, its
  signed decomposition into three origin-anchored subtriangles
  (`elementSingleLayerIntegral_eq_sum_originSubtriangle`), and its polar reductions for constant and
  linear/affine shape functions (`elementSingleLayerIntegral_const_eq_polar`,
  `elementSingleLayerIntegral_affine_eq_polar`) across all field-point projections.
* **Section 3.1 (`sec:analysis:basic`, Eqs. (8a)–(10c): `equ:analysis:i0xy`, `equ:analysis:i0`,
  `equ:analysis:ix`, `equ:analysis:iy`, `equ:exp:approx`, `equ:analysis:ixy0:1`,
  `equ:analysis:i0:1`, `equ:analysis:ix:1`, `equ:analysis:iy:1`)**: The reference-triangle basic
  Helmholtz integrals $I_0', I_x', I_y'$ and $I_0, I_x, I_y$, their normal derivatives via the
  product rule, and their polynomial series approximations `polyApproxI0'`, `polyApproxIx'`,
  `polyApproxIy'` together with exact term-by-term $z$-derivatives (Eqs. (17)–(20)).
* **Sections 3.1 & 3.3 (`sec:analysis:exp`, `equ:exp:approx`, `equ:analysis:ixy0:1`)**:
  Quantitative error bounds on all three basic integrals $I_0', I_x', I_y'$ under polynomial
  approximations $\sum_{q=0}^Q e_q x^q \approx e^{i x}$, including truncated Taylor series
  (`norm_cexp_sub_taylorExp_le`), $\cos/\sin$ splitting (`norm_cexp_sub_poly_of_cos_sin_le`),
  and Acton's Chebyshev economization (`abs_sub_chebyshevEconPoly_le`,
  `exists_chebyshevEcon_cos_sin_cexp_le`), plus convergence as $Q \to \infty$.
* **Sections 3.4 & 4–5 (`sec:analysis:summary`, `sec:testing`, `sec:conclusions`,
  `fig:testing:tri`, `fig:testing:p`, `fig:testing:dp`)**: The hybrid quadrature selection criterion
  `useAnalyticalQuadrature` comparing 1-based `requiredLegendreOrder` against $Q_{\text{limit}}$,
  its $t = 1$ reduction when the field point projects onto the element, and a concrete
  non-vacuity witness (`section4_benchmark_nonvacuous`) on a 3D BEM triangle.
-/

public section

namespace Papers.arxiv_1902_05501

open EuclideanGeometry MeasureTheory Set Filter Module
open scoped Real InnerProductSpace Topology Interval

private lemma continuous_RDist_fst (z : ℝ) : Continuous (fun r : ℝ ↦ RDist r z) := by
  simp only [RDist_def]
  exact Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const)

private lemma fieldPlaneHeight_ne_zero_iff_notMem_affineSpan
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    fieldPlaneHeight T x ≠ 0 ↔ x ∉ affineSpan ℝ (Set.range T.points) := by
  constructor
  · intro hz hx
    rw [fieldPlaneHeight_def] at hz
    exact hz (elementNormal_inner_sub_eq_zero T hx)
  · intro hx hz
    have hproj : fieldPlaneProj T x = x := by
      rw [fieldPlaneProj_def, hz, zero_smul, sub_zero]
    exact hx (hproj ▸ fieldPlaneProj_mem_affineSpan T x)

private lemma sub_ne_zero_of_areaForm_pos {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) : P₂ - P₁ ≠ 0 := by
  intro h0
  have heq : P₂ = P₁ := sub_eq_zero.mp h0
  rw [heq, stdPlaneOrientation_areaForm_apply, mul_comm (P₁ 0), sub_self] at hpos
  exact lt_irrefl 0 hpos

private lemma inner_eq_altUnit_sum {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) (w y : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, y⟫_ℝ = ⟪w, altPerpUnit P₁ P₂⟫_ℝ * ⟪y, altPerpUnit P₁ P₂⟫_ℝ +
      ⟪w, altTangentUnit P₁ P₂⟫_ℝ * ⟪y, altTangentUnit P₁ P₂⟫_ℝ := by
  have hne := sub_ne_zero_of_areaForm_pos hpos
  have hu := inner_altPerpUnit_self hne
  have hv := inner_altTangentUnit_self hne
  have huv := inner_altPerpUnit_altTangentUnit P₁ P₂
  have hon : Orthonormal ℝ ![altPerpUnit P₁ P₂, altTangentUnit P₁ P₂] := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, hu, hv, huv]
    rw [real_inner_comm]; exact huv
  let bon := OrthonormalBasis.mk hon <| by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hrepr : y = ∑ j : Fin 2, ⟪bon j, y⟫_ℝ • bon j := (bon.sum_repr' y).symm
  have h0 : bon 0 = altPerpUnit P₁ P₂ := by simp [bon]
  have h1 : bon 1 = altTangentUnit P₁ P₂ := by simp [bon]
  calc ⟪w, y⟫_ℝ = ⟪w, ∑ j : Fin 2, ⟪bon j, y⟫_ℝ • bon j⟫_ℝ := by rw [← hrepr]
    _ = ∑ j : Fin 2, ⟪bon j, y⟫_ℝ * ⟪w, bon j⟫_ℝ := by
        simp only [inner_sum, real_inner_smul_right]
    _ = ⟪w, altPerpUnit P₁ P₂⟫_ℝ * ⟪y, altPerpUnit P₁ P₂⟫_ℝ +
        ⟪w, altTangentUnit P₁ P₂⟫_ℝ * ⟪y, altTangentUnit P₁ P₂⟫_ℝ := by
        rw [Fin.sum_univ_two, h0, h1, real_inner_comm (altPerpUnit P₁ P₂) y,
          real_inner_comm (altTangentUnit P₁ P₂) y]
        ring

private lemma uIcc_refTri_subset_Ioo_of_areaForm_pos {P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖; let r₂ := ‖P₂‖; let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ
    Set.uIcc (-φ) (Θ - φ) ⊆ Ioo (-(π / 2)) (π / 2) := by
  intro r₁ r₂ Θ φ
  have ha := refTriPhi_mem_Ioo r₁ r₂ Θ
  have hneg : -φ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have h1 : 0 < ‖P₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, stdPlaneOrientation_areaForm_apply] at hpos; simp at hpos
  have h2 : 0 < ‖P₂‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, stdPlaneOrientation_areaForm_apply] at hpos; simp at hpos
  have hdot : |⟪P₁, P₂⟫_ℝ / (r₁ * r₂)| < 1 := by
    have hsq : ⟪P₁, P₂⟫_ℝ ^ 2 + stdPlaneOrientation.areaForm P₁ P₂ ^ 2 = (r₁ * r₂) ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, stdPlaneOrientation_areaForm_apply,
        RCLike.inner_apply, conj_trivial, r₁, r₂, EuclideanSpace.norm_eq, Real.norm_eq_abs,
        sq_abs, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have hpos2 : 0 < stdPlaneOrientation.areaForm P₁ P₂ ^ 2 := sq_pos_of_pos hpos
    have hlt : ⟪P₁, P₂⟫_ℝ ^ 2 < (r₁ * r₂) ^ 2 := by linarith
    rw [abs_div, abs_of_pos (mul_pos h1 h2), div_lt_one (mul_pos h1 h2)]
    simpa only [r₁, r₂, abs_of_pos (mul_pos h1 h2)] using sq_lt_sq.mp hlt
  have hb := sub_refTriPhi_mem_Ioo h1 h2 (Real.arccos_pos.mpr (abs_lt.mp hdot).2)
    (Real.arccos_lt_pi.mpr (abs_lt.mp hdot).1)
  exact uIcc_subset_Ioo_pi_div_two hneg hb

/-! ### 1. Helmholtz Green's function and element single-layer potential (Section 1) -/

/-- The 3D Helmholtz free-space Green's function $G(\mathbf{x}; \mathbf{x}_1) =
\frac{e^{i k R}}{4\pi R}$ with $R = \|\mathbf{x} - \mathbf{x}_1\|$ (Eq. 2, line 134). -/
noncomputable def helmholtzGreens (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖x - x₁‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖x - x₁‖ : ℂ))

lemma helmholtzGreens_def (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreens k x x₁ =
      Complex.exp (Complex.I * (k : ℂ) * (‖x - x₁‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖x - x₁‖ : ℂ)) := by rfl

/-- Symmetry of the free-space Helmholtz Green's function $G(\mathbf{x}; \mathbf{x}_1) =
G(\mathbf{x}_1; \mathbf{x})$. -/
theorem helmholtzGreens_symm (k : ℝ) (x x₁ : EuclideanSpace ℝ (Fin 3)) :
    helmholtzGreens k x x₁ = helmholtzGreens k x₁ x := by
  simp only [helmholtzGreens_def, norm_sub_rev]

/-- Factorization of the Helmholtz Green's function in element-plane coordinates: for an
off-plane field point $x$ ($z = \text{fieldPlaneHeight } T\, x \neq 0$) and an in-plane point
$\mathbf{x}_1 = \psi_{T,x}^{-1}(\text{embedXY } y)$,
$G(\mathbf{x}; \mathbf{x}_1) = \frac{e^{i k |z|}}{4\pi} \cdot \frac{e^{i k (R - |z|)}}{R}$
with $R = \sqrt{\|y\|^2 + z^2}$ (cf. line 520). -/
theorem helmholtzGreens_eq_exp_abs_z_mul (k : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points))
    (y : EuclideanSpace ℝ (Fin 2)) :
    let z := fieldPlaneHeight T x
    let R := RDist ‖y‖ z
    helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        (Complex.exp (Complex.I * (k : ℂ) * ((R - |z| : ℝ) : ℂ)) / (R : ℂ)) := by
  intro z R
  have hz : z ≠ 0 :=
    (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  have hR_pos : 0 < R := RDist_pos_of_ne_zero (Or.inr hz)
  have hdist : ‖x - (elementPlaneIsometry T x).symm (embedXY y)‖ = R := by
    rw [norm_sub_rev, ← dist_eq_norm, ← (elementPlaneIsometry T x).isometry.dist_eq,
      AffineIsometryEquiv.apply_symm_apply, elementPlaneIsometry_fieldPoint, dist_eq_norm]
    dsimp only [R]; rw [RDist_def]; exact norm_embedXY_sub_zAxis y z
  rw [helmholtzGreens_def, hdist]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hpi_ne : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (k : ℂ) * ((R - |z| : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_sub]
    ring
  rw [hexp]
  field_simp [hR_ne, hpi_ne]

/-- The element single-layer Helmholtz potential
$I = \iint_{A_e} f(\mathbf{x}_1) G(\mathbf{x}; \mathbf{x}_1)\,dA_e$ (Eq. 3, line 155),
evaluated in the isometric element-plane coordinate system `projectedTriangle2D T x`. -/
noncomputable def elementSingleLayerIntegral (k : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y in convexHull ℝ (Set.range (projectedTriangle2D T x).points),
    f ((elementPlaneIsometry T x).symm (embedXY y)) *
      helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y))

lemma elementSingleLayerIntegral_def (k : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    elementSingleLayerIntegral k f T x =
      ∫ y in convexHull ℝ (Set.range (projectedTriangle2D T x).points),
        f ((elementPlaneIsometry T x).symm (embedXY y)) *
          helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) := by rfl

/-- **3D element signed subtriangle decomposition**: for any 3D triangular element `T`, any
off-plane field point `x`, and any continuous surface density `f`, the element single-layer
potential decomposes into the signed sum over the three origin-anchored subtriangles of
`projectedTriangle2D T x` (Section 3, line 449 & line 874). -/
theorem elementSingleLayerIntegral_eq_sum_originSubtriangle (k : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points)) :
    let T₂ := projectedTriangle2D T x
    let z := fieldPlaneHeight T x
    elementSingleLayerIntegral k f T x =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∑ i : Fin 3, (triangleOrientSign (originSubtriangle T₂.points i) : ℂ) *
          ∫ y in convexHull ℝ (Set.range (originSubtriangle T₂.points i)),
            f ((elementPlaneIsometry T x).symm (embedXY y)) *
              (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
                (RDist ‖y‖ z : ℂ)) := by
  intro T₂ z
  have hz : z ≠ 0 :=
    (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  have hR_pos : ∀ y : EuclideanSpace ℝ (Fin 2), 0 < RDist ‖y‖ z :=
    fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hcont_g : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      f ((elementPlaneIsometry T x).symm (embedXY y)) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ))) := by
    have hmap : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (elementPlaneIsometry T x).symm (embedXY y)) :=
      (elementPlaneIsometry T x).symm.continuous.comp embedXY.continuous
    have hR_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ RDist ‖y‖ z) :=
      (continuous_RDist_fst z).comp continuous_norm
    refine (hf.comp hmap).mul ?_
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp hR_cont)
      (fun y ↦ Complex.ofReal_ne_zero.mpr (hR_pos y).ne')
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp (hR_cont.sub continuous_const))
  have hdecomp := signed_setIntegral_convexHull_eq_sum_originSubtriangle_of_continuousOn T₂
    hcont_g.continuousOn
  have hpos_area : 0 < stdPlaneOrientation.areaForm
      (T₂.points 1 - T₂.points 0) (T₂.points 2 - T₂.points 0) :=
    projectedTriangle2D_areaForm_pos T x
  have hsign_T : triangleOrientSign T₂.points = 1 := by
    rw [triangleOrientSign_def, Real.sign_of_pos hpos_area]
  rw [hsign_T, one_smul] at hdecomp
  rw [elementSingleLayerIntegral_def]
  have hcongr : ∫ y in convexHull ℝ (Set.range T₂.points),
      f ((elementPlaneIsometry T x).symm (embedXY y)) *
        helmholtzGreens k x ((elementPlaneIsometry T x).symm (embedXY y)) =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∫ y in convexHull ℝ (Set.range T₂.points),
          f ((elementPlaneIsometry T x).symm (embedXY y)) *
            (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
              (RDist ‖y‖ z : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun
      ((Set.finite_range T₂.points).isCompact_convexHull ℝ).measurableSet fun y _ ↦ ?_
    rw [helmholtzGreens_eq_exp_abs_z_mul k T hx y]
    dsimp only [z]
    ring
  rw [hcongr, hdecomp]
  congr 1

/-! ### 2. Reference-triangle basic integrals I_0', I_x', I_y', I_0, I_x, I_y (Section 3.1) -/

/-- Desingularized zeroth-order basic Helmholtz integral $I_0'$ on a reference triangle
(Eq. (8a)). -/
noncomputable def basicHelmholtzI0' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * (r : ℂ)

/-- Desingularized $x$-moment basic Helmholtz integral $I_x'$ on a reference triangle
(Eq. (8b)). -/
noncomputable def basicHelmholtzIx' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (Real.cos θ : ℂ)

/-- Desingularized $y$-moment basic Helmholtz integral $I_y'$ on a reference triangle
(Eq. (8c)). -/
noncomputable def basicHelmholtzIy' (k s z a b : ℝ) : ℂ :=
  ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
    (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
      (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (Real.sin θ : ℂ)

/-- Zeroth-order basic Helmholtz integral $I_0 = e^{i k |z|} I_0'$ (line 520). -/
noncomputable def basicHelmholtzI0 (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzI0' k s z a b

/-- First-order $x$-moment basic Helmholtz integral $I_x = e^{i k |z|} I_x'$ (line 521). -/
noncomputable def basicHelmholtzIx (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIx' k s z a b

/-- First-order $y$-moment basic Helmholtz integral $I_y = e^{i k |z|} I_y'$ (line 522). -/
noncomputable def basicHelmholtzIy (k s z a b : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIy' k s z a b

lemma basicHelmholtzI0_def (k s z a b : ℝ) : basicHelmholtzI0 k s z a b =
    Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzI0' k s z a b := by rfl
lemma basicHelmholtzIx_def (k s z a b : ℝ) : basicHelmholtzIx k s z a b =
    Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIx' k s z a b := by rfl
lemma basicHelmholtzIy_def (k s z a b : ℝ) : basicHelmholtzIy k s z a b =
    Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * basicHelmholtzIy' k s z a b := by rfl

/-- **Polar evaluation of a positively oriented origin subtriangle** for the zeroth-order
desingularized Helmholtz kernel: the 2D planar integral over `(0, P₁, P₂)` equals
`basicHelmholtzI0' k s z (-φ) (Θ - φ)` (lines 503–533). -/
theorem originSubtriangle_helmholtz_eq_basicHelmholtzI0' (k z : ℝ) (hz : z ≠ 0)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖; let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ; let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]),
      (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
        (RDist ‖y‖ z : ℂ)) =
      basicHelmholtzI0' k s z (-φ) (Θ - φ) := by
  intro r₁ r₂ Θ φ s
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hcont : Continuous (fun r : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
        (RDist r z : ℂ)) := by
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp (continuous_RDist_fst z))
      (fun r ↦ Complex.ofReal_ne_zero.mpr (hR_pos r).ne')
    refine Complex.continuous_exp.comp ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_RDist_fst z).sub continuous_const))
  rw [integral_convexHull_radial_eq_polar hpos hcont.continuousOn, basicHelmholtzI0']
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [Complex.real_smul]
  ring

private lemma continuousOn_helmholtzIntegrand (k z : ℝ) (hz : z ≠ 0)
    (w : EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (⟪y, w⟫_ℝ : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ))) S := by
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  refine Continuous.continuousOn ?_
  refine (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul ?_
  refine Continuous.div ?_
    (Complex.continuous_ofReal.comp ((continuous_RDist_fst z).comp continuous_norm))
    (fun y ↦ Complex.ofReal_ne_zero.mpr (hR_pos ‖y‖).ne')
  exact Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp
      (((continuous_RDist_fst z).comp continuous_norm).sub continuous_const)))

private lemma originSubtriangle_helmholtz_xy_aux (k z : ℝ) (hz : z ≠ 0)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂)
    (w : EuclideanSpace ℝ (Fin 2)) (trig : ℝ → ℝ)
    (htrig : ∀ (r θ : ℝ),
      ⟪polarBasisMap (altPerpUnit P₁ P₂) (altTangentUnit P₁ P₂) (r, θ), w⟫_ℝ = r * trig θ) :
    let r₁ := ‖P₁‖; let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ; let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]),
      (⟪y, w⟫_ℝ : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ)) =
      ∫ θ in (-φ)..(Θ - φ), (∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
          (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (trig θ : ℂ) := by
  intro r₁ r₂ Θ φ s
  have hne := sub_ne_zero_of_areaForm_pos hpos
  have hu := inner_altPerpUnit_self hne
  have hv := inner_altTangentUnit_self hne
  have huv := inner_altPerpUnit_altTangentUnit P₁ P₂
  have hsub := uIcc_refTri_subset_Ioo_of_areaForm_pos hpos
  have h1 : 0 < ‖P₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, stdPlaneOrientation_areaForm_apply] at hpos; simp at hpos
  have hs_pos : 0 < s := refTriPerpDist_pos h1 r₂ Θ
  rw [integral_convexHull_originSubtriangle_eq_polar hpos
    (continuousOn_helmholtzIntegrand k z hz _ _)]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hrbar_nn : 0 ≤ rBarPolar s θ := by
    rw [rBarPolar_def]; exact div_nonneg hs_pos.le (Real.cos_pos_of_mem_Ioo (hsub hθ)).le
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hrbar_nn] at hr
  have hnorm := norm_polarBasisMap hu hv huv hr.1 θ
  rw [htrig r θ, hnorm, Complex.real_smul]; push_cast; ring

/-- **Polar evaluation of a positively oriented origin subtriangle** for the $x$-moment
desingularized Helmholtz kernel (`equ:analysis:ix`, lines 503–540). -/
theorem originSubtriangle_helmholtz_x_eq_basicHelmholtzIx' (k z : ℝ) (hz : z ≠ 0)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖; let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ; let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]),
      (⟪y, altPerpUnit P₁ P₂⟫_ℝ : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ)) =
      basicHelmholtzIx' k s z (-φ) (Θ - φ) := by
  have hne := sub_ne_zero_of_areaForm_pos hpos
  have hu := inner_altPerpUnit_self hne
  have huv := inner_altPerpUnit_altTangentUnit P₁ P₂
  have huv' : ⟪altTangentUnit P₁ P₂, altPerpUnit P₁ P₂⟫_ℝ = 0 := by rw [real_inner_comm]; exact huv
  refine originSubtriangle_helmholtz_xy_aux k z hz hpos _ Real.cos fun r θ ↦ ?_
  rw [polarBasisMap_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hu, huv']; ring

/-- **Polar evaluation of a positively oriented origin subtriangle** for the $y$-moment
desingularized Helmholtz kernel (`equ:analysis:iy`, lines 503–546). -/
theorem originSubtriangle_helmholtz_y_eq_basicHelmholtzIy' (k z : ℝ) (hz : z ≠ 0)
    {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < stdPlaneOrientation.areaForm P₁ P₂) :
    let r₁ := ‖P₁‖; let r₂ := ‖P₂‖
    let Θ := Real.arccos (⟪P₁, P₂⟫_ℝ / (r₁ * r₂))
    let φ := refTriPhi r₁ r₂ Θ; let s := refTriPerpDist r₁ r₂ Θ
    ∫ y in convexHull ℝ (Set.range ![0, P₁, P₂]),
      (⟪y, altTangentUnit P₁ P₂⟫_ℝ : ℂ) *
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) /
          (RDist ‖y‖ z : ℂ)) =
      basicHelmholtzIy' k s z (-φ) (Θ - φ) := by
  have hne := sub_ne_zero_of_areaForm_pos hpos
  have hv := inner_altTangentUnit_self hne
  have huv := inner_altPerpUnit_altTangentUnit P₁ P₂
  refine originSubtriangle_helmholtz_xy_aux k z hz hpos _ Real.sin fun r θ ↦ ?_
  rw [polarBasisMap_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hv, huv]; ring

private lemma hasDerivAt_exp_ik_abs_mul_of_pos {k z : ℝ} {g : ℝ → ℂ} {dg : ℂ} (hz : 0 < z)
    (hd : HasDerivAt g dg z) :
    HasDerivAt (fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((|w| : ℝ) : ℂ)) * g w)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * g z +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dg) z := by
  have hev : (fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((|w| : ℝ) : ℂ)) * g w) =ᶠ[𝓝 z]
      fun w ↦ Complex.exp (Complex.I * (k : ℂ) * (w : ℂ)) * g w := by
    filter_upwards [eventually_gt_nhds hz] with w hw
    rw [abs_of_pos hw]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Complex.I * (k : ℂ) * (w : ℂ))
      (Complex.I * (k : ℂ)) z := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul (Complex.I * (k : ℂ))
  refine ((hd_lin.cexp.mul hd).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_pos hz]; ring

private lemma hasDerivAt_exp_ik_abs_mul_of_neg {k z : ℝ} {g : ℝ → ℂ} {dg : ℂ} (hz : z < 0)
    (hd : HasDerivAt g dg z) :
    HasDerivAt (fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((|w| : ℝ) : ℂ)) * g w)
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * g z +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dg) z := by
  have hev : (fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((|w| : ℝ) : ℂ)) * g w) =ᶠ[𝓝 z]
      fun w ↦ Complex.exp (Complex.I * (k : ℂ) * ((-w : ℝ) : ℂ)) * g w := by
    filter_upwards [eventually_lt_nhds hz] with w hw
    rw [abs_of_neg hw]
  have hd_lin : HasDerivAt (fun w : ℝ ↦ Complex.I * (k : ℂ) * ((-w : ℝ) : ℂ))
      (-Complex.I * (k : ℂ)) z := by
    have hneg : HasDerivAt (fun w : ℝ ↦ ((-w : ℝ) : ℂ)) (-1 : ℂ) z := by
      simpa using (hasDerivAt_neg z).ofReal_comp
    simpa [mul_neg, neg_mul] using hneg.const_mul (Complex.I * (k : ℂ))
  refine ((hd_lin.cexp.mul hd).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [abs_of_neg hz]; ring

/-- **Normal derivative product rule** for $I_0(z) = e^{i k |z|} I_0'(z)$ when $z > 0$
(line 553, upper sign): $\frac{\partial I_0}{\partial z} = i k e^{i k |z|} I_0' +
e^{i k |z|} \frac{\partial I_0'}{\partial z}$. -/
theorem hasDerivAt_basicHelmholtzI0_of_pos {k s z a b : ℝ} {dI0' : ℂ} (hz : 0 < z)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzI0' k s w a b) dI0' z) :
    HasDerivAt (fun w ↦ basicHelmholtzI0 k s w a b)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzI0' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dI0') z :=
  hasDerivAt_exp_ik_abs_mul_of_pos hz hd

/-- **Normal derivative product rule** for $I_0(z) = e^{i k |z|} I_0'(z)$ when $z < 0$
(line 553, lower sign): $\frac{\partial I_0}{\partial z} = -i k e^{i k |z|} I_0' +
e^{i k |z|} \frac{\partial I_0'}{\partial z}$. -/
theorem hasDerivAt_basicHelmholtzI0_of_neg {k s z a b : ℝ} {dI0' : ℂ} (hz : z < 0)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzI0' k s w a b) dI0' z) :
    HasDerivAt (fun w ↦ basicHelmholtzI0 k s w a b)
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzI0' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dI0') z :=
  hasDerivAt_exp_ik_abs_mul_of_neg hz hd

/-- **Normal derivative product rule** for $I_x(z) = e^{i k |z|} I_x'(z)$ when $z > 0$
(line 553, upper sign). -/
theorem hasDerivAt_basicHelmholtzIx_of_pos {k s z a b : ℝ} {dIx' : ℂ} (hz : 0 < z)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzIx' k s w a b) dIx' z) :
    HasDerivAt (fun w ↦ basicHelmholtzIx k s w a b)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzIx' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dIx') z :=
  hasDerivAt_exp_ik_abs_mul_of_pos hz hd

/-- **Normal derivative product rule** for $I_x(z) = e^{i k |z|} I_x'(z)$ when $z < 0$
(line 553, lower sign). -/
theorem hasDerivAt_basicHelmholtzIx_of_neg {k s z a b : ℝ} {dIx' : ℂ} (hz : z < 0)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzIx' k s w a b) dIx' z) :
    HasDerivAt (fun w ↦ basicHelmholtzIx k s w a b)
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzIx' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dIx') z :=
  hasDerivAt_exp_ik_abs_mul_of_neg hz hd

/-- **Normal derivative product rule** for $I_y(z) = e^{i k |z|} I_y'(z)$ when $z > 0$
(line 553, upper sign). -/
theorem hasDerivAt_basicHelmholtzIy_of_pos {k s z a b : ℝ} {dIy' : ℂ} (hz : 0 < z)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzIy' k s w a b) dIy' z) :
    HasDerivAt (fun w ↦ basicHelmholtzIy k s w a b)
      (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzIy' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dIy') z :=
  hasDerivAt_exp_ik_abs_mul_of_pos hz hd

/-- **Normal derivative product rule** for $I_y(z) = e^{i k |z|} I_y'(z)$ when $z < 0$
(line 553, lower sign). -/
theorem hasDerivAt_basicHelmholtzIy_of_neg {k s z a b : ℝ} {dIy' : ℂ} (hz : z < 0)
    (hd : HasDerivAt (fun w ↦ basicHelmholtzIy' k s w a b) dIy' z) :
    HasDerivAt (fun w ↦ basicHelmholtzIy k s w a b)
      (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) *
          basicHelmholtzIy' k s z a b +
        Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) * dIy') z :=
  hasDerivAt_exp_ik_abs_mul_of_neg hz hd

/-! ### 3. Polynomial series approximations and exact z-derivatives (Eqs. (10a)–(10c)) -/

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,0}$ to $I_0'$ (Eq. (10a)). -/
noncomputable def polyApproxI0' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelK0 k s z a b q : ℂ)

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,x}$ to $I_x'$ (Eq. (10b)). -/
noncomputable def polyApproxIx' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelKx k s z a b q : ℂ)

/-- $Q$-term polynomial approximation $\sum_{q=0}^Q e_q K_{q,y}$ to $I_y'$ (Eq. (10c)). -/
noncomputable def polyApproxIy' (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (Q + 1), e q * (kernelKy k s z a b q : ℂ)

lemma polyApproxI0'_def (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) :
    polyApproxI0' e k s z a b Q =
      ∑ q ∈ Finset.range (Q + 1), e q * (kernelK0 k s z a b q : ℂ) := by rfl
lemma polyApproxIx'_def (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) :
    polyApproxIx' e k s z a b Q =
      ∑ q ∈ Finset.range (Q + 1), e q * (kernelKx k s z a b q : ℂ) := by rfl
lemma polyApproxIy'_def (e : ℕ → ℂ) (k s z a b : ℝ) (Q : ℕ) :
    polyApproxIy' e k s z a b Q =
      ∑ q ∈ Finset.range (Q + 1), e q * (kernelKy k s z a b q : ℂ) := by rfl

/-- Exact $z$-derivative of `polyApproxI0'` for $z > 0$ via Eq. (17)
(`hasDerivAt_kernelK0_of_pos`). -/
theorem hasDerivAt_polyApproxI0'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxI0' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-(k * slantHeightS s z) ^ q *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ) : ℝ) : ℂ)) z := by
  unfold polyApproxI0'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact (hasDerivAt_kernelK0_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)

/-- Exact $z$-derivative of `polyApproxI0'` for $z < 0$ via Eq. (17)
(`hasDerivAt_kernelK0_of_neg`). -/
theorem hasDerivAt_polyApproxI0'_of_neg (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxI0' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q *
          ∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ) : ℝ) : ℂ)) z := by
  unfold polyApproxI0'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact (hasDerivAt_kernelK0_of_neg hs hz ha hb k q).ofReal_comp.const_mul (e q)

/-- Exact $z$-derivative of `polyApproxIx'` for $z > 0$ via Eq. (18)
(`hasDerivAt_kernelKx_of_pos`). -/
theorem hasDerivAt_polyApproxIx'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIx' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) +
          (2 / (q + 2 : ℝ)) * angularICos k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularICos k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIx'
  rw [abs_of_pos hz]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKx_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by congr 1; exact congrArg Complex.ofReal (by ring))

/-- Exact $z$-derivative of `polyApproxIy'` for $z > 0$ via Eq. (19)
(`hasDerivAt_kernelKy_of_pos`). -/
theorem hasDerivAt_polyApproxIy'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIy' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((-s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) +
          (2 / (q + 2 : ℝ)) * angularISin k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularISin k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIy'
  rw [abs_of_pos hz]
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKy_of_pos hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by congr 1; exact congrArg Complex.ofReal (by ring))

private lemma hasDerivAt_deriv_polyApproxI0'_aux (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z ≠ 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    let d := ∑ q ∈ Finset.range (Q + 1), e q *
      (((k * slantHeightS s z) ^ q / slantHeightS s z *
        (alphaParam s z *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
          (q + 1 : ℝ) *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2)) : ℝ) : ℂ)
    HasDerivAt (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w) d z := by
  have hk_deriv : ∀ w : ℝ, w ≠ 0 → ∀ q : ℕ, HasDerivAt (fun u ↦ kernelK0 k s u a b q)
      ((if 0 < w then -1 else 1) * (k * slantHeightS s w) ^ q *
        ∫ θ in a..b, (secDeltaRatio (alphaParam s w) θ - alphaParam s w) ^ (q + 1) *
          (Real.cos θ / deltaFactor (alphaParam s w) θ)) w := fun w hw q ↦ by
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · simpa [not_lt.mpr hneg.le] using hasDerivAt_kernelK0_of_neg hs hneg ha hb k q
    · simpa [hpos] using hasDerivAt_kernelK0_of_pos hs hpos ha hb k q
  have hev : (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w) =ᶠ[𝓝 z]
      fun w ↦ ∑ q ∈ Finset.range (Q + 1), e q *
        ((deriv (fun u ↦ kernelK0 k s u a b q) w : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    unfold polyApproxI0'
    rw [deriv_fun_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hd_real := hk_deriv w hw q
      rw [((hd_real.ofReal_comp).const_mul (e q)).deriv, hd_real.deriv]
    · intro q _
      exact ((hk_deriv w hw q).ofReal_comp.const_mul (e q)).differentiableAt
  refine (HasDerivAt.fun_sum fun q _ ↦ ?_).congr_of_eventuallyEq hev
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · exact (hasDerivAt_deriv_kernelK0_of_neg hs hneg ha hb k q).ofReal_comp.const_mul (e q)
  · exact (hasDerivAt_deriv_kernelK0_of_pos hs hpos ha hb k q).ofReal_comp.const_mul (e q)

/-- Exact second $z$-derivative (Burton–Miller hypersingular kernel, Eq. (20)) of
`polyApproxI0'` for $z > 0$ via `hasDerivAt_deriv_kernelK0_of_pos`. -/
theorem hasDerivAt_deriv_polyApproxI0'_of_pos (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : 0 < z)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w)
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q / slantHeightS s z *
          (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
            (q + 1 : ℝ) *
              (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
                (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2)) : ℝ) : ℂ)) z :=
  hasDerivAt_deriv_polyApproxI0'_aux e hs hz.ne' ha hb Q

/-- Exact $z$-derivative of `polyApproxIx'` for $z < 0$ via Eq. (18) (`equ:analysis:dk:x`,
`hasDerivAt_kernelKx_of_neg`). -/
theorem hasDerivAt_polyApproxIx'_of_neg (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIx' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.cos θ / deltaFactor (alphaParam s z) θ)) -
          (2 / (q + 2 : ℝ)) * angularICos k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularICos k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIx'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKx_of_neg hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by push_cast; ring)

/-- Exact $z$-derivative of `polyApproxIy'` for $z < 0$ via Eq. (19) (`equ:terms:dz:1`,
`hasDerivAt_kernelKy_of_neg`). -/
theorem hasDerivAt_polyApproxIy'_of_neg (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ polyApproxIy' e k s w a b Q)
      (∑ q ∈ Finset.range (Q + 1), e q *
        ((s * (k * slantHeightS s z) ^ q * ((q + 1 : ℝ) / (q + 2 : ℝ)) *
          (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
            (Real.sin θ / deltaFactor (alphaParam s z) θ)) -
          (2 / (q + 2 : ℝ)) * angularISin k s z a b q +
          (2 * |z| / (q + 2 : ℝ)) * deriv (fun w ↦ angularISin k s w a b q) z : ℝ) : ℂ)) z := by
  unfold polyApproxIy'
  refine HasDerivAt.fun_sum fun q _ ↦ ?_
  exact ((hasDerivAt_kernelKy_of_neg hs hz ha hb k q).ofReal_comp.const_mul (e q)).congr_deriv
    (by push_cast; ring)

/-- Exact second $z$-derivative (Burton–Miller hypersingular kernel, Eq. (20),
`equ:analysis:d2k:0`) of `polyApproxI0'` for $z < 0$ via `hasDerivAt_deriv_kernelK0_of_neg`. -/
theorem hasDerivAt_deriv_polyApproxI0'_of_neg (e : ℕ → ℂ) {k s z a b : ℝ}
    (hs : 0 < s) (hz : z < 0)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) (Q : ℕ) :
    HasDerivAt (fun w ↦ deriv (fun u ↦ polyApproxI0' e k s u a b Q) w)
      (∑ q ∈ Finset.range (Q + 1), e q *
        (((k * slantHeightS s z) ^ q / slantHeightS s z *
          (alphaParam s z *
            (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
              (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 3) +
            (q + 1 : ℝ) *
              (∫ θ in a..b, (secDeltaRatio (alphaParam s z) θ - alphaParam s z) ^ (q + 1) *
                (Real.cos θ / deltaFactor (alphaParam s z) θ) ^ 2)) : ℝ) : ℂ)) z :=
  hasDerivAt_deriv_polyApproxI0'_aux e hs hz.ne ha hb Q

/-! ### 4. Exponential polynomial approximation error bounds on $I_0', I_x', I_y'$ (Section 3.3) -/

private lemma continuousOn_RBarPolar_sub_abs {s z a b : ℝ} (hs : 0 < s)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ContinuousOn (fun θ : ℝ ↦ RBarPolar s z θ - |z|) (Icc a b) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hrbar : ContinuousOn (rBarPolar s) (Icc a b) := by
    rw [show rBarPolar s = fun θ ↦ s / Real.cos θ from funext (rBarPolar_def s)]
    exact continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have heq : EqOn (fun ψ : ℝ ↦ RBarPolar s z ψ) (fun ψ : ℝ ↦ RDist (rBarPolar s ψ) z) (Icc a b) :=
    fun ψ hψ ↦ RBarPolar_eq_RDist hs z (hsub hψ)
  have hRBar : ContinuousOn (fun θ : ℝ ↦ RBarPolar s z θ) (Icc a b) := fun θ hθ ↦
    ((continuous_RDist_fst z).continuousOn.comp hrbar (Set.mapsTo_univ _ _) θ hθ).congr
      heq (heq hθ)
  exact hRBar.sub continuousOn_const

private lemma exists_taylor_exp_M_of_Icc {k s z a b : ℝ} (hk : 0 ≤ k) (hs : 0 < s)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    ∃ M : ℝ, ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_RBarPolar_sub_abs hs ha hb)
  exact ⟨max 0 (k * B), fun θ hθ ↦
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB θ hθ)) hk).trans (le_max_right _ _)⟩

private lemma norm_exp_sub_poly_at_r_le {e : ℕ → ℂ} {k s z M ε_exp θ r : ℝ} {Q : ℕ}
    (hk : 0 ≤ k) (hs : 0 < s) (hθ : θ ∈ Ioo (-(π / 2)) (π / 2))
    (hr : r ∈ Ι (0 : ℝ) (rBarPolar s θ))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q‖ ≤ ε_exp := by
  have hrbar_nn : 0 ≤ rBarPolar s θ := by
    rw [rBarPolar_def]; exact div_nonneg hs.le (Real.cos_pos_of_mem_Ioo hθ).le
  rw [Set.uIoc_of_le hrbar_nn] at hr
  have hr0 : 0 ≤ r := hr.1.le
  have hR_ge : |z| ≤ RDist r z := by
    rw [RDist_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hR_le : RDist r z ≤ RBarPolar s z θ := by
    rw [RBarPolar_eq_RDist hs z hθ, RDist_def, RDist_def]
    exact Real.sqrt_le_sqrt (by nlinarith [hr.2])
  have hx_mem : k * (RDist r z - |z|) ∈ Icc (0 : ℝ) M :=
    ⟨mul_nonneg hk (sub_nonneg.mpr hR_ge),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hR_le |z|) hk).trans hM⟩
  have harg_eq : Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ) =
      Complex.I * ((k * (RDist r z - |z|) : ℝ) : ℂ) := by push_cast; ring
  rw [harg_eq]
  exact hexp (k * (RDist r z - |z|)) hx_mem

private lemma radial_int_r_div_RDist {s z θ : ℝ} (hs : 0 < s) (hz : z ≠ 0)
    (hθ : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    ∫ r in (0 : ℝ)..(rBarPolar s θ), r / RDist r z = RBarPolar s z θ - |z| := by
  have h0 := innerRadialK0_eq hz 1 (rBarPolar s θ) 0
  rw [innerRadialK0_def] at h0
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_add, div_one, pow_one] at h0
  rw [h0, RBarPolar_eq_RDist hs z hθ]

private lemma continuous_polyApprox_term (e : ℕ → ℂ) (k z : ℝ) (q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ)) := by
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  exact (continuous_const.mul
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_RDist_fst z).sub continuous_const))).pow q)).mul
    (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_RDist_fst z) fun r ↦ (hR_pos r).ne'))

private lemma continuous_polyApprox_sum (e : ℕ → ℂ) (k z : ℝ) (Q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      ∑ q ∈ Finset.range Q,
        e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ)) := by
  induction Q with
  | zero => simp [continuous_const]
  | succ Q ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuous_polyApprox_term e k z Q hz)

/-- **Uniform error bound for $I_0'$ under any polynomial exponential approximation**
$\sum_{q=0}^Q e_q x^q$ (`equ:analysis:i0:1` & `sec:analysis:exp`): if
$\|e^{i x} - \sum_{q=0}^Q e_q x^q\| \le \varepsilon_{\exp}$ on $[0, M]$ and
$k(\overline{R}(\theta) - |z|) \le M$ for all $\theta \in [a, b]$, then
$\|I_0' - \sum_{q=0}^Q e_q K_{q,0}\| \le \varepsilon_{\exp}
\int_a^b (\overline{R}(\theta) - |z|)\,d\theta$. -/
theorem norm_basicHelmholtzI0'_sub_polyApprox_le
    {e : ℕ → ℂ} {k s z a b M ε_exp : ℝ} {Q : ℕ}
    (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖basicHelmholtzI0' k s z a b - polyApproxI0' e k s z a b Q‖ ≤
      ε_exp * ∫ θ in a..b, (RBarPolar s z θ - |z|) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hrbar_nn : ∀ θ ∈ Icc a b, 0 ≤ rBarPolar s θ := fun θ hθ ↦ by
    rw [rBarPolar_def]; exact div_nonneg hs.le (Real.cos_pos_of_mem_Ioo (hsub hθ)).le
  have hrbar_contOn : ContinuousOn (rBarPolar s) (Icc a b) := by
    rw [show rBarPolar s = fun θ ↦ s / Real.cos θ from funext (rBarPolar_def s)]
    exact continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hcont_lhs : Continuous (fun r : ℝ ↦
      (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
        (RDist r z : ℂ)) * (r : ℂ)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_RDist_fst z).sub continuous_const)))).div
      (Complex.continuous_ofReal.comp (continuous_RDist_fst z))
      fun r ↦ Complex.ofReal_ne_zero.mpr (hR_pos r).ne').mul Complex.continuous_ofReal
  have hcont_rhs : Continuous (fun r : ℝ ↦
      (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
        ((r / RDist r z : ℝ) : ℂ)) := by
    simpa [Finset.sum_mul] using continuous_polyApprox_sum e k z (Q + 1) hz
  have hexp_diff : basicHelmholtzI0' k s z a b - polyApproxI0' e k s z a b Q =
      ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r / RDist r z : ℝ) : ℂ) := by
    rw [basicHelmholtzI0', polyApproxI0']
    simp only [kernelK0_def, innerRadialK0_def]
    have hsum_int :
        ∑ q ∈ Finset.range (Q + 1), e q *
          ((∫ θ in a..b, k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r / RDist r z) : ℝ) : ℂ) =
        ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
          (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
            ((r / RDist r z : ℝ) : ℂ) := by
      have hterm : ∀ q ∈ Finset.range (Q + 1),
          e q * ((∫ θ in a..b, k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r / RDist r z) : ℝ) : ℂ) =
          ∫ θ in a..b, ∫ r in (0 : ℝ)..(rBarPolar s θ),
            e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r / RDist r z : ℝ) : ℂ) := by
        intro q _
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← intervalIntegral.integral_finsetSum]
        · refine intervalIntegral.integral_congr fun r _ ↦ ?_; rw [Finset.sum_mul]
        · intro q _
          exact (continuous_polyApprox_term e k z q hz).intervalIntegrable 0 (rBarPolar s θ)
      · intro q _
        exact (Continuous.comp_continuousOn
          (intervalIntegral.continuous_primitive (μ := volume)
            (fun a₀ b₀ ↦ (continuous_polyApprox_term e k z q hz).intervalIntegrable a₀ b₀) 0)
          hrbar_contOn).intervalIntegrable_of_Icc hab
    rw [hsum_int, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp only [Complex.ofReal_div]; ring
      · exact hcont_lhs.intervalIntegrable 0 (rBarPolar s θ)
      · exact hcont_rhs.intervalIntegrable 0 (rBarPolar s θ)
    · exact (Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_lhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).intervalIntegrable_of_Icc hab
    · exact (Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_rhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).intervalIntegrable_of_Icc hab
  rw [hexp_diff]
  have hinner_bound : ∀ θ ∈ Icc a b,
      ‖∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r / RDist r z : ℝ) : ℂ)‖ ≤
      ε_exp * (RBarPolar s z θ - |z|) := by
    intro θ hθ
    rw [← radial_int_r_div_RDist hs hz (hsub hθ), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (hrbar_nn θ hθ) ?_ ?_
    · filter_upwards with r hr
      have hexp_r := norm_exp_sub_poly_at_r_le hk hs (hsub hθ)
        ((Set.uIoc_of_le (hrbar_nn θ hθ)).symm ▸ hr) hexp (hM θ hθ)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr.1.le (hR_pos r).le)]
      exact mul_le_mul_of_nonneg_right hexp_r (div_nonneg hr.1.le (hR_pos r).le)
    · exact ((continuous_id.div (continuous_RDist_fst z)
        fun r ↦ (hR_pos r).ne').const_mul ε_exp).intervalIntegrable 0 (rBarPolar s θ)
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ fun θ hθ ↦ hinner_bound θ (Ioc_subset_Icc_self hθ)) ?_).trans_eq ?_
  · exact (continuousOn_const.mul
      (continuousOn_RBarPolar_sub_abs hs ha hb)).intervalIntegrable_of_Icc hab
  · rw [intervalIntegral.integral_const_mul]

private lemma continuous_polyApprox_xy_term (e : ℕ → ℂ) (k z : ℝ) (q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r ^ 2 / RDist r z : ℝ) : ℂ)) := by
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  exact (continuous_const.mul
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul ((continuous_RDist_fst z).sub continuous_const))).pow q)).mul
    (Complex.continuous_ofReal.comp
      ((continuous_pow 2).div (continuous_RDist_fst z) fun r ↦ (hR_pos r).ne'))

private lemma continuous_polyApprox_xy_sum (e : ℕ → ℂ) (k z : ℝ) (Q : ℕ) (hz : z ≠ 0) :
    Continuous (fun r : ℝ ↦
      ∑ q ∈ Finset.range Q,
        e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q * ((r ^ 2 / RDist r z : ℝ) : ℂ)) := by
  induction Q with
  | zero => simp [continuous_const]
  | succ Q ih =>
      simp only [Finset.sum_range_succ]; exact ih.add (continuous_polyApprox_xy_term e k z Q hz)

private lemma norm_basicHelmholtzIxy'_sub_polyApprox_le
    {e : ℕ → ℂ} {k s z a b M ε_exp : ℝ} {Q : ℕ}
    {trig bound : ℝ → ℝ} (htrig_cont : Continuous trig)
    (hbound_cont : ContinuousOn bound (Icc a b))
    (hbound_le : ∀ θ ∈ Icc a b, rBarPolar s θ * |trig θ| ≤ bound θ)
    (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖(∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
          (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (trig θ : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), e q *
        ((∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * trig θ : ℝ) : ℂ)‖ ≤
      ε_exp * ∫ θ in a..b, bound θ * (RBarPolar s z θ - |z|) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
  have hrbar_nn : ∀ θ ∈ Icc a b, 0 ≤ rBarPolar s θ := fun θ hθ ↦ by
    rw [rBarPolar_def]; exact div_nonneg hs.le (Real.cos_pos_of_mem_Ioo (hsub hθ)).le
  have hrbar_contOn : ContinuousOn (rBarPolar s) (Icc a b) := by
    rw [show rBarPolar s = fun θ ↦ s / Real.cos θ from funext (rBarPolar_def s)]
    exact continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  have hcont_lhs : Continuous (fun r : ℝ ↦
      (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
        (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        ((continuous_RDist_fst z).sub continuous_const)))).div
      (Complex.continuous_ofReal.comp (continuous_RDist_fst z))
      fun r ↦ Complex.ofReal_ne_zero.mpr (hR_pos r).ne').mul (Complex.continuous_ofReal.pow 2)
  have hcont_rhs : Continuous (fun r : ℝ ↦
      (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
        ((r ^ 2 / RDist r z : ℝ) : ℂ)) := by
    simpa [Finset.sum_mul] using continuous_polyApprox_xy_sum e k z (Q + 1) hz
  have hexp_diff :
      (∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) /
          (RDist r z : ℂ)) * ((r : ℂ) ^ 2)) * (trig θ : ℂ)) -
      ∑ q ∈ Finset.range (Q + 1), e q *
        ((∫ θ in a..b, innerRadialKxy k z (rBarPolar s θ) q * trig θ : ℝ) : ℂ) =
      ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r ^ 2 / RDist r z : ℝ) : ℂ)) * (trig θ : ℂ) := by
    simp only [innerRadialKxy_def]
    have hsum_int :
        ∑ q ∈ Finset.range (Q + 1), e q *
          ((∫ θ in a..b, (k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z)) * trig θ : ℝ) : ℂ) =
        ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
          (∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
            ((r ^ 2 / RDist r z : ℝ) : ℂ)) * (trig θ : ℂ) := by
      have hterm : ∀ q ∈ Finset.range (Q + 1),
          e q * ((∫ θ in a..b, (k ^ q * ∫ r in (0 : ℝ)..(rBarPolar s θ),
            (RDist r z - |z|) ^ q * (r ^ 2 / RDist r z)) * trig θ : ℝ) : ℂ) =
          ∫ θ in a..b, (∫ r in (0 : ℝ)..(rBarPolar s θ),
            e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q *
              ((r ^ 2 / RDist r z : ℝ) : ℂ)) * (trig θ : ℂ) := by
        intro q _
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
          ← mul_assoc (e q), ← intervalIntegral.integral_const_mul]
        refine congrArg (· * (trig θ : ℂ)) (intervalIntegral.integral_congr fun r _ ↦ ?_)
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← Finset.sum_mul, ← intervalIntegral.integral_finsetSum]
        · refine congrArg (· * (trig θ : ℂ)) ?_
          refine intervalIntegral.integral_congr fun r _ ↦ ?_; rw [Finset.sum_mul]
        · intro q _
          exact (continuous_polyApprox_xy_term e k z q hz).intervalIntegrable 0 (rBarPolar s θ)
      · intro q _
        exact ((Continuous.comp_continuousOn
          (intervalIntegral.continuous_primitive (μ := volume)
            (fun a₀ b₀ ↦ (continuous_polyApprox_xy_term e k z q hz).intervalIntegrable a₀ b₀) 0)
          hrbar_contOn).mul
          (Complex.continuous_ofReal.comp htrig_cont).continuousOn).intervalIntegrable_of_Icc hab
    rw [hsum_int, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [← sub_mul, ← intervalIntegral.integral_sub]
      · refine congrArg (· * (trig θ : ℂ)) ?_
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        simp only [Complex.ofReal_div, Complex.ofReal_pow]; ring
      · exact hcont_lhs.intervalIntegrable 0 (rBarPolar s θ)
      · exact hcont_rhs.intervalIntegrable 0 (rBarPolar s θ)
    · exact ((Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_lhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).mul
        (Complex.continuous_ofReal.comp htrig_cont).continuousOn).intervalIntegrable_of_Icc hab
    · exact ((Continuous.comp_continuousOn
        (intervalIntegral.continuous_primitive (μ := volume)
          (fun a₀ b₀ ↦ hcont_rhs.intervalIntegrable a₀ b₀) 0)
        hrbar_contOn).mul
        (Complex.continuous_ofReal.comp htrig_cont).continuousOn).intervalIntegrable_of_Icc hab
  rw [hexp_diff]
  have hinner_bound : ∀ θ ∈ Icc a b,
      ‖(∫ r in (0 : ℝ)..(rBarPolar s θ),
        (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
          ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
          ((r ^ 2 / RDist r z : ℝ) : ℂ)) * (trig θ : ℂ)‖ ≤
      ε_exp * (bound θ * (RBarPolar s z θ - |z|)) := by
    intro θ hθ
    have hε_nn : 0 ≤ ε_exp := (norm_nonneg _).trans (hexp 0 ⟨le_rfl, by
      have h0 := (mul_le_mul_of_nonneg_left (sub_nonneg.mpr <| by
        rw [RBarPolar_eq_RDist hs z (hsub hθ), RDist_def, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)) hk).trans (hM θ hθ)
      simpa using h0⟩)
    have hbound1 :
        ‖∫ r in (0 : ℝ)..(rBarPolar s θ),
          (Complex.exp (Complex.I * (k : ℂ) * ((RDist r z - |z| : ℝ) : ℂ)) -
            ∑ q ∈ Finset.range (Q + 1), e q * ((k * (RDist r z - |z|) : ℝ) : ℂ) ^ q) *
            ((r ^ 2 / RDist r z : ℝ) : ℂ)‖ ≤
        ∫ r in (0 : ℝ)..(rBarPolar s θ), ε_exp * rBarPolar s θ * (r / RDist r z) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (hrbar_nn θ hθ) ?_ ?_
      · filter_upwards with r hr
        have hexp_r := norm_exp_sub_poly_at_r_le hk hs (hsub hθ)
          ((Set.uIoc_of_le (hrbar_nn θ hθ)).symm ▸ hr) hexp (hM θ hθ)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (sq_nonneg r) (hR_pos r).le)]
        calc _ ≤ ε_exp * (r ^ 2 / RDist r z) :=
              mul_le_mul_of_nonneg_right hexp_r (div_nonneg (sq_nonneg r) (hR_pos r).le)
          _ = (ε_exp * r) * (r / RDist r z) := by ring
          _ ≤ (ε_exp * rBarPolar s θ) * (r / RDist r z) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hε_nn)
                (div_nonneg hr.1.le (hR_pos r).le)
      · exact ((continuous_id.div (continuous_RDist_fst z)
          fun r ↦ (hR_pos r).ne').const_mul (ε_exp * rBarPolar s θ)).intervalIntegrable
          0 (rBarPolar s θ)
    have hrad_val := radial_int_r_div_RDist hs hz (hsub hθ)
    have hR_ge : 0 ≤ RBarPolar s z θ - |z| := by
      rw [RBarPolar_eq_RDist hs z (hsub hθ), RDist_def, ← Real.sqrt_sq_eq_abs]
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖_‖ * |trig θ|
        ≤ (∫ r in (0 : ℝ)..(rBarPolar s θ), ε_exp * rBarPolar s θ * (r / RDist r z)) * |trig θ| :=
          mul_le_mul_of_nonneg_right hbound1 (abs_nonneg _)
      _ = ε_exp * ((rBarPolar s θ * |trig θ|) * (RBarPolar s z θ - |z|)) := by
          rw [intervalIntegral.integral_const_mul, hrad_val]; ring
      _ ≤ ε_exp * (bound θ * (RBarPolar s z θ - |z|)) := by
          gcongr; exact hbound_le θ hθ
  refine (intervalIntegral.norm_integral_le_of_norm_le hab
    (ae_of_all _ fun θ hθ ↦ hinner_bound θ (Ioc_subset_Icc_self hθ)) ?_).trans_eq ?_
  · exact (continuousOn_const.mul
      (hbound_cont.mul (continuousOn_RBarPolar_sub_abs hs ha hb))).intervalIntegrable_of_Icc hab
  · rw [intervalIntegral.integral_const_mul]

/-- **Uniform error bound for $I_x'$ under any polynomial exponential approximation**
$\sum_{q=0}^Q e_q x^q$ (Eq. (10b) `equ:analysis:ix:1` & Section 3.3 `sec:analysis:exp`):
if $\|e^{i x} - \sum_{q=0}^Q e_q x^q\| \le \varepsilon_{\exp}$ on $[0, M]$ and
$k(\overline{R}(\theta) - |z|) \le M$ for all $\theta \in [a, b]$, then
$\|I_x' - \sum_{q=0}^Q e_q K_{q,x}\| \le
\varepsilon_{\exp} s \int_a^b (\overline{R}(\theta) - |z|)\,d\theta$. -/
theorem norm_basicHelmholtzIx'_sub_polyApprox_le
    {e : ℕ → ℂ} {k s z a b M ε_exp : ℝ} {Q : ℕ}
    (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖basicHelmholtzIx' k s z a b - polyApproxIx' e k s z a b Q‖ ≤
      ε_exp * s * ∫ θ in a..b, (RBarPolar s z θ - |z|) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  unfold basicHelmholtzIx' polyApproxIx'; simp only [kernelKx_def]
  refine (norm_basicHelmholtzIxy'_sub_polyApprox_le Real.continuous_cos
    (continuousOn_const (c := s)) (fun θ hθ ↦ ?_) hk hs hz hab ha hb hexp hM).trans_eq ?_
  · have hcos := Real.cos_pos_of_mem_Ioo (hsub hθ)
    rw [rBarPolar_def, abs_of_pos hcos, div_mul_cancel₀ _ hcos.ne']
  · rw [intervalIntegral.integral_const_mul, mul_assoc]

/-- **Uniform error bound for $I_y'$ under any polynomial exponential approximation**
$\sum_{q=0}^Q e_q x^q$ (Eq. (10c) `equ:analysis:iy:1` & Section 3.3 `sec:analysis:exp`):
if $\|e^{i x} - \sum_{q=0}^Q e_q x^q\| \le \varepsilon_{\exp}$ on $[0, M]$ and
$k(\overline{R}(\theta) - |z|) \le M$ for all $\theta \in [a, b]$, then
$\|I_y' - \sum_{q=0}^Q e_q K_{q,y}\| \le \varepsilon_{\exp}
\int_a^b \overline{r}(\theta)(\overline{R}(\theta) - |z|)\,d\theta$. -/
theorem norm_basicHelmholtzIy'_sub_polyApprox_le
    {e : ℕ → ℂ} {k s z a b M ε_exp : ℝ} {Q : ℕ}
    (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2))
    (hexp : ∀ x ∈ Icc (0 : ℝ) M,
      ‖Complex.exp (Complex.I * (x : ℂ)) -
        ∑ q ∈ Finset.range (Q + 1), e q * (x : ℂ) ^ q‖ ≤ ε_exp)
    (hM : ∀ θ ∈ Icc a b, k * (RBarPolar s z θ - |z|) ≤ M) :
    ‖basicHelmholtzIy' k s z a b - polyApproxIy' e k s z a b Q‖ ≤
      ε_exp * ∫ θ in a..b, rBarPolar s θ * (RBarPolar s z θ - |z|) := by
  have hsub : Icc a b ⊆ Ioo (-(π / 2)) (π / 2) := fun θ hθ ↦
    ⟨lt_of_lt_of_le ha.1 hθ.1, lt_of_le_of_lt hθ.2 hb.2⟩
  have hrbar_contOn : ContinuousOn (rBarPolar s) (Icc a b) := by
    rw [show rBarPolar s = fun θ ↦ s / Real.cos θ from funext (rBarPolar_def s)]
    exact continuousOn_const.div Real.continuous_cos.continuousOn fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  unfold basicHelmholtzIy' polyApproxIy'; simp only [kernelKy_def]
  refine norm_basicHelmholtzIxy'_sub_polyApprox_le Real.continuous_sin hrbar_contOn
    (fun θ hθ ↦ ?_) hk hs hz hab ha hb hexp hM
  have hrbar_nn : 0 ≤ rBarPolar s θ := by
    rw [rBarPolar_def]; exact div_nonneg hs.le (Real.cos_pos_of_mem_Ioo (hsub hθ)).le
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hrbar_nn).trans_eq (mul_one _)

/-- Convergence of the Taylor-series polynomial approximation `polyApproxI0' taylorExpCoeff`
to `basicHelmholtzI0'` as $Q \to \infty$ (Section 3.1 & Section 3.3). -/
theorem tendsto_polyApproxI0'_taylor
    {k s z a b : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    Tendsto (fun Q : ℕ ↦ polyApproxI0' taylorExpCoeff k s z a b Q)
      atTop (nhds (basicHelmholtzI0' k s z a b)) := by
  obtain ⟨M, hM⟩ := exists_taylor_exp_M_of_Icc (z := z) hk hs ha hb
  set C_int : ℝ := ∫ θ in a..b, (RBarPolar s z θ - |z|)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun Q ↦ ?_) (by simpa using (tendsto_taylorExp_bound_atTop M).mul_const C_int))
  rw [norm_sub_rev]
  exact norm_basicHelmholtzI0'_sub_polyApprox_le hk hs hz hab ha hb
    (fun _ hx ↦ norm_cexp_sub_taylorExp_le hx.1 hx.2 Q) hM

/-- Convergence of the Taylor-series polynomial approximation `polyApproxIx' taylorExpCoeff`
to `basicHelmholtzIx'` as $Q \to \infty$ (Section 3.1 & Section 3.3). -/
theorem tendsto_polyApproxIx'_taylor
    {k s z a b : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    Tendsto (fun Q : ℕ ↦ polyApproxIx' taylorExpCoeff k s z a b Q)
      atTop (nhds (basicHelmholtzIx' k s z a b)) := by
  obtain ⟨M, hM⟩ := exists_taylor_exp_M_of_Icc (z := z) hk hs ha hb
  set C_int : ℝ := s * ∫ θ in a..b, (RBarPolar s z θ - |z|)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun Q ↦ ?_) (by simpa using (tendsto_taylorExp_bound_atTop M).mul_const C_int))
  rw [norm_sub_rev]
  exact (norm_basicHelmholtzIx'_sub_polyApprox_le hk hs hz hab ha hb
    (fun _ hx ↦ norm_cexp_sub_taylorExp_le hx.1 hx.2 Q) hM).trans_eq (by dsimp only [C_int]; ring)

/-- Convergence of the Taylor-series polynomial approximation `polyApproxIy' taylorExpCoeff`
to `basicHelmholtzIy'` as $Q \to \infty$ (Section 3.1 & Section 3.3). -/
theorem tendsto_polyApproxIy'_taylor
    {k s z a b : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hz : z ≠ 0) (hab : a ≤ b)
    (ha : a ∈ Ioo (-(π / 2)) (π / 2)) (hb : b ∈ Ioo (-(π / 2)) (π / 2)) :
    Tendsto (fun Q : ℕ ↦ polyApproxIy' taylorExpCoeff k s z a b Q)
      atTop (nhds (basicHelmholtzIy' k s z a b)) := by
  obtain ⟨M, hM⟩ := exists_taylor_exp_M_of_Icc (z := z) hk hs ha hb
  set C_int : ℝ := ∫ θ in a..b, rBarPolar s θ * (RBarPolar s z θ - |z|)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun Q ↦ ?_) (by simpa using (tendsto_taylorExp_bound_atTop M).mul_const C_int))
  rw [norm_sub_rev]
  exact norm_basicHelmholtzIy'_sub_polyApprox_le hk hs hz hab ha hb
    (fun _ hx ↦ norm_cexp_sub_taylorExp_le hx.1 hx.2 Q) hM

/-! ### 5. End-to-end 3D polar reduction & adaptive quadrature rule criterion (Section 3.4 & 4) -/

private lemma range_originSubtriangle_eq {T₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)} {i : Fin 3}
    (hpos : 0 ≠ stdPlaneOrientation.areaForm
      ((originSubtriangle T₂ i) 1) ((originSubtriangle T₂ i) 2)) :
    let P := originSubtriangle T₂ i
    let Q₁ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 1 else P 2
    let Q₂ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 2 else P 1
    Set.range P = Set.range ![0, Q₁, Q₂] ∧ 0 < stdPlaneOrientation.areaForm Q₁ Q₂ := by
  intro P Q₁ Q₂
  have hP0 : P 0 = 0 := originSubtriangle_zero T₂ i
  have hP_eq : P = ![0, P 1, P 2] := by
    funext k; fin_cases k
    · exact hP0
    · rfl
    · rfl
  by_cases h : 0 < stdPlaneOrientation.areaForm (P 1) (P 2)
  · exact ⟨by simp only [Q₁, Q₂, h, ↓reduceIte]; exact congrArg Set.range hP_eq,
      by simp only [Q₁, Q₂, h, ↓reduceIte]⟩
  · have hneg : stdPlaneOrientation.areaForm (P 1) (P 2) < 0 :=
      lt_of_le_of_ne (le_of_not_gt h) hpos.symm
    refine ⟨?_, ?_⟩
    · rw [hP_eq]; simp only [Q₁, Q₂, h, ↓reduceIte]; ext y; simp only [Set.mem_range]
      constructor <;> rintro ⟨j, rfl⟩ <;> fin_cases j <;>
        first | exact ⟨0, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩
    · simp only [Q₁, Q₂, h, ↓reduceIte]
      rw [stdPlaneOrientation.areaForm_swap]; linarith

/-- **End-to-end 3D element single-layer reduction for linear/affine shape functions**
(`equ:element`, `equ:analysis:i0xy`, lines 155, 549–550, 874–879): for any 3D triangular element
`T`, any off-plane field point `x`, and any continuous surface density `f` whose element-plane
restriction satisfies
$f(\psi_{T,x}^{-1}(y)) = c_0 + \langle w_1, y\rangle + i \langle w_2, y\rangle$,
the single-layer potential reduces to the signed sum over the three subtriangles of the zero- and
first-order reference integrals $I_0', I_x', I_y'$. -/
theorem elementSingleLayerIntegral_affine_eq_polar (k : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points))
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : Continuous f)
    (c₀ : ℂ) (w₁ w₂ : EuclideanSpace ℝ (Fin 2))
    (hf_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      f ((elementPlaneIsometry T x).symm (embedXY y)) =
        c₀ + (⟪w₁, y⟫_ℝ : ℂ) + Complex.I * (⟪w₂, y⟫_ℝ : ℂ)) :
    let T₂ := projectedTriangle2D T x
    let z := fieldPlaneHeight T x
    elementSingleLayerIntegral k f T x =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∑ i : Fin 3,
          let P := originSubtriangle T₂.points i
          let Q₁ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 1 else P 2
          let Q₂ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 2 else P 1
          let r₁ := ‖Q₁‖
          let r₂ := ‖Q₂‖
          let theta := Real.arccos (⟪Q₁, Q₂⟫_ℝ / (r₁ * r₂))
          let φ := refTriPhi r₁ r₂ theta
          let s := refTriPerpDist r₁ r₂ theta
          let cx : ℂ := (⟪w₁, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) +
            Complex.I * (⟪w₂, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ)
          let cy : ℂ := (⟪w₁, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) +
            Complex.I * (⟪w₂, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ)
          (triangleOrientSign P : ℂ) *
            (c₀ * basicHelmholtzI0' k s z (-φ) (theta - φ) +
              cx * basicHelmholtzIx' k s z (-φ) (theta - φ) +
              cy * basicHelmholtzIy' k s z (-φ) (theta - φ)) := by
  intro T₂ z
  have hz : z ≠ 0 := (fieldPlaneHeight_ne_zero_iff_notMem_affineSpan T x).mpr hx
  rw [elementSingleLayerIntegral_eq_sum_originSubtriangle k hf T hx]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  set P := originSubtriangle T₂.points i
  by_cases hzero : stdPlaneOrientation.areaForm (P 1) (P 2) = 0
  · have hsign : triangleOrientSign P = 0 := by
      rw [triangleOrientSign_def, show P 0 = 0 from originSubtriangle_zero _ _, sub_zero,
        sub_zero, hzero, Real.sign_zero]
    simp [hsign]
  · obtain ⟨hrange, hpos⟩ := range_originSubtriangle_eq (Ne.symm hzero)
    set Q₁ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 1 else P 2
    set Q₂ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 2 else P 1
    let K : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦
      Complex.exp (Complex.I * (k : ℂ) * ((RDist ‖y‖ z - |z| : ℝ) : ℂ)) / (RDist ‖y‖ z : ℂ)
    have hR_pos : ∀ r : ℝ, 0 < RDist r z := fun _ ↦ RDist_pos_of_ne_zero (Or.inr hz)
    have hK_cont : Continuous K :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((continuous_RDist_fst z).comp continuous_norm).sub continuous_const)))).div
        (Complex.continuous_ofReal.comp ((continuous_RDist_fst z).comp continuous_norm))
        fun y ↦ Complex.ofReal_ne_zero.mpr (hR_pos ‖y‖).ne'
    have hcomp : IsCompact (convexHull ℝ (Set.range ![0, Q₁, Q₂])) :=
      (Set.finite_range _).isCompact_convexHull ℝ
    have hint0 : IntegrableOn K (convexHull ℝ (Set.range ![0, Q₁, Q₂])) :=
      hK_cont.continuousOn.integrableOn_compact hcomp
    have hintx : IntegrableOn (fun y ↦ (⟪y, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) * K y)
        (convexHull ℝ (Set.range ![0, Q₁, Q₂])) :=
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        hK_cont).continuousOn.integrableOn_compact hcomp
    have hinty : IntegrableOn (fun y ↦ (⟪y, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) * K y)
        (convexHull ℝ (Set.range ![0, Q₁, Q₂])) :=
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        hK_cont).continuousOn.integrableOn_compact hcomp
    let cx : ℂ :=
      (⟪w₁, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) + Complex.I * (⟪w₂, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ)
    let cy : ℂ :=
      (⟪w₁, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) + Complex.I * (⟪w₂, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ)
    have hdecomp : ∀ y : EuclideanSpace ℝ (Fin 2),
        f ((elementPlaneIsometry T x).symm (embedXY y)) * K y =
          c₀ * K y + (cx * ((⟪y, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) * K y) +
            cy * ((⟪y, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) * K y)) := fun y ↦ by
      rw [hf_eq y, inner_eq_altUnit_sum hpos w₁ y, inner_eq_altUnit_sum hpos w₂ y]
      dsimp only [cx, cy]; push_cast; ring
    congr 1; rw [hrange]
    calc ∫ y in convexHull ℝ (Set.range ![0, Q₁, Q₂]),
          f ((elementPlaneIsometry T x).symm (embedXY y)) * K y
        = ∫ y in convexHull ℝ (Set.range ![0, Q₁, Q₂]),
            (c₀ * K y + (cx * ((⟪y, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) * K y) +
              cy * ((⟪y, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) * K y))) :=
          setIntegral_congr_fun hcomp.measurableSet fun y _ ↦ hdecomp y
      _ = (∫ y in convexHull ℝ (Set.range ![0, Q₁, Q₂]), c₀ * K y) +
            ((∫ y in convexHull ℝ (Set.range ![0, Q₁, Q₂]),
              cx * ((⟪y, altPerpUnit Q₁ Q₂⟫_ℝ : ℂ) * K y)) +
              (∫ y in convexHull ℝ (Set.range ![0, Q₁, Q₂]),
                cy * ((⟪y, altTangentUnit Q₁ Q₂⟫_ℝ : ℂ) * K y))) :=
          (integral_add (hint0.const_mul c₀)
            ((hintx.const_mul cx).add (hinty.const_mul cy))).trans
            (congrArg _ (integral_add (hintx.const_mul cx) (hinty.const_mul cy)))
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul,
            originSubtriangle_helmholtz_eq_basicHelmholtzI0' k z hz hpos,
            originSubtriangle_helmholtz_x_eq_basicHelmholtzIx' k z hz hpos,
            originSubtriangle_helmholtz_y_eq_basicHelmholtzIy' k z hz hpos]
          ring

/-- **End-to-end 3D element single-layer reduction for constant shape functions** (valid for
all off-plane field points `x`, including interior, edge, vertex, and exterior projections;
`sec:analysis`, `sec:analysis:summary`, lines 449–450, 874–879): degenerate edge-aligned
subtriangles have `triangleOrientSign P = 0` and contribute zero. -/
theorem elementSingleLayerIntegral_const_eq_polar (k : ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ affineSpan ℝ (Set.range T.points)) :
    let T₂ := projectedTriangle2D T x
    let z := fieldPlaneHeight T x
    elementSingleLayerIntegral k (fun _ ↦ (1 : ℂ)) T x =
      (Complex.exp (Complex.I * (k : ℂ) * ((|z| : ℝ) : ℂ)) / (4 * (Real.pi : ℂ))) *
        ∑ i : Fin 3,
          let P := originSubtriangle T₂.points i
          let Q₁ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 1 else P 2
          let Q₂ := if 0 < stdPlaneOrientation.areaForm (P 1) (P 2) then P 2 else P 1
          let r₁ := ‖Q₁‖
          let r₂ := ‖Q₂‖
          let theta := Real.arccos (⟪Q₁, Q₂⟫_ℝ / (r₁ * r₂))
          let φ := refTriPhi r₁ r₂ theta
          let s := refTriPerpDist r₁ r₂ theta
          (triangleOrientSign P : ℂ) * basicHelmholtzI0' k s z (-φ) (theta - φ) := by
  simpa using elementSingleLayerIntegral_affine_eq_polar k T hx continuous_const (1 : ℂ) 0 0
    fun _ ↦ by simp

/-- Quadrature selection criterion (`sec:analysis:switch` lines 266–268 & `sec:analysis:summary`
step 3 lines 867–879): select the analytical series method over numerical polar Gaussian quadrature
when the 1-based required polynomial order `requiredLegendreOrder Rmid_val φ t ε` meets or exceeds
the threshold `Q_limit`. -/
def useAnalyticalQuadrature (Q_limit : ℕ) (Rmid_val φ t ε : ℝ) : Prop :=
  Q_limit ≤ requiredLegendreOrder Rmid_val φ t ε

lemma useAnalyticalQuadrature_def (Q_limit : ℕ) (Rmid_val φ t ε : ℝ) :
    useAnalyticalQuadrature Q_limit Rmid_val φ t ε =
      (Q_limit ≤ requiredLegendreOrder Rmid_val φ t ε) := by rfl

/-- Characterization of `useAnalyticalQuadrature`: analytical integration is selected iff no
positive polynomial order `1 ≤ Q < Q_limit` achieves `errorEnvelope Rmid_val φ t Q < ε`. -/
theorem useAnalyticalQuadrature_iff (Q_limit : ℕ)
    (Rmid_val φ : ℝ) {t ε : ℝ} (ht : |t * Real.cos φ| < 1) (hε : 0 < ε) :
    useAnalyticalQuadrature Q_limit Rmid_val φ t ε ↔
      ∀ Q, 1 ≤ Q → Q < Q_limit → ε ≤ errorEnvelope Rmid_val φ t Q := by
  rw [useAnalyticalQuadrature_def]
  constructor
  · intro hle Q hQ1 hlt
    exact requiredLegendreOrder_min Rmid_val φ ht hε Q hQ1 (lt_of_lt_of_le hlt hle)
  · intro hall
    by_contra hlt
    push Not at hlt
    have hspec := requiredLegendreOrder_spec Rmid_val φ ht hε
    have h1 := one_le_requiredLegendreOrder Rmid_val φ t ε
    linarith [hall (requiredLegendreOrder Rmid_val φ t ε) h1 hlt]

/-- When the field point projects onto the element (`0 ∈ convexHull ℝ (Set.range T₂.points)`),
$r_{\min} = 0$, so $t = (r_{\mathrm{mid}} - r_{\min}) / r_{\mathrm{mid}} = 1$ (Section 2,
Eq. (7) and lines 372–383, 414–417). -/
theorem rParamAtMin_of_zero_mem_convexHull {T₂ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂))
    {rmid : ℝ} (hrmid : rmid ≠ 0) :
    rParamAtMin rmid (triangleMinDist T₂) = 1 := by
  rw [(triangleMinDist_eq_zero_iff T₂).mpr h0, rParamAtMin_def, sub_zero, div_self hrmid]

/-- **End-to-end non-vacuity witness (Section 4)**: on a concrete 3D BEM triangle
`T = ((1, 0, 0), (0, 1, 0), (-1, -1, 0))` and off-plane field point `x = (0, 0, 1/10)` enclosing
the projected origin, all geometric, subtriangle decomposition, polar reduction, and quadrature
criterion hypotheses hold jointly. -/
theorem section4_benchmark_nonvacuous :
    let v₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let v₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let v₂ : EuclideanSpace ℝ (Fin 3) := !₂[-1, -1, 0]
    let x : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, (1 / 10 : ℝ)]
    AffineIndependent ℝ ![v₀, v₁, v₂] ∧
      ∀ (haff : AffineIndependent ℝ ![v₀, v₁, v₂]),
        let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) :=
          ⟨![v₀, v₁, v₂], haff⟩
        let T₂ := projectedTriangle2D T x
        x ∉ affineSpan ℝ (Set.range T.points) ∧
          fieldPlaneHeight T x = 1 / 10 ∧
          (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂.points) ∧
          rParamAtMin (triangleMaxDist T₂.points / 2) (triangleMinDist T₂.points) = 1 := by
  intro v₀ v₁ v₂ x
  have haff : AffineIndependent ℝ ![v₀, v₁, v₂] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      Fintype.linearIndependent_iff]
    intro g hg
    have huniv :
        (Finset.univ : Finset { i : Fin 3 // i ≠ 0 }) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
    simp only [vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecTail, Matrix.vecHead, Fin.succ_zero_eq_one, Function.comp_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, v₀, v₁, v₂] at h0 h1
    intro ⟨i, hne⟩
    fin_cases i
    · exact absurd rfl hne
    · change g ⟨1, by decide⟩ = 0; linarith
    · change g ⟨2, by decide⟩ = 0; linarith
  refine ⟨haff, fun haff' ↦ ?_⟩
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨![v₀, v₁, v₂], haff'⟩
  let T₂ := projectedTriangle2D T x
  have hcross : cross3 (T.points 1 - T.points 0) (T.points 2 - T.points 0) = !₂[0, 0, 3] := by
    ext i; fin_cases i <;>
      simp [cross3_apply, T, v₀, v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]; norm_num
  have hnorm3 : ‖(!₂[0, 0, 3] : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs]
    norm_num
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he1 : ‖T.points 1 - T.points 0‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [T, v₀, v₁]
    norm_num
  have hz : fieldPlaneHeight T x = 1 / 10 := by
    rw [fieldPlaneHeight_def, elementNormal_def, hcross, hnorm3, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, T, v₀, v₁, v₂, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, RCLike.inner_apply,
      conj_trivial]
    norm_num
  have hx : x ∉ affineSpan ℝ (Set.range T.points) := by
    rw [← fieldPlaneHeight_ne_zero_iff_notMem_affineSpan, hz]
    norm_num
  have hfp : fieldPlaneProj T x = 0 := by
    rw [fieldPlaneProj_def, hz, elementNormal_def, hcross, hnorm3]
    ext i; fin_cases i <;>
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two]
  have hp0 := projectedTriangle2D_points T x 0
  have hp1 := projectedTriangle2D_points T x 1
  have hp2 := projectedTriangle2D_points T x 2
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (Set.range T₂.points) := by
    have havg : (1 / 3 : ℝ) • T.points 0 + (1 / 3 : ℝ) • T.points 1 +
        (1 / 3 : ℝ) • T.points 2 = fieldPlaneProj T x := by
      rw [hfp]
      ext i; fin_cases i <;>
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, T, v₀, v₁, v₂,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have hcomb : (1 / 3 : ℝ) • T₂.points 0 + (1 / 3 : ℝ) • T₂.points 1 +
        (1 / 3 : ℝ) • T₂.points 2 = 0 := by
      rw [hp0, hp1, hp2, ← map_smul projXY, ← map_smul projXY, ← map_smul projXY,
        ← map_add projXY, ← map_add projXY,
        elementPlaneIsometry_apply, elementPlaneIsometry_apply, elementPlaneIsometry_apply,
        ← LinearIsometryEquiv.map_smul, ← LinearIsometryEquiv.map_smul,
        ← LinearIsometryEquiv.map_smul, ← LinearIsometryEquiv.map_add,
        ← LinearIsometryEquiv.map_add]
      have hsum_sub :
          (1 / 3 : ℝ) • (T.points 0 - fieldPlaneProj T x) +
            (1 / 3 : ℝ) • (T.points 1 - fieldPlaneProj T x) +
            (1 / 3 : ℝ) • (T.points 2 - fieldPlaneProj T x) = 0 := by
        calc _ = ((1 / 3 : ℝ) • T.points 0 + (1 / 3 : ℝ) • T.points 1 +
                (1 / 3 : ℝ) • T.points 2) -
              ((1 / 3 : ℝ) + (1 / 3 : ℝ) + (1 / 3 : ℝ)) • fieldPlaneProj T x := by module
          _ = 0 := by rw [havg]; norm_num
      rw [hsum_sub, map_zero, map_zero]
    exact mem_convexHull_of_exists_fintype
      (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) T₂.points (fun _ ↦ by norm_num) (by norm_num)
      (fun i ↦ Set.mem_range_self i) (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
  have hmax_pos : 0 < triangleMaxDist T₂.points / 2 := by
    have hnorm0 : 0 < ‖T₂.points 0‖ := by
      by_contra h0
      have h0eq : T₂.points 0 = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
      have hu := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h0eq.symm.trans hp0)
      rw [PiLp.zero_apply, projXY_zero, elementPlaneIsometry_apply, hfp, sub_zero,
        OrthonormalBasis.repr_apply_apply, elementFrameBasis_apply,
        Matrix.cons_val_zero, elementTangentU_def, he1] at hu
      simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
        T, v₀, v₁, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, RCLike.inner_apply, conj_trivial] at hu
      norm_num at hu
    linarith [norm_le_triangleMaxDist T₂.points (subset_convexHull ℝ _ (Set.mem_range_self 0))]
  exact ⟨hx, hz, h0_mem, rParamAtMin_of_zero_mem_convexHull h0_mem hmax_pos.ne'⟩

end Papers.arxiv_1902_05501
