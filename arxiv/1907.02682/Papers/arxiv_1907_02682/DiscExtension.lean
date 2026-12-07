module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   "Extension property of continuous functions in a Riemannain manifold with a pole",
   arXiv:1907.02682, https://arxiv.org/abs/1907.02682v3. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Fixed-Point-Free Interior Extensions on the Unit Disc and Closed Unit Ball

This module formalizes the unit-disc extension theory underlying Section 1 and Section 2 of
Absos Ali Shaikh and Chandan Kumar Mondal, *"Extension property of continuous functions in a
Riemannain manifold with a pole"* (`arXiv:1907.02682v3`), under standard Lean axioms:

1. **Brouwer Fixed-Point and No-Retraction Obstruction on the Closed Unit Ball**:
   Every continuous self-map of the closed unit ball in a finite-dimensional real normed space
   admits a fixed point (`exists_isFixedPt_closedBall`), and consequently there exists no
   continuous retraction from the closed unit ball onto the unit sphere
   (`not_exists_continuous_retraction_closedBall_sphere`). On the Euclidean plane, this provides a
   counterexample (`thm1_1_codomain_sphere_counterexample`) to the literal boundary-codomain
   reading $G : D \to S$ in the statement of Theorem 1.1.
2. **Discontinuity at the Origin of the Radial-Rotation Construction**:
   Formalizes the concentric-circle clockwise rotation map $G$ constructed in the proof of
   Theorem 1.1 (`paperRadialRotationMap`) and proves that for every continuous angle schedule
   $i : \mathbb{R} \to \mathbb{R}$ with $i(0) = 0$, the resulting map for $f = \mathrm{id}_S$ is
   discontinuous at the center of the disc (`not_continuousAt_zero_paperRadialRotationMap`,
   `not_continuous_paperRadialRotationMap`).
3. **Brown–Greene Chordal Extension Theorem in Arbitrary Real Inner Product Spaces**:
   Constructs the explicit chordal homotopy of R. F. Brown and R. E. Greene (*Amer. Math. Monthly*
   **101**(1) (1994), 39–47) in any real inner product space (`brownGreeneScale`,
   `brownGreeneChordPt`, `brownGreeneExtension`) and proves that any continuous self-map
   $f : S \to S$ of the unit sphere admitting a fixed point extends to a continuous self-map
   $G : D \to D$ of the closed unit ball without fixed points in the open unit ball or interior
   (`brown_greene_closedBall`, `brown_greene_closedBall_interior`, `thm1_1_repaired`), together
   with a non-identity planar reflection witness (`thm1_1_repaired_planarSphereReflect_nonvacuous`).

## Main declarations

- `exists_isFixedPt_closedBall`: Brouwer fixed-point theorem on `Metric.closedBall (0 : E) 1` in
  any finite-dimensional real normed space `E`.
- `not_exists_continuous_retraction_closedBall_sphere`: nonexistence of a continuous retraction
  `Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1`.
- `thm1_1_codomain_sphere_counterexample`: concrete counterexample ($f = \mathrm{id}$ on $S^1$) to
  extending $f : S \to S$ to a continuous map $G : D \to S$ into the boundary circle.
- `planarUnitVec`, `planarSphereBasePt`, `planarRotate`, `paperRadialRotationMap`: the planar unit
  base vector, clockwise planar rotation, and the concentric-circle radial-rotation map from the
  proof of Theorem 1.1.
- `not_continuousAt_zero_paperRadialRotationMap`, `not_continuous_paperRadialRotationMap`:
  discontinuity at the origin of `paperRadialRotationMap i id planarSphereBasePt` for any
  continuous $i : \mathbb{R} \to \mathbb{R}$ satisfying $i(0) = 0$.
- `brownGreeneScale`, `brownGreeneChordPt`, `brownGreeneExtension`: Brown–Greene chordal scale
  factor, boundary chord projection, and continuous self-map extension on `Metric.closedBall 0 1`.
- `continuous_brownGreeneExtension`, `brownGreeneExtension_eq_on_sphere`,
  `brownGreeneExtension_no_interior_fixedPt`: continuity, boundary agreement with $f$, and absence
  of interior fixed points of `brownGreeneExtension`.
- `brown_greene_closedBall`, `brown_greene_closedBall_interior`, `thm1_1_repaired`: existential
  Brown–Greene extension theorems in general real inner product spaces and on the Euclidean disc.
- `planarSphereReflect`, `thm1_1_repaired_planarSphereReflect_nonvacuous`: non-identity reflection
  witness on $S^1 \subseteq \mathbb{R}^2$ jointly inhabiting all hypotheses of `thm1_1_repaired`.

## Source correspondence

- `fixedpoint.tex`, line 48 (Brouwer fixed-point theorem on the
  closed disc): `exists_isFixedPt_closedBall`.
- `fixedpoint.tex`, lines 51–53 (, Theorem 1.1):
  `thm1_1_codomain_sphere_counterexample` (literal codomain-$S$ obstruction) and `thm1_1_repaired`,
  `brown_greene_closedBall`, `brown_greene_closedBall_interior` (repaired codomain-$D$ extension
  matching Brown–Greene [BG94] and line 79).
- `fixedpoint.tex`, lines 68–80 (radial-rotation formula in the
  proof of Theorem 1.1): `planarRotate`, `paperRadialRotationMap`,
  `not_continuousAt_zero_paperRadialRotationMap`, `not_continuous_paperRadialRotationMap`.

## Formalization Notes

- In `arXiv:1907.02682v3` (`fixedpoint.tex`, lines 51–53, Theorem 1.1), the target of the extension
  $G$ is written as the boundary circle $S$ ($G : D \to S$ with $G|_S = f$), whereas line 79 of the
  proof writes $G : D \to D$. For $f = \mathrm{id}_S$, a continuous map $G : D \to S$ with
  $G|_S = \mathrm{id}_S$ would be a continuous retraction of the closed unit disc onto its boundary
  circle, which does not exist (`thm1_1_codomain_sphere_counterexample`). Restoring the codomain
  $D$ from Brown and Greene (*Amer. Math. Monthly* **101**(1) (1994), 39–47) yields the valid
  extension statement (`thm1_1_repaired`).
- In `arXiv:1907.02682v3` (`fixedpoint.tex`, lines 68–80), the geometric construction defines
  $G(q_t) = f(q''_t)$ on concentric circles $S_t$ ($t \in (0, 1]$) by clockwise rotation by $i(t)$
  followed by radial normalization onto $S$, with $G(o) = p$ at the center $o$. Because $G$ sends
  $D \setminus \{o\}$ into $S$, for $f = \mathrm{id}_S$ and any continuous $i$ with $i(0) = 0$ the
  limit along $t \mapsto -t p$ ($t \to 0^+$) equals $-p \neq p = G(o)$, so $G$ is not continuous
  at $o$ (`not_continuousAt_zero_paperRadialRotationMap`). The Brown–Greene chordal formula
  (`brownGreeneExtension`) provides a continuous self-map $G : D \to D$ extending $f$ without
  interior fixed points.
-/

public section

namespace Papers.arxiv_1907_02682

open Filter Topology

/-! ### 1. Brouwer Fixed-Point and No-Retraction on the Closed Unit Ball -/

/-- Radial clamping of a normed space $E$ onto its closed unit ball $x \mapsto
(\max(1, \|x\|))^{-1} x$. -/
private noncomputable def closedUnitBallClamp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) : Metric.closedBall (0 : E) 1 :=
  ⟨(max (1 : ℝ) ‖x‖)⁻¹ • x, by
    have hpos : (0 : ℝ) < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_eq_div]
    exact (div_le_one hpos).mpr (le_max_right 1 ‖x‖)⟩

private lemma continuous_closedUnitBallClamp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Continuous (closedUnitBallClamp (E := E)) := by
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.inv₀ (continuous_const.max continuous_norm) ?_).smul continuous_id
  intro x
  exact (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)).ne'

private lemma closedUnitBallClamp_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) :
    closedUnitBallClamp x = ⟨x, hx⟩ := by
  ext
  have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  simp [closedUnitBallClamp, max_eq_left hx_norm]

/-- Brouwer's fixed-point theorem on the closed unit ball: in any finite-dimensional real normed
space $E$, every continuous self-map of the closed unit ball $\overline{B}(0, 1)$ admits a fixed
point. -/
theorem exists_isFixedPt_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (G : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1) (hG : Continuous G) :
    ∃ x : Metric.closedBall (0 : E) 1, G x = x := by
  let K : Set E := Metric.closedBall (0 : E) 1
  let g : E → E := fun x ↦ (G (closedUnitBallClamp x)).1
  have hg_cont : Continuous g :=
    continuous_subtype_val.comp (hG.comp continuous_closedUnitBallClamp)
  have hne : K.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hK_compact : IsCompact K := isCompact_closedBall (0 : E) 1
  have hK_convex : Convex ℝ K := convex_closedBall (0 : E) 1
  have hg_maps : Set.MapsTo g K K := fun x _ ↦ (G (closedUnitBallClamp x)).2
  obtain ⟨xStar, hxStarK, hxStar_fix⟩ :=
    exists_isFixedPt_of_locallyConvexSpace hne hK_compact hK_convex hg_cont.continuousOn hg_maps
  refine ⟨⟨xStar, hxStarK⟩, Subtype.ext ?_⟩
  have hclamp : closedUnitBallClamp xStar = ⟨xStar, hxStarK⟩ :=
    closedUnitBallClamp_eq_of_mem hxStarK
  simpa [g, Function.IsFixedPt, hclamp] using hxStar_fix

/-- Brouwer's no-retraction theorem on the closed unit ball: in any finite-dimensional real normed
space $E$, there exists no continuous map $G : \overline{B}(0, 1) \to S(0, 1)$ whose restriction to
the unit sphere $S(0, 1)$ is the identity. -/
theorem not_exists_continuous_retraction_closedBall_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ¬ ∃ G : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1,
      Continuous G ∧
        ∀ x : Metric.sphere (0 : E) 1, G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = x := by
  rintro ⟨G, hG_cont, hG_ret⟩
  let F : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1 :=
    fun z ↦ ⟨-(G z).1, by
      have hnorm : ‖(G z).1‖ = 1 := mem_sphere_zero_iff_norm.mp (G z).2
      rw [mem_closedBall_zero_iff, norm_neg, hnorm]⟩
  have hF_cont : Continuous F :=
    Continuous.subtype_mk (continuous_subtype_val.comp hG_cont).neg _
  obtain ⟨z, hz_fix⟩ := exists_isFixedPt_closedBall F hF_cont
  have hz_eq : -(G z).1 = z.1 := congrArg Subtype.val hz_fix
  have hz_norm : ‖z.1‖ = 1 := by
    rw [← hz_eq, norm_neg]
    exact mem_sphere_zero_iff_norm.mp (G z).2
  have hz_sphere : z.1 ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hz_norm
  have hGz : (G z).1 = z.1 := by
    have hsub : z = ⟨z.1, Metric.sphere_subset_closedBall hz_sphere⟩ := rfl
    rw [hsub]
    exact congrArg Subtype.val (hG_ret ⟨z.1, hz_sphere⟩)
  have htwo : (2 : ℝ) • z.1 = 0 := by
    rw [two_smul]
    calc
      z.1 + z.1 = -(G z).1 + z.1 := by rw [hz_eq]
      _ = -z.1 + z.1 := by rw [hGz]
      _ = 0 := neg_add_cancel z.1
  have hz_zero : z.1 = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  rw [hz_zero, norm_zero] at hz_norm
  exact zero_ne_one hz_norm

/-- The standard first coordinate unit vector $(1, 0)$ in $\mathbb{R}^2$. -/
noncomputable def planarUnitVec : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `planarUnitVec`. -/
lemma planarUnitVec_def :
    planarUnitVec = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rfl

/-- The vector `planarUnitVec` has Euclidean norm $1$. -/
@[simp, grind =]
lemma norm_planarUnitVec : ‖planarUnitVec‖ = 1 := by
  have hsq : ‖planarUnitVec‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [planarUnitVec]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- The vector `planarUnitVec` lies on the unit circle $S(0, 1) \subseteq \mathbb{R}^2$. -/
lemma planarUnitVec_mem_sphere :
    planarUnitVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

/-- The base point $(1, 0)$ viewed as an element of the unit circle
$S(0, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def planarSphereBasePt : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨planarUnitVec, planarUnitVec_mem_sphere⟩

/-- Definitional unfolding of `planarSphereBasePt`. -/
lemma planarSphereBasePt_def :
    planarSphereBasePt = ⟨planarUnitVec, planarUnitVec_mem_sphere⟩ := by
  rfl

/-- Coercion of `planarSphereBasePt` to $\mathbb{R}^2$ yields `planarUnitVec`. -/
@[simp, grind =]
lemma coe_planarSphereBasePt :
    (planarSphereBasePt : EuclideanSpace ℝ (Fin 2)) = planarUnitVec := by
  rfl

/-- Concrete planar counterexample to extending boundary self-maps with a fixed point into the
boundary circle: the identity map $\mathrm{id} : S^1 \to S^1$ is continuous and fixes $(1, 0)$, yet
admits no continuous extension $G : \overline{B}(0, 1) \to S^1$. -/
theorem thm1_1_codomain_sphere_counterexample :
    Continuous (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, id p = p) ∧
      ¬ ∃ G : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Continuous G ∧
          ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = id x :=
  ⟨continuous_id, ⟨planarSphereBasePt, rfl⟩, not_exists_continuous_retraction_closedBall_sphere⟩

/-! ### 2. Discontinuity at the Origin of the Radial-Rotation Map -/

/-- Clockwise planar rotation by angle $\theta \in \mathbb{R}$ on $\mathbb{R}^2$, sending
$(x_0, x_1)$ to $(\cos \theta \, x_0 + \sin \theta \, x_1,
-\sin \theta \, x_0 + \cos \theta \, x_1)$. -/
noncomputable def planarRotate (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1,
    -Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1]

/-- Definitional unfolding of `planarRotate`. -/
lemma planarRotate_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ x =
      WithLp.toLp 2 ![Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1,
        -Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1] := by
  rfl

/-- Rotation by angle $0$ is the identity on $\mathbb{R}^2$. -/
@[simp, grind =]
lemma planarRotate_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotate 0 x = x := by
  ext i
  fin_cases i <;> simp [planarRotate]

/-- Clockwise planar rotation commutes with real scalar multiplication. -/
lemma planarRotate_smul (θ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotate θ (c • x) = c • planarRotate θ x := by
  ext i
  fin_cases i <;> simp [planarRotate] <;> ring

/-- Clockwise planar rotation preserves the Euclidean norm on $\mathbb{R}^2$. -/
@[simp, grind =]
lemma norm_planarRotate (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarRotate θ x‖ = ‖x‖ := by
  have hsq : ‖planarRotate θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarRotate, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    calc
      (Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1) ^ 2 +
          (-Real.sin θ * x.ofLp 0 + Real.cos θ * x.ofLp 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by ring
      _ = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Joint continuity of $(\theta, x) \mapsto \mathrm{planarRotate}(\theta, x)$. -/
lemma continuous_planarRotate :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ planarRotate q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · dsimp [planarRotate]
    exact ((Real.continuous_cos.comp continuous_fst).mul
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).add
      ((Real.continuous_sin.comp continuous_fst).mul
      ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
  · dsimp [planarRotate]
    exact (((Real.continuous_sin.comp continuous_fst).neg).mul
      ((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).add
      ((Real.continuous_cos.comp continuous_fst).mul
      ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

/-- The concentric-circle radial-rotation map on the closed unit disc $\overline{B}(0, 1) \subseteq
\mathbb{R}^2$: sends the origin $0$ to $p \in S^1$, and sends each nonzero point $z \in
\overline{B}(0, 1)$ to $f(\|z\|^{-1} \mathrm{planarRotate}(i(\|z\|), z))$. -/
noncomputable def paperRadialRotationMap (i : ℝ → ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : z.1 = 0 then p.1
    else (f ⟨‖z.1‖⁻¹ • planarRotate (i ‖z.1‖) z.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        norm_planarRotate, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩).1

/-- Definitional unfolding of `paperRadialRotationMap`. -/
lemma paperRadialRotationMap_def (i : ℝ → ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    paperRadialRotationMap i f p z = by
      classical
      exact if h : z.1 = 0 then p.1
        else (f ⟨‖z.1‖⁻¹ • planarRotate (i ‖z.1‖) z.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            norm_planarRotate, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩).1 := by
  rfl

/-- At the center $0$ of the unit disc, `paperRadialRotationMap` evaluates to $p$. -/
@[simp, grind =]
lemma paperRadialRotationMap_zero (i : ℝ → ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    paperRadialRotationMap i f p ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = p.1 := by
  classical
  simp [paperRadialRotationMap]

/-- Discontinuity at the center of the disc of `paperRadialRotationMap`: for every continuous
function $i : \mathbb{R} \to \mathbb{R}$ with $i(0) = 0$, the map
`paperRadialRotationMap i id planarSphereBasePt` fails to be continuous at $0 \in
\overline{B}(0, 1)$. -/
theorem not_continuousAt_zero_paperRadialRotationMap {i : ℝ → ℝ} (hi : Continuous i)
    (hi0 : i 0 = 0) :
    ¬ ContinuousAt (paperRadialRotationMap i id planarSphereBasePt)
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
  classical
  intro hcont
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by positivity
  have ht_le_one : ∀ n : ℕ, t n ≤ 1 := fun n ↦ by
    dsimp [t]
    rw [div_le_one (by positivity)]
    linarith
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    have hshift :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, t]
    ring
  let z : ℕ → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun n ↦ ⟨(-t n) • planarUnitVec, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (ht_pos n), norm_planarUnitVec, mul_one]
      exact ht_le_one n⟩
  have hz_tendsto : Tendsto z atTop (𝓝 ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
    rw [tendsto_subtype_rng]
    have hsmul : Tendsto (fun n : ℕ ↦ (-t n) • planarUnitVec) atTop
        (𝓝 ((-0 : ℝ) • planarUnitVec)) :=
      ht_tendsto.neg.smul tendsto_const_nhds
    simpa only [neg_zero, zero_smul, z] using hsmul
  have hval_eq : ∀ n : ℕ,
      paperRadialRotationMap i id planarSphereBasePt (z n) =
        planarRotate (i (t n)) (-planarUnitVec) := by
    intro n
    have hznorm : ‖(z n).1‖ = t n := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (ht_pos n), norm_planarUnitVec, mul_one]
    have hzne : (z n).1 ≠ 0 := by
      intro h0
      have hn : ‖(z n).1‖ = 0 := by rw [h0, norm_zero]
      linarith [ht_pos n]
    simp only [paperRadialRotationMap, hzne, ↓reduceDIte, id_eq, hznorm]
    have hrot : planarRotate (i (t n)) (z n).1 = t n • planarRotate (i (t n)) (-planarUnitVec) := by
      have heq : (z n).1 = t n • (-planarUnitVec) := by simp [z, neg_smul, smul_neg]
      rw [heq, planarRotate_smul]
    rw [hrot, inv_smul_smul₀ (ht_pos n).ne']
  have hlim_neg : Tendsto (fun n : ℕ ↦ paperRadialRotationMap i id planarSphereBasePt (z n))
      atTop (𝓝 (-planarUnitVec)) := by
    simp only [hval_eq]
    have hit : Tendsto (fun n : ℕ ↦ i (t n)) atTop (𝓝 0) := by
      have hcomp := (hi.tendsto 0).comp ht_tendsto
      rwa [hi0, Function.comp_def] at hcomp
    have hpair : Tendsto (fun n : ℕ ↦ (i (t n), -planarUnitVec)) atTop (𝓝 (0, -planarUnitVec)) :=
      Tendsto.prodMk_nhds hit tendsto_const_nhds
    have hrot_lim := (continuous_planarRotate.tendsto (0, -planarUnitVec)).comp hpair
    rwa [planarRotate_zero, Function.comp_def] at hrot_lim
  have hlim_pos : Tendsto (fun n : ℕ ↦ paperRadialRotationMap i id planarSphereBasePt (z n))
      atTop (𝓝 planarUnitVec) := by
    have hcomp := hcont.tendsto.comp hz_tendsto
    rwa [paperRadialRotationMap_zero, coe_planarSphereBasePt, Function.comp_def] at hcomp
  have heq : -planarUnitVec = planarUnitVec := tendsto_nhds_unique hlim_neg hlim_pos
  have hcoord : (-planarUnitVec).ofLp 0 = planarUnitVec.ofLp 0 := by rw [heq]
  simp only [planarUnitVec, PiLp.neg_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero] at hcoord
  linarith

/-- Global discontinuity of `paperRadialRotationMap i id planarSphereBasePt` on the closed unit
disc for every continuous function $i : \mathbb{R} \to \mathbb{R}$ satisfying $i(0) = 0$. -/
theorem not_continuous_paperRadialRotationMap {i : ℝ → ℝ} (hi : Continuous i) (hi0 : i 0 = 0) :
    ¬ Continuous (paperRadialRotationMap i id planarSphereBasePt) :=
  fun h ↦ not_continuousAt_zero_paperRadialRotationMap hi hi0 h.continuousAt

/-! ### 3. Brown–Greene Chordal Extension in Arbitrary Real Inner Product Spaces -/

section BrownGreene

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Brown–Greene chordal scale factor $s(p, z) = \frac{\|p - z\|^2}{2 \langle p - z, p \rangle}$
for a boundary base point $p$ and disc point $z$. -/
noncomputable def brownGreeneScale (p z : E) : ℝ :=
  ‖p - z‖ ^ 2 / (2 * inner ℝ (p - z) p)

/-- Definitional unfolding of `brownGreeneScale`. -/
lemma brownGreeneScale_def (p z : E) :
    brownGreeneScale p z = ‖p - z‖ ^ 2 / (2 * inner ℝ (p - z) p) := by
  rfl

/-- Brown–Greene chord projection $u(p, z)$ sending $z = p$ to $p$ and $z \neq p$ to the second
intersection $p - s(p, z)^{-1}(p - z)$ of the line through $p$ and $z$ with the unit sphere. -/
noncomputable def brownGreeneChordPt (p z : E) : E := by
  classical
  exact if z = p then p else p - (brownGreeneScale p z)⁻¹ • (p - z)

/-- Definitional unfolding of `brownGreeneChordPt`. -/
lemma brownGreeneChordPt_def (p z : E) :
    brownGreeneChordPt p z = by
      classical
      exact if z = p then p else p - (brownGreeneScale p z)⁻¹ • (p - z) := by
  rfl

/-- At $z = p$, `brownGreeneChordPt p p` equals $p$. -/
@[simp, grind =]
lemma brownGreeneChordPt_self (p : E) :
    brownGreeneChordPt p p = p := by
  classical
  simp [brownGreeneChordPt]

/-- For $z \neq p$, `brownGreeneChordPt p z` unfolds to $p - s(p, z)^{-1}(p - z)$. -/
lemma brownGreeneChordPt_of_ne {p z : E} (h : z ≠ p) :
    brownGreeneChordPt p z = p - (brownGreeneScale p z)⁻¹ • (p - z) := by
  classical
  simp [brownGreeneChordPt, h]

/-- Polarization identity on the unit sphere: for $\|p\| = 1$ and any $z \in E$,
$2 \langle p - z, p \rangle = \|p - z\|^2 + (1 - \|z\|^2)$. -/
lemma two_mul_inner_sub_eq {p : E} (hp : p ∈ Metric.sphere (0 : E) 1) (z : E) :
    2 * inner ℝ (p - z) p = ‖p - z‖ ^ 2 + (1 - ‖z‖ ^ 2) := by
  have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hsub : ‖p - (p - z)‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p (p - z) + ‖p - z‖ ^ 2 :=
    norm_sub_sq_real p (p - z)
  rw [sub_sub_cancel, hp_norm, one_pow, real_inner_comm] at hsub
  linarith

/-- For $p \in S(0, 1)$ and $z \in \overline{B}(0, 1)$ with $z \neq p$, the inner product
$\langle p - z, p \rangle$ is strictly positive. -/
lemma inner_sub_pos_of_mem_closedBall {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.closedBall (0 : E) 1) (hne : z ≠ p) :
    0 < inner ℝ (p - z) p := by
  have hpz_pos : 0 < ‖p - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hz_sq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_norm
  have hid := two_mul_inner_sub_eq hp z
  linarith

/-- For $p \in S(0, 1)$ and $z \in \overline{B}(0, 1)$ with $z \neq p$, the chordal scale factor
`brownGreeneScale p z` is strictly positive. -/
lemma brownGreeneScale_pos {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.closedBall (0 : E) 1) (hne : z ≠ p) :
    0 < brownGreeneScale p z := by
  rw [brownGreeneScale_def]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))
    (mul_pos zero_lt_two (inner_sub_pos_of_mem_closedBall hp hz hne))

/-- For $p \in S(0, 1)$ and $z \in \overline{B}(0, 1)$ with $z \neq p$, the chordal scale factor
satisfies `brownGreeneScale p z ≤ 1`. -/
lemma brownGreeneScale_le_one {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.closedBall (0 : E) 1) (hne : z ≠ p) :
    brownGreeneScale p z ≤ 1 := by
  have hden : 0 < 2 * inner ℝ (p - z) p :=
    mul_pos zero_lt_two (inner_sub_pos_of_mem_closedBall hp hz hne)
  have hz_sq : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz)
  have hid := two_mul_inner_sub_eq hp z
  rw [brownGreeneScale_def, div_le_one hden]
  linarith

/-- On the unit sphere $S(0, 1)$, for $z \neq p$ the chordal scale factor equals $1$. -/
lemma brownGreeneScale_eq_one_of_mem_sphere {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.sphere (0 : E) 1) (hne : z ≠ p) :
    brownGreeneScale p z = 1 := by
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hid := two_mul_inner_sub_eq hp z
  rw [hz_norm, one_pow, sub_self, add_zero] at hid
  have hpz_ne : ‖p - z‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))).ne'
  rw [brownGreeneScale_def, hid, div_self hpz_ne]

omit [InnerProductSpace ℝ E] in
/-- Any point in the open unit ball $B(0, 1)$ is distinct from any point on the unit sphere
$S(0, 1)$. -/
private lemma ne_of_mem_ball_of_mem_sphere {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.ball (0 : E) 1) : z ≠ p := by
  intro h
  have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [h, hp_norm] at hz_norm
  exact lt_irrefl 1 hz_norm

/-- On the open unit ball $B(0, 1)$, the chordal scale factor satisfies
`brownGreeneScale p z < 1`. -/
lemma brownGreeneScale_lt_one_of_mem_ball {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.ball (0 : E) 1) :
    brownGreeneScale p z < 1 := by
  have hne : z ≠ p := ne_of_mem_ball_of_mem_sphere hp hz
  have hden : 0 < 2 * inner ℝ (p - z) p :=
    mul_pos zero_lt_two (inner_sub_pos_of_mem_closedBall hp (Metric.ball_subset_closedBall hz) hne)
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hid := two_mul_inner_sub_eq hp z
  rw [brownGreeneScale_def, div_lt_one hden]
  linarith

/-- For $p \in S(0, 1)$ and every $z \in \overline{B}(0, 1)$, the chord projection
`brownGreeneChordPt p z` lies on the unit sphere $S(0, 1)$. -/
lemma brownGreeneChordPt_mem_sphere {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.closedBall (0 : E) 1) :
    brownGreeneChordPt p z ∈ Metric.sphere (0 : E) 1 := by
  by_cases hne : z = p
  · rw [hne, brownGreeneChordPt_self]
    exact hp
  · rw [brownGreeneChordPt_of_ne hne, mem_sphere_zero_iff_norm]
    set s := brownGreeneScale p z
    have hs_pos : 0 < s := brownGreeneScale_pos hp hz hne
    have hp_norm : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
    have hpz_ne : ‖p - z‖ ^ 2 ≠ 0 :=
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))).ne'
    have hsq : ‖p - s⁻¹ • (p - z)‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, hp_norm, one_pow, real_inner_smul_right, real_inner_comm (p - z) p,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow]
      have hs_inv : s⁻¹ * ‖p - z‖ ^ 2 = 2 * inner ℝ (p - z) p := by
        change (‖p - z‖ ^ 2 / (2 * inner ℝ (p - z) p))⁻¹ * ‖p - z‖ ^ 2 = 2 * inner ℝ (p - z) p
        rw [inv_div, div_mul_cancel₀ _ hpz_ne]
      calc
        1 - 2 * (s⁻¹ * inner ℝ (p - z) p) + s⁻¹ ^ 2 * ‖p - z‖ ^ 2
          = 1 - 2 * (s⁻¹ * inner ℝ (p - z) p) + s⁻¹ * (s⁻¹ * ‖p - z‖ ^ 2) := by ring
        _ = 1 - 2 * (s⁻¹ * inner ℝ (p - z) p) + s⁻¹ * (2 * inner ℝ (p - z) p) := by rw [hs_inv]
        _ = 1 := by ring
    have hsq1 : ‖p - s⁻¹ • (p - z)‖ ^ 2 = 1 ^ 2 := by simpa using hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1

/-- On the unit sphere $S(0, 1)$, the chord projection `brownGreeneChordPt p z` is the identity. -/
lemma brownGreeneChordPt_eq_self_of_mem_sphere {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.sphere (0 : E) 1) :
    brownGreeneChordPt p z = z := by
  by_cases hne : z = p
  · rw [hne, brownGreeneChordPt_self]
  · rw [brownGreeneChordPt_of_ne hne, brownGreeneScale_eq_one_of_mem_sphere hp hz hne, inv_one,
      one_smul, sub_sub_cancel]

/-- Vector identity relating $p - u(p, z)$ and $p - z$ for $z \neq p$. -/
lemma sub_brownGreeneChordPt_of_ne {p z : E} (hne : z ≠ p) :
    p - brownGreeneChordPt p z = (brownGreeneScale p z)⁻¹ • (p - z) := by
  rw [brownGreeneChordPt_of_ne hne, sub_sub_cancel]

/-- Norm identity $\|p - u(p, z)\| = s(p, z)^{-1} \|p - z\|$ for $p \in S(0, 1)$ and
$z \in \overline{B}(0, 1)$ with $z \neq p$. -/
lemma norm_sub_brownGreeneChordPt {p z : E} (hp : p ∈ Metric.sphere (0 : E) 1)
    (hz : z ∈ Metric.closedBall (0 : E) 1) (hne : z ≠ p) :
    ‖p - brownGreeneChordPt p z‖ = (brownGreeneScale p z)⁻¹ * ‖p - z‖ := by
  have hs_pos : 0 < brownGreeneScale p z := brownGreeneScale_pos hp hz hne
  rw [sub_brownGreeneChordPt_of_ne hne, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs_pos)]

/-- The Brown–Greene extension $G : \overline{B}(0, 1) \to \overline{B}(0, 1)$ associated to a
boundary map $f : S(0, 1) \to S(0, 1)$ and a base point $p \in S(0, 1)$: sends $p$ to $p$, and
sends $z \neq p$ to $(1 - s(p, z)^2) p + s(p, z)^2 f(u(p, z))$. -/
noncomputable def brownGreeneExtension (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (p : Metric.sphere (0 : E) 1) (z : Metric.closedBall (0 : E) 1) :
    Metric.closedBall (0 : E) 1 := by
  classical
  exact if h : z.1 = p.1 then
    ⟨p.1, Metric.sphere_subset_closedBall p.2⟩
  else
    ⟨(1 - brownGreeneScale p.1 z.1 ^ 2) • p.1 +
        brownGreeneScale p.1 z.1 ^ 2 •
          (f ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩).1, by
      have hs_pos : 0 < brownGreeneScale p.1 z.1 := brownGreeneScale_pos p.2 z.2 h
      have hs_le : brownGreeneScale p.1 z.1 ≤ 1 := brownGreeneScale_le_one p.2 z.2 h
      have hs2_nonneg : 0 ≤ brownGreeneScale p.1 z.1 ^ 2 := sq_nonneg _
      have hs2_le : brownGreeneScale p.1 z.1 ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs_le
      exact convex_closedBall (0 : E) 1 (Metric.sphere_subset_closedBall p.2)
        (Metric.sphere_subset_closedBall
          (f ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩).2)
        (sub_nonneg.mpr hs2_le) hs2_nonneg (sub_add_cancel 1 _)⟩

/-- Definitional unfolding of the ambient vector value of `brownGreeneExtension`. -/
lemma coe_brownGreeneExtension_def (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (p : Metric.sphere (0 : E) 1) (z : Metric.closedBall (0 : E) 1) :
    (brownGreeneExtension f p z).1 = by
      classical
      exact if z.1 = p.1 then p.1
        else (1 - brownGreeneScale p.1 z.1 ^ 2) • p.1 +
          brownGreeneScale p.1 z.1 ^ 2 •
            (f ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩).1 := by
  classical
  dsimp [brownGreeneExtension]
  split_ifs <;> rfl

/-- Ambient vector value of `brownGreeneExtension` when $z = p$. -/
lemma coe_brownGreeneExtension_of_eq (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (p : Metric.sphere (0 : E) 1) {z : Metric.closedBall (0 : E) 1} (h : z.1 = p.1) :
    (brownGreeneExtension f p z).1 = p.1 := by
  classical
  rw [coe_brownGreeneExtension_def]
  simp [h]

/-- Ambient vector value of `brownGreeneExtension` when $z \neq p$. -/
lemma coe_brownGreeneExtension_of_ne (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (p : Metric.sphere (0 : E) 1) {z : Metric.closedBall (0 : E) 1} (h : z.1 ≠ p.1) :
    (brownGreeneExtension f p z).1 =
      (1 - brownGreeneScale p.1 z.1 ^ 2) • p.1 +
        brownGreeneScale p.1 z.1 ^ 2 •
          (f ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩).1 := by
  classical
  rw [coe_brownGreeneExtension_def]
  simp [h]

/-- If $f : S(0, 1) \to S(0, 1)$ is continuous and fixes $p \in S(0, 1)$, then
`brownGreeneExtension f p` is continuous on the closed unit ball $\overline{B}(0, 1)$. -/
theorem continuous_brownGreeneExtension {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    {p : Metric.sphere (0 : E) 1} (hf : Continuous f) (hfp : f p = p) :
    Continuous (brownGreeneExtension f p) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let chordMap : Metric.closedBall (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    fun z ↦ ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩
  by_cases hz₀ : z₀.1 = p.1
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
    let δ : ℝ := δ₁ * min 1 (ε / 2)
    have hmin_pos : 0 < min (1 : ℝ) (ε / 2) := lt_min zero_lt_one (half_pos hε)
    refine ⟨δ, mul_pos hδ₁ hmin_pos, fun z hz_dist ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, coe_brownGreeneExtension_of_eq f p hz₀]
    by_cases hz : z.1 = p.1
    · rw [coe_brownGreeneExtension_of_eq f p hz, sub_self, norm_zero]
      exact hε
    · rw [coe_brownGreeneExtension_of_ne f p hz]
      set s := brownGreeneScale p.1 z.1
      set u := chordMap z
      have hs_pos : 0 < s := brownGreeneScale_pos p.2 z.2 hz
      have hs_le : s ≤ 1 := brownGreeneScale_le_one p.2 z.2 hz
      have hvec : ((1 - s ^ 2) • p.1 + s ^ 2 • (f u).1) - p.1 = s ^ 2 • ((f u).1 - p.1) := by
        module
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
      by_cases hu : dist u p < δ₁
      · have hfu : ‖(f u).1 - p.1‖ < ε := by
          have hfu_dist := hball₁ hu
          rwa [hfp, Subtype.dist_eq, dist_eq_norm] at hfu_dist
        have hs2_le : s ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs_le
        calc
          s ^ 2 * ‖(f u).1 - p.1‖ ≤ 1 * ‖(f u).1 - p.1‖ :=
            mul_le_mul_of_nonneg_right hs2_le (norm_nonneg _)
          _ = ‖(f u).1 - p.1‖ := one_mul _
          _ < ε := hfu
      · have hu_ge : δ₁ ≤ ‖p.1 - u.1‖ := by
          have hnot : δ₁ ≤ dist u p := le_of_not_gt hu
          rwa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hnot
        have hpz_lt : ‖p.1 - z.1‖ < δ := by
          rwa [Subtype.dist_eq, dist_eq_norm, hz₀, norm_sub_rev] at hz_dist
        have hu_norm : ‖p.1 - u.1‖ = s⁻¹ * ‖p.1 - z.1‖ :=
          norm_sub_brownGreeneChordPt p.2 z.2 hz
        have hs_mul_lt : s * δ₁ < δ := by
          calc
            s * δ₁ ≤ s * (s⁻¹ * ‖p.1 - z.1‖) := by
              rw [← hu_norm]
              exact mul_le_mul_of_nonneg_left hu_ge hs_pos.le
            _ = ‖p.1 - z.1‖ := mul_inv_cancel_left₀ hs_pos.ne' _
            _ < δ := hpz_lt
        have hs_lt_half : s < ε / 2 := by
          have hs_lt_min : s < min 1 (ε / 2) := by
            have hmul : δ₁ * s < δ₁ * min 1 (ε / 2) := by
              dsimp [δ] at hs_mul_lt
              linarith
            exact lt_of_mul_lt_mul_left hmul hδ₁.le
          exact hs_lt_min.trans_le (min_le_right 1 (ε / 2))
        have hs2_le_s : s ^ 2 ≤ s := by
          rw [sq]
          exact mul_le_of_le_one_right hs_pos.le hs_le
        have hfu_le_two : ‖(f u).1 - p.1‖ ≤ 2 := by
          calc
            ‖(f u).1 - p.1‖ ≤ ‖(f u).1‖ + ‖p.1‖ := norm_sub_le _ _
            _ = 1 + 1 := by
              rw [mem_sphere_zero_iff_norm.mp (f u).2, mem_sphere_zero_iff_norm.mp p.2]
            _ = 2 := by norm_num
        calc
          s ^ 2 * ‖(f u).1 - p.1‖ ≤ s * 2 :=
            mul_le_mul hs2_le_s hfu_le_two (norm_nonneg _) hs_pos.le
          _ < (ε / 2) * 2 := mul_lt_mul_of_pos_right hs_lt_half zero_lt_two
          _ = ε := div_mul_cancel₀ ε two_ne_zero
  · have hU_open : IsOpen {z : Metric.closedBall (0 : E) 1 | z.1 ≠ p.1} :=
      isOpen_ne.preimage continuous_subtype_val
    have hU_nhds : {z : Metric.closedBall (0 : E) 1 | z.1 ≠ p.1} ∈ 𝓝 z₀ :=
      hU_open.mem_nhds hz₀
    have hs_cont : ContinuousAt (fun z : Metric.closedBall (0 : E) 1 ↦ brownGreeneScale p.1 z.1)
        z₀ := by
      dsimp [brownGreeneScale]
      refine ContinuousAt.div ?_ ?_ ?_
      · exact (((continuous_const.sub continuous_subtype_val).norm).pow 2).continuousAt
      · exact (continuous_const.mul
          ((continuous_const.sub continuous_subtype_val).inner continuous_const)).continuousAt
      · exact (mul_pos zero_lt_two (inner_sub_pos_of_mem_closedBall p.2 z₀.2 hz₀)).ne'
    have hs_ne : brownGreeneScale p.1 z₀.1 ≠ 0 := (brownGreeneScale_pos p.2 z₀.2 hz₀).ne'
    have hchord_val_cont : ContinuousAt
        (fun z : Metric.closedBall (0 : E) 1 ↦ brownGreeneChordPt p.1 z.1) z₀ := by
      have hform : ContinuousAt
          (fun z : Metric.closedBall (0 : E) 1 ↦
            p.1 - (brownGreeneScale p.1 z.1)⁻¹ • (p.1 - z.1)) z₀ :=
        continuousAt_const.sub
          ((hs_cont.inv₀ hs_ne).smul (continuousAt_const.sub continuous_subtype_val.continuousAt))
      refine hform.congr (Filter.eventuallyEq_of_mem hU_nhds fun z hz ↦ ?_)
      exact (brownGreeneChordPt_of_ne hz).symm
    have hchord_cont : ContinuousAt chordMap z₀ := by
      rw [ContinuousAt, tendsto_subtype_rng]
      exact hchord_val_cont
    have hf_cont : ContinuousAt (fun z : Metric.closedBall (0 : E) 1 ↦ (f (chordMap z)).1) z₀ :=
      continuous_subtype_val.continuousAt.comp (hf.continuousAt.comp hchord_cont)
    have hval_cont : ContinuousAt
        (fun z : Metric.closedBall (0 : E) 1 ↦ (brownGreeneExtension f p z).1) z₀ := by
      have hform : ContinuousAt
          (fun z : Metric.closedBall (0 : E) 1 ↦
            (1 - brownGreeneScale p.1 z.1 ^ 2) • p.1 +
              brownGreeneScale p.1 z.1 ^ 2 • (f (chordMap z)).1) z₀ :=
        ((continuousAt_const.sub (hs_cont.pow 2)).smul continuousAt_const).add
          ((hs_cont.pow 2).smul hf_cont)
      refine hform.congr (Filter.eventuallyEq_of_mem hU_nhds fun z hz ↦ ?_)
      exact (coe_brownGreeneExtension_of_ne f p hz).symm
    rw [ContinuousAt, tendsto_subtype_rng]
    exact hval_cont

/-- On the unit sphere $S(0, 1)$, `brownGreeneExtension f p` agrees everywhere with $f$ whenever
$f(p) = p$. -/
theorem brownGreeneExtension_eq_on_sphere {f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1}
    {p : Metric.sphere (0 : E) 1} (hfp : f p = p) (x : Metric.sphere (0 : E) 1) :
    (brownGreeneExtension f p ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 = (f x).1 := by
  by_cases hx : x.1 = p.1
  · rw [coe_brownGreeneExtension_of_eq f p hx]
    have hxp : x = p := Subtype.ext hx
    rw [hxp, hfp]
  · rw [coe_brownGreeneExtension_of_ne f p hx]
    have hs : brownGreeneScale p.1 x.1 = 1 := brownGreeneScale_eq_one_of_mem_sphere p.2 x.2 hx
    have hchord : (⟨brownGreeneChordPt p.1 x.1,
        brownGreeneChordPt_mem_sphere p.2 (Metric.sphere_subset_closedBall x.2)⟩ :
          Metric.sphere (0 : E) 1) = x :=
      Subtype.ext (brownGreeneChordPt_eq_self_of_mem_sphere p.2 x.2)
    rw [hs, one_pow, sub_self, zero_smul, zero_add, one_smul, hchord]

/-- The Brown–Greene extension `brownGreeneExtension f p` has no fixed points in the open unit ball
$B(0, 1)$. -/
theorem brownGreeneExtension_no_interior_fixedPt
    (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) (p : Metric.sphere (0 : E) 1)
    {z : Metric.closedBall (0 : E) 1} (hz : z.1 ∈ Metric.ball (0 : E) 1) :
    brownGreeneExtension f p z ≠ z := by
  intro hfix
  have hne : z.1 ≠ p.1 := ne_of_mem_ball_of_mem_sphere p.2 hz
  set s := brownGreeneScale p.1 z.1
  set u : Metric.sphere (0 : E) 1 :=
    ⟨brownGreeneChordPt p.1 z.1, brownGreeneChordPt_mem_sphere p.2 z.2⟩
  have hs_pos : 0 < s := brownGreeneScale_pos p.2 z.2 hne
  have hs_lt : s < 1 := brownGreeneScale_lt_one_of_mem_ball p.2 hz
  have hval : (1 - s ^ 2) • p.1 + s ^ 2 • (f u).1 = z.1 := by
    have h1 := congrArg Subtype.val hfix
    rwa [coe_brownGreeneExtension_of_ne f p hne] at h1
  set w : E := p.1 - (f u).1
  have hpz1 : p.1 - z.1 = s ^ 2 • w := by
    dsimp [w]
    calc
      p.1 - z.1 = p.1 - ((1 - s ^ 2) • p.1 + s ^ 2 • (f u).1) := by rw [hval]
      _ = s ^ 2 • (p.1 - (f u).1) := by module
  have hpz2 : s • (p.1 - u.1) = p.1 - z.1 := by
    change s • (p.1 - brownGreeneChordPt p.1 z.1) = p.1 - z.1
    rw [sub_brownGreeneChordPt_of_ne hne, smul_inv_smul₀ hs_pos.ne']
  have hpu : p.1 - u.1 = s • w := by
    have hmul : s • (p.1 - u.1) = s • (s • w) := by
      rw [hpz2, hpz1, sq, mul_smul]
    have hinv := congrArg (s⁻¹ • ·) hmul
    simpa [inv_smul_smul₀ hs_pos.ne'] using hinv
  have hu_eq : u.1 = p.1 - s • w := by
    rw [← hpu, sub_sub_cancel]
  have hfu_eq : (f u).1 = p.1 - w := by
    dsimp [w]
    rw [sub_sub_cancel]
  have hp_norm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hfu_norm : ‖(f u).1‖ = 1 := mem_sphere_zero_iff_norm.mp (f u).2
  have hinner_w : 2 * inner ℝ p.1 w = ‖w‖ ^ 2 := by
    have hsq : ‖p.1 - w‖ ^ 2 = ‖p.1‖ ^ 2 - 2 * inner ℝ p.1 w + ‖w‖ ^ 2 :=
      norm_sub_sq_real p.1 w
    rw [← hfu_eq, hfu_norm, hp_norm] at hsq
    linarith
  have hw_sq_zero : s * (1 - s) * ‖w‖ ^ 2 = 0 := by
    have hsq : ‖p.1 - s • w‖ ^ 2 = ‖p.1‖ ^ 2 - 2 * inner ℝ p.1 (s • w) + ‖s • w‖ ^ 2 :=
      norm_sub_sq_real p.1 (s • w)
    rw [← hu_eq, hu_norm, hp_norm, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, mul_pow] at hsq
    have hlin : 1 = 1 - s * (2 * inner ℝ p.1 w) + s ^ 2 * ‖w‖ ^ 2 := by linarith
    rw [hinner_w] at hlin
    linarith
  have hs_prod_pos : 0 < s * (1 - s) := mul_pos hs_pos (sub_pos.mpr hs_lt)
  have hw_zero : w = 0 := by
    have hsq0 : ‖w‖ ^ 2 = 0 := (mul_eq_zero.mp hw_sq_zero).resolve_left hs_prod_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  rw [hw_zero, smul_zero] at hpz1
  exact hne (sub_eq_zero.mp hpz1).symm

/-- Brown–Greene theorem on the closed unit ball of an arbitrary real inner product space (open-ball
form): every continuous self-map $f : S(0, 1) \to S(0, 1)$ admitting at least one fixed point
extends to a continuous self-map $G : \overline{B}(0, 1) \to \overline{B}(0, 1)$ without fixed
points in $B(0, 1)$. -/
theorem brown_greene_closedBall (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hf : Continuous f) (hfix : ∃ p : Metric.sphere (0 : E) 1, f p = p) :
    ∃ G : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1,
      Continuous G ∧
        (∀ x : Metric.sphere (0 : E) 1,
          (G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 = (f x).1) ∧
        ∀ z : Metric.closedBall (0 : E) 1, z.1 ∈ Metric.ball (0 : E) 1 → G z ≠ z := by
  rcases hfix with ⟨p, hfp⟩
  exact ⟨brownGreeneExtension f p, continuous_brownGreeneExtension hf hfp,
    brownGreeneExtension_eq_on_sphere hfp,
    fun z hz ↦ brownGreeneExtension_no_interior_fixedPt f p hz⟩

/-- Brown–Greene theorem on the closed unit ball of an arbitrary real inner product space
(topological-interior form): every continuous self-map $f : S(0, 1) \to S(0, 1)$ admitting at least
one fixed point extends to a continuous self-map $G : \overline{B}(0, 1) \to \overline{B}(0, 1)$
with no fixed points in $\mathrm{int}(\overline{B}(0, 1))$. -/
theorem brown_greene_closedBall_interior (f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
    (hf : Continuous f) (hfix : ∃ p : Metric.sphere (0 : E) 1, f p = p) :
    ∃ G : Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1,
      Continuous G ∧
        (∀ x : Metric.sphere (0 : E) 1,
          (G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 = (f x).1) ∧
        ∀ z : Metric.closedBall (0 : E) 1,
          z.1 ∈ interior (Metric.closedBall (0 : E) 1) → G z ≠ z := by
  rcases hfix with ⟨p, hfp⟩
  have hp_ne : p.1 ≠ 0 := by
    intro h0
    have hn := mem_sphere_zero_iff_norm.mp p.2
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have : Nontrivial E := ⟨⟨p.1, 0, hp_ne⟩⟩
  refine ⟨brownGreeneExtension f p, continuous_brownGreeneExtension hf hfp,
    brownGreeneExtension_eq_on_sphere hfp, fun z hz ↦ ?_⟩
  rw [interior_closedBall (0 : E) one_ne_zero] at hz
  exact brownGreeneExtension_no_interior_fixedPt f p hz

end BrownGreene

/-! ### 4. Planar Unit Disc Specialization and Non-Vacuity Witness -/

/-- Repaired planar unit-disc extension theorem: on the closed unit disc $D = \overline{B}(0, 1)
\subseteq \mathbb{R}^2$ with boundary circle $S = S(0, 1)$, every continuous self-map $f : S \to S$
admitting at least one fixed point extends to a continuous self-map $G : D \to D$ without fixed
points in $\mathrm{int}(D)$. -/
theorem thm1_1_repaired
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hf : Continuous f)
    (hfix : ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f p = p) :
    ∃ G : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Continuous G ∧
        (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 = (f x).1) ∧
        ∀ z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
          z.1 ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → G z ≠ z :=
  brown_greene_closedBall_interior f hf hfix

/-- Reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ across the horizontal axis on the planar unit
circle $S^1 \subseteq \mathbb{R}^2$. -/
noncomputable def planarSphereReflect
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![x.1.ofLp 0, -x.1.ofLp 1], by
    rw [mem_sphere_zero_iff_norm]
    have hx_norm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(WithLp.toLp 2 ![x.1.ofLp 0, -x.1.ofLp 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        ‖x.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hsq1 : ‖(WithLp.toLp 2 ![x.1.ofLp 0, -x.1.ofLp 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        1 ^ 2 := by rw [hsq, hx_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1⟩

/-- Definitional unfolding of the ambient vector of `planarSphereReflect`. -/
lemma coe_planarSphereReflect (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (planarSphereReflect x).1 = WithLp.toLp 2 ![x.1.ofLp 0, -x.1.ofLp 1] := by
  rfl

/-- Horizontal-axis reflection `planarSphereReflect` on $S^1$ is continuous. -/
lemma continuous_planarSphereReflect : Continuous planarSphereReflect := by
  refine Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
  fin_cases i
  · dsimp
    exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
  · dsimp
    exact ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).neg

/-- Horizontal-axis reflection `planarSphereReflect` fixes $(1, 0) \in S^1$. -/
@[simp, grind =]
lemma planarSphereReflect_basePt :
    planarSphereReflect planarSphereBasePt = planarSphereBasePt := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [planarSphereReflect, planarSphereBasePt, planarUnitVec]

/-- Horizontal-axis reflection `planarSphereReflect` is a non-identity map on $S^1$. -/
lemma planarSphereReflect_ne_id :
    planarSphereReflect ≠ id := by
  intro h
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hv₁ : v₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖v₁‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v₁]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨v₁, hv₁⟩
  have he₁ := congrFun h e₁
  have hcoord : ((planarSphereReflect e₁).1).ofLp 1 = ((id e₁).1).ofLp 1 :=
    congrArg (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ u.1.ofLp 1) he₁
  simp only [coe_planarSphereReflect, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
    id_eq, e₁, v₁] at hcoord
  linarith

/-- Non-vacuity witness for `thm1_1_repaired`: the non-identity reflection `planarSphereReflect`
on $S^1$ jointly satisfies continuity and existence of a boundary fixed point, and admits a
continuous extension $G : \overline{B}(0, 1) \to \overline{B}(0, 1)$ without interior fixed
points. -/
theorem thm1_1_repaired_planarSphereReflect_nonvacuous :
    planarSphereReflect ≠ id ∧
      Continuous planarSphereReflect ∧
      (∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, planarSphereReflect p = p) ∧
      ∃ G : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        Continuous G ∧
          (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 = (planarSphereReflect x).1) ∧
          ∀ z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
            z.1 ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) → G z ≠ z :=
  ⟨planarSphereReflect_ne_id, continuous_planarSphereReflect,
    ⟨planarSphereBasePt, planarSphereReflect_basePt⟩,
    thm1_1_repaired planarSphereReflect continuous_planarSphereReflect
      ⟨planarSphereBasePt, planarSphereReflect_basePt⟩⟩

end Papers.arxiv_1907_02682
