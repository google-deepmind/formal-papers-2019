module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Siemer, Ivan Ovsyannikov, Jens D. M.
   Rademacher, "Inhomogeneous domain walls in spintronic nanowires", arXiv:1907.07470,
   https://arxiv.org/abs/1907.07470v2, DOI: https://doi.org/10.1088/1361-6544/ab6f4e. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Landau-Lifschitz-Gilbert-Slonczewski PDE and Coherent Structure ODEs

This module defines the canonical 3D magnetization carrier, the Landau-Lifschitz-Gilbert-Slonczewski
(LLGS) and Landau-Lifschitz-Gilbert (LLG) PDEs, spatially homogeneous equilibria, spherical
magnetization coordinates, and the singular and desingularized blow-up coherent-structure ODEs for
`arXiv:1907.07470v2` (*Inhomogeneous domain walls in spintronic nanowires*, L. Siemer,
I. Ovsyannikov, and J. D. M. Rademacher), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1907_07470.Vec3`, `e1Vec`, `e2Vec`, `e3Vec`, `vec3Cross`: canonical 3D Euclidean
  magnetization carrier, basis vectors, and cross product.
* `Papers.arxiv_1907_07470.effectiveField`, `slonczewskiTorqueField`, `IsLLGSSolution`,
  `IsLLGSolution`: axially symmetric effective field, Slonczewski spin-transfer field, and
  classical unit-sphere solutions of the LLGS and LLG PDEs.
* `Papers.arxiv_1907_07470.spatially_homogeneous_llgs_iff_poles`,
  `spatially_homogeneous_llg_iff`, `llgHomogeneousCircle`: classification of spatially homogeneous
  equilibria for $\beta \neq 0$ and $\beta = 0$ (Remarks 1 and 2).
* `Papers.arxiv_1907_07470.sphericalMag`, `cartesianWavenumber`, `coherent1Field`,
  `IsCoherent1Sol`, `coherent2Field`, `IsCoherent2Sol`, `coherentAnsatz`: spherical magnetization
  coordinates, local wavenumber, singular and desingularized blow-up coherent-structure ODEs,
  bootstrap $C^\infty$ regularity, and lifting of coherent ODE solutions to LLGS PDE solutions.
-/

public section

namespace Papers.arxiv_1907_07470

open scoped ContDiff RealInnerProductSpace

/-! ### 1. 3D Magnetization Carrier, Cross Product, and the LLGS / LLG PDEs -/

/-- Canonical 3D Euclidean carrier $\mathbb{R}^3$ equipped with the $\ell^2$ inner product. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- First standard unit basis vector $e_1 = (1, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def e1Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Second standard unit basis vector $e_2 = (0, 1, 0) \in \mathbb{R}^3$. -/
noncomputable def e2Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

/-- Third standard unit basis vector $e_3 = (0, 0, 1) \in \mathbb{R}^3$ (nanowire symmetry axis). -/
noncomputable def e3Vec : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

theorem e1Vec_def : e1Vec = EuclideanSpace.single 0 1 := by rfl
theorem e2Vec_def : e2Vec = EuclideanSpace.single 1 1 := by rfl
theorem e3Vec_def : e3Vec = EuclideanSpace.single 2 1 := by rfl
@[simp] theorem e1Vec_apply_zero : e1Vec 0 = 1 := by simp [e1Vec]
@[simp] theorem e1Vec_apply_one : e1Vec 1 = 0 := by simp [e1Vec]
@[simp] theorem e1Vec_apply_two : e1Vec 2 = 0 := by simp [e1Vec]
@[simp] theorem e2Vec_apply_zero : e2Vec 0 = 0 := by simp [e2Vec]
@[simp] theorem e2Vec_apply_one : e2Vec 1 = 1 := by simp [e2Vec]
@[simp] theorem e2Vec_apply_two : e2Vec 2 = 0 := by simp [e2Vec]
@[simp] theorem e3Vec_apply_zero : e3Vec 0 = 0 := by simp [e3Vec]
@[simp] theorem e3Vec_apply_one : e3Vec 1 = 0 := by simp [e3Vec]
@[simp] theorem e3Vec_apply_two : e3Vec 2 = 1 := by simp [e3Vec]

private lemma vec3_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma mem_unitSphere_iff_coords (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine ⟨fun h ↦ by rw [← vec3_norm_sq, h, one_pow], fun h ↦ ?_⟩
  have hsq : ‖v‖ ^ 2 = 1 := by rw [vec3_norm_sq, h]
  nlinarith [norm_nonneg v]

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- The north-pole basis vector $e_3$ lies on the unit sphere $\mathbb{S}^2$. -/
theorem e3Vec_mem_unitSphere : e3Vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_unitSphere_iff_coords]; simp

/-- The south-pole vector $-e_3$ lies on the unit sphere $\mathbb{S}^2$. -/
theorem neg_e3Vec_mem_unitSphere : -e3Vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_unitSphere_iff_coords]; simp

/-- Euclidean cross product $u \times v$ on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

theorem vec3Cross_def :
    vec3Cross = fun u v : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (crossProduct u.ofLp v.ofLp) :=
  by rfl
@[simp] theorem vec3Cross_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 0 = u 1 * v 2 - u 2 * v 1 := by simp [vec3Cross, cross_apply]
@[simp] theorem vec3Cross_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 1 = u 2 * v 0 - u 0 * v 2 := by simp [vec3Cross, cross_apply]
@[simp] theorem vec3Cross_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by simp [vec3Cross, cross_apply]
@[simp] theorem vec3Cross_zero_left (v : EuclideanSpace ℝ (Fin 3)) : vec3Cross 0 v = 0 := by
  apply vec3_ext <;> simp
@[simp] theorem vec3Cross_zero_right (u : EuclideanSpace ℝ (Fin 3)) : vec3Cross u 0 = 0 := by
  apply vec3_ext <;> simp
@[simp] theorem vec3Cross_self (u : EuclideanSpace ℝ (Fin 3)) : vec3Cross u u = 0 := by
  apply vec3_ext <;> simp <;> ring
theorem vec3Cross_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u v = -vec3Cross v u := by apply vec3_ext <;> simp <;> ring
theorem vec3Cross_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (u₁ + u₂) v = vec3Cross u₁ v + vec3Cross u₂ v := by apply vec3_ext <;> simp <;> ring
theorem vec3Cross_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (v₁ + v₂) = vec3Cross u v₁ + vec3Cross u v₂ := by apply vec3_ext <;> simp <;> ring
@[simp] theorem vec3Cross_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (c • u) v = c • vec3Cross u v := by apply vec3_ext <;> simp <;> ring
@[simp] theorem vec3Cross_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (c • v) = c • vec3Cross u v := by apply vec3_ext <;> simp <;> ring
@[simp] theorem vec3Cross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross (-u) v = -vec3Cross u v := by apply vec3_ext <;> simp <;> ring
@[simp] theorem vec3Cross_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    vec3Cross u (-v) = -vec3Cross u v := by apply vec3_ext <;> simp <;> ring
@[simp] theorem inner_self_vec3Cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, vec3Cross u v⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring
@[simp] theorem inner_vec3Cross_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, vec3Cross u v⟫ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- Axially symmetric effective magnetic field
$h_{\mathrm{eff}} = \partial_x^2 m + (h - \mu m_3) e_3$. -/
noncomputable def effectiveField (h μ : ℝ) (m_xx m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  m_xx + (h - μ * m 2) • e3Vec

theorem effectiveField_def :
    effectiveField = fun (h μ : ℝ) (m_xx m : EuclideanSpace ℝ (Fin 3)) ↦
      m_xx + (h - μ * m 2) • e3Vec := by rfl
@[simp] theorem effectiveField_apply (h μ : ℝ) (m_xx m : EuclideanSpace ℝ (Fin 3)) :
    effectiveField h μ m_xx m = m_xx + (h - μ * m 2) • e3Vec := by rfl

/-- Polarized spin-transfer Slonczewski field $J(m) = \frac{\beta}{1 + c_p m_3} e_3$. -/
noncomputable def slonczewskiTorqueField (β ccp : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (β / (1 + ccp * m 2)) • e3Vec

theorem slonczewskiTorqueField_def :
    slonczewskiTorqueField = fun (β ccp : ℝ) (m : EuclideanSpace ℝ (Fin 3)) ↦
      (β / (1 + ccp * m 2)) • e3Vec := by rfl
@[simp] theorem slonczewskiTorqueField_apply (β ccp : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    slonczewskiTorqueField β ccp m = (β / (1 + ccp * m 2)) • e3Vec := by rfl

/-- Classical unit-sphere solution $m : \mathbb{R} \to \mathbb{R} \to \mathbb{S}^2$ of the
one-dimensional Landau-Lifschitz-Gilbert-Slonczewski PDE
$\partial_t m - \alpha m \times \partial_t m = -m \times h_{\mathrm{eff}} +
m \times (m \times J(m))$. -/
def IsLLGSSolution (α β ccp h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ x t, m x t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ x t, DifferentiableAt ℝ (fun t' ↦ m x t') t) ∧
    (∀ x t, ContDiffAt ℝ 2 (fun x' ↦ m x' t) x) ∧
    ∀ x t,
      let m_t := deriv (fun t' ↦ m x t') t
      let m_xx := deriv (deriv (fun x' ↦ m x' t)) x
      m_t - α • vec3Cross (m x t) m_t =
        -vec3Cross (m x t) (effectiveField h μ m_xx (m x t)) +
          vec3Cross (m x t) (vec3Cross (m x t) (slonczewskiTorqueField β ccp (m x t)))

theorem isLLGSSolution_def :
    IsLLGSSolution = fun (α β ccp h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) ↦
      (∀ x t, m x t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (∀ x t, DifferentiableAt ℝ (fun t' ↦ m x t') t) ∧
        (∀ x t, ContDiffAt ℝ 2 (fun x' ↦ m x' t) x) ∧
        ∀ x t,
          let m_t := deriv (fun t' ↦ m x t') t
          let m_xx := deriv (deriv (fun x' ↦ m x' t)) x
          m_t - α • vec3Cross (m x t) m_t =
            -vec3Cross (m x t) (effectiveField h μ m_xx (m x t)) +
              vec3Cross (m x t) (vec3Cross (m x t) (slonczewskiTorqueField β ccp (m x t))) := by
  rfl

@[simp] theorem isLLGSSolution_iff (α β ccp h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLLGSSolution α β ccp h μ m ↔
      (∀ x t, m x t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        (∀ x t, DifferentiableAt ℝ (fun t' ↦ m x t') t) ∧
        (∀ x t, ContDiffAt ℝ 2 (fun x' ↦ m x' t) x) ∧
        ∀ x t,
          let m_t := deriv (fun t' ↦ m x t') t
          let m_xx := deriv (deriv (fun x' ↦ m x' t)) x
          m_t - α • vec3Cross (m x t) m_t =
            -vec3Cross (m x t) (effectiveField h μ m_xx (m x t)) +
              vec3Cross (m x t) (vec3Cross (m x t) (slonczewskiTorqueField β ccp (m x t))) := by
  rfl

/-- Classical unit-sphere solution of the Landau-Lifschitz-Gilbert PDE without spin-transfer
torque ($\beta = 0$). -/
def IsLLGSolution (α h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsLLGSSolution α 0 0 h μ m

theorem isLLGSolution_def :
    IsLLGSolution = fun (α h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) ↦
      IsLLGSSolution α 0 0 h μ m := by rfl
@[simp] theorem isLLGSolution_iff (α h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLLGSolution α h μ m ↔ IsLLGSSolution α 0 0 h μ m := by rfl

/-- For vanishing spin-transfer strength $\beta = 0$, the LLGS equation is independent of $c_p$
and coincides with the LLG equation. -/
theorem isLLGSSolution_beta_zero_iff (α ccp h μ : ℝ) (m : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsLLGSSolution α 0 ccp h μ m ↔ IsLLGSolution α h μ m := by simp

private lemma isLLGSSolution_const_iff (α β ccp h μ : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLLGSSolution α β ccp h μ (fun _ _ ↦ m₀) ↔
      m₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        (0 : EuclideanSpace ℝ (Fin 3)) =
          -vec3Cross m₀ ((h - μ * m₀ 2) • e3Vec) +
            vec3Cross m₀ (vec3Cross m₀ ((β / (1 + ccp * m₀ 2)) • e3Vec)) := by
  rw [isLLGSSolution_iff]
  have hd : deriv (fun _ : ℝ ↦ m₀) = fun _ ↦ 0 := funext fun z ↦ deriv_const z m₀
  refine ⟨fun ⟨h1, _, _, h4⟩ ↦ ⟨h1 0 0, ?_⟩,
    fun ⟨h1, h4⟩ ↦ ⟨fun _ _ ↦ h1, fun _ _ ↦ differentiableAt_const m₀,
      fun _ _ ↦ contDiffAt_const, fun x t ↦ ?_⟩⟩
  · have h0 := h4 0 0; dsimp only at h0; rw [hd, deriv_const] at h0
    simpa only [vec3Cross_zero_right, smul_zero, sub_self, effectiveField_apply, zero_add,
      slonczewskiTorqueField_apply] using h0
  · dsimp only; rw [hd, deriv_const]
    simpa only [vec3Cross_zero_right, smul_zero, sub_self, effectiveField_apply, zero_add,
      slonczewskiTorqueField_apply] using h4

/-- For nonzero spin-transfer torque $\beta \neq 0$ and polarization $c_p \in (-1, 1)$, the only
spatially and temporally constant solutions of the LLGS equation are the north and south poles
$\pm e_3$. -/
theorem spatially_homogeneous_llgs_iff_poles {α β ccp h μ : ℝ} (hβ : β ≠ 0)
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (m₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLLGSSolution α β ccp h μ (fun _ _ ↦ m₀) ↔ m₀ = e3Vec ∨ m₀ = -e3Vec := by
  obtain ⟨hccp1, hccp2⟩ := hccp
  rw [isLLGSSolution_const_iff]
  constructor
  · rintro ⟨hsph, hpde⟩
    rw [mem_unitSphere_iff_coords] at hsph
    have hm2_sq : m₀ 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (m₀ 0), sq_nonneg (m₀ 1)]
    have hm2_lo : -1 ≤ m₀ 2 := by nlinarith
    have hm2_hi : m₀ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < 1 + ccp * m₀ 2 := by
      rcases le_or_gt 0 (m₀ 2) with hm2 | hm2 <;> nlinarith
    have hcoef_ne : β / (1 + ccp * m₀ 2) ≠ 0 := div_ne_zero hβ hden_pos.ne'
    have hcoord2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hpde
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.neg_apply, vec3Cross_smul_right,
      PiLp.smul_apply, smul_eq_mul, vec3Cross_apply_zero, vec3Cross_apply_one,
      vec3Cross_apply_two, e3Vec_apply_zero, e3Vec_apply_one, e3Vec_apply_two] at hcoord2
    have hsum_zero : m₀ 0 ^ 2 + m₀ 1 ^ 2 = 0 := by
      have hmul : (β / (1 + ccp * m₀ 2)) * (m₀ 0 ^ 2 + m₀ 1 ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hcoef_ne
    have hm0 : m₀ 0 = 0 := by nlinarith [sq_nonneg (m₀ 0), sq_nonneg (m₀ 1)]
    have hm1 : m₀ 1 = 0 := by nlinarith [sq_nonneg (m₀ 0), sq_nonneg (m₀ 1)]
    rcases sq_eq_one_iff.mp (by nlinarith : m₀ 2 ^ 2 = 1) with hm2 | hm2
    · left; apply vec3_ext <;> simp [hm0, hm1, hm2]
    · right; apply vec3_ext <;> simp [hm0, hm1, hm2]
  · rintro (rfl | rfl)
    · exact ⟨e3Vec_mem_unitSphere, by apply vec3_ext <;> simp⟩
    · exact ⟨neg_e3Vec_mem_unitSphere, by apply vec3_ext <;> simp⟩

/-- For the LLG equation ($\beta = 0$) with $\mu \neq 0$, spatially and temporally constant
equilibria consist of the poles $\pm e_3$ together with the circle of states satisfying
$m_3 = h / \mu$ and $m_1^2 + m_2^2 = 1 - (h / \mu)^2$. -/
theorem spatially_homogeneous_llg_iff {α h μ : ℝ} (hμ : μ ≠ 0)
    (m₀ : EuclideanSpace ℝ (Fin 3)) :
    IsLLGSolution α h μ (fun _ _ ↦ m₀) ↔
      m₀ = e3Vec ∨ m₀ = -e3Vec ∨ (m₀ 2 = h / μ ∧ m₀ 0 ^ 2 + m₀ 1 ^ 2 = 1 - (h / μ) ^ 2) := by
  rw [isLLGSolution_iff, isLLGSSolution_const_iff, mem_unitSphere_iff_coords]
  constructor
  · rintro ⟨hsph, hpde⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hpde
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hpde
    simp only [zero_div, zero_smul, vec3Cross_zero_right, add_zero, PiLp.zero_apply,
      PiLp.neg_apply, vec3Cross_smul_right, PiLp.smul_apply, smul_eq_mul,
      vec3Cross_apply_zero, vec3Cross_apply_one, e3Vec_apply_zero, e3Vec_apply_one,
      e3Vec_apply_two] at h0 h1
    by_cases hfield : h - μ * m₀ 2 = 0
    · have hm2 : m₀ 2 = h / μ := (eq_div_iff hμ).mpr (by linarith)
      exact Or.inr (Or.inr ⟨hm2, by rw [← hm2]; linarith⟩)
    · have hm1 : m₀ 1 = 0 :=
        (mul_eq_zero.mp (by linarith : (h - μ * m₀ 2) * m₀ 1 = 0)).resolve_left hfield
      have hm0 : m₀ 0 = 0 :=
        (mul_eq_zero.mp (by linarith : (h - μ * m₀ 2) * m₀ 0 = 0)).resolve_left hfield
      rcases sq_eq_one_iff.mp (by nlinarith : m₀ 2 ^ 2 = 1) with hm2 | hm2
      · left; apply vec3_ext <;> simp [hm0, hm1, hm2]
      · right; left; apply vec3_ext <;> simp [hm0, hm1, hm2]
  · rintro (rfl | rfl | ⟨hm2, hcircle⟩)
    · exact ⟨by simp, by apply vec3_ext <;> simp⟩
    · exact ⟨by simp, by apply vec3_ext <;> simp⟩
    · refine ⟨by linarith [show m₀ 2 ^ 2 = (h / μ) ^ 2 by rw [hm2]], ?_⟩
      have hfield : h - μ * m₀ 2 = 0 := by rw [hm2, mul_div_cancel₀ _ hμ, sub_self]
      rw [hfield]; apply vec3_ext <;> simp

/-- Explicit circle of non-pole spatially homogeneous LLG equilibria at latitude $m_3 = h / \mu$
for $|h / \mu| < 1$, parameterized by azimuthal angle $\varphi \in \mathbb{R}$. -/
noncomputable def llgHomogeneousCircle (h μ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt (1 - (h / μ) ^ 2) * Real.cos φ) • e1Vec +
    (Real.sqrt (1 - (h / μ) ^ 2) * Real.sin φ) • e2Vec +
    (h / μ) • e3Vec

theorem llgHomogeneousCircle_def :
    llgHomogeneousCircle = fun h μ φ : ℝ ↦
      (Real.sqrt (1 - (h / μ) ^ 2) * Real.cos φ) • e1Vec +
        (Real.sqrt (1 - (h / μ) ^ 2) * Real.sin φ) • e2Vec +
        (h / μ) • e3Vec := by rfl
@[simp] theorem llgHomogeneousCircle_apply_zero (h μ φ : ℝ) :
    llgHomogeneousCircle h μ φ 0 = Real.sqrt (1 - (h / μ) ^ 2) * Real.cos φ := by
  simp [llgHomogeneousCircle]
@[simp] theorem llgHomogeneousCircle_apply_one (h μ φ : ℝ) :
    llgHomogeneousCircle h μ φ 1 = Real.sqrt (1 - (h / μ) ^ 2) * Real.sin φ := by
  simp [llgHomogeneousCircle]
@[simp] theorem llgHomogeneousCircle_apply_two (h μ φ : ℝ) :
    llgHomogeneousCircle h μ φ 2 = h / μ := by simp [llgHomogeneousCircle]

/-- Every point on `llgHomogeneousCircle h μ` for $|h / \mu| < 1$ and $\mu \neq 0$ lies on
$\mathbb{S}^2$, solves the LLG equation as a spatially homogeneous equilibrium, and is distinct
from $\pm e_3$. -/
theorem llgHomogeneousCircle_isLLGSolution {α h μ : ℝ} (hμ : μ ≠ 0) (hhμ : |h / μ| < 1)
    (φ : ℝ) :
    llgHomogeneousCircle h μ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      IsLLGSolution α h μ (fun _ _ ↦ llgHomogeneousCircle h μ φ) ∧
      llgHomogeneousCircle h μ φ ≠ e3Vec ∧
      llgHomogeneousCircle h μ φ ≠ -e3Vec := by
  have hbounds := abs_lt.mp hhμ
  have hrad_nonneg : 0 ≤ 1 - (h / μ) ^ 2 := by nlinarith [hbounds.1, hbounds.2]
  have hcircle :
      llgHomogeneousCircle h μ φ 0 ^ 2 + llgHomogeneousCircle h μ φ 1 ^ 2 =
        1 - (h / μ) ^ 2 := by
    simp only [llgHomogeneousCircle_apply_zero, llgHomogeneousCircle_apply_one, mul_pow,
      Real.sq_sqrt hrad_nonneg]
    linear_combination (1 - (h / μ) ^ 2) * Real.sin_sq_add_cos_sq φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_unitSphere_iff_coords, llgHomogeneousCircle_apply_two]; linarith
  · rw [spatially_homogeneous_llg_iff hμ]
    exact Or.inr (Or.inr ⟨by simp, hcircle⟩)
  · intro heq
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [llgHomogeneousCircle_apply_two, e3Vec_apply_two] at this
    linarith [hbounds.2]
  · intro heq
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [llgHomogeneousCircle_apply_two, PiLp.neg_apply, e3Vec_apply_two] at this
    linarith [hbounds.1]

/-! ### 2. Spherical Coordinates, Local Wavenumber, and Coherent Structure ODEs -/

/-- Spherical-coordinate unit magnetization vector
$(\cos \varphi \sin \theta, \sin \varphi \sin \theta, \cos \theta) \in \mathbb{S}^2$. -/
noncomputable def sphericalMag (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.cos φ * Real.sin θ) • e1Vec + (Real.sin φ * Real.sin θ) • e2Vec + Real.cos θ • e3Vec

theorem sphericalMag_def :
    sphericalMag = fun θ φ : ℝ ↦
      (Real.cos φ * Real.sin θ) • e1Vec + (Real.sin φ * Real.sin θ) • e2Vec +
        Real.cos θ • e3Vec := by rfl
@[simp] theorem sphericalMag_apply_zero (θ φ : ℝ) :
    sphericalMag θ φ 0 = Real.cos φ * Real.sin θ := by simp [sphericalMag]
@[simp] theorem sphericalMag_apply_one (θ φ : ℝ) :
    sphericalMag θ φ 1 = Real.sin φ * Real.sin θ := by simp [sphericalMag]
@[simp] theorem sphericalMag_apply_two (θ φ : ℝ) :
    sphericalMag θ φ 2 = Real.cos θ := by simp [sphericalMag]

/-- Spherical magnetization always lies on the unit sphere $\mathbb{S}^2$. -/
theorem sphericalMag_mem_unitSphere (θ φ : ℝ) :
    sphericalMag θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_unitSphere_iff_coords]
  simp only [sphericalMag_apply_zero, sphericalMag_apply_one, sphericalMag_apply_two]
  linear_combination Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

@[simp] theorem sphericalMag_zero (φ : ℝ) : sphericalMag 0 φ = e3Vec := by
  apply vec3_ext <;> simp

@[simp] theorem sphericalMag_pi (φ : ℝ) : sphericalMag Real.pi φ = -e3Vec := by
  apply vec3_ext <;> simp

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x y : ℝ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' x) (hy : g x = y := by rfl) :
    HasDerivAt (fun z ↦ f (g z)) (f' * g') x := by
  subst hy; exact HasDerivAt.comp x hf hg

private lemma hasDerivAt_sub_mul (x s t : ℝ) :
    HasDerivAt (fun t' ↦ x - s * t') (-s) t := by
  have hd : (-s : ℝ) = 0 - s * 1 := by ring
  rw [hd]
  exact (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul s)

private lemma hasDerivAt_const_mul_id (c t : ℝ) :
    HasDerivAt (fun t' ↦ c * t') c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma hasDerivAt_sphericalMag {θ φ : ℝ → ℝ} {θ' φ' x : ℝ}
    (hθ : HasDerivAt θ θ' x) (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun y ↦ sphericalMag (θ y) (φ y))
      ((-Real.sin (φ x) * φ' * Real.sin (θ x) + Real.cos (φ x) * (Real.cos (θ x) * θ')) • e1Vec +
        (Real.cos (φ x) * φ' * Real.sin (θ x) + Real.sin (φ x) * (Real.cos (θ x) * θ')) • e2Vec +
        (-Real.sin (θ x) * θ') • e3Vec) x := by
  simp_rw [sphericalMag_def]
  exact (((hφ.cos.mul hθ.sin).smul_const e1Vec).add
    ((hφ.sin.mul hθ.sin).smul_const e2Vec)).add (hθ.cos.smul_const e3Vec)

/-- Cartesian expression $\frac{-m_1' m_2 + m_2' m_1}{1 - m_3^2}$ for the local azimuthal
wavenumber $q = \phi'$. -/
noncomputable def cartesianWavenumber (m m' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (-(m' 0 * m 1) + m' 1 * m 0) / (1 - m 2 ^ 2)

theorem cartesianWavenumber_def :
    cartesianWavenumber = fun m m' : EuclideanSpace ℝ (Fin 3) ↦
      (-(m' 0 * m 1) + m' 1 * m 0) / (1 - m 2 ^ 2) := by rfl
@[simp] theorem cartesianWavenumber_apply (m m' : EuclideanSpace ℝ (Fin 3)) :
    cartesianWavenumber m m' = (-(m' 0 * m 1) + m' 1 * m 0) / (1 - m 2 ^ 2) := by rfl

/-- Away from the poles ($\sin(\theta(\xi)) \neq 0$), the Cartesian wavenumber formula recovers
the azimuthal derivative $q = \varphi'(\xi)$ of a spherical magnetization profile. -/
theorem cartesianWavenumber_sphericalMag {θ φ : ℝ → ℝ} {θ' q ξ : ℝ}
    (hθ : HasDerivAt θ θ' ξ) (hφ : HasDerivAt φ q ξ) (hsin : Real.sin (θ ξ) ≠ 0) :
    cartesianWavenumber (sphericalMag (θ ξ) (φ ξ))
      (deriv (fun η ↦ sphericalMag (θ η) (φ η)) ξ) = q := by
  rw [(hasDerivAt_sphericalMag hθ hφ).deriv]
  simp only [cartesianWavenumber_apply, sphericalMag_apply_zero, sphericalMag_apply_one,
    sphericalMag_apply_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    e1Vec_apply_zero, e2Vec_apply_zero, e3Vec_apply_zero,
    e1Vec_apply_one, e2Vec_apply_one, e3Vec_apply_one]
  have hcos : 1 - Real.cos (θ ξ) ^ 2 = Real.sin (θ ξ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ ξ)]
  have hnum :
      -((((-Real.sin (φ ξ) * q * Real.sin (θ ξ) +
              Real.cos (φ ξ) * (Real.cos (θ ξ) * θ')) * 1 +
            (Real.cos (φ ξ) * q * Real.sin (θ ξ) +
              Real.sin (φ ξ) * (Real.cos (θ ξ) * θ')) * 0 +
            -Real.sin (θ ξ) * θ' * 0) * (Real.sin (φ ξ) * Real.sin (θ ξ)))) +
        ((( -Real.sin (φ ξ) * q * Real.sin (θ ξ) +
              Real.cos (φ ξ) * (Real.cos (θ ξ) * θ')) * 0 +
            (Real.cos (φ ξ) * q * Real.sin (θ ξ) +
              Real.sin (φ ξ) * (Real.cos (θ ξ) * θ')) * 1 +
            -Real.sin (θ ξ) * θ' * 0) * (Real.cos (φ ξ) * Real.sin (θ ξ))) =
        q * Real.sin (θ ξ) ^ 2 := by
    linear_combination q * Real.sin (θ ξ) ^ 2 * Real.sin_sq_add_cos_sq (φ ξ)
  rw [hnum, hcos, mul_div_cancel_right₀ q (pow_ne_zero 2 hsin)]

/-- Singular first-order coherent-structure ODE vector field in coordinates
$(\theta, \psi, q) = (\theta, \theta', \phi')$. -/
noncomputable def coherent1Field (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (θ, ψ, q) := u
  (ψ,
   Real.sin θ * (h - Ω + s * q + (q ^ 2 - μ) * Real.cos θ) - α * s * ψ,
   α * Ω - β / (1 + ccp * Real.cos θ) - α * s * q -
     (s + 2 * q * Real.cos θ) / Real.sin θ * ψ)

theorem coherent1Field_def :
    coherent1Field = fun (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) ↦
      (u.2.1,
       Real.sin u.1 * (h - Ω + s * u.2.2 + (u.2.2 ^ 2 - μ) * Real.cos u.1) - α * s * u.2.1,
       α * Ω - β / (1 + ccp * Real.cos u.1) - α * s * u.2.2 -
         (s + 2 * u.2.2 * Real.cos u.1) / Real.sin u.1 * u.2.1) := by rfl
@[simp] theorem coherent1Field_apply (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) :
    coherent1Field α β ccp h μ s Ω u =
      (u.2.1,
       Real.sin u.1 * (h - Ω + s * u.2.2 + (u.2.2 ^ 2 - μ) * Real.cos u.1) - α * s * u.2.1,
       α * Ω - β / (1 + ccp * Real.cos u.1) - α * s * u.2.2 -
         (s + 2 * u.2.2 * Real.cos u.1) / Real.sin u.1 * u.2.1) := by rfl

/-- Solution predicate for the singular coherent-structure ODE system $v' = F_1(v)$. -/
def IsCoherent1Sol (α β ccp h μ s Ω : ℝ) (v : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ ξ, HasDerivAt v (coherent1Field α β ccp h μ s Ω (v ξ)) ξ

theorem isCoherent1Sol_def :
    IsCoherent1Sol = fun (α β ccp h μ s Ω : ℝ) (v : ℝ → ℝ × ℝ × ℝ) ↦
      ∀ ξ, HasDerivAt v (coherent1Field α β ccp h μ s Ω (v ξ)) ξ := by rfl
@[simp] theorem isCoherent1Sol_iff (α β ccp h μ s Ω : ℝ) (v : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent1Sol α β ccp h μ s Ω v ↔
      ∀ ξ, HasDerivAt v (coherent1Field α β ccp h μ s Ω (v ξ)) ξ := by rfl

/-- Desingularized blow-up coherent-structure ODE vector field in coordinates
$(\theta, p, q)$ with $\theta' = \sin(\theta) p$. -/
noncomputable def coherent2Field (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (θ, p, q) := u
  (Real.sin θ * p,
   h - Ω - α * s * p + s * q - (p ^ 2 - q ^ 2 + μ) * Real.cos θ,
   α * Ω - β / (1 + ccp * Real.cos θ) - s * p - α * s * q - 2 * p * q * Real.cos θ)

theorem coherent2Field_def :
    coherent2Field = fun (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) ↦
      (Real.sin u.1 * u.2.1,
       h - Ω - α * s * u.2.1 + s * u.2.2 - (u.2.1 ^ 2 - u.2.2 ^ 2 + μ) * Real.cos u.1,
       α * Ω - β / (1 + ccp * Real.cos u.1) - s * u.2.1 - α * s * u.2.2 -
         2 * u.2.1 * u.2.2 * Real.cos u.1) := by rfl
@[simp] theorem coherent2Field_apply (α β ccp h μ s Ω : ℝ) (u : ℝ × ℝ × ℝ) :
    coherent2Field α β ccp h μ s Ω u =
      (Real.sin u.1 * u.2.1,
       h - Ω - α * s * u.2.1 + s * u.2.2 - (u.2.1 ^ 2 - u.2.2 ^ 2 + μ) * Real.cos u.1,
       α * Ω - β / (1 + ccp * Real.cos u.1) - s * u.2.1 - α * s * u.2.2 -
         2 * u.2.1 * u.2.2 * Real.cos u.1) := by rfl

/-- Solution predicate for the desingularized blow-up coherent-structure ODE system. -/
def IsCoherent2Sol (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ ξ, HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ

theorem isCoherent2Sol_def :
    IsCoherent2Sol = fun (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) ↦
      ∀ ξ, HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ := by rfl
@[simp] theorem isCoherent2Sol_iff (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω u ↔
      ∀ ξ, HasDerivAt u (coherent2Field α β ccp h μ s Ω (u ξ)) ξ := by rfl

/-- Componentwise characterization of solutions to the desingularized blow-up ODE system. -/
theorem isCoherent2Sol_iff_components (α β ccp h μ s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω u ↔
      ∀ ξ,
        HasDerivAt (fun η ↦ (u η).1) (Real.sin (u ξ).1 * (u ξ).2.1) ξ ∧
          HasDerivAt (fun η ↦ (u η).2.1)
            (h - Ω - α * s * (u ξ).2.1 + s * (u ξ).2.2 -
              ((u ξ).2.1 ^ 2 - (u ξ).2.2 ^ 2 + μ) * Real.cos (u ξ).1) ξ ∧
          HasDerivAt (fun η ↦ (u η).2.2)
            (α * Ω - β / (1 + ccp * Real.cos (u ξ).1) - s * (u ξ).2.1 - α * s * (u ξ).2.2 -
              2 * (u ξ).2.1 * (u ξ).2.2 * Real.cos (u ξ).1) ξ := by
  rw [isCoherent2Sol_iff]
  exact ⟨fun hu ξ ↦ ⟨(hu ξ).fst, (hu ξ).snd.fst, (hu ξ).snd.snd⟩,
    fun hu ξ ↦ (hu ξ).1.prodMk ((hu ξ).2.1.prodMk (hu ξ).2.2)⟩

/-- Away from the poles ($\sin(\theta(\xi)) \neq 0$ for all $\xi$), the desingularized blow-up
ODE system is equivalent to the singular coherent-structure ODE system under the blow-down
map $\psi = p \sin \theta$. -/
theorem isCoherent2Sol_iff_isCoherent1Sol {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hsin : ∀ ξ, Real.sin (u ξ).1 ≠ 0) :
    IsCoherent2Sol α β ccp h μ s Ω u ↔
      IsCoherent1Sol α β ccp h μ s Ω
        (fun ξ ↦ ((u ξ).1, (u ξ).2.1 * Real.sin (u ξ).1, (u ξ).2.2)) := by
  rw [isCoherent2Sol_iff_components, isCoherent1Sol_iff]
  constructor
  · intro hu ξ
    obtain ⟨hθ, hp, hq⟩ := hu ξ
    have h1 : HasDerivAt (fun η ↦ (u η).1) ((u ξ).2.1 * Real.sin (u ξ).1) ξ := by
      rw [mul_comm]; exact hθ
    have h2 : HasDerivAt (fun η ↦ (u η).2.1 * Real.sin (u η).1)
        (Real.sin (u ξ).1 *
            (h - Ω + s * (u ξ).2.2 + ((u ξ).2.2 ^ 2 - μ) * Real.cos (u ξ).1) -
          α * s * ((u ξ).2.1 * Real.sin (u ξ).1)) ξ := by
      convert hp.mul hθ.sin using 1; ring
    have h3 : HasDerivAt (fun η ↦ (u η).2.2)
        (α * Ω - β / (1 + ccp * Real.cos (u ξ).1) - α * s * (u ξ).2.2 -
          (s + 2 * (u ξ).2.2 * Real.cos (u ξ).1) / Real.sin (u ξ).1 *
            ((u ξ).2.1 * Real.sin (u ξ).1)) ξ := by
      convert hq using 1; field_simp [hsin ξ]; ring
    exact h1.prodMk (h2.prodMk h3)
  · intro hv ξ
    have hvξ := hv ξ
    have hθ1 : HasDerivAt (fun η ↦ (u η).1) ((u ξ).2.1 * Real.sin (u ξ).1) ξ := hvξ.fst
    have hθ : HasDerivAt (fun η ↦ (u η).1) (Real.sin (u ξ).1 * (u ξ).2.1) ξ := by
      rwa [mul_comm]
    have hψ : HasDerivAt (fun η ↦ (u η).2.1 * Real.sin (u η).1)
        (Real.sin (u ξ).1 *
            (h - Ω + s * (u ξ).2.2 + ((u ξ).2.2 ^ 2 - μ) * Real.cos (u ξ).1) -
          α * s * ((u ξ).2.1 * Real.sin (u ξ).1)) ξ := hvξ.snd.fst
    have hq1 : HasDerivAt (fun η ↦ (u η).2.2)
        (α * Ω - β / (1 + ccp * Real.cos (u ξ).1) - α * s * (u ξ).2.2 -
          (s + 2 * (u ξ).2.2 * Real.cos (u ξ).1) / Real.sin (u ξ).1 *
            ((u ξ).2.1 * Real.sin (u ξ).1)) ξ := hvξ.snd.snd
    have hp_eq : (fun η ↦ (u η).2.1) =
        fun η ↦ ((u η).2.1 * Real.sin (u η).1) / Real.sin (u η).1 :=
      funext fun η ↦ (mul_div_cancel_right₀ _ (hsin η)).symm
    have hp : HasDerivAt (fun η ↦ (u η).2.1)
        (h - Ω - α * s * (u ξ).2.1 + s * (u ξ).2.2 -
          ((u ξ).2.1 ^ 2 - (u ξ).2.2 ^ 2 + μ) * Real.cos (u ξ).1) ξ := by
      rw [hp_eq]; convert hψ.div hθ.sin (hsin ξ) using 1; field_simp [hsin ξ]; ring
    have hq : HasDerivAt (fun η ↦ (u η).2.2)
        (α * Ω - β / (1 + ccp * Real.cos (u ξ).1) - s * (u ξ).2.1 - α * s * (u ξ).2.2 -
          2 * (u ξ).2.1 * (u ξ).2.2 * Real.cos (u ξ).1) ξ := by
      convert hq1 using 1; field_simp [hsin ξ]; ring
    exact ⟨hθ, hp, hq⟩

/-- Flow-invariance of the north-pole blow-up chart $\{\theta = 0\}$ under the desingularized
coherent-structure ODE. -/
theorem isCoherent2Sol_chartZero_iff (α β ccp h μ s Ω : ℝ) (p q : ℝ → ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (0, p ξ, q ξ)) ↔
      ∀ ξ,
        HasDerivAt p (h - Ω - α * s * p ξ + s * q ξ - (p ξ ^ 2 - q ξ ^ 2 + μ)) ξ ∧
          HasDerivAt q
            (α * Ω - β / (1 + ccp) - s * p ξ - α * s * q ξ - 2 * p ξ * q ξ) ξ := by
  rw [isCoherent2Sol_iff_components]
  have h0 : ∀ ξ : ℝ, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 ξ := fun ξ ↦ hasDerivAt_const ξ 0
  simp [h0]

/-- Flow-invariance of the south-pole blow-up chart $\{\theta = \pi\}$ under the desingularized
coherent-structure ODE. -/
theorem isCoherent2Sol_chartPi_iff (α β ccp h μ s Ω : ℝ) (p q : ℝ → ℝ) :
    IsCoherent2Sol α β ccp h μ s Ω (fun ξ ↦ (Real.pi, p ξ, q ξ)) ↔
      ∀ ξ,
        HasDerivAt p (h - Ω - α * s * p ξ + s * q ξ + (p ξ ^ 2 - q ξ ^ 2 + μ)) ξ ∧
          HasDerivAt q
            (α * Ω - β / (1 - ccp) - s * p ξ - α * s * q ξ + 2 * p ξ * q ξ) ξ := by
  rw [isCoherent2Sol_iff_components]
  refine forall_congr' fun ξ ↦ ?_
  simp only [Real.sin_pi, zero_mul, Real.cos_pi, mul_neg_one, sub_neg_eq_add, ← sub_eq_add_neg]
  exact ⟨fun ⟨_, hp, hq⟩ ↦ ⟨hp, hq⟩, fun ⟨hp, hq⟩ ↦ ⟨hasDerivAt_const ξ Real.pi, hp, hq⟩⟩

/-- Positivity of the Slonczewski denominator $1 + c_p \cos \theta$ for $c_p \in (-1, 1)$. -/
theorem one_add_ccp_mul_cos_pos {ccp : ℝ} (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    0 < 1 + ccp * Real.cos θ := by
  obtain ⟨h1, h2⟩ := hccp
  have hcos := Real.cos_le_one θ
  have hncos := Real.neg_one_le_cos θ
  rcases le_or_gt 0 (Real.cos θ) with hc | hc <;> nlinarith

/-- Smoothness ($C^\infty$) of the desingularized blow-up vector field for $c_p \in (-1, 1)$. -/
theorem contDiff_coherent2Field {α β ccp h μ s Ω : ℝ} (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (coherent2Field α β ccp h μ s Ω) := by
  rw [coherent2Field_def]
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ u.1) := contDiff_fst
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ u.2.1) := contDiff_fst.comp contDiff_snd
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ u.2.2) := contDiff_snd.comp contDiff_snd
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ Real.sin u.1) := Real.contDiff_sin.comp hθ
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ Real.cos u.1) := Real.contDiff_cos.comp hθ
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ 1 + ccp * Real.cos u.1) :=
    contDiff_const.add (contDiff_const.mul hcos)
  have hdiv : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ × ℝ × ℝ ↦ β / (1 + ccp * Real.cos u.1)) :=
    contDiff_const.div hden fun u ↦ (one_add_ccp_mul_cos_pos hccp u.1).ne'
  refine ContDiff.prodMk (hsin.mul hp) (ContDiff.prodMk ?_ ?_)
  · exact (((contDiff_const.sub (contDiff_const.mul hp)).add (contDiff_const.mul hq)).sub
      ((((hp.pow 2).sub (hq.pow 2)).add contDiff_const).mul hcos))
  · exact ((((contDiff_const.sub hdiv).sub (contDiff_const.mul hp)).sub
      (contDiff_const.mul hq)).sub (((contDiff_const.mul hp).mul hq).mul hcos))

/-- Bootstrap regularity: for $c_p \in (-1, 1)$, every everywhere-differentiable solution of the
desingularized blow-up ODE system is automatically $C^\infty$ smooth. -/
theorem IsCoherent2Sol.contDiff {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hu : IsCoherent2Sol α β ccp h μ s Ω u) :
    ContDiff ℝ (⊤ : ℕ∞) u := by
  have hdiff : Differentiable ℝ u := fun ξ ↦ (hu ξ).differentiableAt
  have hderiv : deriv u = fun ξ ↦ coherent2Field α β ccp h μ s Ω (u ξ) :=
    funext fun ξ ↦ (hu ξ).deriv
  have hF := contDiff_coherent2Field (α := α) (β := β) (h := h) (μ := μ) (s := s) (Ω := Ω) hccp
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, (fun hω ↦ nomatch hω), ?_⟩
    rw [hderiv]
    exact (hF.of_le (by simp)).comp ih

/-- Traveling-precessing coherent magnetization ansatz
$m(x, t) = \mathrm{sphericalMag}(\theta(x - s t), \phi(x - s t) + \Omega t)$. -/
noncomputable def coherentAnsatz (s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ϕ : ℝ → ℝ) (x t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  sphericalMag (u (x - s * t)).1 (ϕ (x - s * t) + Ω * t)

theorem coherentAnsatz_def :
    coherentAnsatz = fun (s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ϕ : ℝ → ℝ) (x t : ℝ) ↦
      sphericalMag (u (x - s * t)).1 (ϕ (x - s * t) + Ω * t) := by rfl
@[simp] theorem coherentAnsatz_apply (s Ω : ℝ) (u : ℝ → ℝ × ℝ × ℝ) (ϕ : ℝ → ℝ) (x t : ℝ) :
    coherentAnsatz s Ω u ϕ x t = sphericalMag (u (x - s * t)).1 (ϕ (x - s * t) + Ω * t) := by rfl

/-- Every solution $u = (\theta, p, q)$ of the desingularized coherent-structure ODE with $c_p \in
(-1, 1)$ and azimuthal antiderivative $\phi' = q$ lifts via `coherentAnsatz` to a smooth global
unit-sphere solution of the LLGS PDE, including across points where $\sin \theta = 0$. -/
theorem coherentAnsatz_isLLGSSolution {α β ccp h μ s Ω : ℝ} {u : ℝ → ℝ × ℝ × ℝ} {ϕ : ℝ → ℝ}
    (hccp : ccp ∈ Set.Ioo (-1 : ℝ) 1) (hu : IsCoherent2Sol α β ccp h μ s Ω u)
    (hϕ : ∀ ξ, HasDerivAt ϕ (u ξ).2.2 ξ) :
    IsLLGSSolution α β ccp h μ (coherentAnsatz s Ω u ϕ) := by
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u := hu.contDiff hccp
  have hϕ_smooth : ContDiff ℝ (⊤ : ℕ∞) ϕ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun ξ ↦ (hϕ ξ).differentiableAt, ?_⟩
    rw [funext fun ξ ↦ (hϕ ξ).deriv]
    exact (contDiff_snd.comp contDiff_snd).comp hu_smooth
  have hu_comp := (isCoherent2Sol_iff_components α β ccp h μ s Ω u).mp hu
  rw [isLLGSSolution_iff]
  refine ⟨fun x t ↦ sphericalMag_mem_unitSphere _ _, ?_, ?_, ?_⟩
  · intro x t
    have hξt := hasDerivAt_sub_mul x s t
    have hθt := hasDerivAt_comp_real (hu_comp (x - s * t)).1 hξt
    have hφt := (hasDerivAt_comp_real (hϕ (x - s * t)) hξt).add (hasDerivAt_const_mul_id Ω t)
    exact (hasDerivAt_sphericalMag hθt hφt).differentiableAt
  · intro x t
    have hξx : ContDiff ℝ (⊤ : ℕ∞) (fun x' ↦ x' - s * t) := contDiff_id.sub contDiff_const
    have hθx : ContDiff ℝ (⊤ : ℕ∞) (fun x' ↦ (u (x' - s * t)).1) :=
      contDiff_fst.comp (hu_smooth.comp hξx)
    have hφx : ContDiff ℝ (⊤ : ℕ∞) (fun x' ↦ ϕ (x' - s * t) + Ω * t) :=
      (hϕ_smooth.comp hξx).add contDiff_const
    have hm_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x' ↦ coherentAnsatz s Ω u ϕ x' t) := by
      simp_rw [coherentAnsatz_apply, sphericalMag_def]
      exact ((((Real.contDiff_cos.comp hφx).mul (Real.contDiff_sin.comp hθx)).smul
        contDiff_const).add (((Real.contDiff_sin.comp hφx).mul
          (Real.contDiff_sin.comp hθx)).smul contDiff_const)).add
        ((Real.contDiff_cos.comp hθx).smul contDiff_const)
    exact (hm_smooth.of_le (by simp)).contDiffAt
  · intro x t
    set ξ := x - s * t
    set θ := (u ξ).1
    set p := (u ξ).2.1
    set q := (u ξ).2.2
    set φ := ϕ ξ + Ω * t
    set p' := h - Ω - α * s * p + s * q - (p ^ 2 - q ^ 2 + μ) * Real.cos θ
    set q' := α * Ω - β / (1 + ccp * Real.cos θ) - s * p - α * s * q - 2 * p * q * Real.cos θ
    have hm_t :
        HasDerivAt (fun t' ↦ coherentAnsatz s Ω u ϕ x t')
          ((-Real.sin φ * (q * (-s) + Ω) * Real.sin θ +
              Real.cos φ * (Real.cos θ * (Real.sin θ * p * (-s)))) • e1Vec +
            (Real.cos φ * (q * (-s) + Ω) * Real.sin θ +
              Real.sin φ * (Real.cos θ * (Real.sin θ * p * (-s)))) • e2Vec +
            (-Real.sin θ * (Real.sin θ * p * (-s))) • e3Vec) t := by
      have hξt := hasDerivAt_sub_mul x s t
      have hθt := hasDerivAt_comp_real (hu_comp ξ).1 hξt
      have hφt := (hasDerivAt_comp_real (hϕ ξ) hξt).add (hasDerivAt_const_mul_id Ω t)
      exact hasDerivAt_sphericalMag hθt hφt
    have hm_x_fun : ∀ y : ℝ,
        deriv (fun x' ↦ coherentAnsatz s Ω u ϕ x' t) y =
          (-Real.sin (ϕ (y - s * t) + Ω * t) * (u (y - s * t)).2.2 * Real.sin (u (y - s * t)).1 +
              Real.cos (ϕ (y - s * t) + Ω * t) *
                (Real.cos (u (y - s * t)).1 *
                  (Real.sin (u (y - s * t)).1 * (u (y - s * t)).2.1))) • e1Vec +
            (Real.cos (ϕ (y - s * t) + Ω * t) * (u (y - s * t)).2.2 * Real.sin (u (y - s * t)).1 +
              Real.sin (ϕ (y - s * t) + Ω * t) *
                (Real.cos (u (y - s * t)).1 *
                  (Real.sin (u (y - s * t)).1 * (u (y - s * t)).2.1))) • e2Vec +
            (-Real.sin (u (y - s * t)).1 *
              (Real.sin (u (y - s * t)).1 * (u (y - s * t)).2.1)) • e3Vec := by
      intro y
      have hξx : HasDerivAt (fun x' ↦ x' - s * t) 1 y := (hasDerivAt_id y).sub_const (s * t)
      have hθx : HasDerivAt (fun x' ↦ (u (x' - s * t)).1)
          (Real.sin (u (y - s * t)).1 * (u (y - s * t)).2.1) y := by
        have hc := hasDerivAt_comp_real (hu_comp (y - s * t)).1 hξx
        rwa [mul_one] at hc
      have hφx : HasDerivAt (fun x' ↦ ϕ (x' - s * t) + Ω * t) (u (y - s * t)).2.2 y := by
        have hc := (hasDerivAt_comp_real (hϕ (y - s * t)) hξx).add_const (Ω * t)
        rwa [mul_one] at hc
      exact (hasDerivAt_sphericalMag hθx hφx).deriv
    have hξx0 : HasDerivAt (fun y ↦ y - s * t) 1 x := (hasDerivAt_id x).sub_const (s * t)
    have hθx0 : HasDerivAt (fun y ↦ (u (y - s * t)).1) (Real.sin θ * p) x := by
      have hc := hasDerivAt_comp_real (hu_comp ξ).1 hξx0; rwa [mul_one] at hc
    have hpx0 : HasDerivAt (fun y ↦ (u (y - s * t)).2.1) p' x := by
      have hc := hasDerivAt_comp_real (hu_comp ξ).2.1 hξx0; rwa [mul_one] at hc
    have hqx0 : HasDerivAt (fun y ↦ (u (y - s * t)).2.2) q' x := by
      have hc := hasDerivAt_comp_real (hu_comp ξ).2.2 hξx0; rwa [mul_one] at hc
    have hφx0 : HasDerivAt (fun y ↦ ϕ (y - s * t) + Ω * t) q x := by
      have hc := (hasDerivAt_comp_real (hϕ ξ) hξx0).add_const (Ω * t); rwa [mul_one] at hc
    have hd1 := ((hφx0.sin.neg.mul hqx0).mul hθx0.sin).add
      (hφx0.cos.mul (hθx0.cos.mul (hθx0.sin.mul hpx0)))
    have hd2 := ((hφx0.cos.mul hqx0).mul hθx0.sin).add
      (hφx0.sin.mul (hθx0.cos.mul (hθx0.sin.mul hpx0)))
    have hd3 := (hθx0.sin.neg.mul (hθx0.sin.mul hpx0))
    have hm_xx :
        HasDerivAt (deriv (fun x' ↦ coherentAnsatz s Ω u ϕ x' t))
          ((((-(Real.cos φ * q) * q + -Real.sin φ * q') * Real.sin θ +
                -Real.sin φ * q * (Real.cos θ * (Real.sin θ * p))) +
              (-Real.sin φ * q * (Real.cos θ * (Real.sin θ * p)) +
                Real.cos φ * ((-Real.sin θ * (Real.sin θ * p)) * (Real.sin θ * p) +
                  Real.cos θ * (Real.cos θ * (Real.sin θ * p) * p + Real.sin θ * p')))) • e1Vec +
            ((((-Real.sin φ * q * q + Real.cos φ * q') * Real.sin θ +
                Real.cos φ * q * (Real.cos θ * (Real.sin θ * p))) +
              (Real.cos φ * q * (Real.cos θ * (Real.sin θ * p)) +
                Real.sin φ * ((-Real.sin θ * (Real.sin θ * p)) * (Real.sin θ * p) +
                  Real.cos θ * (Real.cos θ * (Real.sin θ * p) * p + Real.sin θ * p'))))) • e2Vec +
            ((-(Real.cos θ * (Real.sin θ * p)) * (Real.sin θ * p) +
              -Real.sin θ * (Real.cos θ * (Real.sin θ * p) * p + Real.sin θ * p'))) • e3Vec) x := by
      rw [funext hm_x_fun]
      exact ((hd1.smul_const e1Vec).add (hd2.smul_const e2Vec)).add (hd3.smul_const e3Vec)
    dsimp only
    rw [hm_t.deriv, hm_xx.deriv]
    have hcθ2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hcθ3 : Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := by
      rw [pow_succ', hcθ2]
    have hcφ2 : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq φ]
    have hfold_ξ : x - s * t = ξ := rfl
    have hfold_θ : (u ξ).1 = θ := rfl
    have hfold_φ : ϕ ξ + Ω * t = φ := rfl
    apply vec3_ext <;>
    · simp only [coherentAnsatz_apply, effectiveField_apply, slonczewskiTorqueField_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        vec3Cross_apply_zero, vec3Cross_apply_one, vec3Cross_apply_two,
        sphericalMag_apply_zero, sphericalMag_apply_one, sphericalMag_apply_two,
        e1Vec_apply_zero, e1Vec_apply_one, e1Vec_apply_two,
        e2Vec_apply_zero, e2Vec_apply_one, e2Vec_apply_two,
        e3Vec_apply_zero, e3Vec_apply_one, e3Vec_apply_two]
      rw [hfold_ξ, hfold_θ, hfold_φ]
      dsimp only [p', q']
      ring_nf
      try simp only [hcθ2, hcθ3]
      try simp only [hcφ2]
      ring


end Papers.arxiv_1907_07470

end
