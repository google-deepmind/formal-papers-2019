module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Gromov, Amit Sever, "The
   Holographic Fishchain", arXiv:1903.10508 (v3), https://arxiv.org/abs/1903.10508, DOI:
   https://doi.org/10.1103/PhysRevLett.123.081602. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1903_10508.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Graph-Building Operator, Classical Hamiltonian, and 4D Lagrangians

Derivation of the 4D classical fishchain Hamiltonian `\label{H1}`, the Polyakov-type
Lagrangian `\label{Lpo}`, and the Nambu-Goto-type Lagrangian `\label{Sng}` from the
graph-building integral operator `\label{gb}` of Gromov and Sever's holographic fishchain
(`arXiv:1903.10508v3`, Section 2).

## Main declarations

* `Papers.arxiv_1903_10508.newtonianKernel_four`: explicit 4D Newtonian kernel formula
  `G₄(x) = (4π² ‖x‖²)⁻¹`.
* `Papers.arxiv_1903_10508.graphKernelFactor`, `Papers.arxiv_1903_10508.graphKernel`,
  `Papers.arxiv_1903_10508.graphOperator`: graph-building integral kernel and operator
  `\widehat B`.
* `Papers.arxiv_1903_10508.fishchainHamiltonian4D`: 4D fishchain Hamiltonian Eq. (5).
* `Papers.arxiv_1903_10508.integral_laplacian_mul_fishnetPropagator`,
  `Papers.arxiv_1903_10508.integral_prod_laplacian_mul_graphKernel`,
  `Papers.arxiv_1903_10508.weak_eigenvalue_eq_implies_hamiltonian_eq_zero`: Green's
  identity cancellation showing that `(B̂ - 1) Ψ = 0` implies `H ∘ Ψ = 0` weakly against
  `C_c²` product test functions.
* `Papers.arxiv_1903_10508.legendreTransform_fishchainHamiltonian4D`: Legendre transform from
  `fishchainHamiltonian4D` to `polyakovLagrangian4D`.
* `Papers.arxiv_1903_10508.polyakovLagrangian4D_ge_nambuGotoLagrangian4D`,
  `Papers.arxiv_1903_10508.polyakovLagrangian4D_eq_nambuGotoLagrangian4D_iff`: extremization of
  the einbein `γ > 0` yielding `nambuGotoLagrangian4D`.
* `Papers.arxiv_1903_10508.polyakovLagrangian4D_reparam`,
  `Papers.arxiv_1903_10508.nambuGotoLagrangian4D_reparam`,
  `Papers.arxiv_1903_10508.xi_root_of_unity_invariant`: time-reparametrization covariance and
  `2J`-th root symmetry of the coupling `ξ`.

## Source correspondence

* `main.tex:190` (`\label{gb}`): `graphKernel`, `graphKernelFactor`, `graphOperator`
* `main.tex:198-200` (`\label{H1}`): `fishchainHamiltonian4D`,
  `integral_laplacian_mul_fishnetPropagator`, `integral_prod_laplacian_mul_graphKernel`,
  `weak_eigenvalue_eq_implies_hamiltonian_eq_zero`
* `main.tex:203-205` (`\label{Lpo}`): `legendreTransform_fishchainHamiltonian4D`,
  `hasFDerivAt_fishchainHamiltonian4D_update`, `inverseLegendre_fishchainHamiltonian4D`
* `main.tex:207-211` (`\label{Sng}`): `polyakovLagrangian4D_ge_nambuGotoLagrangian4D`,
  `polyakovLagrangian4D_eq_nambuGotoLagrangian4D_iff`, `deriv_polyakovLagrangian4D_eq_zero_iff`,
  `polyakovLagrangian4D_reparam`, `nambuGotoLagrangian4D_reparam`
* `main.tex:217-218`: `graphKernel_eq_pow_mul`, `xi_root_of_unity_invariant`
-/

public section

namespace Papers.arxiv_1903_10508

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology

open scoped RealInnerProductSpace

/-! ### 4D Newtonian kernel and graph-building operator -/

/-- The 4D Newtonian kernel is `G₄(x) = (4π² ‖x‖²)⁻¹` (totalized to `0` at `x = 0`). -/
theorem newtonianKernel_four (x : Vec4) :
    TauCeti.newtonianKernel 4 x = (4 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹ := by
  have hvol : volume.real (ball (0 : Vec4) 1) = Real.pi ^ 2 / 2 := by
    rw [Measure.real_def,
      InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) (0 : Vec4) 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [TauCeti.newtonianKernel_def, hvol]
  have hnorm : ‖x‖ ^ (2 - ((4 : ℕ) : ℝ)) = (‖x‖ ^ 2)⁻¹ := by
    have hexp : 2 - ((4 : ℕ) : ℝ) = -(2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  rw [hnorm, mul_inv]
  norm_num
  ring

/-- Single-site factor `(ξ² / π²) / (‖y₀ - y₁‖² ‖x - y₀‖²)` of the graph-building kernel
(`\label{gb}`, `main.tex:190`). -/
noncomputable def graphKernelFactor (xi : ℝ) (y₀ y₁ x : Vec4) : ℝ :=
  (xi ^ 2 / Real.pi ^ 2) / (‖y₀ - y₁‖ ^ 2 * ‖x - y₀‖ ^ 2)

lemma graphKernelFactor_def (xi : ℝ) (y₀ y₁ x : Vec4) :
    graphKernelFactor xi y₀ y₁ x = (xi ^ 2 / Real.pi ^ 2) / (‖y₀ - y₁‖ ^ 2 * ‖x - y₀‖ ^ 2) := by
  rw [graphKernelFactor]

/-- Decomposition of a single-site factor into the nearest-neighbor propagator and the 4D
Newtonian kernel `TauCeti.newtonianKernel 4`. -/
theorem graphKernelFactor_eq_mul_newtonianKernel (xi : ℝ) (y₀ y₁ x : Vec4) :
    graphKernelFactor xi y₀ y₁ x =
      (4 * xi ^ 2 / ‖y₀ - y₁‖ ^ 2) * TauCeti.newtonianKernel 4 (x - y₀) := by
  rw [graphKernelFactor_def, newtonianKernel_four]
  by_cases ha : ‖y₀ - y₁‖ ^ 2 = 0
  · simp [ha]
  · by_cases hb : ‖x - y₀‖ ^ 2 = 0
    · simp [hb]
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp

/-- Graph-building integral kernel `B(y, x)` (`\label{gb}`, `main.tex:190`). -/
noncomputable def graphKernel (J : ℕ) [NeZero J] (xi : ℝ) (y x : Fin J → Vec4) : ℝ :=
  ∏ i : Fin J, (xi ^ 2 / Real.pi ^ 2) / (‖y i - y (i + 1)‖ ^ 2 * ‖x i - y i‖ ^ 2)

lemma graphKernel_def (J : ℕ) [NeZero J] (xi : ℝ) (y x : Fin J → Vec4) :
    graphKernel J xi y x =
      ∏ i : Fin J, (xi ^ 2 / Real.pi ^ 2) / (‖y i - y (i + 1)‖ ^ 2 * ‖x i - y i‖ ^ 2) := by
  rw [graphKernel]

theorem graphKernel_eq_prod_factor (J : ℕ) [NeZero J] (xi : ℝ) (y x : Fin J → Vec4) :
    graphKernel J xi y x = ∏ i : Fin J, graphKernelFactor xi (y i) (y (i + 1)) (x i) := by
  rw [graphKernel_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [graphKernelFactor_def]

theorem graphKernel_eq_mul_prod_newtonianKernel (J : ℕ) [NeZero J] (xi : ℝ)
    (y x : Fin J → Vec4) :
    graphKernel J xi y x =
      (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
        ∏ i : Fin J, TauCeti.newtonianKernel 4 (x i - y i) := by
  rw [graphKernel_eq_prod_factor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact graphKernelFactor_eq_mul_newtonianKernel xi (y i) (y (i + 1)) (x i)

/-- The graph-building kernel depends on `ξ` solely through `ξ ^ (2 * J)` (`main.tex:217`). -/
theorem graphKernel_eq_pow_mul (J : ℕ) [NeZero J] (xi : ℝ) (y x : Fin J → Vec4) :
    graphKernel J xi y x =
      xi ^ (2 * J) *
        ∏ i : Fin J, (1 / Real.pi ^ 2) / (‖y i - y (i + 1)‖ ^ 2 * ‖x i - y i‖ ^ 2) := by
  rw [graphKernel_def]
  have hterm : ∀ i : Fin J,
      (xi ^ 2 / Real.pi ^ 2) / (‖y i - y (i + 1)‖ ^ 2 * ‖x i - y i‖ ^ 2) =
        xi ^ 2 * ((1 / Real.pi ^ 2) / (‖y i - y (i + 1)‖ ^ 2 * ‖x i - y i‖ ^ 2)) := fun i ↦ by
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]

/-- Graph-building integral operator `(B̂ ψ)(x) = ∫ y, B(y, x) ψ(y)` (`\label{gb}`). -/
noncomputable def graphOperator (J : ℕ) [NeZero J] (xi : ℝ) (psi : (Fin J → Vec4) → ℝ)
    (x : Fin J → Vec4) : ℝ :=
  ∫ y : Fin J → Vec4, graphKernel J xi y x * psi y

lemma graphOperator_def (J : ℕ) [NeZero J] (xi : ℝ) (psi : (Fin J → Vec4) → ℝ)
    (x : Fin J → Vec4) :
    graphOperator J xi psi x = ∫ y : Fin J → Vec4, graphKernel J xi y x * psi y := by
  rw [graphOperator]

/-- Classical 4D fishchain Hamiltonian `H = ∏_i ‖p_i‖² - ∏_i 4ξ² / ‖x_i - x_{i+1}‖²`
(`\label{H1}`, `main.tex:200`). -/
noncomputable def fishchainHamiltonian4D (J : ℕ) [NeZero J] (xi : ℝ)
    (x p : Fin J → Vec4) : ℝ :=
  (∏ i : Fin J, ‖p i‖ ^ 2) - ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)

lemma fishchainHamiltonian4D_def (J : ℕ) [NeZero J] (xi : ℝ) (x p : Fin J → Vec4) :
    fishchainHamiltonian4D J xi x p =
      (∏ i : Fin J, ‖p i‖ ^ 2) - ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := by
  rw [fishchainHamiltonian4D]

/-! ### Green's identity and reduction of `(B̂ - 1) Ψ = 0` to `H ∘ Ψ = 0` -/

/-- Exact 4D Green's identity for the fishnet propagator (`main.tex:198`). -/
theorem integral_laplacian_mul_fishnetPropagator (xi : ℝ) {f : Vec4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (y : Vec4) :
    ∫ x : Vec4, (-Δ f x) * (xi ^ 2 / Real.pi ^ 2 / ‖x - y‖ ^ 2) = 4 * xi ^ 2 * f y := by
  have hfun : (fun x : Vec4 ↦ (-Δ f x) * (xi ^ 2 / Real.pi ^ 2 / ‖x - y‖ ^ 2)) =
      fun x : Vec4 ↦ (4 * xi ^ 2) * (-(Δ f x * TauCeti.newtonianKernel 4 (x - y))) := by
    funext x
    rw [newtonianKernel_four]
    by_cases h : ‖x - y‖ ^ 2 = 0
    · simp [h]
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
  rw [hfun, integral_const_mul, integral_neg,
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := 4)
      (by norm_num) (by norm_num) hf hc y]
  ring

/-- Single-site Green's identity against `graphKernelFactor`. -/
theorem integral_laplacian_mul_graphKernelFactor (xi : ℝ) {f : Vec4 → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (y₀ y₁ : Vec4) :
    ∫ x : Vec4, (-Δ f x) * graphKernelFactor xi y₀ y₁ x =
      (4 * xi ^ 2 / ‖y₀ - y₁‖ ^ 2) * f y₀ := by
  have hfun : (fun x : Vec4 ↦ (-Δ f x) * graphKernelFactor xi y₀ y₁ x) =
      fun x : Vec4 ↦
        (4 * xi ^ 2 / ‖y₀ - y₁‖ ^ 2) * (-(Δ f x * TauCeti.newtonianKernel 4 (x - y₀))) := by
    funext x
    rw [graphKernelFactor_eq_mul_newtonianKernel]
    ring
  rw [hfun, integral_const_mul, integral_neg,
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := 4)
      (by norm_num) (by norm_num) hf hc y₀]
  ring

/-- `J`-fold product Green's identity cancelling the spoke propagators of `graphKernel`
against `∏_i (-Δ φ_i)` (`main.tex:198-200`). -/
theorem integral_prod_laplacian_mul_graphKernel (J : ℕ) [NeZero J] (xi : ℝ)
    (φ : Fin J → Vec4 → ℝ) (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hsupp : ∀ i, HasCompactSupport (φ i)) (y : Fin J → Vec4) :
    ∫ x : Fin J → Vec4, (∏ i : Fin J, (-Δ (φ i) (x i))) * graphKernel J xi y x =
      (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) * (∏ i : Fin J, φ i (y i)) := by
  have hfun :
      (fun x : Fin J → Vec4 ↦ (∏ i : Fin J, (-Δ (φ i) (x i))) * graphKernel J xi y x) =
        fun x : Fin J → Vec4 ↦
          (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
            ∏ i : Fin J, ((-Δ (φ i) (x i)) * TauCeti.newtonianKernel 4 (x i - y i)) := by
    funext x
    rw [graphKernel_eq_mul_prod_newtonianKernel, Finset.prod_mul_distrib]
    ring
  rw [hfun, integral_const_mul,
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun i z ↦ (-Δ (φ i) z) * TauCeti.newtonianKernel 4 (z - y i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hneg : (fun z : Vec4 ↦ (-Δ (φ i) z) * TauCeti.newtonianKernel 4 (z - y i)) =
      fun z : Vec4 ↦ -(Δ (φ i) z * TauCeti.newtonianKernel 4 (z - y i)) := by
    funext z
    ring
  rw [hneg, integral_neg,
    TauCeti.integral_laplacian_mul_newtonianKernel_sub (n := 4)
      (by norm_num) (by norm_num) (hφ i) (hsupp i) (y i),
    neg_neg]

/-- `J`-fold product Green's identity using positive Laplacians `∏_i Δ φ_i`, picking up `(-1)^J`
(`main.tex:198`). -/
theorem integral_prod_laplacian_pos_mul_graphKernel (J : ℕ) [NeZero J] (xi : ℝ)
    (φ : Fin J → Vec4 → ℝ) (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hsupp : ∀ i, HasCompactSupport (φ i)) (y : Fin J → Vec4) :
    ∫ x : Fin J → Vec4, (∏ i : Fin J, Δ (φ i) (x i)) * graphKernel J xi y x =
      (-1 : ℝ) ^ J *
        ((∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) * (∏ i : Fin J, φ i (y i))) := by
  have hneg : ∀ x : Fin J → Vec4,
      (∏ i : Fin J, (-Δ (φ i) (x i))) = (-1 : ℝ) ^ J * ∏ i : Fin J, Δ (φ i) (x i) := by
    intro x
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  have hone : (-1 : ℝ) ^ J * (-1 : ℝ) ^ J = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hfun : (fun x : Fin J → Vec4 ↦ (∏ i : Fin J, Δ (φ i) (x i)) * graphKernel J xi y x) =
      fun x : Fin J → Vec4 ↦
        (-1 : ℝ) ^ J * ((∏ i : Fin J, (-Δ (φ i) (x i))) * graphKernel J xi y x) := by
    funext x
    rw [hneg x, ← mul_assoc, ← mul_assoc, hone, one_mul]
  rw [hfun, integral_const_mul, integral_prod_laplacian_mul_graphKernel J xi φ hφ hsupp y]

private lemma continuous_prod_neg_laplacian {J : ℕ} (φ : Fin J → Vec4 → ℝ)
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) :
    Continuous (fun x : Fin J → Vec4 ↦ ∏ i : Fin J, (-Δ (φ i) (x i))) := by
  have hterm : ∀ i : Fin J, Continuous (fun x : Fin J → Vec4 ↦ -Δ (φ i) (x i)) :=
    fun i ↦ ((hφ i).continuous_laplacian.neg).comp (continuous_apply i)
  fun_prop

private lemma hasCompactSupport_prod_neg_laplacian {J : ℕ} (φ : Fin J → Vec4 → ℝ)
    (hsupp : ∀ i, HasCompactSupport (φ i)) :
    HasCompactSupport (fun x : Fin J → Vec4 ↦ ∏ i : Fin J, (-Δ (φ i) (x i))) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun i ↦ (hsupp i).laplacian.isCompact) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  intro i _
  by_contra hi
  apply hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [image_eq_zero_of_notMem_tsupport hi, neg_zero]

/-- Weak equivalence between `(B̂ - 1) Ψ = 0` and `H ∘ Ψ = 0` (`\label{H1}`,
`main.tex:198-200`) tested against `C_c²` product test functions. -/
theorem weak_eigenvalue_eq_implies_hamiltonian_eq_zero (J : ℕ) [NeZero J] (xi : ℝ)
    (psi : (Fin J → Vec4) → ℝ) (φ : Fin J → Vec4 → ℝ)
    (hφ : ∀ i, ContDiff ℝ 2 (φ i)) (hsupp : ∀ i, HasCompactSupport (φ i))
    (hIntProd : Integrable (fun p : (Fin J → Vec4) × (Fin J → Vec4) ↦
      (∏ i : Fin J, (-Δ (φ i) (p.1 i))) * (graphKernel J xi p.2 p.1 * psi p.2)))
    (hIntPsi : Integrable (fun y : Fin J → Vec4 ↦
      (∏ i : Fin J, (-Δ (φ i) (y i))) * psi y))
    (hweak : ∫ x : Fin J → Vec4,
      (∏ i : Fin J, (-Δ (φ i) (x i))) * (graphOperator J xi psi x - psi x) = 0) :
    ∫ y : Fin J → Vec4,
      ((∏ i : Fin J, (-Δ (φ i) (y i))) -
        (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) * (∏ i : Fin J, φ i (y i))) *
        psi y = 0 := by
  have hIntB : Integrable (fun x : Fin J → Vec4 ↦
      (∏ i : Fin J, (-Δ (φ i) (x i))) * graphOperator J xi psi x) := by
    have h := hIntProd.integral_prod_left
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [graphOperator_def, integral_const_mul]
  have hweak' : ∫ x : Fin J → Vec4,
      ((∏ i : Fin J, (-Δ (φ i) (x i))) * graphOperator J xi psi x -
        (∏ i : Fin J, (-Δ (φ i) (x i))) * psi x) = 0 := by
    simpa [mul_sub] using hweak
  rw [integral_sub hIntB hIntPsi, sub_eq_zero] at hweak'
  have hswap : ∫ x : Fin J → Vec4,
      (∏ i : Fin J, (-Δ (φ i) (x i))) * graphOperator J xi psi x =
      ∫ y : Fin J → Vec4,
        ((∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
          (∏ i : Fin J, φ i (y i))) * psi y := by
    calc
      ∫ x : Fin J → Vec4, (∏ i : Fin J, (-Δ (φ i) (x i))) * graphOperator J xi psi x
          = ∫ x : Fin J → Vec4, ∫ y : Fin J → Vec4,
              (∏ i : Fin J, (-Δ (φ i) (x i))) * (graphKernel J xi y x * psi y) := by
            congr 1
            funext x
            rw [graphOperator_def, integral_const_mul]
      _ = ∫ y : Fin J → Vec4, ∫ x : Fin J → Vec4,
            (∏ i : Fin J, (-Δ (φ i) (x i))) * (graphKernel J xi y x * psi y) :=
          MeasureTheory.integral_integral_swap hIntProd
      _ = ∫ y : Fin J → Vec4,
            (∫ x : Fin J → Vec4, (∏ i : Fin J, (-Δ (φ i) (x i))) * graphKernel J xi y x) *
              psi y := by
          congr 1
          funext y
          simp_rw [← mul_assoc]
          rw [integral_mul_const]
      _ = ∫ y : Fin J → Vec4,
            ((∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
              (∏ i : Fin J, φ i (y i))) * psi y := by
          congr 1
          funext y
          rw [integral_prod_laplacian_mul_graphKernel J xi φ hφ hsupp y]
  have hIntV : Integrable (fun y : Fin J → Vec4 ↦
      ((∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
        (∏ i : Fin J, φ i (y i))) * psi y) := by
    have h := hIntProd.integral_prod_right
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    simp_rw [← mul_assoc]
    rw [integral_mul_const, integral_prod_laplacian_mul_graphKernel J xi φ hφ hsupp y]
  have hsub : (fun y : Fin J → Vec4 ↦
      ((∏ i : Fin J, (-Δ (φ i) (y i))) -
        (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) * (∏ i : Fin J, φ i (y i))) *
        psi y) =
      fun y : Fin J → Vec4 ↦
        (∏ i : Fin J, (-Δ (φ i) (y i))) * psi y -
        ((∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) *
          (∏ i : Fin J, φ i (y i))) * psi y := by
    funext y
    ring
  rw [hsub, integral_sub hIntPsi hIntV, ← hswap, hweak', sub_self]

/-- Distributional formulation: if `psi` is locally integrable and `(B̂ - 1) psi = 0` against all
continuous compactly supported test functions, then `H ∘ psi = 0` weakly against `C_c²` product
test functions `φ` (under Fubini integrability). -/
theorem distributional_eigenvalue_eq_implies_hamiltonian_eq_zero (J : ℕ) [NeZero J] (xi : ℝ)
    (psi : (Fin J → Vec4) → ℝ) (hloc : LocallyIntegrable psi volume)
    (hdist : ∀ f : (Fin J → Vec4) → ℝ,
      Continuous f → HasCompactSupport f →
        ∫ x : Fin J → Vec4, f x * (graphOperator J xi psi x - psi x) = 0)
    (φ : Fin J → Vec4 → ℝ) (hφ : ∀ i, ContDiff ℝ 2 (φ i))
    (hsupp : ∀ i, HasCompactSupport (φ i))
    (hIntProd : Integrable (fun p : (Fin J → Vec4) × (Fin J → Vec4) ↦
      (∏ i : Fin J, (-Δ (φ i) (p.1 i))) * (graphKernel J xi p.2 p.1 * psi p.2))) :
    ∫ y : Fin J → Vec4,
      ((∏ i : Fin J, (-Δ (φ i) (y i))) -
        (∏ i : Fin J, (4 * xi ^ 2 / ‖y i - y (i + 1)‖ ^ 2)) * (∏ i : Fin J, φ i (y i))) *
        psi y = 0 := by
  have hcont := continuous_prod_neg_laplacian φ hφ
  have hcs := hasCompactSupport_prod_neg_laplacian φ hsupp
  have hIntPsi : Integrable (fun y : Fin J → Vec4 ↦
      (∏ i : Fin J, (-Δ (φ i) (y i))) * psi y) := by
    simpa [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport hcont hcs
  exact weak_eigenvalue_eq_implies_hamiltonian_eq_zero J xi psi φ hφ hsupp hIntProd hIntPsi
    (hdist _ hcont hcs)

/-! ### Legendre transform from `H` to Polyakov and Nambu-Goto Lagrangians -/

private lemma prod_erase_prod_eq_pow {J : ℕ} (a : Fin J → ℝ) :
    ∏ i : Fin J, (∏ k ∈ Finset.univ.erase i, a k) = (∏ k : Fin J, a k) ^ (J - 1) := by
  have hite : ∀ i : Fin J,
      (∏ k ∈ Finset.univ.erase i, a k) = ∏ k : Fin J, (if k = i then (1 : ℝ) else a k) := by
    intro i
    rw [← Finset.prod_erase_mul Finset.univ (fun k ↦ if k = i then (1 : ℝ) else a k)
      (Finset.mem_univ i), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    exact (ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hk h).elim).symm
  simp_rw [hite]
  rw [Finset.prod_comm]
  have hcol : ∀ k : Fin J,
      (∏ i : Fin J, (if k = i then (1 : ℝ) else a k)) = a k ^ (J - 1) := by
    intro k
    rw [← Finset.prod_erase_mul Finset.univ (fun i ↦ if k = i then (1 : ℝ) else a k)
      (Finset.mem_univ k), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_one]
    have hconst : ∏ i ∈ Finset.univ.erase k, (if k = i then (1 : ℝ) else a k) =
        ∏ _i ∈ Finset.univ.erase k, a k := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hi h.symm).elim
    rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hcol, Finset.prod_pow]

private lemma two_mul_nat_sub_one_pos {J : ℕ} [NeZero J] : (0 : ℝ) < 2 * (J : ℝ) - 1 := by
  have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast NeZero.pos J
  linarith

private lemma two_mul_nat_sub_one_ne_zero {J : ℕ} [NeZero J] : 2 * (J : ℝ) - 1 ≠ 0 :=
  (two_mul_nat_sub_one_pos (J := J)).ne'

private lemma two_mul_nat_pos {J : ℕ} [NeZero J] : (0 : ℝ) < 2 * (J : ℝ) := by
  have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast NeZero.pos J
  linarith

private lemma two_mul_nat_ne_zero {J : ℕ} [NeZero J] : 2 * (J : ℝ) ≠ 0 :=
  (two_mul_nat_pos (J := J)).ne'

/-- The velocity `v i = γ (2 ∏_{k ≠ i} ‖p_k‖²) p_i` equals `γ` times the `p_i`-gradient of
`fishchainHamiltonian4D` (`main.tex:203`). -/
theorem hasFDerivAt_fishchainHamiltonian4D_update (J : ℕ) [NeZero J] (xi : ℝ)
    (x p : Fin J → Vec4) (i : Fin J) :
    HasFDerivAt (fun q : Vec4 ↦ fishchainHamiltonian4D J xi x (Function.update p i q))
      (innerSL ℝ ((2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i)) (p i) := by
  have hfun : (fun q : Vec4 ↦ fishchainHamiltonian4D J xi x (Function.update p i q)) =
      fun q : Vec4 ↦
        (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖q‖ ^ 2 -
          ∏ k : Fin J, (4 * xi ^ 2 / ‖x k - x (k + 1)‖ ^ 2) := by
    funext q
    rw [fishchainHamiltonian4D_def]
    congr 1
    calc
      ∏ k : Fin J, ‖Function.update p i q k‖ ^ 2
          = (∏ k ∈ Finset.univ.erase i, ‖Function.update p i q k‖ ^ 2) *
              ‖Function.update p i q i‖ ^ 2 :=
            (Finset.prod_erase_mul Finset.univ (fun k ↦ ‖Function.update p i q k‖ ^ 2)
              (Finset.mem_univ i)).symm
      _ = (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖q‖ ^ 2 := by
            rw [Function.update_self]
            congr 1
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hfun]
  have hsq : HasFDerivAt (fun q : Vec4 ↦ ‖q‖ ^ 2) (2 • innerSL ℝ (p i)) (p i) :=
    (hasStrictFDerivAt_norm_sq (p i)).hasFDerivAt
  refine ((hsq.const_mul (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2)).sub_const _).congr_fderiv ?_
  ext w
  simp
  ring

/-- Legendre transform from the 4D fishchain Hamiltonian `\label{H1}` to the Polyakov-type
Lagrangian `\label{Lpo}` (`main.tex:203-205`). -/
theorem legendreTransform_fishchainHamiltonian4D (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hgamma : 0 < gamma) (x p : Fin J → Vec4) :
    let v : Fin J → Vec4 := fun i ↦ gamma • (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i
    ∑ i : Fin J, ⟪p i, v i⟫_ℝ - gamma * fishchainHamiltonian4D J xi x p =
      polyakovLagrangian4D J xi gamma x v := by
  intro v
  set P : ℝ := ∏ k : Fin J, ‖p k‖ ^ 2
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hinner : ∀ i : Fin J, ⟪p i, v i⟫_ℝ = 2 * gamma * P := by
    intro i
    simp only [v, smul_smul, inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖p i‖ ^ 2 = P :=
      Finset.prod_erase_mul Finset.univ (fun k ↦ ‖p k‖ ^ 2) (Finset.mem_univ i)
    calc
      gamma * (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖p i‖ ^ 2
          = 2 * gamma * ((∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖p i‖ ^ 2) := by ring
      _ = 2 * gamma * P := by rw [hmul]
  have hsum : ∑ i : Fin J, ⟪p i, v i⟫_ℝ = 2 * (J : ℝ) * gamma * P := by
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvi_sq : ∀ i : Fin J,
      ‖v i‖ ^ 2 = 4 * gamma ^ 2 * P * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by
    intro i
    simp only [v, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      gamma ^ 2 * (2 ^ 2 * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) ^ 2) * ‖p i‖ ^ 2
          = 4 * gamma ^ 2 * ((∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖p i‖ ^ 2) *
              (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by ring
      _ = 4 * gamma ^ 2 * P * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by
            rw [Finset.prod_erase_mul Finset.univ (fun k ↦ ‖p k‖ ^ 2) (Finset.mem_univ i)]
  have hV : ∏ i : Fin J, ‖v i‖ ^ 2 =
      (2 : ℝ) ^ (2 * J) * gamma ^ (2 * J) * P ^ (2 * J - 1) := by
    simp_rw [hvi_sq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_erase_prod_eq_pow]
    have hJ : 1 ≤ J := NeZero.pos J
    have hexp : J + (J - 1) = 2 * J - 1 := by omega
    change 4 ^ J * (gamma ^ 2) ^ J * P ^ J * P ^ (J - 1) =
      (2 : ℝ) ^ (2 * J) * gamma ^ (2 * J) * P ^ (2 * J - 1)
    calc
      4 ^ J * (gamma ^ 2) ^ J * P ^ J * P ^ (J - 1)
          = (4 : ℝ) ^ J * (gamma ^ 2) ^ J * (P ^ J * P ^ (J - 1)) := by ring
      _ = ((2 : ℝ) ^ 2) ^ J * gamma ^ (2 * J) * P ^ (J + (J - 1)) := by
            rw [← pow_mul, ← pow_add]
            norm_num
      _ = (2 : ℝ) ^ (2 * J) * gamma ^ (2 * J) * P ^ (2 * J - 1) := by
            rw [← pow_mul, hexp]
  have hgamma_V : gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2 =
      (2 : ℝ) ^ (2 * J) * (gamma * P) ^ (2 * J - 1) := by
    rw [hV]
    have hJ : 1 ≤ J := NeZero.pos J
    have hexp : 2 * J = (2 * J - 1) + 1 := by omega
    have hgpow : gamma ^ (2 * J) = gamma ^ (2 * J - 1) * gamma := by
      conv_lhs => rw [hexp, pow_succ]
    rw [hgpow]
    have hg0 : gamma ≠ 0 := hgamma.ne'
    calc
      gamma⁻¹ * ((2 : ℝ) ^ (2 * J) * (gamma ^ (2 * J - 1) * gamma) * P ^ (2 * J - 1))
          = (gamma⁻¹ * gamma) *
              ((2 : ℝ) ^ (2 * J) * (gamma ^ (2 * J - 1) * P ^ (2 * J - 1))) := by ring
      _ = (2 : ℝ) ^ (2 * J) * (gamma * P) ^ (2 * J - 1) := by
            rw [inv_mul_cancel₀ hg0, one_mul, mul_pow]
  have h2J1 : (2 * (J : ℝ) - 1) ≠ 0 := two_mul_nat_sub_one_ne_zero (J := J)
  have hrpow : (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) =
      (2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1)) * (gamma * P) := by
    rw [hgamma_V, Real.mul_rpow (by positivity) (pow_nonneg (mul_nonneg hgamma.le hP0) _)]
    congr 1
    · rw [← Real.rpow_natCast (2 : ℝ) (2 * J),
        ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat]
      ring_nf
    · rw [← Real.rpow_natCast (gamma * P) (2 * J - 1),
        ← Real.rpow_mul (mul_nonneg hgamma.le hP0)]
      have hcast : ((2 * J - 1 : ℕ) : ℝ) = 2 * (J : ℝ) - 1 := by
        have h1 : 1 ≤ 2 * J := by have := NeZero.pos J; omega
        rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast, mul_one_div_cancel h2J1, Real.rpow_one]
  rw [hsum, fishchainHamiltonian4D_def, polyakovLagrangian4D_def, hrpow]
  have h2pow : (2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1)) ≠ 0 := by positivity
  field_simp [h2pow]
  ring

/-- Inversion of the Legendre map `p ↦ v` (`main.tex:203`): for nonzero velocities `v_i ≠ 0`
and `γ > 0`, solving `v_i = γ ∇_{p_i} H` yields `p_i = (2 γ P / ‖v_i‖²) v_i`. -/
theorem inverseLegendre_fishchainHamiltonian4D (J : ℕ) [NeZero J] (gamma : ℝ)
    (hgamma : 0 < gamma) (v : Fin J → Vec4) (hv : ∀ i, v i ≠ 0) :
    let P : ℝ := ((∏ i : Fin J, ‖v i‖ ^ 2) / (2 * gamma) ^ (2 * J)) ^
      ((1 : ℝ) / (2 * (J : ℝ) - 1))
    let p : Fin J → Vec4 := fun i ↦ (2 * gamma * P / ‖v i‖ ^ 2) • v i
    (∀ i, p i ≠ 0) ∧
      (∀ i, gamma • (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i = v i) := by
  intro P p
  set V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
  have hV : 0 < V := Finset.prod_pos fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hv i))
  have h2g : 0 < 2 * gamma := by positivity
  have hP : 0 < P := Real.rpow_pos_of_pos (div_pos hV (pow_pos h2g (2 * J))) _
  have hPpow : P ^ (2 * J - 1) = V / (2 * gamma) ^ (2 * J) := by
    have h1 : 1 ≤ 2 * J := by have := NeZero.pos J; omega
    have hcast : ((2 * J - 1 : ℕ) : ℝ) = 2 * (J : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← Real.rpow_natCast P (2 * J - 1),
      ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg h2g.le _)), hcast,
      one_div_mul_cancel (two_mul_nat_sub_one_ne_zero (J := J)), Real.rpow_one]
  have hp_ne : ∀ i, p i ≠ 0 := by
    intro i
    refine smul_ne_zero ?_ (hv i)
    exact div_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv i)))
  refine ⟨hp_ne, fun i ↦ ?_⟩
  have hpi_sq : ∀ k : Fin J, ‖p k‖ ^ 2 = (2 * gamma * P) ^ 2 / ‖v k‖ ^ 2 := by
    intro k
    simp only [p, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    have hvk : ‖v k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv k))
    field_simp [hvk]
  have hprodP : ∏ k : Fin J, ‖p k‖ ^ 2 = P := by
    simp_rw [hpi_sq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
    have hJ : 1 ≤ J := NeZero.pos J
    have hexp : 2 * J = (2 * J - 1) + 1 := by omega
    have hPsucc : P ^ (2 * J) = P ^ (2 * J - 1) * P := by
      conv_lhs => rw [hexp, pow_succ]
    change ((2 * gamma * P) ^ (2 * J)) / V = P
    rw [mul_pow, hPsucc, hPpow]
    have hV0 : V ≠ 0 := hV.ne'
    have h2g0 : (2 * gamma) ^ (2 * J) ≠ 0 := pow_ne_zero _ h2g.ne'
    field_simp [hV0, h2g0]
  have herase : ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2 = P / ‖p i‖ ^ 2 := by
    have hpi0 : ‖p i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hp_ne i))
    rw [eq_div_iff hpi0,
      Finset.prod_erase_mul Finset.univ (fun k ↦ ‖p k‖ ^ 2) (Finset.mem_univ i), hprodP]
  rw [smul_smul, smul_smul, herase, hpi_sq i]
  have hcoeff : gamma * (2 * (P / ((2 * gamma * P) ^ 2 / ‖v i‖ ^ 2))) *
      (2 * gamma * P / ‖v i‖ ^ 2) = 1 := by
    have hvi0 : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hv i)
    have h2gp : 2 * gamma * P ≠ 0 := by positivity
    field_simp [hvi0, h2gp]
  rw [hcoeff, one_smul]

private lemma polyakov_eq_weighted_sum (J : ℕ) [NeZero J] (xi gamma : ℝ) (x v : Fin J → Vec4) :
    let V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
    let W : ℝ := ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
    let w₁ : ℝ := (2 * (J : ℝ) - 1) / (2 * (J : ℝ))
    let w₂ : ℝ := 1 / (2 * (J : ℝ))
    let a : ℝ :=
      (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
        (gamma⁻¹ * V) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1))
    let b : ℝ := gamma * W
    polyakovLagrangian4D J xi gamma x v = 2 * (J : ℝ) * (w₁ * a + w₂ * b) := by
  intro V W w₁ w₂ a b
  rw [polyakovLagrangian4D_def]
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  have hr : (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) =
      ((2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1)))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  dsimp only [w₁, w₂, a, b, V, W]
  rw [hr]
  field_simp [hJ0]

private lemma nambuGoto_eq_weighted_geom (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hxi : 0 < xi) (hgamma : 0 < gamma) (x v : Fin J → Vec4) :
    let V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
    let W : ℝ := ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
    let w₁ : ℝ := (2 * (J : ℝ) - 1) / (2 * (J : ℝ))
    let w₂ : ℝ := 1 / (2 * (J : ℝ))
    let a : ℝ :=
      (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
        (gamma⁻¹ * V) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1))
    let b : ℝ := gamma * W
    nambuGotoLagrangian4D J xi x v = 2 * (J : ℝ) * (a ^ w₁ * b ^ w₂) := by
  intro V W w₁ w₂ a b
  set D : ℝ := ∏ i : Fin J, (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun _ _ ↦ by positivity
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := mul_nonneg hgamma.le (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hVW : V * W = (2 * xi) ^ (2 * J) * D := by
    simp only [V, W, D, ← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin J,
        ‖v i‖ ^ 2 * (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2) =
          (2 * xi) ^ 2 * (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := fun i ↦ by ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  have h2J1 : 2 * (J : ℝ) - 1 ≠ 0 := two_mul_nat_sub_one_ne_zero (J := J)
  have ha_pow : a ^ ((2 * (J : ℝ) - 1) : ℝ) = (2 : ℝ) ^ (-(2 * (J : ℝ))) * (gamma⁻¹ * V) := by
    dsimp only [a]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
      neg_mul, div_mul_cancel₀ _ h2J1, one_div_mul_cancel h2J1, Real.rpow_one]
  have hcomb : a ^ ((2 * (J : ℝ) - 1) : ℝ) * b = xi ^ (2 * J) * D := by
    rw [ha_pow]
    have hg0 : gamma ≠ 0 := hgamma.ne'
    have hpow2 : (2 : ℝ) ^ (-(2 * (J : ℝ))) * (2 * xi) ^ (2 * J) = xi ^ (2 * J) := by
      rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) (2 * J), Nat.cast_mul, Nat.cast_ofNat,
        ← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
    calc
      (2 : ℝ) ^ (-(2 * (J : ℝ))) * (gamma⁻¹ * V) * (gamma * W)
          = (gamma⁻¹ * gamma) * ((2 : ℝ) ^ (-(2 * (J : ℝ))) * (V * W)) := by ring
      _ = (2 : ℝ) ^ (-(2 * (J : ℝ))) * ((2 * xi) ^ (2 * J) * D) := by
            rw [inv_mul_cancel₀ hg0, one_mul, hVW]
      _ = ((2 : ℝ) ^ (-(2 * (J : ℝ))) * (2 * xi) ^ (2 * J)) * D := by ring
      _ = xi ^ (2 * J) * D := by rw [hpow2]
  have hw1_eq : w₁ = (2 * (J : ℝ) - 1) * w₂ := by
    dsimp only [w₁, w₂]
    ring
  have hgeom : a ^ w₁ * b ^ w₂ = xi * D ^ ((1 : ℝ) / (2 * (J : ℝ))) := by
    rw [hw1_eq, Real.rpow_mul ha0, ← Real.mul_rpow (Real.rpow_nonneg ha0 _) hb0, hcomb,
      Real.mul_rpow (pow_nonneg hxi.le _) hD0, ← Real.rpow_natCast xi (2 * J),
      ← Real.rpow_mul hxi.le, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [w₂]
    rw [mul_one_div_cancel (two_mul_nat_ne_zero (J := J)), Real.rpow_one]
  rw [nambuGotoLagrangian4D_def, hgeom]
  ring

/-- Extremization inequality: for `γ > 0`, the 4D Polyakov Lagrangian bounds the 4D Nambu-Goto
Lagrangian from below (`\label{Lpo}`, `\label{Sng}`, `main.tex:205-209`). -/
theorem polyakovLagrangian4D_ge_nambuGotoLagrangian4D (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hgamma : 0 < gamma) (x v : Fin J → Vec4) :
    nambuGotoLagrangian4D J xi x v ≤ polyakovLagrangian4D J xi gamma x v := by
  have hpoly_nonneg : 0 ≤ polyakovLagrangian4D J xi gamma x v := by
    rw [polyakovLagrangian4D_def]
    have h2J1 : 0 < 2 * (J : ℝ) - 1 := two_mul_nat_sub_one_pos (J := J)
    positivity
  rcases le_or_gt xi 0 with hxi | hxi
  · have hD0 : 0 ≤ ∏ i : Fin J, (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) :=
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have hng_nonpos : nambuGotoLagrangian4D J xi x v ≤ 0 := by
      rw [nambuGotoLagrangian4D_def]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hxi)
        (Real.rpow_nonneg hD0 _)
    exact hng_nonpos.trans hpoly_nonneg
  · have hw₁ : 0 < (2 * (J : ℝ) - 1) / (2 * (J : ℝ)) :=
      div_pos (two_mul_nat_sub_one_pos (J := J)) (two_mul_nat_pos (J := J))
    have hw₂ : 0 < 1 / (2 * (J : ℝ)) := div_pos one_pos (two_mul_nat_pos (J := J))
    have hw : (2 * (J : ℝ) - 1) / (2 * (J : ℝ)) + 1 / (2 * (J : ℝ)) = 1 := by
      have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
      field_simp [hJ0]
      ring
    have ha0 : 0 ≤ (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
        (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) := by
      positivity
    have hb0 : 0 ≤ gamma * ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := by positivity
    rw [polyakov_eq_weighted_sum J xi gamma x v,
      nambuGoto_eq_weighted_geom J xi gamma hxi hgamma x v]
    exact mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le ha0 hb0 hw)
      (two_mul_nat_pos (J := J)).le

/-- Equality characterization for `polyakovLagrangian4D ≥ nambuGotoLagrangian4D`: equality holds
iff `γ` equals the extremal value (`main.tex:207-209`). -/
theorem polyakovLagrangian4D_eq_nambuGotoLagrangian4D_iff (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hxi : 0 < xi) (hgamma : 0 < gamma) (x v : Fin J → Vec4)
    (hv : ∀ i, v i ≠ 0) (hx : ∀ i, x i ≠ x (i + 1)) :
    polyakovLagrangian4D J xi gamma x v = nambuGotoLagrangian4D J xi x v ↔
      gamma = 1 / 2 *
        ((∏ i : Fin J, ‖v i‖ ^ 2) /
          (∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)) ^ (2 * J - 1)) ^
          ((1 : ℝ) / (2 * (J : ℝ))) := by
  set V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
  set W : ℝ := ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
  have hV : 0 < V := Finset.prod_pos fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hv i))
  have hW : 0 < W := Finset.prod_pos fun i _ ↦
    div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))))
  set w₁ : ℝ := (2 * (J : ℝ) - 1) / (2 * (J : ℝ))
  set w₂ : ℝ := 1 / (2 * (J : ℝ))
  set a : ℝ :=
    (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) *
      (gamma⁻¹ * V) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1))
  set b : ℝ := gamma * W
  have hw₁ : 0 < w₁ := div_pos (two_mul_nat_sub_one_pos (J := J)) (two_mul_nat_pos (J := J))
  have hw₂ : 0 < w₂ := div_pos one_pos (two_mul_nat_pos (J := J))
  have hw : w₁ + w₂ = 1 := by
    have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
    simp only [w₁, w₂]
    field_simp [hJ0]
    ring
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  rw [polyakov_eq_weighted_sum J xi gamma x v,
    nambuGoto_eq_weighted_geom J xi gamma hxi hgamma x v,
    mul_right_inj' (two_mul_nat_ne_zero (J := J)), eq_comm,
    Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw₁ hw₂ ha0 hb0 hw]
  have h2J1_nat : 0 < 2 * J - 1 := by have := NeZero.pos J; omega
  have h1 : 1 ≤ 2 * J := by have := NeZero.pos J; omega
  have hcast : ((2 * J - 1 : ℕ) : ℝ) = 2 * (J : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have ha_nat : a ^ (2 * J - 1) = (2 : ℝ) ^ (-(2 * (J : ℝ))) * (gamma⁻¹ * V) := by
    dsimp only [a]
    rw [← Real.rpow_natCast _ (2 * J - 1), hcast,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity),
      neg_mul, div_mul_cancel₀ _ (two_mul_nat_sub_one_ne_zero (J := J)),
      one_div_mul_cancel (two_mul_nat_sub_one_ne_zero (J := J)), Real.rpow_one]
  have hab_iff : a = b ↔ gamma ^ (2 * J) = (1 / 2 : ℝ) ^ (2 * J) * (V / W ^ (2 * J - 1)) := by
    rw [← pow_left_inj₀ ha0 hb0 h2J1_nat.ne', ha_nat]
    have hg0 : gamma ≠ 0 := hgamma.ne'
    have hW0 : W ^ (2 * J - 1) ≠ 0 := pow_ne_zero _ hW.ne'
    have h2pow : (2 : ℝ) ^ (-(2 * (J : ℝ))) = ((2 : ℝ) ^ (2 * J))⁻¹ := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * J), Nat.cast_mul, Nat.cast_ofNat,
        Real.rpow_neg (by norm_num)]
    rw [show b ^ (2 * J - 1) = gamma ^ (2 * J - 1) * W ^ (2 * J - 1) from mul_pow gamma W _]
    have hexp : 2 * J = (2 * J - 1) + 1 := by omega
    have hgpow : gamma ^ (2 * J) = gamma * gamma ^ (2 * J - 1) := by
      conv_lhs => rw [hexp, pow_succ']
    constructor
    · intro h
      have hmul := congrArg (fun t ↦ gamma * t / W ^ (2 * J - 1)) h
      rw [h2pow] at hmul
      calc
        gamma ^ (2 * J) = gamma * (gamma ^ (2 * J - 1) * W ^ (2 * J - 1)) / W ^ (2 * J - 1) := by
          rw [hgpow]
          field_simp [hW0]
        _ = gamma * (((2 : ℝ) ^ (2 * J))⁻¹ * (gamma⁻¹ * V)) / W ^ (2 * J - 1) := hmul.symm
        _ = (1 / 2 : ℝ) ^ (2 * J) * (V / W ^ (2 * J - 1)) := by
          rw [one_div, inv_pow]
          field_simp [hg0, hW0]
    · intro h
      rw [h2pow]
      have h' : gamma ^ (2 * J) * W ^ (2 * J - 1) = (1 / 2 : ℝ) ^ (2 * J) * V := by
        rw [h]
        field_simp [hW0]
      rw [one_div, inv_pow, hgpow] at h'
      have h'' := congrArg (fun t ↦ gamma⁻¹ * t) h'
      calc
        ((2 : ℝ) ^ (2 * J))⁻¹ * (gamma⁻¹ * V)
            = gamma⁻¹ * (((2 : ℝ) ^ (2 * J))⁻¹ * V) := by ring
        _ = gamma⁻¹ * (gamma * gamma ^ (2 * J - 1) * W ^ (2 * J - 1)) := h''.symm
        _ = gamma ^ (2 * J - 1) * W ^ (2 * J - 1) := by field_simp [hg0]
  rw [hab_iff]
  constructor
  · intro h
    have hpow : (1 / 2 * (V / W ^ (2 * J - 1)) ^ ((1 : ℝ) / (2 * (J : ℝ)))) ^ (2 * J) =
        gamma ^ (2 * J) := by
      rw [mul_pow, ← Real.rpow_natCast ((V / W ^ (2 * J - 1)) ^ _) (2 * J),
        ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg hW.le _)), Nat.cast_mul, Nat.cast_ofNat,
        one_div_mul_cancel (two_mul_nat_ne_zero (J := J)), Real.rpow_one, ← h]
    exact (pow_left_inj₀ hgamma.le (by positivity) (by have := NeZero.pos J; omega)).mp
      hpow.symm
  · intro h
    rw [h, mul_pow, ← Real.rpow_natCast ((V / W ^ (2 * J - 1)) ^ _) (2 * J),
      ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg hW.le _)), Nat.cast_mul, Nat.cast_ofNat,
      one_div_mul_cancel (two_mul_nat_ne_zero (J := J)), Real.rpow_one]

/-- Derivative of `γ ↦ polyakovLagrangian4D J xi gamma x v` with respect to `γ > 0`
(`main.tex:207`). -/
theorem hasDerivAt_polyakovLagrangian4D (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hgamma : 0 < gamma) (x v : Fin J → Vec4) (hv : ∀ i, v i ≠ 0) :
    HasDerivAt (fun g ↦ polyakovLagrangian4D J xi g x v)
      (∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2) -
        ((∏ i : Fin J, ‖v i‖ ^ 2) / (2 * gamma) ^ (2 * J)) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)))
      gamma := by
  set V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
  set W : ℝ := ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
  set p : ℝ := (1 : ℝ) / (2 * (J : ℝ) - 1)
  set c : ℝ := (2 * (J : ℝ) - 1) / (2 : ℝ) ^ ((2 * (J : ℝ)) / (2 * (J : ℝ) - 1)) * V ^ p
  have hV : 0 < V := Finset.prod_pos fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hv i))
  have h2J1 : 2 * (J : ℝ) - 1 ≠ 0 := two_mul_nat_sub_one_ne_zero (J := J)
  have hfun : (fun g ↦ polyakovLagrangian4D J xi g x v) =ᶠ[𝓝 gamma]
      fun g ↦ c * g ^ (-p) + g * W := by
    filter_upwards [eventually_gt_nhds hgamma] with g hg
    rw [polyakovLagrangian4D_def]
    have hr : (g⁻¹ * V) ^ p = V ^ p * g ^ (-p) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hg.le) hV.le, Real.inv_rpow hg.le,
        ← Real.rpow_neg hg.le, mul_comm]
    rw [hr]
    ring
  have hderiv : HasDerivAt (fun g ↦ c * g ^ (-p) + g * W)
      (c * (-p * gamma ^ (-p - 1)) + W) gamma := by
    have hpow : HasDerivAt (fun g : ℝ ↦ g ^ (-p)) (-p * gamma ^ (-p - 1)) gamma :=
      Real.hasDerivAt_rpow_const (Or.inl hgamma.ne')
    have hlin : HasDerivAt (fun g : ℝ ↦ g * W) W gamma := by
      simpa using (hasDerivAt_id' gamma).mul_const W
    exact (hpow.const_mul c).add hlin
  refine (hderiv.congr_of_eventuallyEq hfun).congr_deriv ?_
  have hcoeff : c * (-p) = -((2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) * V ^ p) := by
    simp only [c, p]
    rw [Real.rpow_neg (by norm_num)]
    field_simp [h2J1]
  have hexp : -p - 1 = -((2 * (J : ℝ)) / (2 * (J : ℝ) - 1)) := by
    simp only [p]
    field_simp [h2J1]
    ring
  have hterm : (2 : ℝ) ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) * V ^ p *
      gamma ^ (-((2 * (J : ℝ)) / (2 * (J : ℝ) - 1))) =
      (V / (2 * gamma) ^ (2 * J)) ^ p := by
    have h2g : 0 < 2 * gamma := by positivity
    rw [Real.div_rpow hV.le (pow_nonneg h2g.le _), mul_pow,
      Real.mul_rpow (pow_nonneg (by norm_num) _) (pow_nonneg hgamma.le _),
      ← Real.rpow_natCast (2 : ℝ) (2 * J), ← Real.rpow_natCast gamma (2 * J),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hgamma.le, Nat.cast_mul, Nat.cast_ofNat]
    have hp2J : 2 * (J : ℝ) * p = (2 * (J : ℝ)) / (2 * (J : ℝ) - 1) := by
      simp only [p, mul_one_div]
    rw [hp2J, div_eq_mul_inv (V ^ p), mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg hgamma.le]
    ring
  rw [← mul_assoc c (-p), hcoeff, hexp]
  dsimp only [V] at hterm
  linarith [hterm]

/-- The `γ`-derivative of `polyakovLagrangian4D` vanishes at `γ > 0` iff `γ` equals the
extremizing einbein value (`main.tex:207`). -/
theorem deriv_polyakovLagrangian4D_eq_zero_iff (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hxi : 0 < xi) (hgamma : 0 < gamma) (x v : Fin J → Vec4)
    (hv : ∀ i, v i ≠ 0) (hx : ∀ i, x i ≠ x (i + 1)) :
    deriv (fun g ↦ polyakovLagrangian4D J xi g x v) gamma = 0 ↔
      gamma = 1 / 2 *
        ((∏ i : Fin J, ‖v i‖ ^ 2) /
          (∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)) ^ (2 * J - 1)) ^
          ((1 : ℝ) / (2 * (J : ℝ))) := by
  set V : ℝ := ∏ i : Fin J, ‖v i‖ ^ 2
  set W : ℝ := ∏ i : Fin J, (4 * xi ^ 2 / ‖x i - x (i + 1)‖ ^ 2)
  have hV : 0 < V := Finset.prod_pos fun i _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hv i))
  have hW : 0 < W := Finset.prod_pos fun i _ ↦
    div_pos (mul_pos (by norm_num) (sq_pos_of_pos hxi))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx i))))
  have h2g : 0 < 2 * gamma := by positivity
  rw [(hasDerivAt_polyakovLagrangian4D J xi gamma hgamma x v hv).deriv, sub_eq_zero]
  have h2J1_pos : 0 < 2 * (J : ℝ) - 1 := two_mul_nat_sub_one_pos (J := J)
  have h1 : 1 ≤ 2 * J := by have := NeZero.pos J; omega
  have hcast : ((2 * J - 1 : ℕ) : ℝ) = 2 * (J : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hpow_iff :
      W = (V / (2 * gamma) ^ (2 * J)) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) ↔
        W ^ (2 * J - 1) = V / (2 * gamma) ^ (2 * J) := by
    rw [eq_comm,
      ← Real.rpow_left_inj (Real.rpow_nonneg (div_nonneg hV.le (pow_nonneg h2g.le _)) _)
        hW.le h2J1_pos.ne',
      ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg h2g.le _)),
      one_div_mul_cancel h2J1_pos.ne', Real.rpow_one, ← hcast, Real.rpow_natCast, eq_comm]
  change W = (V / (2 * gamma) ^ (2 * J)) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) ↔ _
  rw [hpow_iff]
  have hW0 : W ^ (2 * J - 1) ≠ 0 := pow_ne_zero _ hW.ne'
  have h2g0 : (2 * gamma) ^ (2 * J) ≠ 0 := pow_ne_zero _ h2g.ne'
  have hpow2_iff :
      W ^ (2 * J - 1) = V / (2 * gamma) ^ (2 * J) ↔
        gamma ^ (2 * J) = (1 / 2 : ℝ) ^ (2 * J) * (V / W ^ (2 * J - 1)) := by
    rw [eq_div_iff h2g0, mul_pow, one_div, inv_pow]
    constructor
    · intro h
      have h' := congrArg (fun t ↦ t * ((2 : ℝ) ^ (2 * J))⁻¹ / W ^ (2 * J - 1)) h
      calc
        gamma ^ (2 * J) = W ^ (2 * J - 1) * ((2 : ℝ) ^ (2 * J) * gamma ^ (2 * J)) *
            ((2 : ℝ) ^ (2 * J))⁻¹ / W ^ (2 * J - 1) := by
          field_simp [hW0]
        _ = V * ((2 : ℝ) ^ (2 * J))⁻¹ / W ^ (2 * J - 1) := h'
        _ = ((2 : ℝ) ^ (2 * J))⁻¹ * (V / W ^ (2 * J - 1)) := by ring
    · intro h
      calc
        W ^ (2 * J - 1) * ((2 : ℝ) ^ (2 * J) * gamma ^ (2 * J))
            = W ^ (2 * J - 1) * ((2 : ℝ) ^ (2 * J) *
                (((2 : ℝ) ^ (2 * J))⁻¹ * (V / W ^ (2 * J - 1)))) := by rw [h]
        _ = V := by field_simp [hW0]
  rw [hpow2_iff]
  constructor
  · intro h
    have hpow : (1 / 2 * (V / W ^ (2 * J - 1)) ^ ((1 : ℝ) / (2 * (J : ℝ)))) ^ (2 * J) =
        gamma ^ (2 * J) := by
      rw [mul_pow, ← Real.rpow_natCast ((V / W ^ (2 * J - 1)) ^ _) (2 * J),
        ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg hW.le _)), Nat.cast_mul, Nat.cast_ofNat,
        one_div_mul_cancel (two_mul_nat_ne_zero (J := J)), Real.rpow_one, ← h]
    exact (pow_left_inj₀ hgamma.le (by positivity) (by have := NeZero.pos J; omega)).mp hpow.symm
  · intro h
    rw [h, mul_pow, ← Real.rpow_natCast ((V / W ^ (2 * J - 1)) ^ _) (2 * J),
      ← Real.rpow_mul (div_nonneg hV.le (pow_nonneg hW.le _)), Nat.cast_mul, Nat.cast_ofNat,
      one_div_mul_cancel (two_mul_nat_ne_zero (J := J)), Real.rpow_one]

/-- Along the Legendre map `v_i = γ ∇_{p_i} H`, the `γ`-derivative of `polyakovLagrangian4D`
equals `-fishchainHamiltonian4D J xi x p` (`main.tex:207`). -/
theorem deriv_polyakovLagrangian4D_eq_neg_hamiltonian (J : ℕ) [NeZero J] (xi gamma : ℝ)
    (hgamma : 0 < gamma) (x p : Fin J → Vec4) (hp : ∀ i, p i ≠ 0) :
    let v : Fin J → Vec4 := fun i ↦ gamma • (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i
    deriv (fun g ↦ polyakovLagrangian4D J xi g x v) gamma = -fishchainHamiltonian4D J xi x p := by
  intro v
  set P : ℝ := ∏ k : Fin J, ‖p k‖ ^ 2
  have hP : 0 < P := Finset.prod_pos fun k _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hp k))
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    refine smul_ne_zero hgamma.ne' (smul_ne_zero ?_ (hp i))
    have hprod_pos : 0 < ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2 :=
      Finset.prod_pos fun k _ ↦ sq_pos_of_pos (norm_pos_iff.mpr (hp k))
    exact mul_ne_zero two_ne_zero hprod_pos.ne'
  have hvi_sq : ∀ i : Fin J,
      ‖v i‖ ^ 2 = 4 * gamma ^ 2 * P * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by
    intro i
    simp only [v, smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      gamma ^ 2 * (2 ^ 2 * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) ^ 2) * ‖p i‖ ^ 2
          = 4 * gamma ^ 2 * ((∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) * ‖p i‖ ^ 2) *
              (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by ring
      _ = 4 * gamma ^ 2 * P * (∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) := by
            rw [Finset.prod_erase_mul Finset.univ (fun k ↦ ‖p k‖ ^ 2) (Finset.mem_univ i)]
  have hV : ∏ i : Fin J, ‖v i‖ ^ 2 = (2 * gamma) ^ (2 * J) * P ^ (2 * J - 1) := by
    simp_rw [hvi_sq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, prod_erase_prod_eq_pow]
    have hJ : 1 ≤ J := NeZero.pos J
    have hexp : J + (J - 1) = 2 * J - 1 := by omega
    change 4 ^ J * (gamma ^ 2) ^ J * P ^ J * P ^ (J - 1) =
      (2 * gamma) ^ (2 * J) * P ^ (2 * J - 1)
    calc
      4 ^ J * (gamma ^ 2) ^ J * P ^ J * P ^ (J - 1)
          = (4 * gamma ^ 2) ^ J * (P ^ J * P ^ (J - 1)) := by ring
      _ = ((2 * gamma) ^ 2) ^ J * P ^ (J + (J - 1)) := by
            rw [← pow_add]
            ring_nf
      _ = (2 * gamma) ^ (2 * J) * P ^ (2 * J - 1) := by
            rw [← pow_mul, hexp]
  have hdiv : (∏ i : Fin J, ‖v i‖ ^ 2) / (2 * gamma) ^ (2 * J) = P ^ (2 * J - 1) := by
    rw [show (∏ i : Fin J, ‖v i‖ ^ 2) = (2 * gamma) ^ (2 * J) * P ^ (2 * J - 1) from hV,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (by positivity))]
  rw [(hasDerivAt_polyakovLagrangian4D J xi gamma hgamma x v hv).deriv, hdiv,
    ← Real.rpow_natCast P (2 * J - 1), ← Real.rpow_mul hP.le]
  have h1 : 1 ≤ 2 * J := by have := NeZero.pos J; omega
  have hcast : ((2 * J - 1 : ℕ) : ℝ) = 2 * (J : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast, mul_one_div_cancel (two_mul_nat_sub_one_ne_zero (J := J)), Real.rpow_one,
    fishchainHamiltonian4D_def]
  ring

/-- Gauge `γ = 1` correspondence (`main.tex:207`): the Polyakov Lagrangian at `γ = 1` is the
Legendre transform at `γ = 1`, and `γ = 1` is stationary iff `H(x, p) = 0`. -/
theorem polyakovLagrangian4D_gauge_one (J : ℕ) [NeZero J] (xi : ℝ) (x p : Fin J → Vec4) :
    let v : Fin J → Vec4 := fun i ↦ (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i
    polyakovLagrangian4D J xi 1 x v =
      ∑ i : Fin J, ⟪p i, v i⟫_ℝ - fishchainHamiltonian4D J xi x p := by
  have h := legendreTransform_fishchainHamiltonian4D J xi 1 one_pos x p
  simpa using h.symm

theorem polyakovLagrangian4D_gauge_one_extremum_iff_hamiltonian_eq_zero (J : ℕ) [NeZero J]
    (xi : ℝ) (x p : Fin J → Vec4) (hp : ∀ i, p i ≠ 0) :
    let v : Fin J → Vec4 := fun i ↦ (2 * ∏ k ∈ Finset.univ.erase i, ‖p k‖ ^ 2) • p i
    deriv (fun g ↦ polyakovLagrangian4D J xi g x v) 1 = 0 ↔
      fishchainHamiltonian4D J xi x p = 0 := by
  have h := deriv_polyakovLagrangian4D_eq_neg_hamiltonian J xi 1 one_pos x p hp
  simp only [one_smul] at h
  dsimp only
  rw [h, neg_eq_zero]

/-! ### Time-reparametrization covariance and `2J`-th root coupling symmetry -/

private lemma rpow_mul_of_pos_left {a : ℝ} (ha : 0 < a) (b p : ℝ) :
    (a * b) ^ p = a ^ p * b ^ p := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    rw [Real.rpow_def_of_neg hab, Real.rpow_def_of_neg hb, Real.rpow_def_of_pos ha,
      Real.log_mul ha.ne' hb.ne, add_mul, Real.exp_add]
    ring
  · by_cases hp : p = 0
    · subst hp
      simp
    · simp [Real.zero_rpow hp]
  · exact Real.mul_rpow ha.le hb.le

/-- Time-reparametrization covariance of the 4D Polyakov Lagrangian (`main.tex:207`): under
`v_i ↦ (f')⁻¹ v_i` and `γ ↦ γ / f'` for `f' > 0`, `L` scales by `(f')⁻¹`. -/
theorem polyakovLagrangian4D_reparam (J : ℕ) [NeZero J] (xi gamma f' : ℝ) (hf' : 0 < f')
    (x v : Fin J → Vec4) :
    polyakovLagrangian4D J xi (gamma / f') x (fun i ↦ (f')⁻¹ • v i) =
      (f')⁻¹ * polyakovLagrangian4D J xi gamma x v := by
  rw [polyakovLagrangian4D_def, polyakovLagrangian4D_def]
  have hV :
      ∏ i : Fin J, ‖(f')⁻¹ • v i‖ ^ 2 = (f') ^ (-(2 * (J : ℝ))) * ∏ i : Fin J, ‖v i‖ ^ 2 := by
    have hterm : ∀ i : Fin J, ‖(f')⁻¹ • v i‖ ^ 2 = (f')⁻¹ ^ 2 * ‖v i‖ ^ 2 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf'), mul_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, inv_pow, ← Real.rpow_natCast f' (2 * J),
      ← Real.rpow_neg hf'.le, Nat.cast_mul, Nat.cast_ofNat]
  have hpow : (f' ^ (1 - 2 * (J : ℝ))) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) = (f')⁻¹ := by
    rw [← Real.rpow_mul hf'.le, show (1 - 2 * (J : ℝ)) * ((1 : ℝ) / (2 * (J : ℝ) - 1)) = -1 by
      have h := two_mul_nat_sub_one_ne_zero (J := J)
      field_simp [h]
      ring, Real.rpow_neg_one]
  have hterm1 :
      ((gamma / f')⁻¹ * ∏ i : Fin J, ‖(f')⁻¹ • v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) =
        (f')⁻¹ * (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) ^ ((1 : ℝ) / (2 * (J : ℝ) - 1)) := by
    rw [hV, inv_div, div_eq_mul_inv f' gamma]
    have hcomb : f' * gamma⁻¹ * (f' ^ (-(2 * (J : ℝ))) * ∏ i : Fin J, ‖v i‖ ^ 2) =
        f' ^ (1 - 2 * (J : ℝ)) * (gamma⁻¹ * ∏ i : Fin J, ‖v i‖ ^ 2) := by
      rw [show 1 - 2 * (J : ℝ) = 1 + -(2 * (J : ℝ)) by ring, Real.rpow_add hf', Real.rpow_one]
      ring
    rw [hcomb, rpow_mul_of_pos_left (Real.rpow_pos_of_pos hf' _), hpow]
  rw [hterm1]
  ring

/-- Time-reparametrization covariance of the 4D Nambu-Goto Lagrangian (`\label{Sng}`,
`main.tex:209`): under `v_i ↦ (f')⁻¹ v_i` for `f' > 0`, `L` scales by `(f')⁻¹`. -/
theorem nambuGotoLagrangian4D_reparam (J : ℕ) [NeZero J] (xi f' : ℝ) (hf' : 0 < f')
    (x v : Fin J → Vec4) :
    nambuGotoLagrangian4D J xi x (fun i ↦ (f')⁻¹ • v i) =
      (f')⁻¹ * nambuGotoLagrangian4D J xi x v := by
  rw [nambuGotoLagrangian4D_def, nambuGotoLagrangian4D_def]
  have hD0 : 0 ≤ ∏ i : Fin J, (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hprod : ∏ i : Fin J, (‖(f')⁻¹ • v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) =
      f' ^ (-(2 * (J : ℝ))) * ∏ i : Fin J, (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := by
    have hterm : ∀ i : Fin J,
        ‖(f')⁻¹ • v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2 =
          (f')⁻¹ ^ 2 * (‖v i‖ ^ 2 / ‖x i - x (i + 1)‖ ^ 2) := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hf'), mul_pow]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, inv_pow, ← Real.rpow_natCast f' (2 * J),
      ← Real.rpow_neg hf'.le, Nat.cast_mul, Nat.cast_ofNat]
  rw [hprod, Real.mul_rpow (Real.rpow_pos_of_pos hf' _).le hD0, ← Real.rpow_mul hf'.le,
    show -(2 * (J : ℝ)) * ((1 : ℝ) / (2 * (J : ℝ))) = -1 by
      have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
      field_simp [hJ],
    Real.rpow_neg_one]
  ring

/-- Branch symmetry of the coupling `ξ ↦ e^{π i n / J} ξ` (`main.tex:218`): since the
graph-building kernel involves only `ξ ^ (2 * J)`, all `2J`-th roots of unity leave `ξ ^ (2 * J)`
invariant. -/
theorem xi_root_of_unity_invariant (J : ℕ) [NeZero J] (n : ℤ) (xi : ℂ) :
    (Complex.exp (Complex.I * Real.pi * n / J) * xi) ^ (2 * J) = xi ^ (2 * J) := by
  have hJ : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [mul_pow, ← Complex.exp_nat_mul]
  have harg : ((2 * J : ℕ) : ℂ) * (Complex.I * Real.pi * n / J) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hJ]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, one_mul]

end Papers.arxiv_1903_10508
