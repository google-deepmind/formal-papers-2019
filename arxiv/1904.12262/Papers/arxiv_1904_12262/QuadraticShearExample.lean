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

public import Papers.arxiv_1904_12262.QuadraticShearTiling

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Example 3.4, Part II: Weyl Equidistribution and Mixed Weak Tiling

Second part of the formalization of Example 3.4 (Section 3.3, lines 1081–1130)
of Nir Lev and Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*
(`arXiv:1904.12262v4`), under standard Lean axioms:

Building on `QuadraticShearTiling.lean`:
1. **Weyl equidistribution and vague convergence** (`quadraticShear_tendsto_vague_autocorrelation`,
   `main.tex:1117–1123`): for every irrational $\alpha \in \mathbb{R}$, the cube-averaged measures
   $\nu_{N+1} = |\Lambda_{N+1}|^{-1}(\delta_{\Lambda_\alpha} \ast \delta_{-\Lambda_{N+1}})$
   converge vaguely as $N \to \infty$ to
   $$\gamma = \delta_0 \times \delta_{\mathbb{Z}}
     + \delta_{\mathbb{Z} \setminus \{0\}} \times m_1.$$
2. **Distributional Fourier transform / diffraction**
   (`quadraticShear_fourier_autocorrelation_eq_diffraction`, `main.tex:1124–1125`):
   $$\widehat{\gamma} = \delta_{\mathbb{Z}} \times \delta_0
     + m_1 \times \delta_{\mathbb{Z} \setminus \{0\}}.$$
3. **Mixed pure-point and singular-continuous weak tiling**
   (`quadraticShear_autocorrelation_diffraction_weakTiling`, `main.tex:1126–1130`): the weak tiling
   measure $\mu = m(\Omega)^{-1} \widehat{\gamma}|_{\Delta(\Omega)^\complement}$ of
   $\Omega^\complement$ decomposes as $\mu = \mu_{\mathrm{pp}} + \mu_{\mathrm{sc}}$ into a nonzero
   pure-point part $\mu_{\mathrm{pp}} = \delta_{\mathbb{Z} \setminus \{0\}} \times \delta_0$ and a
   nonzero atomless (`NullSingletonClass`) singular-continuous part
   $\mu_{\mathrm{sc}} = m_1 \times \delta_{\mathbb{Z} \setminus \{0\}}$, and is not a proper tiling
   measure.

## Main declarations

- `Papers.arxiv_1904_12262.quadraticShear_tendsto_vague_autocorrelation`
- `Papers.arxiv_1904_12262.quadraticShear_fourier_autocorrelation_eq_diffraction`
- `Papers.arxiv_1904_12262.quadraticShearPurePointPart_eq_sum`
- `Papers.arxiv_1904_12262.quadraticShearSingularContPart_eq_sum`
- `Papers.arxiv_1904_12262.quadraticShear_autocorrelation_diffraction_weakTiling`

## Source correspondence

Compiled `main.tex` (`arXiv:1904.12262v4`): Section 3.3 (lines
1081–1130, Example 3.4).
-/

public section
noncomputable section

namespace Papers.arxiv_1904_12262

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CompactlySupported ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal
  Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Schwartz slices, rapid-decay bounds, and Weyl vague convergence -/

section VagueConvergence

private def vertSliceSchwartz (x₀ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : 𝓢(ℝ, ℂ) :=
  have hg : Function.HasTemperateGrowth (fun y : ℝ ↦ e₂ x₀ y) := by
    have heq : (fun y : ℝ ↦ e₂ x₀ y) = fun y : ℝ ↦ e₂ x₀ 0 + y • e₂ 0 1 := by
      ext y i; fin_cases i <;> simp
    rw [heq]
    exact (Function.HasTemperateGrowth.const _).add
      (Function.HasTemperateGrowth.id'.smul (Function.HasTemperateGrowth.const _))
  have hanti : AntilipschitzWith 1 (fun y : ℝ ↦ e₂ x₀ y) :=
    (Isometry.of_dist_eq fun y₁ y₂ ↦ by
      rw [dist_eq_norm, Real.dist_eq, ← e₂_sub, sub_self, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]).antilipschitzWith
  SchwartzMap.compCLMOfAntilipschitz ℂ hg hanti ψ

@[simp]
private lemma vertSliceSchwartz_apply (x₀ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (y : ℝ) :
    vertSliceSchwartz x₀ ψ y = ψ (e₂ x₀ y) := rfl

private def horizSliceSchwartz (y₀ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : 𝓢(ℝ, ℂ) :=
  have hg : Function.HasTemperateGrowth (fun x : ℝ ↦ e₂ x y₀) := by
    have heq : (fun x : ℝ ↦ e₂ x y₀) = fun x : ℝ ↦ x • e₂ 1 0 + e₂ 0 y₀ := by
      ext x i; fin_cases i <;> simp
    rw [heq]
    exact (Function.HasTemperateGrowth.id'.smul (Function.HasTemperateGrowth.const _)).add
      (Function.HasTemperateGrowth.const _)
  have hanti : AntilipschitzWith 1 (fun x : ℝ ↦ e₂ x y₀) :=
    (Isometry.of_dist_eq fun x₁ x₂ ↦ by
      rw [dist_eq_norm, Real.dist_eq, ← e₂_sub, sub_self, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]).antilipschitzWith
  SchwartzMap.compCLMOfAntilipschitz ℂ hg hanti ψ

@[simp]
private lemma horizSliceSchwartz_apply (y₀ : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (x : ℝ) :
    horizSliceSchwartz y₀ ψ x = ψ (e₂ x y₀) := rfl

private lemma schwartz_sep_decay_bound (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      ‖ψ (e₂ x y)‖ ≤ C * ((1 + |x|) ^ 2)⁻¹ * ((1 + |y|) ^ 2)⁻¹ := by
  let C : ℝ := 2 ^ 4 * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ 4 0 ψ)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun x y ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := e₂ x y
  have hpow4 : (1 + ‖z‖) ^ 4 * ‖ψ z‖ ≤ C := by
    rcases le_total ‖z‖ 1 with hz | hz
    · calc (1 + ‖z‖) ^ 4 * ‖ψ z‖ ≤ 2 ^ 4 * SchwartzMap.seminorm ℝ 0 0 ψ :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 4)
              (by simpa using SchwartzMap.le_seminorm ℝ 0 0 ψ z) (norm_nonneg _) (by positivity)
        _ ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (apply_nonneg _ _))
            (by positivity)
    · calc (1 + ‖z‖) ^ 4 * ‖ψ z‖ ≤ (2 * ‖z‖) ^ 4 * ‖ψ z‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4)
              (norm_nonneg _)
        _ = 2 ^ 4 * (‖z‖ ^ 4 * ‖ψ z‖) := by ring
        _ ≤ 2 ^ 4 * SchwartzMap.seminorm ℝ 4 0 ψ :=
            mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm ℝ 4 0 ψ z)
              (by positivity)
        _ ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (apply_nonneg _ _))
            (by positivity)
  have hx_le : 1 + |x| ≤ 1 + ‖z‖ := by
    have h0 := norm_coord_fin_two_le z 0; simp only [z, e₂_apply_zero] at h0; linarith
  have hy_le : 1 + |y| ≤ 1 + ‖z‖ := by
    have h1 := norm_coord_fin_two_le z 1; simp only [z, e₂_apply_one] at h1; linarith
  have hprod_le : (1 + |x|) ^ 2 * (1 + |y|) ^ 2 ≤ (1 + ‖z‖) ^ 4 := by
    calc (1 + |x|) ^ 2 * (1 + |y|) ^ 2 ≤ (1 + ‖z‖) ^ 2 * (1 + ‖z‖) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hx_le 2)
            (pow_le_pow_left₀ (by positivity) hy_le 2) (by positivity) (by positivity)
      _ = (1 + ‖z‖) ^ 4 := by ring
  have hmul : ((1 + |x|) ^ 2 * (1 + |y|) ^ 2) * ‖ψ z‖ ≤ C :=
    (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans hpow4
  have hpos_x : 0 < (1 + |x|) ^ 2 := by positivity
  have hpos_y : 0 < (1 + |y|) ^ 2 := by positivity
  dsimp only [z] at hmul
  exact (le_div_iff₀' (mul_pos hpos_x hpos_y)).mpr hmul
    |>.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)

private lemma schwartz1D_decay_bound (g : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖g x‖ ≤ C * ((1 + |x|) ^ 2)⁻¹ := by
  let C : ℝ := 2 ^ 2 * (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ 2 0 g)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hpow2 : (1 + |x|) ^ 2 * ‖g x‖ ≤ C := by
    rcases le_total |x| 1 with hx | hx
    · calc (1 + |x|) ^ 2 * ‖g x‖ ≤ 2 ^ 2 * SchwartzMap.seminorm ℝ 0 0 g :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
              (by simpa using SchwartzMap.le_seminorm ℝ 0 0 g x) (norm_nonneg _) (by positivity)
        _ ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (apply_nonneg _ _))
            (by positivity)
    · calc (1 + |x|) ^ 2 * ‖g x‖ ≤ (2 * |x|) ^ 2 * ‖g x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
              (norm_nonneg _)
        _ = 2 ^ 2 * (‖x‖ ^ 2 * ‖g x‖) := by rw [Real.norm_eq_abs]; ring
        _ ≤ 2 ^ 2 * SchwartzMap.seminorm ℝ 2 0 g :=
            mul_le_mul_of_nonneg_left (by simpa using SchwartzMap.le_seminorm ℝ 2 0 g x)
              (by positivity)
        _ ≤ C := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (apply_nonneg _ _))
            (by positivity)
  have hpos : 0 < (1 + |x|) ^ 2 := by positivity
  exact (le_div_iff₀' hpos).mpr hpow2 |>.trans_eq (div_eq_mul_inv _ _)

private lemma tsum_int_eq_zero_add_ne_zero {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + ∑' n : {n : ℤ // n ≠ 0}, f n.1 := by
  rw [← hf.sum_add_tsum_compl (s := {0}), Finset.sum_singleton]
  congr 1
  let e : {x : ℤ // x ≠ 0} ≃ ↑(({0} : Finset ℤ) : Set ℤ)ᶜ :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  exact (e.tsum_eq fun x ↦ f x.1).symm

private lemma summable_inv_one_add_abs_sq_shift (c : ℝ) :
    Summable (fun k : ℤ ↦ ((1 + |c + (k : ℝ)|) ^ 2)⁻¹) ∧
      ∑' k : ℤ, ((1 + |c + (k : ℝ)|) ^ 2)⁻¹ ≤
        2 * ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hp2 : Summable fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  let q : ℤ := ⌊c⌋
  have hq_le : (q : ℝ) ≤ c := Int.floor_le c
  have hq_lt : c < (q : ℝ) + 1 := Int.lt_floor_add_one c
  let g : ℤ → ℝ := fun m ↦ ((1 + |c + ((m - q : ℤ) : ℝ)|) ^ 2)⁻¹
  have hpt_pos : ∀ n : ℕ, g (n : ℤ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
    dsimp only [g]
    have h1 : (n : ℝ) ≤ c + ((n : ℝ) - (q : ℝ)) := by linarith
    have h2 : (n : ℝ) ≤ |c + ((n : ℝ) - (q : ℝ))| := h1.trans (le_abs_self _)
    rw [one_div, Int.cast_sub, Int.cast_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
  have hpt_neg : ∀ n : ℕ, g (-(n + 1 : ℤ)) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦ by
    dsimp only [g]
    have h1 : (n : ℝ) ≤ -(c + (-((n : ℝ) + 1) - (q : ℝ))) := by linarith
    have h2 : (n : ℝ) ≤ |c + (-((n : ℝ) + 1) - (q : ℝ))| := h1.trans (neg_le_abs _)
    rw [one_div, Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2)
  have hg_pos : Summable fun n : ℕ ↦ g (n : ℤ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [g]; positivity) hpt_pos hp2
  have hg_neg : Summable fun n : ℕ ↦ g (-(n + 1 : ℤ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [g]; positivity) hpt_neg hp2
  have hg_sum : Summable g := Summable.of_nat_of_neg_add_one hg_pos hg_neg
  have hsum_k : Summable (fun k : ℤ ↦ ((1 + |c + (k : ℝ)|) ^ 2)⁻¹) :=
    (Equiv.subRight q).summable_iff.mp hg_sum
  refine ⟨hsum_k, ?_⟩
  rw [← (Equiv.subRight q).tsum_eq]
  change ∑' m : ℤ, g m ≤ _
  rw [tsum_of_nat_of_neg_add_one hg_pos hg_neg, two_mul]
  exact add_le_add (hg_pos.tsum_le_tsum hpt_pos hp2) (hg_neg.tsum_le_tsum hpt_neg hp2)

private lemma summable_norm_schwartz1D_shift (g : 𝓢(ℝ, ℂ)) (c : ℝ) :
    Summable (fun m : ℤ ↦ ‖g (c + (m : ℝ))‖) := by
  obtain ⟨C, _, hbd⟩ := schwartz1D_decay_bound g
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ hbd (c + (m : ℝ)))
    ((summable_inv_one_add_abs_sq_shift c).1.mul_left C)

private lemma tendsto_exp_avg_irrational {α : ℝ} (hα : Irrational α) {h m : ℤ}
    (hh : h ≠ 0) (hm : m ≠ 0) :
    Tendsto (fun N : ℕ ↦
      ((2 * (N + 1) : ℕ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((2 * (h : ℝ) * (m : ℝ) * α : ℝ) : ℂ))
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have heq_c : ((2 * (h : ℝ) * (m : ℝ) * α : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ h2pi_ne
      calc (2 * ↑Real.pi * Complex.I) * ↑(2 * (h : ℝ) * (m : ℝ) * α) = _ := rfl
        _ = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := hk
        _ = (2 * ↑Real.pi * Complex.I) * (k : ℂ) := mul_comm _ _
    have heq_r : 2 * (h : ℝ) * (m : ℝ) * α = (k : ℝ) := by exact_mod_cast heq_c
    have h2hm_ne : (2 * h * m : ℤ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) hh) hm
    have h2hm_r : ((2 * h * m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2hm_ne
    have hrat : α = (k : ℝ) / ((2 * h * m : ℤ) : ℝ) := by
      rw [eq_div_iff h2hm_r]; push_cast; linarith
    exact hα.ne_rational k (2 * h * m) hrat
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne_one
  have hpos_sub : 0 < ‖z - 1‖ := norm_pos_iff.mpr hsub_ne
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((h : ℝ) ^ 2 * α * (m : ℝ) : ℝ) : ℂ))
  have hbound (N : ℕ) :
      ‖((2 * (N + 1) : ℕ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))‖ ≤
        (2 / ‖z - 1‖) * ((2 * (N + 1) : ℕ) : ℝ)⁻¹ := by
    let M : ℕ := N + 1
    have hreindex : (∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))) =
        w * z ^ (-(M : ℤ)) * ∑ j ∈ Finset.range (2 * M), z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (n : ℤ) _ ↦ (n + (M : ℤ)).toNat)
        (fun n hn ↦ by rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega)
        (fun n₁ hn₁ n₂ hn₂ heq ↦ by
          rw [Finset.mem_Ico] at hn₁ hn₂; omega)
        (fun j hj ↦ ⟨(j : ℤ) - (M : ℤ), by
          rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega, by omega⟩)
        fun n hn ↦ ?_
      rw [Finset.mem_Ico] at hn
      have hj_eq : (((n + (M : ℤ)).toNat : ℕ) : ℤ) = n + (M : ℤ) := by omega
      have hpow_z : ∀ k : ℤ, z ^ k =
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (m : ℝ) * α * (k : ℝ) : ℝ) : ℂ))) := fun k ↦ by
        dsimp only [z]
        rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      symm
      rw [mul_assoc, ← zpow_natCast z, hj_eq, ← zpow_add₀ (Complex.exp_ne_zero _),
        show -(M : ℤ) + (n + (M : ℤ)) = n by omega, hpow_z n]
      dsimp only [w]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    change ‖((2 * M : ℕ) : ℂ)⁻¹ * _‖ ≤ (2 / ‖z - 1‖) * ((2 * M : ℕ) : ℝ)⁻¹
    rw [hreindex]
    have hgeom : ∑ j ∈ Finset.range (2 * M), z ^ j = (z ^ (2 * M) - 1) / (z - 1) :=
      eq_div_iff hsub_ne |>.mpr (geom_sum_mul z (2 * M))
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [show 2 * Real.pi * Complex.I * (((h : ℝ) ^ 2 * α * (m : ℝ) : ℝ) : ℂ) =
          ((2 * Real.pi * ((h : ℝ) ^ 2 * α * (m : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hz_norm : ‖z‖ = 1 := by
      dsimp only [z]
      rw [show 2 * Real.pi * Complex.I * ((2 * (h : ℝ) * (m : ℝ) * α : ℝ) : ℂ) =
          ((2 * Real.pi * (2 * (h : ℝ) * (m : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hnum_le : ‖z ^ (2 * M) - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
    rw [hgeom, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_mul, hw_norm,
      norm_zpow, hz_norm, one_zpow, mul_one, one_mul, norm_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le hpos_sub.le)
      (by positivity)
  refine squeeze_zero_norm hbound ?_
  have hinv : Tendsto (fun N : ℕ ↦ ((2 * (N + 1) : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun N : ℕ ↦ by omega : ∀ N, N ≤ 2 * (N + 1)) tendsto_id)
  simpa only [mul_zero] using hinv.const_mul (2 / ‖z - 1‖)

/-- **Vague convergence in Example 3.4 (`main.tex:1117–1123`)**: for irrational
`α`, the cube-averaged measures `ν_{N+1} = |Λ_{N+1}|⁻¹ (δ_Λ ∗ δ_{-Λ_{N+1}})` converge vaguely as
`N → ∞` to `quadraticShearAutocorrelation`. -/
theorem quadraticShear_tendsto_vague_autocorrelation {α : ℝ} (hα : Irrational α) :
    ∀ f : C_c(EuclideanSpace ℝ (Fin 2), ℝ),
      Tendsto (fun N : ℕ ↦
        ∫ x, f x ∂(((quadraticShearTruncation α (N + 1)).ncard : ℝ≥0∞)⁻¹ •
          (countingOn (quadraticShearSet α) ∗
            countingOn (-(quadraticShearTruncation α (N + 1))))))
        atTop (𝓝 (∫ x, f x ∂quadraticShearAutocorrelation)) := by
  let νs : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun N ↦
    ((quadraticShearTruncation α (N + 1)).ncard : ℝ≥0∞)⁻¹ •
      (countingOn (quadraticShearSet α) ∗
        countingOn (-(quadraticShearTruncation α (N + 1))))
  have hUTB := isUniformlyTranslationBounded_quadraticShearAvg α
  have hγ_tb := isTranslationBounded_quadraticShearAutocorrelation
  rw [tendsto_vague_iff_tendsto_toTemperedDistribution hUTB hγ_tb,
    PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro ψ
  simp only [Measure.toTemperedDistribution_apply]
  obtain ⟨Cψ, _, hψ_bd⟩ := schwartz_sep_decay_bound ψ
  let P2 : ℝ := 2 * ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) ^ 2)
  have hP2_nonneg : 0 ≤ P2 := by
    dsimp [P2]; exact mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ by positivity)
  let I_term (N : ℕ) (h : ℤ) : ℂ :=
    ((2 * (N + 1) : ℕ) : ℂ)⁻¹ *
      ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
        ∑' k : ℤ, ψ (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))
  let L_term (h : ℤ) : ℂ :=
    if h = 0 then ∑' k : ℤ, ψ (e₂ 0 (k : ℝ)) else ∫ y : ℝ, ψ (e₂ (h : ℝ) y)
  have hk_sum (h n : ℤ) :
      Summable (fun k : ℤ ↦
        ‖ψ (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))‖) ∧
        (∑' k : ℤ,
          ‖ψ (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))‖) ≤
          Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹ * P2 := by
    let c : ℝ := 2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α
    obtain ⟨hcsum, hcle⟩ := summable_inv_one_add_abs_sq_shift c
    have hpt (k : ℤ) :
        ‖ψ (e₂ (h : ℝ) (c + (k : ℝ)))‖ ≤
          (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹) * ((1 + |c + (k : ℝ)|) ^ 2)⁻¹ := by
      simpa only [mul_assoc] using hψ_bd (h : ℝ) (c + (k : ℝ))
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hcsum.mul_left _)
    refine ⟨hs, ?_⟩
    calc ∑' k : ℤ, ‖ψ (e₂ (h : ℝ) (c + (k : ℝ)))‖
        ≤ ∑' k : ℤ, (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹) * ((1 + |c + (k : ℝ)|) ^ 2)⁻¹ :=
          hs.tsum_le_tsum hpt (hcsum.mul_left _)
      _ = (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹) * ∑' k : ℤ, ((1 + |c + (k : ℝ)|) ^ 2)⁻¹ :=
          hcsum.tsum_mul_left _
      _ ≤ (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹) * P2 :=
          mul_le_mul_of_nonneg_left hcle (by positivity)
  have hint_ν (N : ℕ) : ∫ x, ψ x ∂(νs N) = ∑' h : ℤ, I_term N h := by
    let _ := (hUTB.isTranslationBounded N).hasTemperateGrowth
    have hint_ψ : Integrable (ψ : _ → ℂ) (νs N) := ψ.integrable
    obtain ⟨_, _, hdecomp, _⟩ := quadraticShear_truncation_line_restriction α (Nat.succ_pos N)
    dsimp only [νs] at hint_ψ ⊢
    rw [hdecomp] at hint_ψ ⊢
    rw [integral_sum_measure hint_ψ]
    refine tsum_congr fun h ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    let μ_fn : ℤ → Measure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
      Measure.sum fun k : ℤ ↦ Measure.dirac (e₂ (h : ℝ)
        (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))
    have hint_n : ∀ n : ℤ, Integrable (ψ : _ → ℂ) (μ_fn n) := fun n ↦ by
      rw [integrable_sum_measure_iff]
      refine ⟨fun k ↦ integrable_dirac (by simp), ?_⟩
      refine (hk_sum h n).1.congr fun k ↦ ?_
      rw [integral_dirac]
    have hs_int : ∀ s : Finset ℤ, Integrable (ψ : _ → ℂ) (∑ n ∈ s, μ_fn n) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (hint_n b).add_measure iht
    have hfin_int : ∀ s : Finset ℤ,
        ∫ x, ψ x ∂(∑ n ∈ s, μ_fn n) = ∑ n ∈ s, ∫ x, ψ x ∂(μ_fn n) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, integral_add_measure (hint_n a) (hs_int s),
          Finset.sum_insert ha, ih]
    rw [hfin_int]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_sum_measure (hint_n n)]
    exact tsum_congr fun k ↦ integral_dirac _ _
  have hint_γ : ∫ x, ψ x ∂quadraticShearAutocorrelation = ∑' h : ℤ, L_term h := by
    let _ := hγ_tb.hasTemperateGrowth
    have hint_ψ : Integrable (ψ : _ → ℂ) quadraticShearAutocorrelation := ψ.integrable
    rw [quadraticShearAutocorrelation_eq_sum] at hint_ψ ⊢
    obtain ⟨hint1, hint2⟩ := integrable_add_measure.mp hint_ψ
    rw [integral_add_measure hint1 hint2, integral_sum_measure hint1, integral_sum_measure hint2]
    have h1 : (∑' m : ℤ, ∫ x, ψ x ∂Measure.dirac (e₂ 0 (m : ℝ))) = L_term 0 := by
      simp only [L_term, ↓reduceIte]
      exact tsum_congr fun m ↦ integral_dirac _ _
    have h2 : (∑' h : {h : ℤ // h ≠ 0},
        ∫ x, ψ x ∂((volume : Measure ℝ).map (fun y ↦ e₂ (h.1 : ℝ) y))) =
        ∑' h : {h : ℤ // h ≠ 0}, L_term h.1 := by
      refine tsum_congr fun h ↦ ?_
      have hm_line : Measurable (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
        have heq : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) = fun y ↦ equivR2.symm ((h.1 : ℝ), y) := by
          ext y; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_left
      simp only [L_term, h.2, ↓reduceIte]
      exact integral_map hm_line.aemeasurable ψ.continuous.aestronglyMeasurable
    have hsum_L : Summable L_term := by
      let bL : ℤ → ℝ := fun h ↦
        (Cψ * (P2 + ∫ y : ℝ, (1 + y ^ 2)⁻¹)) * ((1 + |(h : ℝ)|) ^ 2)⁻¹
      have hbL : Summable bL :=
        (summable_inv_one_add_abs_sq_shift 0).1.congr (fun h ↦ by simp) |>.mul_left _
      refine Summable.of_norm_bounded hbL fun h ↦ ?_
      have hint_inv_pos : 0 ≤ ∫ y : ℝ, (1 + y ^ 2)⁻¹ :=
        integral_nonneg fun y ↦ by positivity
      by_cases hh0 : h = 0
      · subst hh0
        simp only [L_term, ↓reduceIte]
        have h0 := (norm_tsum_le_tsum_norm (hk_sum 0 0).1).trans (hk_sum 0 0).2
        simp only [Int.cast_zero, mul_zero, zero_mul, zero_pow two_ne_zero, zero_add] at h0
        refine h0.trans ?_
        dsimp only [bL]; simp only [Int.cast_zero]
        have hnn : 0 ≤ Cψ * ((1 + |(0 : ℝ)|) ^ 2)⁻¹ * ∫ y : ℝ, (1 + y ^ 2)⁻¹ :=
          mul_nonneg (by positivity) hint_inv_pos
        linarith
      · simp only [L_term, hh0, ↓reduceIte]
        have hslice_int : Integrable (fun y : ℝ ↦ ψ (e₂ (h : ℝ) y)) volume :=
          (vertSliceSchwartz (h : ℝ) ψ).integrable
        have hle_int : ‖∫ y : ℝ, ψ (e₂ (h : ℝ) y)‖ ≤
            (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine (integral_mono hslice_int.norm (integrable_inv_one_add_sq.const_mul _)
            fun y ↦ ?_).trans_eq (integral_const_mul _ _)
          refine (hψ_bd (h : ℝ) y).trans ?_
          have hc_nn : 0 ≤ Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹ := by positivity
          refine mul_le_mul_of_nonneg_left ?_ hc_nn
          exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg y, sq_abs y])
        refine hle_int.trans ?_
        dsimp only [bL]
        have hnn : 0 ≤ Cψ * P2 * ((1 + |(h : ℝ)|) ^ 2)⁻¹ := by positivity
        linarith
    rw [h1, h2, ← tsum_int_eq_zero_add_ne_zero hsum_L]
  rw [funext hint_ν, hint_γ]
  have hI_bound (N : ℕ) (h : ℤ) : ‖I_term N h‖ ≤ (Cψ * P2) * ((1 + |(h : ℝ)|) ^ 2)⁻¹ := by
    dsimp only [I_term]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          ∑' k : ℤ, ψ (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))‖ ≤
        ((2 * (N + 1) : ℕ) : ℝ) * (Cψ * ((1 + |(h : ℝ)|) ^ 2)⁻¹ * P2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun n _ ↦
        (norm_tsum_le_tsum_norm (hk_sum h n).1).trans (hk_sum h n).2).trans ?_
      simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
      have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
      rw [hcard_eq]
    have h2N_pos : (0 : ℝ) < ((2 * (N + 1) : ℕ) : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq <| by
      rw [← mul_assoc, inv_mul_cancel₀ h2N_pos.ne', one_mul]; ring
  have hb_sum : Summable (fun h : ℤ ↦ (Cψ * P2) * ((1 + |(h : ℝ)|) ^ 2)⁻¹) :=
    ((summable_inv_one_add_abs_sq_shift 0).1.congr fun h ↦ by simp).mul_left _
  refine tendsto_tsum_of_dominated_convergence hb_sum (fun h ↦ ?_)
    (Eventually.of_forall fun N h ↦ hI_bound N h)
  by_cases hh0 : h = 0
  · subst hh0
    have heq : (fun N : ℕ ↦ I_term N 0) = fun _ : ℕ ↦ L_term 0 := funext fun N ↦ by
      dsimp only [I_term, L_term]
      simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, zero_pow two_ne_zero, add_zero,
        zero_add, Finset.sum_const, Int.card_Ico]
      have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
      rw [hcard_eq, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [heq]; exact tendsto_const_nhds
  · simp only [L_term, hh0, ↓reduceIte]
    let ψh : 𝓢(ℝ, ℂ) := vertSliceSchwartz (h : ℝ) ψ
    let Fh : 𝓢(ℝ, ℂ) := 𝓕 ψh
    have hFh_sum : Summable (fun m : ℤ ↦ ‖Fh (m : ℝ)‖) :=
      (summable_norm_schwartz1D_shift Fh 0).congr (by simp)
    let A_term (N : ℕ) (m : ℤ) : ℂ :=
      ((2 * (N + 1) : ℕ) : ℂ)⁻¹ *
        ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))
    have hterm_sum (n : ℤ) : Summable (fun m : ℤ ↦
        Fh (m : ℝ) * Complex.exp (2 * Real.pi * Complex.I *
          (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))) :=
      Summable.of_norm_bounded hFh_sum fun m ↦ by
        rw [norm_mul, show 2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ) =
            ((2 * Real.pi *
              ((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ)) : ℝ) : ℂ) *
              Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hfin_tsum : ∀ s : Finset ℤ,
        (∑ n ∈ s, ∑' m : ℤ, Fh (m : ℝ) * Complex.exp (2 * Real.pi * Complex.I *
          (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))) =
        ∑' m : ℤ, Fh (m : ℝ) * ∑ n ∈ s, Complex.exp (2 * Real.pi * Complex.I *
          (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ)) := by
      classical
      intro s
      have hs_sum : ∀ s : Finset ℤ, Summable (fun m : ℤ ↦ Fh (m : ℝ) * ∑ n ∈ s,
          Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          refine ((hterm_sum b).add iht).congr fun m ↦ ?_
          rw [Finset.sum_insert hb, mul_add]
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, ← (hterm_sum a).tsum_add (hs_sum s)]
        refine tsum_congr fun m ↦ ?_
        rw [Finset.sum_insert ha, mul_add]
    have hI_eq_fourier (N : ℕ) : I_term N h = ∑' m : ℤ, Fh (m : ℝ) * A_term N m := by
      dsimp only [I_term]
      have hpoiss (n : ℤ) :
          (∑' k : ℤ, ψ (e₂ (h : ℝ) (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) =
          ∑' m : ℤ, Fh (m : ℝ) * Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ)) := by
        have hp := real_schwartz_poisson ψh (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α)
        dsimp only [Fh, ψh, vertSliceSchwartz_apply] at hp ⊢
        rw [hp]
        refine tsum_congr fun m ↦ ?_
        rw [SchwartzMap.fourier_coe]
        congr 2; push_cast; ring
      simp_rw [hpoiss]
      rw [hfin_tsum]
      have hsum_A : Summable (fun m : ℤ ↦ Fh (m : ℝ) *
          ∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            Complex.exp (2 * Real.pi * Complex.I *
              (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))) := by
        refine Summable.of_norm_bounded
          (hFh_sum.mul_right ((2 * (N + 1) : ℕ) : ℝ)) fun m ↦ ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I *
            (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))‖ = 1 :=
          fun n ↦ by
            rw [show 2 * Real.pi * Complex.I *
                (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ) =
                ((2 * Real.pi *
                  ((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ)) : ℝ) : ℂ) *
                  Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
        simp_rw [h1]
        simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
        have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
        rw [hcard_eq]
      rw [← hsum_A.tsum_mul_left]
      exact tsum_congr fun m ↦ by dsimp only [A_term]; ring
    simp_rw [hI_eq_fourier]
    let lim_m : ℤ → ℂ := fun m ↦ if m = 0 then Fh 0 else 0
    have hFh0 : Fh 0 = ∫ y : ℝ, ψ (e₂ (h : ℝ) y) := by
      dsimp only [Fh, ψh]
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      simp
    rw [← hFh0, show Fh 0 = ∑' m : ℤ, lim_m m by simp [lim_m]]
    refine tendsto_tsum_of_dominated_convergence hFh_sum (fun m ↦ ?_)
      (Eventually.of_forall fun N m ↦ ?_)
    · by_cases hm0 : m = 0
      · subst hm0
        have heq : (fun N : ℕ ↦ Fh ((0 : ℤ) : ℝ) * A_term N 0) =
            fun _ : ℕ ↦ lim_m 0 := funext fun N ↦ by
          dsimp only [A_term, lim_m]
          simp only [↓reduceIte, Int.cast_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
            Finset.sum_const, Int.card_Ico]
          have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by
            omega
          rw [hcard_eq, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), mul_one]
        rw [heq]; exact tendsto_const_nhds
      · simp only [lim_m, hm0, ↓reduceIte]
        simpa only [mul_zero] using (tendsto_exp_avg_irrational hα hh0 hm0).const_mul (Fh (m : ℝ))
    · have hA_le : ‖A_term N m‖ ≤ 1 := by
        dsimp only [A_term]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ n ∈ Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              Complex.exp (2 * Real.pi * Complex.I *
                (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))‖ ≤
            ((2 * (N + 1) : ℕ) : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ n : ℤ, ‖Complex.exp (2 * Real.pi * Complex.I *
              (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ))‖ = 1 :=
            fun n ↦ by
              rw [show 2 * Real.pi * Complex.I *
                  (((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ) : ℝ) : ℂ) =
                  ((2 * Real.pi *
                    ((2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α) * (m : ℝ)) : ℝ) : ℂ) *
                    Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
          simp_rw [h1]
          simp only [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
          have hcard_eq : (((N + 1 : ℕ) : ℤ) - -((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by
            omega
          rw [hcard_eq]
        have h2N_pos : (0 : ℝ) < ((2 * (N + 1) : ℕ) : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
          (inv_mul_cancel₀ h2N_pos.ne')
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _)).trans_eq (mul_one _)

end VagueConvergence

/-! ### 2. Distributional Fourier transform $\widehat{\gamma} = \sigma$ -/

section FourierDuality

private def swapE2CLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ e₂ (x 1) (x 0)
      map_add' := fun x y ↦ e₂_ext (by simp) (by simp)
      map_smul' := fun r x ↦ e₂_ext (by simp) (by simp)
      invFun := fun x ↦ e₂ (x 1) (x 0)
      left_inv := fun x ↦ e₂_ext (by simp) (by simp)
      right_inv := fun x ↦ e₂_ext (by simp) (by simp)
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm] }

@[simp]
private lemma swapE2CLE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    swapE2CLE x = e₂ (x 1) (x 0) := rfl

private lemma measurePreserving_swapE2 :
    MeasurePreserving swapE2CLE (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume := by
  let li : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := swapE2CLE
      map_add' := swapE2CLE.map_add
      map_smul' := swapE2CLE.map_smul
      invFun := swapE2CLE
      left_inv := fun x ↦ e₂_ext (by simp) (by simp)
      right_inv := fun x ↦ e₂_ext (by simp) (by simp)
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [add_comm] }
  exact li.measurePreserving

private lemma integral_fourier_snd (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (ξ : ℝ) :
    ∫ η : ℝ, (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (e₂ ξ η) =
      𝓕 (horizSliceSchwartz 0 ψ : ℝ → ℂ) ξ := by
  let Fψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := 𝓕 ψ
  obtain ⟨Cψ, _, hψ_bd⟩ := schwartz_sep_decay_bound ψ
  let G : ℝ → ℂ := fun y ↦ ∫ x : ℝ, Real.fourierChar (-(x * ξ)) • ψ (e₂ x y)
  have hG_cont : Continuous G := by
    refine continuous_of_dominated
      (fun y ↦ (((Continuous.measurable (by fun_prop)).aestronglyMeasurable).smul
        (horizSliceSchwartz y ψ).continuous.aestronglyMeasurable))
      (fun y ↦ .of_forall fun x ↦ ?_)
      (integrable_inv_one_add_sq.const_mul Cψ)
      (.of_forall fun x ↦ by
        have hc : Continuous (fun y : ℝ ↦ ψ (e₂ x y)) := (vertSliceSchwartz x ψ).continuous
        exact hc.const_smul _)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    refine (hψ_bd x y).trans ?_
    have hy_le : ((1 + |y|) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg y])
    have hx_le : ((1 + |x|) ^ 2)⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [abs_nonneg x, sq_abs x])
    calc Cψ * ((1 + |x|) ^ 2)⁻¹ * ((1 + |y|) ^ 2)⁻¹
        ≤ Cψ * ((1 + |x|) ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hy_le (by positivity)
      _ = Cψ * ((1 + |x|) ^ 2)⁻¹ := mul_one _
      _ ≤ Cψ * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hx_le (by positivity)
  have hψ_prod_int : Integrable (fun p : ℝ × ℝ ↦ ψ (e₂ p.2 p.1))
      ((volume : Measure ℝ).prod volume) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ ψ (equivR2.symm p))
        ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (measurePreserving_equivR2.symm.integrable_comp_emb
        equivR2.symm.measurableEmbedding).mpr ψ.integrable
    exact h1.swap.congr (.of_forall fun ⟨y, x⟩ ↦ by simp [Prod.swap])
  have hK_int (η : ℝ) : Integrable
      (fun p : ℝ × ℝ ↦ Real.fourierChar (-⟪p.1, η⟫_ℝ) •
        (Real.fourierChar (-(p.2 * ξ)) • ψ (e₂ p.2 p.1)))
      ((volume : Measure ℝ).prod volume) := by
    have hψc : Continuous (fun p : ℝ × ℝ ↦ ψ (e₂ p.2 p.1)) := by
      have heq : (fun p : ℝ × ℝ ↦ ψ (e₂ p.2 p.1)) =
          fun p : ℝ × ℝ ↦ ψ (p.2 • e₂ 1 0 + p.1 • e₂ 0 1) := by
        ext p; congr 1; ext i; fin_cases i <;> simp
      rw [heq]
      exact ψ.continuous.comp (by fun_prop)
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Real.fourierChar (-⟪p.1, η⟫_ℝ) •
          (Real.fourierChar (-(p.2 * ξ)) • ψ (e₂ p.2 p.1))) :=
      (Real.continuous_fourierChar.comp (by fun_prop)).smul
        ((Real.continuous_fourierChar.comp (by fun_prop)).smul hψc)
    refine hψ_prod_int.norm.mono' hcont.measurable.aestronglyMeasurable
      (.of_forall fun ⟨y, x⟩ ↦ ?_)
    simp [Circle.smul_def]
  have hG_int : Integrable G volume := by
    have h0 := (hK_int 0).integral_prod_left
    refine h0.congr (.of_forall fun y ↦ ?_)
    simp [G]
  have hFG_eq : 𝓕 G = fun η : ℝ ↦ Fψ (e₂ ξ η) := by
    ext η
    rw [Real.fourier_eq]
    dsimp only [G, Fψ]
    have hlhs_prod : (∫ v : ℝ, Real.fourierChar (-⟪v, η⟫_ℝ) •
          ∫ x : ℝ, Real.fourierChar (-(x * ξ)) • ψ (e₂ x v)) =
        ∫ p : ℝ × ℝ, Real.fourierChar (-⟪p.1, η⟫_ℝ) •
          (Real.fourierChar (-(p.2 * ξ)) • ψ (e₂ p.2 p.1)) ∂(volume.prod volume) := by
      rw [integral_prod _ (hK_int η)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp_rw [Circle.smul_def, smul_eq_mul]
      exact (integral_const_mul _ _).symm
    have hrhs_prod : Fψ (e₂ ξ η) =
        ∫ p : ℝ × ℝ, Real.fourierChar (-⟪equivR2.symm p.swap, e₂ ξ η⟫_ℝ) •
          ψ (equivR2.symm p.swap) ∂(volume.prod volume) := by
      dsimp only [Fψ]
      rw [SchwartzMap.fourier_coe, Real.fourier_eq,
        ← measurePreserving_equivR2.symm.integral_comp', Measure.volume_eq_prod,
        ← integral_prod_swap (fun p : ℝ × ℝ ↦
          Real.fourierChar (-⟪equivR2.symm p, e₂ ξ η⟫_ℝ) • ψ (equivR2.symm p))]
    rw [hlhs_prod, hrhs_prod]
    refine integral_congr_ae (.of_forall fun ⟨y, x⟩ ↦ ?_)
    dsimp only [Prod.swap]
    simp only [equivR2_symm_apply, Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply,
      ← Complex.exp_add]
    congr 2
    rw [PiLp.inner_apply, Fin.sum_univ_two, e₂_apply_zero, e₂_apply_one]
    simp; ring
  have hFG_int : Integrable (𝓕 G) volume := by
    rw [hFG_eq]
    exact (vertSliceSchwartz ξ Fψ).integrable
  have hinv := congrFun (hG_cont.fourierInv_fourier_eq hG_int hFG_int) 0
  rw [Real.fourierInv_eq] at hinv
  have hlhs : (∫ v : ℝ, Real.fourierChar ⟪v, (0 : ℝ)⟫_ℝ • 𝓕 G v) =
      ∫ η : ℝ, Fψ (e₂ ξ η) := by
    rw [hFG_eq]
    simp
  have hrhs : G 0 = 𝓕 (horizSliceSchwartz 0 ψ : ℝ → ℂ) ξ := by
    dsimp only [G]
    rw [Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [horizSliceSchwartz_apply]
    exact congr_arg (fun θ : ℝ ↦ Real.fourierChar θ • ψ (e₂ x 0)) (by simp [mul_comm])
  rw [← hlhs, hinv, hrhs]

private lemma integral_fourier_fst (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (η : ℝ) :
    ∫ ξ : ℝ, (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (e₂ ξ η) =
      𝓕 (vertSliceSchwartz 0 ψ : ℝ → ℂ) η := by
  let ψs : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ swapE2CLE ψ
  have hF_swap (ξ : ℝ) :
      (𝓕 ψs : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (e₂ η ξ) =
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (e₂ ξ η) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    nth_rw 2 [← measurePreserving_swapE2.integral_comp swapE2CLE.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_apply, ψs, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    refine congr_arg (fun θ : ℝ ↦ Real.fourierChar θ • ψ (swapE2CLE z)) ?_
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [add_comm]
  have hsnd := integral_fourier_snd ψs η
  simp_rw [hF_swap] at hsnd
  have hslice_eq : (horizSliceSchwartz 0 ψs : ℝ → ℂ) = (vertSliceSchwartz 0 ψ : ℝ → ℂ) := by
    ext y; simp [ψs]
  rwa [hslice_eq] at hsnd

/-- **Diffraction identity in Example 3.4 (`main.tex:1124–1125`)**:
$\widehat{\gamma} = \sigma$ as tempered distributions (`∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ` for every
`φ ∈ 𝓢(ℝ^2, ℂ)`). -/
theorem quadraticShear_fourier_autocorrelation_eq_diffraction
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ t, 𝓕 φ t ∂quadraticShearAutocorrelation = ∫ y, φ y ∂quadraticShearDiffraction := by
  let hγ_tb := isTranslationBounded_quadraticShearAutocorrelation
  let hσ_tb := isTranslationBounded_quadraticShearDiffraction
  let _ := hγ_tb.hasTemperateGrowth
  let _ := hσ_tb.hasTemperateGrowth
  let Fφ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := 𝓕 φ
  have hlhs_expand : ∫ t, Fφ t ∂quadraticShearAutocorrelation =
      (∑' m : ℤ, Fφ (e₂ 0 (m : ℝ))) +
        ∑' h : {h : ℤ // h ≠ 0}, ∫ η : ℝ, Fφ (e₂ (h.1 : ℝ) η) := by
    have hint : Integrable (Fφ : _ → ℂ) quadraticShearAutocorrelation := Fφ.integrable
    rw [quadraticShearAutocorrelation_eq_sum] at hint ⊢
    obtain ⟨h1, h2⟩ := integrable_add_measure.mp hint
    rw [integral_add_measure h1 h2, integral_sum_measure h1, integral_sum_measure h2]
    congr 1
    · exact tsum_congr fun m ↦ integral_dirac _ _
    · refine tsum_congr fun h ↦ ?_
      have hm_line : Measurable (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) := by
        have heq : (fun y : ℝ ↦ e₂ (h.1 : ℝ) y) = fun y ↦ equivR2.symm ((h.1 : ℝ), y) := by
          ext y; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_left
      exact integral_map hm_line.aemeasurable Fφ.continuous.aestronglyMeasurable
  have hrhs_expand : ∫ y, φ y ∂quadraticShearDiffraction =
      (∑' k : ℤ, φ (e₂ (k : ℝ) 0)) +
        ∑' m : {m : ℤ // m ≠ 0}, ∫ x : ℝ, φ (e₂ x (m.1 : ℝ)) := by
    have hint : Integrable (φ : _ → ℂ) quadraticShearDiffraction := φ.integrable
    rw [quadraticShearDiffraction_eq_sum] at hint ⊢
    obtain ⟨h1, h2⟩ := integrable_add_measure.mp hint
    rw [integral_add_measure h1 h2, integral_sum_measure h1, integral_sum_measure h2]
    congr 1
    · exact tsum_congr fun k ↦ integral_dirac _ _
    · refine tsum_congr fun m ↦ ?_
      have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      exact integral_map hm_line.aemeasurable φ.continuous.aestronglyMeasurable
  have hpoiss_h :
      (∑' h : ℤ, ∫ η : ℝ, Fφ (e₂ (h : ℝ) η)) = ∑' k : ℤ, φ (e₂ (k : ℝ) 0) := by
    have hp := (real_schwartz_poisson (horizSliceSchwartz 0 φ) 0).symm
    simp only [zero_add, horizSliceSchwartz_apply, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one] at hp
    rw [← hp]
    exact tsum_congr fun h ↦ integral_fourier_snd φ (h : ℝ)
  have h0_eq : ∫ η : ℝ, Fφ (e₂ 0 η) = ∫ x : ℝ, φ (e₂ x 0) := by
    rw [integral_fourier_snd φ 0, Real.fourier_eq]
    simp [horizSliceSchwartz_apply]
  let ψ_inv : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := 𝓕⁻ φ
  have hF_ψ_inv : (𝓕 ψ_inv : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) = φ := by
    ext z
    rw [SchwartzMap.fourier_coe]
    dsimp only [ψ_inv]
    rw [SchwartzMap.fourierInv_coe]
    exact congrFun (φ.continuous.fourier_fourierInv_eq φ.integrable
      (by rw [← SchwartzMap.fourier_coe]; exact Fφ.integrable)) z
  have hψ_inv_vert (y : ℝ) : vertSliceSchwartz 0 ψ_inv y = Fφ (e₂ 0 (-y)) := by
    rw [vertSliceSchwartz_apply]
    dsimp only [ψ_inv, Fφ]
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    refine congr_arg (fun θ : ℝ ↦ Real.fourierChar θ • φ z) ?_
    have hneg_e : e₂ 0 (-y) = -e₂ 0 y := e₂_ext (by simp) (by simp)
    rw [hneg_e, inner_neg_right, neg_neg]
  have hpoiss_m :
      (∑' m : ℤ, Fφ (e₂ 0 (m : ℝ))) = ∑' m : ℤ, ∫ x : ℝ, φ (e₂ x (m : ℝ)) := by
    have hp := real_schwartz_poisson (vertSliceSchwartz 0 ψ_inv) 0
    simp only [zero_add, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one] at hp
    have hlhs_neg : (∑' k : ℤ, vertSliceSchwartz 0 ψ_inv (k : ℝ)) =
        ∑' m : ℤ, Fφ (e₂ 0 (m : ℝ)) := by
      simp_rw [hψ_inv_vert]
      rw [← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun m ↦ by simp
    have hrhs_fst : (∑' m : ℤ, 𝓕 (vertSliceSchwartz 0 ψ_inv : ℝ → ℂ) (m : ℝ)) =
        ∑' m : ℤ, ∫ x : ℝ, φ (e₂ x (m : ℝ)) := by
      refine tsum_congr fun m ↦ ?_
      have hfst := (integral_fourier_fst ψ_inv (m : ℝ)).symm
      rwa [hF_ψ_inv] at hfst
    rw [← hlhs_neg, hp, hrhs_fst]
  have hsum_F_int : Summable (fun h : ℤ ↦ ∫ η : ℝ, Fφ (e₂ (h : ℝ) η)) := by
    have hs : Summable (fun h : ℤ ↦ ‖𝓕 (horizSliceSchwartz 0 φ : ℝ → ℂ) (h : ℝ)‖) := by
      refine (summable_norm_schwartz1D_shift (𝓕 (horizSliceSchwartz 0 φ)) 0).congr fun h ↦ ?_
      rw [zero_add, SchwartzMap.fourier_coe]
    exact Summable.of_norm (hs.congr fun h ↦ by rw [integral_fourier_snd])
  have hsum_φ_int : Summable (fun m : ℤ ↦ ∫ x : ℝ, φ (e₂ x (m : ℝ))) := by
    have hs : Summable (fun m : ℤ ↦ ‖𝓕 (vertSliceSchwartz 0 ψ_inv : ℝ → ℂ) (m : ℝ)‖) := by
      refine (summable_norm_schwartz1D_shift (𝓕 (vertSliceSchwartz 0 ψ_inv)) 0).congr fun m ↦ ?_
      rw [zero_add, SchwartzMap.fourier_coe]
    refine Summable.of_norm (hs.congr fun m ↦ ?_)
    have hfst := integral_fourier_fst ψ_inv (m : ℝ)
    rw [hF_ψ_inv] at hfst
    rw [hfst]
  have hsplit_F : (∑' h : ℤ, ∫ η : ℝ, Fφ (e₂ (h : ℝ) η)) =
      (∫ η : ℝ, Fφ (e₂ 0 η)) + ∑' h : {h : ℤ // h ≠ 0}, ∫ η : ℝ, Fφ (e₂ (h.1 : ℝ) η) := by
    simpa only [Int.cast_zero] using tsum_int_eq_zero_add_ne_zero hsum_F_int
  have hsplit_φ : (∑' m : ℤ, ∫ x : ℝ, φ (e₂ x (m : ℝ))) =
      (∫ x : ℝ, φ (e₂ x 0)) + ∑' m : {m : ℤ // m ≠ 0}, ∫ x : ℝ, φ (e₂ x (m.1 : ℝ)) := by
    simpa only [Int.cast_zero] using tsum_int_eq_zero_add_ne_zero hsum_φ_int
  change ∫ t, Fφ t ∂quadraticShearAutocorrelation = ∫ y, φ y ∂quadraticShearDiffraction
  rw [hlhs_expand, hrhs_expand, hpoiss_m, hsplit_φ, h0_eq] at *
  linear_combination hpoiss_h - hsplit_F

end FourierDuality

/-! ### 3. Mixed pure-point and singular-continuous weak tiling of $\Omega^\complement$ -/

section MixedWeakTiling

/-- Sum representation of `quadraticShearPurePointPart`:
$\mu_{\mathrm{pp}} = \sum_{k \in \mathbb{Z} \setminus \{0\}} \delta_{(k, 0)}$. -/
theorem quadraticShearPurePointPart_eq_sum :
    quadraticShearPurePointPart =
      Measure.sum fun k : {k : ℤ // k ≠ 0} ↦ Measure.dirac (e₂ (k.1 : ℝ) 0) := by
  have hcntℤ0 : (Set.range (Int.cast : ℤ → ℝ) \ {0}).Countable :=
    (Set.countable_range _).mono Set.sdiff_subset
  let _ : SFinite nonzeroIntCountingMeasure := by
    rw [nonzeroIntCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ0
  let eℤ0 : {k : ℤ // k ≠ 0} ≃ (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ) :=
    { toFun := fun k ↦ ⟨(k.1 : ℝ), ⟨k.1, rfl⟩, by simp [k.2]⟩
      invFun := fun x ↦ ⟨x.2.1.choose, fun h0 ↦ x.2.2 <| by
        rw [Set.mem_singleton_iff, ← x.2.1.choose_spec, h0, Int.cast_zero]⟩
      left_inv := fun k ↦ Subtype.ext <| Int.cast_injective (α := ℝ) <| by
        exact (Exists.choose_spec (⟨k.1, rfl⟩ : ∃ m : ℤ, (m : ℝ) = (k.1 : ℝ)))
      right_inv := fun x ↦ Subtype.ext <| x.2.1.choose_spec }
  ext A hA
  have hB : MeasurableSet (equivR2.symm ⁻¹' A) := hA.preimage equivR2.symm.measurable
  rw [quadraticShearPurePointPart_def, Measure.map_apply equivR2.symm.measurable hA,
    Measure.prod_apply_symm hB, lintegral_dirac, nonzeroIntCountingMeasure_def,
    countingOn_eq_sum hcntℤ0, Measure.sum_apply _ (hB.preimage measurable_prodMk_right),
    ← eℤ0.tsum_eq, Measure.sum_apply _ hA]
  refine tsum_congr fun k ↦ ?_
  have h1 : ((eℤ0 k : (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ)) : ℝ) = (k.1 : ℝ) := rfl
  rw [h1, Measure.dirac_apply' _ (hB.preimage measurable_prodMk_right),
    Measure.dirac_apply' _ hA]
  by_cases hk : e₂ (k.1 : ℝ) 0 ∈ A <;> simp [hk]

/-- Sum-of-lines representation of `quadraticShearSingularContPart`:
$$\mu_{\mathrm{sc}} = \sum_{m \in \mathbb{Z} \setminus \{0\}}
  (m_1).\mathrm{map}(x \mapsto (x, m)).$$ -/
theorem quadraticShearSingularContPart_eq_sum :
    quadraticShearSingularContPart =
      Measure.sum fun m : {m : ℤ // m ≠ 0} ↦
        (volume : Measure ℝ).map (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
  have hcntℤ0 : (Set.range (Int.cast : ℤ → ℝ) \ {0}).Countable :=
    (Set.countable_range _).mono Set.sdiff_subset
  let _ : SFinite nonzeroIntCountingMeasure := by
    rw [nonzeroIntCountingMeasure_def]; exact sfinite_countingOn_of_countable hcntℤ0
  let eℤ0 : {m : ℤ // m ≠ 0} ≃ (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ) :=
    { toFun := fun m ↦ ⟨(m.1 : ℝ), ⟨m.1, rfl⟩, by simp [m.2]⟩
      invFun := fun x ↦ ⟨x.2.1.choose, fun h0 ↦ x.2.2 <| by
        rw [Set.mem_singleton_iff, ← x.2.1.choose_spec, h0, Int.cast_zero]⟩
      left_inv := fun m ↦ Subtype.ext <| Int.cast_injective (α := ℝ) <| by
        exact (Exists.choose_spec (⟨m.1, rfl⟩ : ∃ k : ℤ, (k : ℝ) = (m.1 : ℝ)))
      right_inv := fun x ↦ Subtype.ext <| x.2.1.choose_spec }
  ext A hA
  have hB : MeasurableSet (equivR2.symm ⁻¹' A) := hA.preimage equivR2.symm.measurable
  rw [quadraticShearSingularContPart_def, Measure.map_apply equivR2.symm.measurable hA,
    Measure.prod_apply_symm hB, nonzeroIntCountingMeasure_def, lintegral_countingOn hcntℤ0,
    ← eℤ0.tsum_eq, Measure.sum_apply _ hA]
  refine tsum_congr fun m ↦ ?_
  have h1 : ((eℤ0 m : (Set.range (Int.cast : ℤ → ℝ) \ {0} : Set ℝ)) : ℝ) = (m.1 : ℝ) := rfl
  have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
    have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
      ext x; simp
    rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
  rw [h1, Measure.map_apply hm_line hA]
  congr 1; ext x; simp

private lemma quadraticShearDiffraction_eq_dirac_add_parts :
    quadraticShearDiffraction =
      Measure.dirac 0 + (quadraticShearPurePointPart + quadraticShearSingularContPart) := by
  ext A hA
  rw [quadraticShearDiffraction_eq_sum, add_apply, add_apply, add_apply,
    quadraticShearPurePointPart_eq_sum, quadraticShearSingularContPart_eq_sum,
    Measure.sum_apply _ hA, Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    ← add_assoc]
  congr 1
  rw [← singleton_add_tsum_ne (i := (0 : ℤ))
    (f := fun k : ℤ ↦ Measure.dirac (e₂ (k : ℝ) 0) A)]
  simp only [Int.cast_zero, e₂_zero]

private lemma quadraticShearDiffraction_restrict_posDiffSet :
    quadraticShearDiffraction.restrict (posDiffSet centeredUnitSquare) = Measure.dirac 0 ∧
      quadraticShearDiffraction.restrict (posDiffSet centeredUnitSquare)ᶜ =
        quadraticShearPurePointPart + quadraticShearSingularContPart := by
  have hopen := isOpen_posDiffSet measurableSet_centeredUnitSquare
    isBounded_centeredUnitSquare.measure_lt_top
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ posDiffSet centeredUnitSquare :=
    zero_mem_posDiffSet (by simp)
  have hpp_zero : quadraticShearPurePointPart (posDiffSet centeredUnitSquare) = 0 := by
    rw [quadraticShearPurePointPart_eq_sum, Measure.sum_apply _ hopen.measurableSet]
    have hk0 (k : {k : ℤ // k ≠ 0}) :
        Measure.dirac (e₂ (k.1 : ℝ) 0) (posDiffSet centeredUnitSquare) = 0 := by
      rw [Measure.dirac_apply' _ hopen.measurableSet]
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      rw [posDiffSet_centeredUnitSquare, Set.mem_ofPred, e₂_apply_zero, Set.mem_Ioo] at hmem
      have h1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs k.2
      rcases le_or_gt 0 (k.1 : ℝ) with hnn | hneg
      · rw [abs_of_nonneg hnn] at h1; linarith [hmem.1.2]
      · rw [abs_of_neg hneg] at h1; linarith [hmem.1.1]
    simp [hk0]
  have hsc_zero : quadraticShearSingularContPart (posDiffSet centeredUnitSquare) = 0 := by
    rw [quadraticShearSingularContPart_eq_sum, Measure.sum_apply _ hopen.measurableSet]
    have hm0 (m : {m : ℤ // m ≠ 0}) :
        ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ)))
          (posDiffSet centeredUnitSquare) = 0 := by
      have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      rw [Measure.map_apply hm_line hopen.measurableSet]
      have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' posDiffSet centeredUnitSquare = ∅ := by
        ext x
        simp only [Set.mem_preimage, posDiffSet_centeredUnitSquare, Set.mem_ofPred,
          e₂_apply_one, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hm1 hm2
        have h1 : (1 : ℝ) ≤ |(m.1 : ℝ)| := by exact_mod_cast Int.one_le_abs m.2
        rcases le_or_gt 0 (m.1 : ℝ) with hnn | hneg
        · rw [abs_of_nonneg hnn] at h1; linarith
        · rw [abs_of_neg hneg] at h1; linarith
      rw [hemp, measure_empty]
    simp [hm0]
  constructor
  · ext A hA
    rw [Measure.restrict_apply hA, quadraticShearDiffraction_eq_dirac_add_parts,
      add_apply, add_apply,
      measure_mono_null Set.inter_subset_right hpp_zero,
      measure_mono_null Set.inter_subset_right hsc_zero, add_zero, add_zero,
      Measure.dirac_apply' 0 (hA.inter hopen.measurableSet), Measure.dirac_apply' 0 hA]
    by_cases h0A : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A <;> simp [h0A, h0_mem]
  · ext A hA
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ A ∩ (posDiffSet centeredUnitSquare)ᶜ :=
      fun hx ↦ hx.2 h0_mem
    rw [Measure.restrict_apply hA, quadraticShearDiffraction_eq_dirac_add_parts,
      add_apply, add_apply,
      Measure.dirac_apply' 0 (hA.inter hopen.isClosed_compl.measurableSet),
      Set.indicator_of_notMem h0_not, zero_add]
    congr 1
    · have hdiff : A = (A ∩ (posDiffSet centeredUnitSquare)ᶜ) ∪
          (A ∩ posDiffSet centeredUnitSquare) := by
        rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
      have hunion := measure_union (μ := quadraticShearPurePointPart)
        (s₁ := A ∩ (posDiffSet centeredUnitSquare)ᶜ) (s₂ := A ∩ posDiffSet centeredUnitSquare)
        (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_left)
        (hA.inter hopen.measurableSet)
      rw [← hdiff, measure_mono_null Set.inter_subset_right hpp_zero, add_zero] at hunion
      exact hunion.symm
    · have hdiff : A = (A ∩ (posDiffSet centeredUnitSquare)ᶜ) ∪
          (A ∩ posDiffSet centeredUnitSquare) := by
        rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
      have hunion := measure_union (μ := quadraticShearSingularContPart)
        (s₁ := A ∩ (posDiffSet centeredUnitSquare)ᶜ) (s₂ := A ∩ posDiffSet centeredUnitSquare)
        (Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_left)
        (hA.inter hopen.measurableSet)
      rw [← hdiff, measure_mono_null Set.inter_subset_right hsc_zero, add_zero] at hunion
      exact hunion.symm

/-- `quadraticShearSingularContPart` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_quadraticShearSingularContPart :
    NullSingletonClass quadraticShearSingularContPart := by
  constructor
  intro z
  rw [quadraticShearSingularContPart_eq_sum, Measure.sum_apply _ (measurableSet_singleton z)]
  have hm0 (m : {m : ℤ // m ≠ 0}) :
      ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) {z} = 0 := by
    have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
      have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
        ext x; simp
      rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
    rw [Measure.map_apply hm_line (measurableSet_singleton z)]
    refine measure_mono_null (s := (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' {z}) (t := {z 0})
      (fun x hx ↦ ?_) Real.volume_singleton
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [Set.mem_singleton_iff, ← hx, e₂_apply_zero]
  simp [hm0]

/-- **Example 3.4 (`main.tex:1081–1130`)**: complete proper tiling, Lebesgue
spectrum, cube-averaged vague autocorrelation limit, diffraction formula, and mixed pure-point plus
singular-continuous non-proper weak tiling properties of $\Omega = [-\tfrac{1}{2}, \tfrac{1}{2}]^2$
and $\Lambda_\alpha = \{(n, n^2\alpha + m) : n, m \in \mathbb{Z}\}$ for irrational $\alpha$. -/
theorem quadraticShear_autocorrelation_diffraction_weakTiling {α : ℝ} (hα : Irrational α) :
    let Ω := centeredUnitSquare
    let Λ := quadraticShearSet α
    let γ := quadraticShearAutocorrelation
    let σ := quadraticShearDiffraction
    let μ_pp := quadraticShearPurePointPart
    let μ_sc := quadraticShearSingularContPart
    let μ := (volume Ω)⁻¹ • σ.restrict (posDiffSet Ω)ᶜ
    IsProperTilingMeasure Ω Set.univ (countingOn Λ) ∧
      HasLebesgueSpectrum Ω Λ ∧
      (∀ N : ℕ, 1 ≤ N →
        (quadraticShearTruncation α N).ncard = 4 * N ^ 2 ∧
        ∀ h : ℤ,
          (((quadraticShearTruncation α N).ncard : ℝ≥0∞)⁻¹ •
            (countingOn Λ ∗ countingOn (-(quadraticShearTruncation α N)))).restrict
              {x | x 0 = (h : ℝ)} =
          ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
            ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
              Measure.sum fun k : ℤ ↦
                Measure.dirac (e₂ (h : ℝ)
                  (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ)))) ∧
      (∀ f : C_c(EuclideanSpace ℝ (Fin 2), ℝ),
        Tendsto (fun N : ℕ ↦
          ∫ x, f x ∂(((quadraticShearTruncation α (N + 1)).ncard : ℝ≥0∞)⁻¹ •
            (countingOn Λ ∗ countingOn (-(quadraticShearTruncation α (N + 1))))))
          atTop (𝓝 (∫ x, f x ∂γ))) ∧
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ), ∫ t, 𝓕 φ t ∂γ = ∫ y, φ y ∂σ) ∧
      σ.restrict (posDiffSet Ω) = Measure.dirac 0 ∧
      μ = μ_pp + μ_sc ∧
      μ_pp ≠ 0 ∧
      μ_pp (Set.range fun k : {k : ℤ // k ≠ 0} ↦ e₂ (k.1 : ℝ) 0)ᶜ = 0 ∧
      μ_pp ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      μ_sc ≠ 0 ∧
      NullSingletonClass μ_sc ∧
      μ_sc ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      μ_pp ⟂ₘ μ_sc ∧
      IsWeakTilingMeasure Ω Ωᶜ μ ∧
      ¬ IsProperTilingMeasure Ω Ωᶜ μ := by
  intro Ω Λ γ σ μ_pp μ_sc μ
  have htrunc : ∀ N : ℕ, 1 ≤ N →
      (quadraticShearTruncation α N).ncard = 4 * N ^ 2 ∧
      ∀ h : ℤ,
        (((quadraticShearTruncation α N).ncard : ℝ≥0∞)⁻¹ •
          (countingOn Λ ∗ countingOn (-(quadraticShearTruncation α N)))).restrict
            {x | x 0 = (h : ℝ)} =
        ((2 * N : ℕ) : ℝ≥0∞)⁻¹ •
          ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            Measure.sum fun k : ℤ ↦
              Measure.dirac (e₂ (h : ℝ)
                (2 * (h : ℝ) * (n : ℝ) * α + (h : ℝ) ^ 2 * α + (k : ℝ))) := fun N hN ↦ by
    obtain ⟨hc, _, _, hl⟩ := quadraticShear_truncation_line_restriction α hN
    exact ⟨hc, hl⟩
  obtain ⟨hσ_posDiff, hσ_compl⟩ := quadraticShearDiffraction_restrict_posDiffSet
  have hμ_eq : μ = μ_pp + μ_sc := by
    dsimp only [μ, Ω, σ, μ_pp, μ_sc]
    rw [volume_centeredUnitSquare, inv_one, one_smul, hσ_compl]
  let S_atoms : Set (EuclideanSpace ℝ (Fin 2)) :=
    Set.range fun k : {k : ℤ // k ≠ 0} ↦ e₂ (k.1 : ℝ) 0
  have hS_atoms_meas : MeasurableSet S_atoms := (Set.countable_range _).measurableSet
  have hpp_compl : μ_pp S_atomsᶜ = 0 := by
    dsimp only [μ_pp]
    rw [quadraticShearPurePointPart_eq_sum, Measure.sum_apply _ hS_atoms_meas.compl]
    have hk0 (k : {k : ℤ // k ≠ 0}) :
        Measure.dirac (e₂ (k.1 : ℝ) 0) S_atomsᶜ = 0 := by
      have hnot : e₂ (k.1 : ℝ) 0 ∉ S_atomsᶜ := fun hc ↦ hc ⟨k, rfl⟩
      rw [Measure.dirac_apply' _ hS_atoms_meas.compl]
      exact Set.indicator_of_notMem hnot _
    simp [hk0]
  have hpp_sing_vol : μ_pp ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    ⟨S_atomsᶜ, hS_atoms_meas.compl, hpp_compl, by
      rw [compl_compl]; exact (Set.countable_range _).measure_zero volume⟩
  have hpp_ne : μ_pp ≠ 0 := by
    intro h0
    have h1 : μ_pp {e₂ 1 0} = 1 := by
      dsimp only [μ_pp]
      rw [quadraticShearPurePointPart_eq_sum,
        Measure.sum_apply _ (measurableSet_singleton (e₂ 1 0)),
        tsum_eq_single ⟨1, one_ne_zero⟩]
      · simp
      · intro k hk
        rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        refine Set.indicator_of_notMem (fun heq ↦ hk <| Subtype.ext ?_) _
        rw [Set.mem_singleton_iff] at heq
        exact Int.cast_injective (α := ℝ) (by simpa using (e₂_inj heq).1)
    simp [h0] at h1
  let H_lines : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ m : {m : ℤ // m ≠ 0}, {z | z 1 = (m.1 : ℝ)}
  have hH_meas : MeasurableSet H_lines :=
    MeasurableSet.iUnion fun _ ↦
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet
  have hsc_compl : μ_sc H_linesᶜ = 0 := by
    dsimp only [μ_sc]
    rw [quadraticShearSingularContPart_eq_sum, Measure.sum_apply _ hH_meas.compl]
    have hm0 (m : {m : ℤ // m ≠ 0}) :
        ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) H_linesᶜ = 0 := by
      have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      rw [Measure.map_apply hm_line hH_meas.compl]
      have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' H_linesᶜ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_compl_iff, H_lines, Set.mem_iUnion, Set.mem_ofPred,
          not_exists, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        exact ⟨m, e₂_apply_one _ _⟩
      rw [hemp, measure_empty]
    simp [hm0]
  have hH_vol_zero : (volume : Measure (EuclideanSpace ℝ (Fin 2))) H_lines = 0 := by
    dsimp only [H_lines]
    rw [measure_iUnion_null_iff]
    intro m
    have hpre : equivR2 ⁻¹' (Set.univ ×ˢ {(m.1 : ℝ)}) = {z | z 1 = (m.1 : ℝ)} := by
      ext z; simp
    rw [← hpre, measurePreserving_equivR2.measure_preimage
        (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hsc_sing_vol : μ_sc ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    ⟨H_linesᶜ, hH_meas.compl, hsc_compl, by rw [compl_compl]; exact hH_vol_zero⟩
  have hpp_sing_sc : μ_pp ⟂ₘ μ_sc := by
    refine ⟨H_lines, hH_meas, ?_, hsc_compl⟩
    dsimp only [μ_pp]
    rw [quadraticShearPurePointPart_eq_sum, Measure.sum_apply _ hH_meas]
    have hk0 (k : {k : ℤ // k ≠ 0}) : Measure.dirac (e₂ (k.1 : ℝ) 0) H_lines = 0 := by
      rw [Measure.dirac_apply' _ hH_meas]
      refine Set.indicator_of_notMem (fun hx ↦ ?_) _
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
      rw [Set.mem_ofPred, e₂_apply_one] at hm
      exact m.2 (Int.cast_eq_zero.mp hm.symm)
    simp [hk0]
  let seg_half : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ z 1 = 1}
  have hseg_meas : MeasurableSet seg_half :=
    ((measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const).measurableSet)
  have hseg_bdd : Bornology.IsBounded seg_half := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2, fun z ⟨hz0, hz1⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two, hz1]
    rw [Set.mem_Icc] at hz0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz0.1, abs_one]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsc_seg : μ_sc seg_half = (2 : ℝ≥0∞)⁻¹ := by
    dsimp only [μ_sc]
    rw [quadraticShearSingularContPart_eq_sum, Measure.sum_apply _ hseg_meas,
      tsum_eq_single ⟨1, one_ne_zero⟩]
    · have hm_line : Measurable (fun x : ℝ ↦ e₂ x (1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (1 : ℝ)) = fun x ↦ equivR2.symm (x, (1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      rw [Int.cast_one, Measure.map_apply hm_line hseg_meas,
        show (fun x : ℝ ↦ e₂ x (1 : ℝ)) ⁻¹' seg_half = Set.Icc (0 : ℝ) (1 / 2) by
          ext x; simp [seg_half],
        Real.volume_Icc, sub_zero, one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    · intro m hm
      have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
        have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
          ext x; simp
        rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
      rw [Measure.map_apply hm_line hseg_meas]
      have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' seg_half = ∅ := by
        ext x
        simp only [Set.mem_preimage, seg_half, Set.mem_ofPred, e₂_apply_one,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hm1
        exact hm <| Subtype.ext <| Int.cast_injective (α := ℝ) (by simpa using hm1)
      rw [hemp, measure_empty]
  have hsc_ne : μ_sc ≠ 0 := fun h0 ↦ by
    simp only [h0, FunLike.coe_zero, Pi.zero_apply] at hsc_seg
    exact ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hsc_seg.symm
  have hμ_weak : IsWeakTilingMeasure Ω Ωᶜ μ := by
    let _ : IsLocallyFiniteMeasure σ :=
      isTranslationBounded_quadraticShearDiffraction.isLocallyFiniteMeasure
    have hμ_le_σ : μ ≤ σ := by
      rw [hμ_eq]
      dsimp only [σ, μ_pp, μ_sc]
      rw [quadraticShearDiffraction_eq_dirac_add_parts]
      intro s
      simp [add_apply]
    let _ : IsLocallyFiniteMeasure μ :=
      (isTranslationBounded_quadraticShearDiffraction.mono hμ_le_σ).isLocallyFiniteMeasure
    refine isWeakTilingMeasure_iff.mpr ⟨inferInstance, ?_⟩
    let N_grid : Set (ℝ × ℝ) :=
      {p | (∃ k : ℤ, p.1 + 1 / 2 = (k : ℝ)) ∨ (∃ m : ℤ, p.2 + 1 / 2 = (m : ℝ))}
    have hN_null : volume (equivR2 ⁻¹' N_grid) = 0 := by
      have h1 : (volume : Measure (ℝ × ℝ)) {p | ∃ k : ℤ, p.1 + 1 / 2 = (k : ℝ)} = 0 := by
        have heq : {p : ℝ × ℝ | ∃ k : ℤ, p.1 + 1 / 2 = (k : ℝ)} =
            ⋃ k : ℤ, {((k : ℝ) - 1 / 2)} ×ˢ Set.univ := by
          ext ⟨u, v⟩; simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_univ, and_true]
          exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
        rw [heq, measure_iUnion_null_iff]; intro k
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have h2 : (volume : Measure (ℝ × ℝ)) {p | ∃ m : ℤ, p.2 + 1 / 2 = (m : ℝ)} = 0 := by
        have heq : {p : ℝ × ℝ | ∃ m : ℤ, p.2 + 1 / 2 = (m : ℝ)} =
            ⋃ m : ℤ, Set.univ ×ˢ {((m : ℝ) - 1 / 2)} := by
          ext ⟨u, v⟩; simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_prod,
            Set.mem_singleton_iff, Set.mem_univ, true_and]
          exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m, by linarith⟩⟩
        rw [heq, measure_iUnion_null_iff]; intro m
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact measurePreserving_equivR2.quasiMeasurePreserving.preimage_null
        (measure_union_null h1 h2)
    have hσ_ae : indicatorConv Ω σ =ᵐ[volume] fun _ ↦ (1 : ℝ) := by
      filter_upwards [compl_mem_ae_iff.mpr hN_null] with z hz
      simp only [Set.mem_compl_iff, Set.mem_preimage, equivR2_apply, N_grid, Set.mem_ofPred,
        not_or, not_exists] at hz
      obtain ⟨hz0_not, hz1_not⟩ := hz
      let S_z : Set (EuclideanSpace ℝ (Fin 2)) := (fun y ↦ z - y) ⁻¹' Ω
      have hS_meas : MeasurableSet S_z :=
        measurableSet_centeredUnitSquare.preimage (continuous_const.sub continuous_id).measurable
      rw [indicatorConv_eq_measureReal measurableSet_centeredUnitSquare, Measure.real_def]
      change (σ S_z).toReal = 1
      dsimp only [σ]
      rw [quadraticShearDiffraction_eq_sum, add_apply,
        Measure.sum_apply _ hS_meas, Measure.sum_apply _ hS_meas]
      let k₀ : ℤ := ⌊z 0 + 1 / 2⌋
      have hk₀_lt : (k₀ : ℝ) < z 0 + 1 / 2 :=
        lt_of_le_of_ne (Int.floor_le _) (fun h ↦ hz0_not k₀ h.symm)
      have hk₀_gt : z 0 + 1 / 2 < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      set m₀ : ℤ := ⌊z 1 + 1 / 2⌋
      have hm₀_lt : (m₀ : ℝ) < z 1 + 1 / 2 :=
        lt_of_le_of_ne (Int.floor_le _) (fun h ↦ hz1_not m₀ h.symm)
      have hm₀_gt : z 1 + 1 / 2 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
      by_cases hm₀0 : m₀ = 0
      · have hz1_in : z 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
          rw [hm₀0] at hm₀_lt hm₀_gt
          simp only [Int.cast_zero, zero_add] at hm₀_lt hm₀_gt
          exact ⟨by linarith, by linarith⟩
        have h1 : (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) S_z) = 1 := by
          rw [tsum_eq_single k₀]
          · rw [Measure.dirac_apply' _ hS_meas]
            refine Set.indicator_of_mem ?_ _
            simp only [S_z, Ω, Set.mem_preimage, mem_centeredUnitSquare_iff, PiLp.sub_apply,
              e₂_apply_zero, e₂_apply_one, sub_zero, Set.mem_Icc]
            exact ⟨⟨by linarith, by linarith⟩, hz1_in⟩
          · intro k hk
            rw [Measure.dirac_apply' _ hS_meas]
            refine Set.indicator_of_notMem (fun hmem ↦ hk ?_) _
            simp only [S_z, Ω, Set.mem_preimage, mem_centeredUnitSquare_iff, PiLp.sub_apply,
              e₂_apply_zero, Set.mem_Icc] at hmem
            have ha : (k₀ : ℝ) - 1 < (k : ℝ) := by linarith [hmem.1.2]
            have hb : (k : ℝ) < (k₀ : ℝ) + 1 := by linarith [hmem.1.1]
            have ha' : k₀ - 1 < k := by exact_mod_cast ha
            have hb' : k < k₀ + 1 := by exact_mod_cast hb
            omega
        have h2 : (∑' m : {m : ℤ // m ≠ 0},
            ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) S_z) = 0 := by
          have hm_each (m : {m : ℤ // m ≠ 0}) :
              ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) S_z = 0 := by
            have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
              have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
                ext x; simp
              rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
            rw [Measure.map_apply hm_line hS_meas]
            have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' S_z = ∅ := by
              ext x
              simp only [Set.mem_preimage, S_z, Ω, mem_centeredUnitSquare_iff, PiLp.sub_apply,
                e₂_apply_one, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ hlo hhi
              rw [hm₀0] at hm₀_lt hm₀_gt
              simp only [Int.cast_zero, zero_add] at hm₀_lt hm₀_gt
              have ha : (-1 : ℝ) < (m.1 : ℝ) := by linarith
              have hb : (m.1 : ℝ) < 1 := by linarith
              have ha' : -1 < m.1 := by exact_mod_cast ha
              have hb' : m.1 < 1 := by exact_mod_cast hb
              exact m.2 (by omega)
            rw [hemp, measure_empty]
          simp [hm_each]
        change (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) S_z +
          ∑' m : {m : ℤ // m ≠ 0},
            ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) S_z).toReal = 1
        rw [h1, h2, add_zero, ENNReal.toReal_one]
      · have hz1_not_in : z 1 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun ⟨hlo, hhi⟩ ↦ hm₀0 <| by
          have ha : (-1 : ℝ) < (m₀ : ℝ) := by linarith
          have hb : (m₀ : ℝ) < 1 := by linarith
          have ha' : -1 < m₀ := by exact_mod_cast ha
          have hb' : m₀ < 1 := by exact_mod_cast hb
          omega
        have h1 : (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) S_z) = 0 := by
          have hk_each (k : ℤ) : Measure.dirac (e₂ (k : ℝ) 0) S_z = 0 := by
            rw [Measure.dirac_apply' _ hS_meas]
            refine Set.indicator_of_notMem (fun hmem ↦ hz1_not_in ?_) _
            dsimp only [S_z, Ω] at hmem
            rw [Set.mem_preimage, mem_centeredUnitSquare_iff] at hmem
            simpa using hmem.2
          simp [hk_each]
        have h2 : (∑' m : {m : ℤ // m ≠ 0},
            ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) S_z) = 1 := by
          rw [tsum_eq_single ⟨m₀, hm₀0⟩]
          · have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m₀ : ℝ)) := by
              have heq : (fun x : ℝ ↦ e₂ x (m₀ : ℝ)) = fun x ↦ equivR2.symm (x, (m₀ : ℝ)) := by
                ext x; simp
              rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
            rw [Measure.map_apply hm_line hS_meas]
            have hpre_eq : (fun x : ℝ ↦ e₂ x (m₀ : ℝ)) ⁻¹' S_z =
                Set.Icc (z 0 - 1 / 2) (z 0 + 1 / 2) := by
              ext x
              simp only [Set.mem_preimage, S_z, Ω, mem_centeredUnitSquare_iff, PiLp.sub_apply,
                e₂_apply_zero, e₂_apply_one, Set.mem_Icc]
              exact ⟨fun ⟨⟨h1a, h1b⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
                fun ⟨h1a, h1b⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
            rw [hpre_eq, Real.volume_Icc]
            norm_num
          · intro m hm
            have hm_line : Measurable (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) := by
              have heq : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) = fun x ↦ equivR2.symm (x, (m.1 : ℝ)) := by
                ext x; simp
              rw [heq]; exact equivR2.symm.measurable.comp measurable_prodMk_right
            rw [Measure.map_apply hm_line hS_meas]
            have hemp : (fun x : ℝ ↦ e₂ x (m.1 : ℝ)) ⁻¹' S_z = ∅ := by
              ext x
              simp only [Set.mem_preimage, S_z, Ω, mem_centeredUnitSquare_iff, PiLp.sub_apply,
                e₂_apply_one, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
              intro _ hlo hhi
              have ha : (m₀ : ℝ) - 1 < (m.1 : ℝ) := by linarith
              have hb : (m.1 : ℝ) < (m₀ : ℝ) + 1 := by linarith
              have ha' : m₀ - 1 < m.1 := by exact_mod_cast ha
              have hb' : m.1 < m₀ + 1 := by exact_mod_cast hb
              have hm_eq : m.1 = m₀ := by omega
              exact hm (Subtype.ext hm_eq)
            rw [hemp, measure_empty]
        change (∑' k : ℤ, Measure.dirac (e₂ (k : ℝ) 0) S_z +
          ∑' m : {m : ℤ // m ≠ 0},
            ((volume : Measure ℝ).map (fun x ↦ e₂ x (m.1 : ℝ))) S_z).toReal = 1
        rw [h1, h2, zero_add, ENNReal.toReal_one]
    have hσ_decomp : σ = Measure.dirac 0 + μ := by
      rw [hμ_eq]
      exact quadraticShearDiffraction_eq_dirac_add_parts
    filter_upwards [hσ_ae] with x hx
    rw [hσ_decomp, indicatorConv_add_measure measurableSet_centeredUnitSquare
      isBounded_centeredUnitSquare (Measure.dirac 0) μ x,
      indicatorConv_apply Ω (Measure.dirac 0) x, integral_dirac, sub_zero] at hx
    by_cases hxΩ : x ∈ Ω <;> simp [hxΩ] at hx ⊢ <;> linarith
  have hμ_not_proper : ¬ IsProperTilingMeasure Ω Ωᶜ μ := by
    intro hprop
    have hmem := hprop.apply_mem_range_natCast hseg_meas hseg_bdd
    have hpp_seg : μ_pp seg_half = 0 := by
      dsimp only [μ_pp]
      rw [quadraticShearPurePointPart_eq_sum, Measure.sum_apply _ hseg_meas]
      have hk0 (k : {k : ℤ // k ≠ 0}) : Measure.dirac (e₂ (k.1 : ℝ) 0) seg_half = 0 := by
        have hnot : e₂ (k.1 : ℝ) 0 ∉ seg_half := fun hx ↦ by simp [seg_half] at hx
        rw [Measure.dirac_apply' _ hseg_meas]
        exact Set.indicator_of_notMem hnot _
      simp [hk0]
    have hμ_seg : μ seg_half = (2 : ℝ≥0∞)⁻¹ := by
      rw [hμ_eq, add_apply, hpp_seg, hsc_seg, zero_add]
    rw [hμ_seg] at hmem
    obtain ⟨m, hm⟩ := hmem
    rcases m with _ | m
    · rw [Nat.cast_zero] at hm
      exact absurd hm.symm (ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    · have hge1 : (1 : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_pos m
      rw [hm] at hge1
      have hlt1 : (2 : ℝ≥0∞)⁻¹ < 1 := by norm_num
      exact not_le_of_gt hlt1 hge1
  exact ⟨isProperTilingMeasure_univ_quadraticShear α, hasLebesgueSpectrum_quadraticShear α,
    htrunc, quadraticShear_tendsto_vague_autocorrelation hα,
    quadraticShear_fourier_autocorrelation_eq_diffraction, hσ_posDiff, hμ_eq, hpp_ne, hpp_compl,
    hpp_sing_vol, hsc_ne, nullSingletonClass_quadraticShearSingularContPart,
    hsc_sing_vol, hpp_sing_sc, hμ_weak, hμ_not_proper⟩

end MixedWeakTiling

end Papers.arxiv_1904_12262
